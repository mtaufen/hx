use std::collections::{BTreeSet, HashMap};

use slate::MemStorage;

use crate::dialect::TermBuilder;
use crate::egraph::EGraph;
use crate::lower::{denote_core_to_triage, verify_jet_against_triage};
use crate::proof::{
    AxiomRule, RuleBook, DIALECT_ARITH, DIALECT_CORE, DIALECT_TREE, DIALECT_TRIAGE, OP_ARITH_ADD,
    OP_ARITH_EQ, OP_ARITH_LT, OP_ARITH_MUL, OP_ARITH_NEG, OP_ARITH_SUB, OP_CORE_APP, OP_CORE_FST,
    OP_CORE_LAM, OP_CORE_LET, OP_CORE_PAIR, OP_CORE_SND, OP_TREE_APP, OP_TREE_LEAF, OP_TRIAGE_APP,
    OP_TRIAGE_LEAF,
};
use crate::store::{LatticeStore, LatticeStoreError, Namespace};
use crate::term::{TermNode, TermPool};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SyntaxError {
    Parse(String),
    Macro(String),
    Elaborate(String),
    Store(String),
    Proof(String),
}

impl From<LatticeStoreError> for SyntaxError {
    fn from(e: LatticeStoreError) -> Self {
        SyntaxError::Store(format!("{:?}", e))
    }
}

/// S-expression AST carrying Flatt-style sets of hygiene scopes on symbols.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Sexp {
    Int(i64),
    Sym {
        name: String,
        scopes: BTreeSet<u64>,
    },
    List(Vec<Sexp>),
}

impl Sexp {
    pub fn sym(name: impl Into<String>) -> Self {
        Sexp::Sym {
            name: name.into(),
            scopes: BTreeSet::new(),
        }
    }

    pub fn as_sym_name(&self) -> Option<&str> {
        match self {
            Sexp::Sym { name, .. } => Some(name.as_str()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    LParen,
    RParen,
    Atom(String),
}

fn tokenize(src: &str) -> Result<Vec<Token>, SyntaxError> {
    let mut tokens = Vec::new();
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
        } else if c == ';' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if c == '(' {
            tokens.push(Token::LParen);
            i += 1;
        } else if c == ')' {
            tokens.push(Token::RParen);
            i += 1;
        } else {
            let start = i;
            while i < chars.len()
                && !chars[i].is_whitespace()
                && chars[i] != '('
                && chars[i] != ')'
                && chars[i] != ';'
            {
                i += 1;
            }
            let atom: String = chars[start..i].iter().collect();
            tokens.push(Token::Atom(atom));
        }
    }
    Ok(tokens)
}

fn parse_one(tokens: &[Token], pos: &mut usize) -> Result<Sexp, SyntaxError> {
    if *pos >= tokens.len() {
        return Err(SyntaxError::Parse("unexpected EOF".into()));
    }
    match &tokens[*pos] {
        Token::LParen => {
            *pos += 1;
            let mut items = Vec::new();
            while *pos < tokens.len() && tokens[*pos] != Token::RParen {
                items.push(parse_one(tokens, pos)?);
            }
            if *pos >= tokens.len() {
                return Err(SyntaxError::Parse("unclosed '('".into()));
            }
            *pos += 1;
            Ok(Sexp::List(items))
        }
        Token::RParen => Err(SyntaxError::Parse("unexpected ')'".into())),
        Token::Atom(s) => {
            *pos += 1;
            if let Ok(v) = s.parse::<i64>() {
                Ok(Sexp::Int(v))
            } else {
                Ok(Sexp::sym(s.as_str()))
            }
        }
    }
}

/// Parses one or more S-expressions from source text.
pub fn read_sexps(src: &str) -> Result<Vec<Sexp>, SyntaxError> {
    let tokens = tokenize(src)?;
    let mut pos = 0usize;
    let mut out = Vec::new();
    while pos < tokens.len() {
        out.push(parse_one(&tokens, &mut pos)?);
    }
    Ok(out)
}

/// Hygienic macro definition: `(defmacro name (p1 p2 ...) template)`.
#[derive(Debug, Clone)]
pub struct MacroDef {
    pub params: Vec<String>,
    pub template: Sexp,
}

fn subst_template(
    tmpl: &Sexp,
    bindings: &HashMap<String, Sexp>,
    intro_scope: u64,
) -> Sexp {
    match tmpl {
        Sexp::Int(v) => Sexp::Int(*v),
        Sexp::Sym { name, scopes } => {
            if let Some(arg_sexp) = bindings.get(name) {
                // Macro argument retains caller's scopes (hygienic!).
                arg_sexp.clone()
            } else {
                let mut next = scopes.clone();
                next.insert(intro_scope);
                Sexp::Sym {
                    name: name.clone(),
                    scopes: next,
                }
            }
        }
        Sexp::List(xs) => Sexp::List(
            xs.iter()
                .map(|x| subst_template(x, bindings, intro_scope))
                .collect(),
        ),
    }
}

#[derive(Debug, Clone)]
pub struct LocalBinding {
    name: String,
    scopes: BTreeSet<u64>,
    level: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalOutput {
    Def {
        name: String,
        hash: [u8; 32],
    },
    Macro {
        name: String,
    },
    Rule {
        name: String,
        rule_id: u32,
    },
    Proved {
        lhs_hash: [u8; 32],
        rhs_hash: [u8; 32],
        steps: usize,
    },
    ProvedJet {
        lhs_hash: [u8; 32],
        rhs_hash: [u8; 32],
        fast_steps: usize,
        triage_nf_hash: [u8; 32],
    },
    CheckedPred {
        pred_hash: [u8; 32],
        term_hash: [u8; 32],
        steps: usize,
    },
    Expr {
        term_id: u32,
        hash: [u8; 32],
    },
    Branch {
        name: String,
    },
    Commit {
        branch: String,
        causal_hash: [u8; 32],
    },
    Deps {
        name: String,
        deps: Vec<[u8; 32]>,
    },
}

/// Interactive/batch LATTICE session combining hygienic macros, S-expression elaboration,
/// Unison `#hash`/named bindings, `RuleBook`, e-graph prover, and Triage jet oracle.
pub struct LatticeSession {
    pub store: LatticeStore<MemStorage>,
    pub pool: TermPool,
    pub rules: RuleBook,
    pub macros: HashMap<String, MacroDef>,
    pub current_branch: String,
    pub current_ns: Namespace,
    next_scope: u64,
}

impl LatticeSession {
    pub fn new() -> Result<Self, SyntaxError> {
        Ok(Self {
            store: LatticeStore::open_in_memory()?,
            pool: TermPool::new(),
            rules: RuleBook {
                pats: TermPool::new(),
                rules: Vec::new(),
            },
            macros: HashMap::new(),
            current_branch: "main".to_string(),
            current_ns: Namespace::new(),
            next_scope: 1,
        })
    }

    fn fresh_scope(&mut self) -> u64 {
        let s = self.next_scope;
        self.next_scope += 1;
        s
    }

    /// Expands hygienic macros recursively using sets-of-scopes.
    pub fn expand_macros(&mut self, sexp: Sexp, fuel: usize) -> Result<Sexp, SyntaxError> {
        if fuel == 0 {
            return Err(SyntaxError::Macro("macro expansion fuel exhausted".into()));
        }
        match sexp {
            Sexp::Int(_) | Sexp::Sym { .. } => Ok(sexp),
            Sexp::List(mut items) => {
                if items.is_empty() {
                    return Ok(Sexp::List(items));
                }
                if let Some(head) = items[0].as_sym_name().map(|s| s.to_string()) {
                    // Do not prematurely expand `defmacro` template definition
                    if head == "defmacro" {
                        return Ok(Sexp::List(items));
                    }
                    if let Some(mdef) = self.macros.get(&head).cloned() {
                        if items.len() - 1 != mdef.params.len() {
                            return Err(SyntaxError::Macro(format!(
                                "macro '{}' expected {} args, got {}",
                                head,
                                mdef.params.len(),
                                items.len() - 1
                            )));
                        }
                        let mut bindings = HashMap::new();
                        for (p, arg) in mdef.params.iter().zip(items.drain(1..)) {
                            bindings.insert(p.clone(), arg);
                        }
                        let scope = self.fresh_scope();
                        let expanded = subst_template(&mdef.template, &bindings, scope);
                        return self.expand_macros(expanded, fuel - 1);
                    }
                }
                let mut out = Vec::with_capacity(items.len());
                for it in items {
                    out.push(self.expand_macros(it, fuel - 1)?);
                }
                Ok(Sexp::List(out))
            }
        }
    }

    fn resolve_local(locals: &[LocalBinding], name: &str, use_scopes: &BTreeSet<u64>) -> Option<u32> {
        let mut best: Option<(usize, usize, u32)> = None; // (scope_len, stack_idx, level)
        for (idx, b) in locals.iter().enumerate() {
            if b.name == name && b.scopes.is_subset(use_scopes) {
                let slen = b.scopes.len();
                let better = match best {
                    None => true,
                    Some((bs, bi, _)) => slen > bs || (slen == bs && idx > bi),
                };
                if better {
                    best = Some((slen, idx, b.level));
                }
            }
        }
        best.map(|(_, _, lvl)| lvl)
    }

    /// Elaborates an expanded `Sexp` into `self.pool`, resolving local binders (with
    /// sets-of-scopes hygiene), `?meta` pattern vars, `#hash` refs, and named store defs.
    pub fn elaborate_with_metas(
        &mut self,
        sexp: &Sexp,
        locals: &mut Vec<LocalBinding>,
        metas: &mut HashMap<String, u32>,
    ) -> Result<u32, SyntaxError> {
        match sexp {
            Sexp::Int(v) => self
                .pool
                .push_leaf(TermNode::ConstI64 { val: *v })
                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into())),
            Sexp::Sym { name, scopes } => {
                if let Some(level) = Self::resolve_local(locals, name, scopes) {
                    let db_idx = (locals.len() as u32) - 1 - level;
                    return self
                        .pool
                        .push_leaf(TermNode::BVar { idx: db_idx })
                        .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                }
                if let Some(meta_name) = name.strip_prefix('?') {
                    let next_id = metas.len() as u32;
                    let mid = *metas.entry(meta_name.to_string()).or_insert(next_id);
                    return self
                        .pool
                        .push_leaf(TermNode::Meta { id: mid })
                        .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                }
                if let Some(hex) = name.strip_prefix('#') {
                    if let Some((_digest, tid)) =
                        self.store.resolve_hash_prefix(hex, &mut self.pool)?
                    {
                        return Ok(tid);
                    }
                    return Err(SyntaxError::Elaborate(format!("unknown hash #{}", hex)));
                }
                if name == "Δ" || name == "tree" {
                    return self
                        .pool
                        .push_op(DIALECT_TREE, OP_TREE_LEAF, 0, &[])
                        .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                }
                if name == "▽" || name == "nabla" {
                    return self
                        .pool
                        .push_op(DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0, &[])
                        .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                }
                if let Some((_digest, tid)) = self.store.resolve_name(name, &mut self.pool)? {
                    return Ok(tid);
                }
                Err(SyntaxError::Elaborate(format!("unbound symbol '{}'", name)))
            }
            Sexp::List(items) => {
                if items.is_empty() {
                    return Err(SyntaxError::Elaborate("empty list '()'".into()));
                }
                if let Some(head) = items[0].as_sym_name() {
                    match head {
                        "lam" => {
                            if items.len() != 3 {
                                return Err(SyntaxError::Elaborate(
                                    "expected (lam (x ...) body)".into(),
                                ));
                            }
                            let Sexp::List(params) = &items[1] else {
                                return Err(SyntaxError::Elaborate(
                                    "expected parameter list in lam".into(),
                                ));
                            };
                            if params.is_empty() {
                                return Err(SyntaxError::Elaborate("empty lam params".into()));
                            }
                            let mut pushed = 0usize;
                            for p in params {
                                let Sexp::Sym { name, scopes } = p else {
                                    return Err(SyntaxError::Elaborate(
                                        "lam param must be symbol".into(),
                                    ));
                                };
                                let lvl = locals.len() as u32;
                                locals.push(LocalBinding {
                                    name: name.clone(),
                                    scopes: scopes.clone(),
                                    level: lvl,
                                });
                                pushed += 1;
                            }
                            let mut cur = self.elaborate_with_metas(&items[2], locals, metas)?;
                            for _ in 0..pushed {
                                locals.pop();
                                cur = self
                                    .pool
                                    .push_op(DIALECT_CORE, OP_CORE_LAM, 1, &[cur])
                                    .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                            }
                            return Ok(cur);
                        }
                        "let" => {
                            if items.len() != 3 {
                                return Err(SyntaxError::Elaborate(
                                    "expected (let (x val) body)".into(),
                                ));
                            }
                            let Sexp::List(pair) = &items[1] else {
                                return Err(SyntaxError::Elaborate(
                                    "expected (x val) in let".into(),
                                ));
                            };
                            if pair.len() != 2 {
                                return Err(SyntaxError::Elaborate(
                                    "expected (x val) in let".into(),
                                ));
                            }
                            let Sexp::Sym { name, scopes } = &pair[0] else {
                                return Err(SyntaxError::Elaborate(
                                    "let binder must be symbol".into(),
                                ));
                            };
                            let val_id = self.elaborate_with_metas(&pair[1], locals, metas)?;
                            let lvl = locals.len() as u32;
                            locals.push(LocalBinding {
                                name: name.clone(),
                                scopes: scopes.clone(),
                                level: lvl,
                            });
                            let body_id = self.elaborate_with_metas(&items[2], locals, metas)?;
                            locals.pop();
                            return self
                                .pool
                                .push_op(DIALECT_CORE, OP_CORE_LET, 2, &[val_id, body_id])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "pair" if items.len() == 3 => {
                            let a = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let b = self.elaborate_with_metas(&items[2], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_CORE, OP_CORE_PAIR, 0, &[a, b])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "fst" if items.len() == 2 => {
                            let p = self.elaborate_with_metas(&items[1], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_CORE, OP_CORE_FST, 0, &[p])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "snd" if items.len() == 2 => {
                            let p = self.elaborate_with_metas(&items[1], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_CORE, OP_CORE_SND, 0, &[p])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "+" if items.len() == 3 => {
                            let a = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let b = self.elaborate_with_metas(&items[2], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_ARITH, OP_ARITH_ADD, 0, &[a, b])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "-" if items.len() == 3 => {
                            let a = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let b = self.elaborate_with_metas(&items[2], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_ARITH, OP_ARITH_SUB, 0, &[a, b])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "*" if items.len() == 3 => {
                            let a = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let b = self.elaborate_with_metas(&items[2], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_ARITH, OP_ARITH_MUL, 0, &[a, b])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "neg" if items.len() == 2 => {
                            let a = self.elaborate_with_metas(&items[1], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_ARITH, OP_ARITH_NEG, 0, &[a])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "=" if items.len() == 3 => {
                            let a = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let b = self.elaborate_with_metas(&items[2], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_ARITH, OP_ARITH_EQ, 0, &[a, b])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "<" if items.len() == 3 => {
                            let a = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let b = self.elaborate_with_metas(&items[2], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_ARITH, OP_ARITH_LT, 0, &[a, b])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "Δ" if items.len() == 2 => {
                            let d = self
                                .pool
                                .push_op(DIALECT_TREE, OP_TREE_LEAF, 0, &[])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                            let x = self.elaborate_with_metas(&items[1], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_TREE, OP_TREE_APP, 0, &[d, x])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "tapp" | "Δ" if items.len() == 3 => {
                            let f = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let x = self.elaborate_with_metas(&items[2], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_TREE, OP_TREE_APP, 0, &[f, x])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "▽" | "nabla" if items.len() == 2 => {
                            let d = self
                                .pool
                                .push_op(DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0, &[])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                            let x = self.elaborate_with_metas(&items[1], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[d, x])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "napp" | "▽" if items.len() == 3 => {
                            let f = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let x = self.elaborate_with_metas(&items[2], locals, metas)?;
                            return self
                                .pool
                                .push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[f, x])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()));
                        }
                        "triage" if items.len() == 5 => {
                            let w = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let x = self.elaborate_with_metas(&items[2], locals, metas)?;
                            let y = self.elaborate_with_metas(&items[3], locals, metas)?;
                            let z = self.elaborate_with_metas(&items[4], locals, metas)?;
                            let mut tb = TermBuilder::from_pool(std::mem::replace(
                                &mut self.pool,
                                TermPool::new(),
                            ));
                            let tid = tb.triage(w, x, y, z);
                            self.pool = tb.into_pool();
                            return Ok(tid);
                        }
                        "match" if items.len() == 5 => {
                            // (match target (leaf e_leaf) ((stem u) e_stem) ((fork u v) e_fork))
                            let target = self.elaborate_with_metas(&items[1], locals, metas)?;
                            let Sexp::List(leaf_arm) = &items[2] else {
                                return Err(SyntaxError::Elaborate("expected (leaf body)".into()));
                            };
                            if leaf_arm.len() != 2 || leaf_arm[0].as_sym_name() != Some("leaf") {
                                return Err(SyntaxError::Elaborate("expected (leaf body)".into()));
                            }
                            let on_leaf = self.elaborate_with_metas(&leaf_arm[1], locals, metas)?;

                            let Sexp::List(stem_arm) = &items[3] else {
                                return Err(SyntaxError::Elaborate(
                                    "expected ((stem u) body)".into(),
                                ));
                            };
                            let Sexp::List(stem_pat) = &stem_arm.get(0).ok_or_else(|| {
                                SyntaxError::Elaborate("expected ((stem u) body)".into())
                            })?
                            else {
                                return Err(SyntaxError::Elaborate(
                                    "expected ((stem u) body)".into(),
                                ));
                            };
                            if stem_arm.len() != 2
                                || stem_pat.len() != 2
                                || stem_pat[0].as_sym_name() != Some("stem")
                            {
                                return Err(SyntaxError::Elaborate(
                                    "expected ((stem u) body)".into(),
                                ));
                            }
                            let Sexp::Sym {
                                name: u_name,
                                scopes: u_scopes,
                            } = &stem_pat[1]
                            else {
                                return Err(SyntaxError::Elaborate(
                                    "stem binder must be symbol".into(),
                                ));
                            };
                            let lvl_u = locals.len() as u32;
                            locals.push(LocalBinding {
                                name: u_name.clone(),
                                scopes: u_scopes.clone(),
                                level: lvl_u,
                            });
                            let stem_body = self.elaborate_with_metas(&stem_arm[1], locals, metas)?;
                            locals.pop();
                            let stem_lam = self
                                .pool
                                .push_op(DIALECT_CORE, OP_CORE_LAM, 1, &[stem_body])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                            let on_stem = denote_core_to_triage(&mut self.pool, stem_lam)
                                .map_err(SyntaxError::Elaborate)?;

                            let Sexp::List(fork_arm) = &items[4] else {
                                return Err(SyntaxError::Elaborate(
                                    "expected ((fork u v) body)".into(),
                                ));
                            };
                            let Sexp::List(fork_pat) = &fork_arm.get(0).ok_or_else(|| {
                                SyntaxError::Elaborate("expected ((fork u v) body)".into())
                            })?
                            else {
                                return Err(SyntaxError::Elaborate(
                                    "expected ((fork u v) body)".into(),
                                ));
                            };
                            if fork_arm.len() != 2
                                || fork_pat.len() != 3
                                || fork_pat[0].as_sym_name() != Some("fork")
                            {
                                return Err(SyntaxError::Elaborate(
                                    "expected ((fork u v) body)".into(),
                                ));
                            }
                            let Sexp::Sym {
                                name: fu_name,
                                scopes: fu_scopes,
                            } = &fork_pat[1]
                            else {
                                return Err(SyntaxError::Elaborate(
                                    "fork binder must be symbol".into(),
                                ));
                            };
                            let Sexp::Sym {
                                name: fv_name,
                                scopes: fv_scopes,
                            } = &fork_pat[2]
                            else {
                                return Err(SyntaxError::Elaborate(
                                    "fork binder must be symbol".into(),
                                ));
                            };
                            let lvl1 = locals.len() as u32;
                            locals.push(LocalBinding {
                                name: fu_name.clone(),
                                scopes: fu_scopes.clone(),
                                level: lvl1,
                            });
                            let lvl2 = locals.len() as u32;
                            locals.push(LocalBinding {
                                name: fv_name.clone(),
                                scopes: fv_scopes.clone(),
                                level: lvl2,
                            });
                            let fork_body = self.elaborate_with_metas(&fork_arm[1], locals, metas)?;
                            locals.pop();
                            locals.pop();
                            let fork_lam_inner = self
                                .pool
                                .push_op(DIALECT_CORE, OP_CORE_LAM, 1, &[fork_body])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                            let fork_lam = self
                                .pool
                                .push_op(DIALECT_CORE, OP_CORE_LAM, 1, &[fork_lam_inner])
                                .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                            let on_fork = denote_core_to_triage(&mut self.pool, fork_lam)
                                .map_err(SyntaxError::Elaborate)?;

                            let mut tb = TermBuilder::from_pool(std::mem::replace(
                                &mut self.pool,
                                TermPool::new(),
                            ));
                            let tid = tb.triage(on_leaf, on_stem, on_fork, target);
                            self.pool = tb.into_pool();
                            return Ok(tid);
                        }
                        "app" => {
                            if items.len() < 3 {
                                return Err(SyntaxError::Elaborate(
                                    "expected (app f x ...)".into(),
                                ));
                            }
                            let mut cur = self.elaborate_with_metas(&items[1], locals, metas)?;
                            for arg in &items[2..] {
                                let aid = self.elaborate_with_metas(arg, locals, metas)?;
                                cur = self
                                    .pool
                                    .push_op(DIALECT_CORE, OP_CORE_APP, 0, &[cur, aid])
                                    .ok_or_else(|| {
                                        SyntaxError::Elaborate("TermPool full".into())
                                    })?;
                            }
                            return Ok(cur);
                        }
                        "ref" => {
                            if items.len() != 2 {
                                return Err(SyntaxError::Elaborate(
                                    "expected (ref name) or (ref #hash_prefix)".into(),
                                ));
                            }
                            let target = items[1].as_sym_name().ok_or_else(|| {
                                SyntaxError::Elaborate("ref target must be symbol".into())
                            })?;
                            let digest = if let Some(prefix) = target.strip_prefix('#') {
                                let mut tmp = TermPool::new();
                                self.store
                                    .resolve_hash_prefix(prefix, &mut tmp)?
                                    .map(|(h, _)| h)
                                    .ok_or_else(|| {
                                        SyntaxError::Elaborate(format!(
                                            "unknown hash prefix #{prefix}"
                                        ))
                                    })?
                            } else if let Some(&h) = self.current_ns.terms.get(target) {
                                h
                            } else {
                                let mut tmp = TermPool::new();
                                self.store
                                    .resolve_name(target, &mut tmp)?
                                    .map(|(h, _)| h)
                                    .ok_or_else(|| {
                                        SyntaxError::Elaborate(format!(
                                            "unknown ref target {target}"
                                        ))
                                    })?
                            };
                            return self.pool.push_ref(digest).ok_or_else(|| {
                                SyntaxError::Elaborate("TermPool full".into())
                            });
                        }
                        _ => {}
                    }
                }
                // General application `(f a1 a2 ...)`
                let mut cur = self.elaborate_with_metas(&items[0], locals, metas)?;
                for arg in &items[1..] {
                    let aid = self.elaborate_with_metas(arg, locals, metas)?;
                    cur = self
                        .pool
                        .push_op(DIALECT_CORE, OP_CORE_APP, 0, &[cur, aid])
                        .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                }
                Ok(cur)
            }
        }
    }

    pub fn elaborate(&mut self, sexp: &Sexp) -> Result<u32, SyntaxError> {
        let mut locals = Vec::new();
        let mut metas = HashMap::new();
        self.elaborate_with_metas(sexp, &mut locals, &mut metas)
    }

    /// Evaluates one top-level command or expression.
    pub fn eval_form(&mut self, form: Sexp) -> Result<EvalOutput, SyntaxError> {
        let expanded = self.expand_macros(form, 128)?;
        if let Sexp::List(ref items) = expanded {
            if let Some(head) = items.first().and_then(|s| s.as_sym_name()) {
                match head {
                    "defmacro" => {
                        if items.len() != 4 {
                            return Err(SyntaxError::Macro(
                                "expected (defmacro name (params...) template)".into(),
                            ));
                        }
                        let name = items[1]
                            .as_sym_name()
                            .ok_or_else(|| SyntaxError::Macro("macro name must be symbol".into()))?
                            .to_string();
                        let Sexp::List(param_sexps) = &items[2] else {
                            return Err(SyntaxError::Macro("macro params must be list".into()));
                        };
                        let mut params = Vec::with_capacity(param_sexps.len());
                        for p in param_sexps {
                            let ps = p.as_sym_name().ok_or_else(|| {
                                SyntaxError::Macro("macro param must be symbol".into())
                            })?;
                            params.push(ps.to_string());
                        }
                        self.macros.insert(
                            name.clone(),
                            MacroDef {
                                params,
                                template: items[3].clone(),
                            },
                        );
                        return Ok(EvalOutput::Macro { name });
                    }
                    "def" => {
                        if items.len() != 3 {
                            return Err(SyntaxError::Elaborate("expected (def name expr)".into()));
                        }
                        let name = items[1]
                            .as_sym_name()
                            .ok_or_else(|| {
                                SyntaxError::Elaborate("def name must be symbol".into())
                            })?
                            .to_string();
                        let tid = self.elaborate(&items[2])?;
                        let hash = self.store.define_name(&name, &self.pool, tid)?;
                        self.current_ns.terms.insert(name.clone(), hash);
                        return Ok(EvalOutput::Def { name, hash });
                    }
                    "branch" => {
                        if items.len() != 2 {
                            return Err(SyntaxError::Elaborate("expected (branch name)".into()));
                        }
                        let name = items[1]
                            .as_sym_name()
                            .ok_or_else(|| {
                                SyntaxError::Elaborate("branch name must be symbol".into())
                            })?
                            .to_string();
                        if let Some(ns) = self.store.get_branch_namespace(&name)? {
                            self.current_ns = ns;
                        }
                        self.current_branch = name.clone();
                        return Ok(EvalOutput::Branch { name });
                    }
                    "commit" => {
                        if items.len() != 2 {
                            return Err(SyntaxError::Elaborate("expected (commit message)".into()));
                        }
                        let msg = items[1]
                            .as_sym_name()
                            .ok_or_else(|| {
                                SyntaxError::Elaborate("commit message must be symbol".into())
                            })?
                            .to_string();
                        let causal_hash = self.store.commit_namespace(
                            &self.current_branch,
                            &self.current_ns,
                            None,
                            &msg,
                        )?;
                        return Ok(EvalOutput::Commit {
                            branch: self.current_branch.clone(),
                            causal_hash,
                        });
                    }
                    "deps" => {
                        if items.len() != 2 {
                            return Err(SyntaxError::Elaborate("expected (deps name)".into()));
                        }
                        let name = items[1]
                            .as_sym_name()
                            .ok_or_else(|| {
                                SyntaxError::Elaborate("deps target must be symbol".into())
                            })?
                            .to_string();
                        let hash = if let Some(&h) = self.current_ns.terms.get(&name) {
                            h
                        } else {
                            let mut tmp = TermPool::new();
                            self.store
                                .resolve_name(&name, &mut tmp)?
                                .map(|(h, _)| h)
                                .ok_or_else(|| {
                                    SyntaxError::Elaborate(format!("unknown def {name}"))
                                })?
                        };
                        let deps = self.store.get_term_deps(&hash)?;
                        return Ok(EvalOutput::Deps { name, deps });
                    }
                    "rule" => {
                        if items.len() != 4 {
                            return Err(SyntaxError::Elaborate(
                                "expected (rule name lhs rhs)".into(),
                            ));
                        }
                        let name = items[1]
                            .as_sym_name()
                            .ok_or_else(|| {
                                SyntaxError::Elaborate("rule name must be symbol".into())
                            })?
                            .to_string();
                        let mut locals = Vec::new();
                        let mut metas = HashMap::new();
                        let lhs_tid =
                            self.elaborate_with_metas(&items[2], &mut locals, &mut metas)?;
                        let rhs_tid =
                            self.elaborate_with_metas(&items[3], &mut locals, &mut metas)?;

                        // Import into self.rules.pats so RuleBook owns self-contained rule terms.
                        let rule_id = self.rules.rules.len() as u32;
                        let lhs_rule = copy_term_into(&self.pool, lhs_tid, &mut self.rules.pats);
                        let rhs_rule = copy_term_into(&self.pool, rhs_tid, &mut self.rules.pats);
                        self.rules.rules.push(AxiomRule {
                            lhs: lhs_rule,
                            rhs: rhs_rule,
                        });
                        self.store.put_rule(&name, &self.pool, lhs_tid, rhs_tid)?;
                        return Ok(EvalOutput::Rule { name, rule_id });
                    }
                    "prove" | "assert-eq" => {
                        if items.len() != 3 {
                            return Err(SyntaxError::Proof(format!(
                                "expected ({} lhs rhs)",
                                head
                            )));
                        }
                        let lhs_tid = self.elaborate(&items[1])?;
                        let rhs_tid = self.elaborate(&items[2])?;
                        let mut eg = EGraph::new();
                        let l_nid = eg.add_term(&self.pool, lhs_tid);
                        let r_nid = eg.add_term(&self.pool, rhs_tid);
                        let (proofs, root) = eg
                            .prove_equiv(&self.rules, l_nid, r_nid, 12)
                            .map_err(|e| SyntaxError::Proof(format!("{:?}", e)))?
                            .ok_or_else(|| {
                                SyntaxError::Proof("failed to prove equivalence".into())
                            })?;
                        let steps = proofs.steps.len();
                        let (lhs_hash, rhs_hash) =
                            self.store
                                .put_verified_proof(&self.rules, &eg.pool, &proofs, root)?;
                        return Ok(EvalOutput::Proved {
                            lhs_hash,
                            rhs_hash,
                            steps,
                        });
                    }
                    "check-pred" => {
                        if items.len() != 3 {
                            return Err(SyntaxError::Proof(
                                "expected (check-pred pred expr)".into(),
                            ));
                        }
                        let pred_tid = self.elaborate(&items[1])?;
                        let term_tid = self.elaborate(&items[2])?;
                        let app_tid = self
                            .pool
                            .push_op(DIALECT_CORE, OP_CORE_APP, 0, &[pred_tid, term_tid])
                            .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                        let one_tid = self
                            .pool
                            .push_leaf(TermNode::ConstI64 { val: 1 })
                            .ok_or_else(|| SyntaxError::Elaborate("TermPool full".into()))?;
                        let mut eg = EGraph::new();
                        let app_nid = eg.add_term(&self.pool, app_tid);
                        let one_nid = eg.add_term(&self.pool, one_tid);
                        let (proofs, root) = eg
                            .prove_equiv(&self.rules, app_nid, one_nid, 12)
                            .map_err(|e| SyntaxError::Proof(format!("{:?}", e)))?
                            .ok_or_else(|| {
                                SyntaxError::Proof("predicate check failed (did not reduce to 1)".into())
                            })?;
                        let steps = proofs.steps.len();
                        self.store
                            .put_verified_proof(&self.rules, &eg.pool, &proofs, root)?;
                        let pred_hash = self.store.put_term(&self.pool, pred_tid)?;
                        let term_hash = self.store.put_term(&self.pool, term_tid)?;
                        return Ok(EvalOutput::CheckedPred {
                            pred_hash,
                            term_hash,
                            steps,
                        });
                    }
                    "prove-jet" => {
                        if items.len() != 3 && items.len() != 4 {
                            return Err(SyntaxError::Proof(
                                "expected (prove-jet lhs rhs [(arg ...)])".into(),
                            ));
                        }
                        let lhs_tid = self.elaborate(&items[1])?;
                        let rhs_tid = self.elaborate(&items[2])?;
                        let mut sample_args = Vec::new();
                        if items.len() == 4 {
                            let Sexp::List(arg_sexps) = &items[3] else {
                                return Err(SyntaxError::Proof(
                                    "prove-jet sample args must be a list".into(),
                                ));
                            };
                            for a in arg_sexps {
                                sample_args.push(self.elaborate(a)?);
                            }
                        }
                        let (eg, fast_proofs, fast_root, lhs_nf, _rhs_nf) =
                            verify_jet_against_triage(
                                &mut self.pool,
                                &self.rules,
                                lhs_tid,
                                rhs_tid,
                                &sample_args,
                                512,
                            )
                            .map_err(SyntaxError::Proof)?;
                        let fast_steps = fast_proofs.steps.len();
                        let (lhs_hash, rhs_hash) = self.store.put_verified_proof(
                            &self.rules,
                            &eg.pool,
                            &fast_proofs,
                            fast_root,
                        )?;
                        let triage_nf_hash = self.store.put_term(&self.pool, lhs_nf)?;
                        return Ok(EvalOutput::ProvedJet {
                            lhs_hash,
                            rhs_hash,
                            fast_steps,
                            triage_nf_hash,
                        });
                    }
                    _ => {}
                }
            }
        }
        let tid = self.elaborate(&expanded)?;
        let hash = self.store.put_term(&self.pool, tid)?;
        Ok(EvalOutput::Expr { term_id: tid, hash })
    }

    pub fn eval_program(&mut self, src: &str) -> Result<Vec<EvalOutput>, SyntaxError> {
        let forms = read_sexps(src)?;
        let mut outs = Vec::with_capacity(forms.len());
        for f in forms {
            outs.push(self.eval_form(f)?);
        }
        Ok(outs)
    }
}

fn copy_term_into(src: &TermPool, id: u32, dst: &mut TermPool) -> u32 {
    match src.nodes[id as usize] {
        TermNode::ConstI64 { val } => dst.push_leaf(TermNode::ConstI64 { val }).unwrap(),
        TermNode::ConstSym { sym } => dst.push_leaf(TermNode::ConstSym { sym }).unwrap(),
        TermNode::BVar { idx } => dst.push_leaf(TermNode::BVar { idx }).unwrap(),
        TermNode::Meta { id: mid } => dst.push_leaf(TermNode::Meta { id: mid }).unwrap(),
        TermNode::Ref { hash_idx } => dst.push_ref(src.hashes[hash_idx as usize]).unwrap(),
        TermNode::CycleRef { member_idx } => {
            dst.push_leaf(TermNode::CycleRef { member_idx }).unwrap()
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } => {
            let mut kids = Vec::with_capacity(args_len as usize);
            for k in 0..(args_len as usize) {
                let cid = src.args[(args_start as usize) + k];
                kids.push(copy_term_into(src, cid, dst));
            }
            dst.push_op(dialect, op, bind_mask, &kids).unwrap()
        }
    }
}

/// Formats a 32-byte BLAKE3 digest as lowercase hex (for Unison `#hash` references).
pub fn hex_digest(digest: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

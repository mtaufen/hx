use strata::strata::StrataRef;

#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Var(pub u16);

#[derive(Clone, Debug)]
pub enum QueryVal {
    Nil,
    Bool(bool),
    Int(i64),
    UInt(u64),
    Float(f64),
    Str(String),
    Bin(Vec<u8>),
    Raw(u64),
}

impl From<bool> for QueryVal {
    fn from(v: bool) -> Self { QueryVal::Bool(v) }
}
impl From<i64> for QueryVal {
    fn from(v: i64) -> Self { QueryVal::Int(v) }
}
impl From<i32> for QueryVal {
    fn from(v: i32) -> Self { QueryVal::Int(v as i64) }
}
impl From<u64> for QueryVal {
    fn from(v: u64) -> Self { QueryVal::UInt(v) }
}
impl From<f64> for QueryVal {
    fn from(v: f64) -> Self { QueryVal::Float(v) }
}
impl From<&str> for QueryVal {
    fn from(v: &str) -> Self { QueryVal::Str(v.to_string()) }
}
impl From<String> for QueryVal {
    fn from(v: String) -> Self { QueryVal::Str(v) }
}
impl From<Vec<u8>> for QueryVal {
    fn from(v: Vec<u8>) -> Self { QueryVal::Bin(v) }
}

#[derive(Clone, Debug)]
pub enum Term {
    Var(Var),
    Const(QueryVal),
    Wildcard,
}

impl Term {
    pub fn var(id: u16) -> Self { Term::Var(Var(id)) }
    pub fn val(v: impl Into<QueryVal>) -> Self { Term::Const(v.into()) }
}

#[derive(Clone, Debug)]
pub enum AttrSpec {
    Name(String),
    Id(u32),
    Var(Var),
}

impl From<&str> for AttrSpec {
    fn from(s: &str) -> Self { AttrSpec::Name(s.to_string()) }
}
impl From<String> for AttrSpec {
    fn from(s: String) -> Self { AttrSpec::Name(s) }
}
impl From<u32> for AttrSpec {
    fn from(id: u32) -> Self { AttrSpec::Id(id) }
}
impl From<Var> for AttrSpec {
    fn from(v: Var) -> Self { AttrSpec::Var(v) }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum PredOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    StrStartsWith,
    StrContains,
}

#[derive(Clone, Debug)]
pub enum WhereClause {
    Pattern { e: Term, a: AttrSpec, v: Term },
    Pred { op: PredOp, lhs: Term, rhs: Term },
    InColl { var: Var, vals: Vec<QueryVal> },
    Or(Vec<Vec<WhereClause>>),
    OrJoin { join_vars: Vec<Var>, branches: Vec<Vec<WhereClause>> },
    Not(Vec<WhereClause>),
    NotJoin { join_vars: Vec<Var>, clauses: Vec<WhereClause> },
    RuleCall { name: String, args: Vec<Term> },
}

#[derive(Clone, Debug)]
pub enum FindExpr {
    Var(Var),
    Count(Var),
    CountDistinct(Var),
    Sum(Var),
    Min(Var),
    Max(Var),
    Avg(Var),
}

#[derive(Clone, Debug)]
pub enum FindSpec {
    Rel(Vec<FindExpr>),
    Coll(FindExpr),
    Tuple(Vec<FindExpr>),
    Scalar(FindExpr),
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum OrderDir {
    Asc,
    Desc,
}

#[derive(Clone, Debug)]
pub struct OrderBy {
    pub var: Var,
    pub dir: OrderDir,
}

#[derive(Clone, Debug)]
pub enum Bind {
    Scalar(Var, QueryVal),
    Coll(Var, Vec<QueryVal>),
    Rel(Vec<Var>, Vec<Vec<QueryVal>>),
    Strata(Var, StrataRef),
}

#[derive(Clone, Debug)]
pub struct RuleDef {
    pub name: String,
    pub head_vars: Vec<Var>,
    pub body: Vec<WhereClause>,
}

#[derive(Clone, Default, Debug)]
pub struct RuleSet {
    pub rules: Vec<RuleDef>,
}

impl RuleSet {
    pub fn new() -> Self {
        Self { rules: Vec::new() }
    }

    pub fn add(mut self, rule: RuleDef) -> Self {
        self.rules.push(rule);
        self
    }

    pub fn push(&mut self, rule: RuleDef) {
        self.rules.push(rule);
    }
}

#[derive(Clone, Debug)]
pub struct Query {
    pub find: FindSpec,
    pub where_clauses: Vec<WhereClause>,
    pub rules: RuleSet,
    pub order_by: Vec<OrderBy>,
    pub limit: Option<usize>,
    pub offset: usize,
}

impl Query {
    pub fn find_rel(exprs: Vec<FindExpr>) -> Self {
        Self {
            find: FindSpec::Rel(exprs),
            where_clauses: Vec::new(),
            rules: RuleSet::new(),
            order_by: Vec::new(),
            limit: None,
            offset: 0,
        }
    }

    pub fn find_coll(expr: FindExpr) -> Self {
        Self {
            find: FindSpec::Coll(expr),
            where_clauses: Vec::new(),
            rules: RuleSet::new(),
            order_by: Vec::new(),
            limit: None,
            offset: 0,
        }
    }

    pub fn find_tuple(exprs: Vec<FindExpr>) -> Self {
        Self {
            find: FindSpec::Tuple(exprs),
            where_clauses: Vec::new(),
            rules: RuleSet::new(),
            order_by: Vec::new(),
            limit: None,
            offset: 0,
        }
    }

    pub fn find_scalar(expr: FindExpr) -> Self {
        Self {
            find: FindSpec::Scalar(expr),
            where_clauses: Vec::new(),
            rules: RuleSet::new(),
            order_by: Vec::new(),
            limit: None,
            offset: 0,
        }
    }

    pub fn where_pat(mut self, e: Term, a: impl Into<AttrSpec>, v: Term) -> Self {
        self.where_clauses.push(WhereClause::Pattern { e, a: a.into(), v });
        self
    }

    pub fn where_pred(mut self, op: PredOp, lhs: Term, rhs: Term) -> Self {
        self.where_clauses.push(WhereClause::Pred { op, lhs, rhs });
        self
    }

    pub fn where_in(mut self, var: Var, vals: Vec<QueryVal>) -> Self {
        self.where_clauses.push(WhereClause::InColl { var, vals });
        self
    }

    pub fn where_or(mut self, branches: Vec<Vec<WhereClause>>) -> Self {
        self.where_clauses.push(WhereClause::Or(branches));
        self
    }

    pub fn where_or_join(mut self, join_vars: Vec<Var>, branches: Vec<Vec<WhereClause>>) -> Self {
        self.where_clauses.push(WhereClause::OrJoin { join_vars, branches });
        self
    }

    pub fn where_not(mut self, clauses: Vec<WhereClause>) -> Self {
        self.where_clauses.push(WhereClause::Not(clauses));
        self
    }

    pub fn where_not_join(mut self, join_vars: Vec<Var>, clauses: Vec<WhereClause>) -> Self {
        self.where_clauses.push(WhereClause::NotJoin { join_vars, clauses });
        self
    }

    pub fn where_rule(mut self, name: impl Into<String>, args: Vec<Term>) -> Self {
        self.where_clauses.push(WhereClause::RuleCall { name: name.into(), args });
        self
    }

    pub fn with_rules(mut self, rules: RuleSet) -> Self {
        self.rules = rules;
        self
    }

    pub fn order_by(mut self, var: Var, dir: OrderDir) -> Self {
        self.order_by.push(OrderBy { var, dir });
        self
    }

    pub fn limit(mut self, limit: usize) -> Self {
        self.limit = Some(limit);
        self
    }

    pub fn offset(mut self, offset: usize) -> Self {
        self.offset = offset;
        self
    }
}

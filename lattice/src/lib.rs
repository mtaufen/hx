pub mod cap;
pub mod term;
pub mod proof;
#[cfg(not(verus_only))]
pub mod dialect;
#[cfg(not(verus_only))]
pub mod egraph;
#[cfg(not(verus_only))]
pub mod lower;
#[cfg(not(verus_only))]
pub mod store;
#[cfg(not(verus_only))]
pub mod syntax;

pub use cap::{
    attenuate, CapError, CapHeap, CapPtr, FOTEntry, Region, PERM_ALL, PERM_EXEC, PERM_GRANT,
    PERM_READ, PERM_SCRUB, PERM_WRITE,
};
pub use proof::{
    AxiomRule, ProofError, ProofPool, ProofStep, RuleBook, DIALECT_ARITH, DIALECT_CAP,
    DIALECT_CORE, DIALECT_SSA, DIALECT_TREE, DIALECT_TRIAGE, OP_ARITH_ADD, OP_ARITH_EQ,
    OP_ARITH_LT, OP_ARITH_MUL, OP_ARITH_NEG, OP_ARITH_SUB, OP_CORE_APP, OP_CORE_FST, OP_CORE_LAM,
    OP_CORE_LET, OP_CORE_PAIR, OP_CORE_SND, OP_TREE_APP, OP_TREE_LEAF, OP_TRIAGE_APP,
    OP_TRIAGE_LEAF,
};
pub use term::{MAX_TERM_DEPTH, TermNode, TermPool};


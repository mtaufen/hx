use vstd::prelude::*;

verus! {

pub fn slate_ping() -> (x: u64)
    ensures x == 1,
{
    1
}

} // verus!

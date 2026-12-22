use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
verus! {

::vstd::prelude::struct_with_invariants!{
    pub struct Bump {
        pub off: AtomicU64<_, (), _>,
        pub phase: Ghost<int>,
    }

    pub open spec fn wf(&self) -> bool {
        predicate { 0 <= self.phase@ < 8 }
        invariant on off with (phase) is (v: u64, g: ()) {
            v as int % 8 == phase@
        }
    }
}

impl Bump {
    pub fn current(&self) -> (r: u64)
        requires self.wf(),
        ensures r as int % 8 == self.phase@,
    {
        let r = atomic_with_ghost!(self.off => load(); ghost g => { });
        r
    }
}

} // verus!
verus! {
pub fn mk(v: u64) -> (b: Bump) ensures b.wf(), b.phase@ == v as int % 8 {
    let ghost p = v as int % 8;
    let off = AtomicU64::new(Ghost(Ghost(p)), v, Tracked(()));
    Bump { off, phase: Ghost(p) }
}
}

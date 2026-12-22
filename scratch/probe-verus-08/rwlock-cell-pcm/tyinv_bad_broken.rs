use vstd::prelude::*;
use vstd::atomic_ghost::*;
verus! {
struct_with_invariants! {
struct M { a: AtomicU64<_, (), _>, ph: Ghost<int> }
spec fn wf(&self) -> bool {
    predicate { 0 <= self.ph@ < 8 }
    invariant on a with (ph) is (v: u64, g: ()) { v as int % 8 == ph@ }
}
}
struct Outer { m: M }
impl Outer {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool { self.m.wf() }
    fn new() -> (o: Outer) ensures o.m.ph@ == 0 {
        Outer { m: M { a: AtomicU64::new(Ghost(Ghost(0int)), 3, Tracked(())), ph: Ghost(0) } }
    }
    fn get(&self) -> (r: u64) ensures r as int % 8 == self.m.ph@ {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.m.a => load(); ghost g => {})
    }
}
}

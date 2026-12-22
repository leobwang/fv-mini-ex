use vstd::prelude::*;
verus! {
struct S { v: Vec<u64> }
impl S {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool { self.v.len() <= 10 }
    fn add(&mut self) no_unwind { proof { use_type_invariant(&*self); } if self.v.len() < 10 { self.v.push(1); } }
}
}

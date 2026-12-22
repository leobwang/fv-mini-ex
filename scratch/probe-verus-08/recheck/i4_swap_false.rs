use vstd::prelude::*;
verus! {
mod m { use vstd::prelude::*;
pub struct S { v: Vec<u64> }

impl S {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool { self.v.len() <= 10 }
    pub closed spec fn view(&self) -> Seq<u64> { self.v@ }
    pub fn add(&mut self, x: u64) -> (ok: bool)
        ensures ok ==> final(self)@ == old(self)@.push(x), !ok ==> final(self)@ == old(self)@, ok <==> old(self)@.len() < 10,
    { proof { use_type_invariant(&*self); }
      if self.v.len() < 11 { let mut v: Vec<u64> = Vec::new(); std::mem::swap(&mut self.v, &mut v); v.push(x); self.v = v; true } else { false } }
}
} }

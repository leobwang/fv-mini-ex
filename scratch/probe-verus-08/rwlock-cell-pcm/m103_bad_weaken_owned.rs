use vstd::prelude::*;
use vstd::atomic_ghost::*;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};
use vstd::resource::Loc;
verus! {
pub enum Mono { Ok { auth: Option<nat>, lb: nat }, Bad }
pub open spec fn mx(a: nat, b: nat) -> nat { if a >= b { a } else { b } }
impl ResourceAlgebra for Mono {
    open spec fn valid(self) -> bool {
        match self { Mono::Ok { auth, lb } => auth matches Some(n) ==> lb <= n, Mono::Bad => false }
    }
    open spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (Mono::Ok { auth: x, lb: i }, Mono::Ok { auth: y, lb: j }) =>
                if x is Some && y is Some { Mono::Bad }
                else { Mono::Ok { auth: if x is Some { x } else { y }, lb: mx(i, j) } },
            _ => Mono::Bad,
        }
    }
    proof fn associative(a: Self, b: Self, c: Self) {}
    proof fn commutative(a: Self, b: Self) {}
    proof fn valid_op(a: Self, b: Self) {}
}
impl PCM for Mono {
    open spec fn unit() -> Self { Mono::Ok { auth: None, lb: 0 } }
    proof fn op_unit(self) {}
    proof fn unit_valid() {}
}
struct_with_invariants! {
pub struct Hwm { pub a: AtomicU64<_, Resource<Mono>, _>, pub loc: Ghost<Loc>, pub cap: Ghost<nat> }
pub open spec fn wf(&self) -> bool {
    invariant on a with (loc, cap) is (v: u64, g: Resource<Mono>) {
        &&& g.loc() == loc@
        &&& g.value() == Mono::Ok { auth: Some(v as nat), lb: 0 }
        &&& v <= cap@
    }
}
}
impl Hwm {
    fn new(Ghost(cap): Ghost<nat>) -> (s: Self) ensures s.wf(), s.cap@ == cap {
        let tracked r = Resource::alloc(Mono::Ok { auth: Some(0), lb: 0 });
        let ghost l = r.loc();
        Hwm { a: AtomicU64::new(Ghost((Ghost(l), Ghost(cap))), 0, Tracked(r)), loc: Ghost(l), cap: Ghost(cap) }
    }
    fn record(&self, x: u64) -> (tok: Tracked<Resource<Mono>>)
        requires self.wf(), x <= self.cap@,
        ensures tok@.loc() == self.loc@, tok@.value() == (Mono::Ok { auth: None, lb: x as nat }),
    {
        let tracked mut t: Option<Resource<Mono>> = None;
        atomic_with_ghost!(&self.a => fetch_max(x); update prev -> next; ghost g => {
            let tracked u = g.update(Mono::Ok { auth: Some(next as nat), lb: x as nat });
            let tracked (p, q) = u.split(Mono::Ok { auth: Some(next as nat), lb: 0 }, Mono::Ok { auth: None, lb: x as nat });
            let tracked q2: Resource<Mono> = q.weaken(Mono::Ok { auth: None, lb: 0 });
            g = p;
            t = Some(q);
        });
        Tracked(t.tracked_unwrap())
    }
    fn read(&self, Tracked(tok): Tracked<&Resource<Mono>>) -> (r: u64)
        requires self.wf(), tok.loc() == self.loc@, tok.value() matches Mono::Ok { auth: None, .. },
        ensures tok.value()->lb <= r, r <= self.cap@,
    {
        atomic_with_ghost!(&self.a => load(); ghost g => { g.validate_2(tok); })
    }
}
fn client() {
    let h = Hwm::new(Ghost(100));
    let Tracked(t) = h.record(40);
    let Tracked(t2) = h.record(7);
    let r = h.read(Tracked(&t));
    assert(40 <= r <= 100);
}
}

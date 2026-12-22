use vstd::prelude::*;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};
use vstd::resource::Loc;
verus! {
pub enum RcC { Ok { auth: Option<nat>, frags: nat }, Bad }
impl ResourceAlgebra for RcC {
    open spec fn valid(self) -> bool {
        match self {
            RcC::Ok { auth: Some(n), frags } => frags <= n,
            RcC::Ok { auth: None, .. } => false,
            RcC::Bad => false,
        }
    }
    open spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (RcC::Ok { auth: x, frags: i }, RcC::Ok { auth: y, frags: j }) =>
                if x is Some && y is Some { RcC::Bad }
                else { RcC::Ok { auth: if x is Some { x } else { y }, frags: i + j } },
            _ => RcC::Bad,
        }
    }
    proof fn associative(a: Self, b: Self, c: Self) {}
    proof fn commutative(a: Self, b: Self) {}
    proof fn valid_op(a: Self, b: Self) {}
}
impl PCM for RcC {
    open spec fn unit() -> Self { RcC::Ok { auth: None, frags: 0 } }
    proof fn op_unit(self) {}
    proof fn unit_valid() {}
}
spec fn au(n: nat) -> RcC { RcC::Ok { auth: Some(n), frags: 0 } }
spec fn fr(k: nat) -> RcC { RcC::Ok { auth: None, frags: k } }
proof fn clone_tok(tracked a: Resource<RcC>, n: nat) -> (tracked r: (Resource<RcC>, Resource<RcC>))
    requires a.value() == au(n),
    ensures r.0.loc() == a.loc(), r.1.loc() == a.loc(), r.0.value() == au(n + 1), r.1.value() == fr(1),
{
    let tracked u = a.update(RcC::Ok { auth: Some(n + 1), frags: 1 });
    u.split(au(n + 1), fr(1))
}
proof fn drop_tok(tracked a: Resource<RcC>, tracked f: Resource<RcC>, n: nat) -> (tracked r: Resource<RcC>)
    requires a.loc() == f.loc(), a.value() == au(n), f.value() == fr(1),
    ensures n >= 1, r.loc() == a.loc(), r.value() == au((n - 1) as nat),
{
    let tracked j = a.join(f);
    j.validate();
    j.update(au((n - 1) as nat))
}
proof fn no_third(tracked a: &mut Resource<RcC>, tracked f: &Resource<RcC>)
    requires old(a).loc() == f.loc(), old(a).value() == au(1), f.value() == fr(2),
    ensures false,
{
    a.validate_2(f);
}
}

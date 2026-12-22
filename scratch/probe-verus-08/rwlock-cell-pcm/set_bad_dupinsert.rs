use vstd::prelude::*;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
verus! {
proof fn mk() -> (tracked r: (GhostSetAuth<nat>, GhostSingleton<nat>, GhostSingleton<nat>))
    ensures r.1.id() == r.0.id(), r.2.id() == r.0.id(), r.1@ == 0, r.2@ == 1,
{
    let tracked (mut auth, sub) = GhostSetAuth::<nat>::new(Set::empty());
    let tracked mut t0 = auth.insert(0nat);
    let tracked t1 = auth.insert(0nat);
    t0.disjoint(&t1);
    assert(t0@ != t1@);
    (auth, t0, t1)
}
proof fn same(tracked a: &mut GhostSingleton<nat>, tracked b: &GhostSingleton<nat>)
    requires old(a).id() == b.id(), old(a)@ == b@,
    ensures false,
{ a.disjoint(b); }
}

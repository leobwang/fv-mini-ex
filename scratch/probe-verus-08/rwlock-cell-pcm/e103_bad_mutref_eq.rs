use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVarAuth, GhostVar};
use vstd::resource::Loc;
verus! {
proof fn bump(tracked auth: &mut GhostVarAuth<int>, tracked frag: &mut GhostVar<int>)
    requires old(auth).id() == old(frag).id(),
    ensures
        final(auth).id() == old(auth).id(),
        final(frag).id() == old(frag).id(),
        final(auth)@ == old(frag)@ + 1,
        final(frag)@ == final(auth)@,
        final(auth) == old(auth),
{
    auth.agree(frag);
    let ghost x = frag@;
    auth.update(frag, x + 1);
}
proof fn mk() -> (tracked r: (GhostVarAuth<int>, GhostVar<int>, Ghost<Loc>))
    ensures r.0.id() == r.1.id(), r.2@ == r.0.id(), r.0@ == 1, r.1@ == 1,
{
    let tracked (mut a, mut f) = GhostVarAuth::<int>::new(0);
    bump(&mut a, &mut f);
    let ghost l: Loc = a.id();
    (a, f, Ghost(l))
}
}

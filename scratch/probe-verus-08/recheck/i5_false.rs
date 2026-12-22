use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};
use vstd::resource::frac::*;
use vstd::resource::frac_opt::*;
verus! {
proof fn bump(tracked a: &mut GhostVarAuth<int>, tracked f: &mut GhostVar<int>)
    requires old(a).id() == old(f).id(),
    ensures final(a).id() == old(a).id(), final(f).id() == old(f).id(), final(a)@ == old(f)@ + 1, final(f)@ == final(a)@,
{ a.agree(f); let v = f@ + 2; a.update(f, v); }
}

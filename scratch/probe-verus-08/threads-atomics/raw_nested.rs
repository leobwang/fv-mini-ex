use vstd::prelude::*;
use vstd::atomic::{PAtomicU64, PermissionU64};
use vstd::invariant::{AtomicInvariant, LocalInvariant, InvariantPredicate, open_atomic_invariant, open_local_invariant};
verus! {
pub struct Small;
impl InvariantPredicate<int, PermissionU64> for Small {
    open spec fn inv(k: int, p: PermissionU64) -> bool { p.view().patomic == k && p.view().value < 10 }
}
fn raw() {
    let (at, Tracked(perm)) = PAtomicU64::new(5);
    assert(perm.view().patomic == at.id() && perm.view().value == 5);
    let a = at.load(Tracked(&perm));
    assert(a == 5);
    let b = at.fetch_add(Tracked(&mut perm), 2);
    assert(b == 5 && perm.view().value == 7);
    at.store(Tracked(&mut perm), 8);
    let c = at.compare_exchange(Tracked(&mut perm), 8, 9);
    assert(c is Ok && perm.view().value == 9);
    let ghost id = at.id();
    let tracked inv: AtomicInvariant<int, PermissionU64, Small> = AtomicInvariant::new(id, perm, 7);
    assert(inv.constant() == id && inv.namespace() == 7);
    let r;
    open_atomic_invariant!(&inv => p => { r = at.load(Tracked(&p)); });
    assert(r < 10);
    open_atomic_invariant!(&inv => p => { open_atomic_invariant!(&inv => q => { let _ = at.swap(Tracked(&mut q), 3); }); });
}
fn local(at: &PAtomicU64, Tracked(inv): Tracked<&LocalInvariant<int, PermissionU64, Small>>) -> (r: u64)
    requires inv.constant() == at.id(),
    ensures r < 10,
{
    let r;
    open_local_invariant!(inv => p => { let x = at.load(Tracked(&p)); let y = at.load(Tracked(&p)); assert(x == y); r = y; });
    r
}
}

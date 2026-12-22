use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};
use vstd::atomic::{PAtomicU64, PermissionU64};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};
use std::sync::Arc;
verus! {
pub struct LanePred;
impl InvariantPredicate<(int, PAtomicU64), PermissionU64> for LanePred {
    open spec fn inv(k: (int, PAtomicU64), p: PermissionU64) -> bool {
        p.view().patomic == k.1.id() && p.view().value as int % 4 == k.0
    }
}
pub struct Lane {
    pub at: PAtomicU64,
    pub inv: Tracked<AtomicInvariant<(int, PAtomicU64), PermissionU64, LanePred>>,
}
impl Lane {
    pub open spec fn wf(&self) -> bool {
        self.inv@.constant().1 == self.at && 0 <= self.inv@.constant().0 < 4
    }
}
fn new(lane: u64) -> (s: Lane)
    requires lane < 4,
    ensures s.wf(), s.inv@.constant().0 == lane as int,
{
    let (at, Tracked(perm)) = PAtomicU64::new(0);
    let tracked none: Option<AtomicInvariant<(int, PAtomicU64), PermissionU64, LanePred>> = None;
    Lane { at, inv: Tracked(none.tracked_unwrap()) }
}
fn alloc_id(s: &Lane) -> (id: u64)
    requires s.wf(),
    ensures id as int % 4 == s.inv@.constant().0,
{
    let id;
    open_atomic_invariant!(s.inv.borrow() => perm => {
        id = s.at.fetch_add_wrapping(Tracked(&mut perm), 4);
    });
    id
}
fn spawn_alloc(s: Arc<Lane>) -> (h: JoinHandle<u64>)
    requires s.wf(),
    ensures forall|v: u64| #[trigger] h.predicate(v) ==> v as int % 4 == s.inv@.constant().0,
{
    spawn(move || -> (out: u64) ensures out as int % 4 == s.inv@.constant().0 { alloc_id(&*s) })
}
fn driver() -> (r: Option<(u64, u64)>)
    ensures r matches Some((x, y)) ==> x != y,
{
    let a = Arc::new(new(1));
    let b = Arc::new(new(2));
    let h1 = spawn_alloc(a.clone());
    let h2 = spawn_alloc(b.clone());
    match (h1.join(), h2.join()) {
        (Ok(x), Ok(y)) => Some((x, y)),
        _ => None,
    }
}
}

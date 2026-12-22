use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};
verus! {
fn bump(c: &PCell<u64>, Tracked(p): Tracked<&mut PointsTo<u64>>) -> (old_v: u64)
    requires old(p).id() == c.id(), *old(p).value() < 100,
    ensures final(p).id() == c.id(), *final(p).value() == *old(p).value() + 1, old_v == *old(p).value(),
{
    let x = *c.borrow(Tracked(&*p));
    let o = c.replace(Tracked(&mut *p), x + 1);
    o
}
fn t() {
    let (cell, Tracked(mut perm)) = PCell::new(0u64);
    assert(perm.id() == cell.id());
    let o = bump(&cell, Tracked(&mut perm));
    cell.write(Tracked(&mut perm), 9);
    let r = cell.read(Tracked(&perm));
    assert(r == 9 && o == 0);
    let z = cell.into_inner(Tracked(perm));
    assert(z == 9);
    let (c3, _) = PCell::new(0u64);
    let y = c3.into_inner(Tracked(perm));
}
proof fn excl(tracked a: &mut PointsTo<u64>, tracked b: &PointsTo<u64>)
    requires old(a).id() == b.id(),
    ensures false,
{ a.is_exclusive(b); }
}

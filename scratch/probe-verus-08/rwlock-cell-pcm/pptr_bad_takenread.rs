use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};
verus! {
fn t() -> (r: u64)
    ensures r == 8,
{
    let (p, Tracked(perm)) = PPtr::<u64>::new(5);
    assert(perm.pptr() == p);
    let tracked mut perm = perm;
    let a = *p.borrow(Tracked(&perm));
    p.write(Tracked(&mut perm), a + 1);
    let b = p.take(Tracked(&mut perm));
    let zz = *p.borrow(Tracked(&perm));
    p.put(Tracked(&mut perm), b + 2);
    p.into_inner(Tracked(perm))
}
}

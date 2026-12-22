use vstd::prelude::*;
use vstd::modes::tracked_swap;
use vstd::cell::pcell::{PCell, PointsTo};
verus! {
fn t() {
    let (c, Tracked(p)) = PCell::new(3u64);
    let tracked mut a: Option<PointsTo<u64>> = Some(p);
    let tracked mut b: Option<PointsTo<u64>> = None;
    proof { tracked_swap(&mut a, &mut b); }
    assert(a is Some && b is None);
    let tracked q = b.tracked_unwrap();
    let v = c.into_inner(Tracked(q));
    assert(v == 3);
}
}

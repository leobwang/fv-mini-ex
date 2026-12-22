use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;
use std::sync::Arc;
verus! {
::vstd::prelude::struct_with_invariants!{
    pub struct C {
        pub atomic: AtomicU64<_, (GhostVarAuth<int>, GhostVarAuth<int>), _>,
        pub ida: Ghost<Loc>,
        pub idb: Ghost<Loc>,
    }
    pub open spec fn wf(&self) -> bool {
        invariant on atomic with (ida, idb) is (v: u64, g: (GhostVarAuth<int>, GhostVarAuth<int>)) {
            g.0.id() == ida@ && g.1.id() == idb@ && 0 <= g.0@ <= 1 && 0 <= g.1@ <= 1 && v == g.0@ + g.1@
        }
    }
}
fn inc(c: &C, is_a: bool, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<GhostVar<int>>)
    requires c.wf(), f.id() == (if is_a { c.ida@ } else { c.idb@ }), f@ == 0,
    ensures out@.id() == f.id(), out@@ == 1,
{
    let tracked mut f = f;
    atomic_with_ghost!(&c.atomic => fetch_add(1); ghost g => {
        if is_a { g.0.update(&mut f, 1); } else { g.1.update(&mut f, 1); }
    });
    Tracked(f)
}
fn read_total(c: &C, Tracked(fa): Tracked<&GhostVar<int>>, Tracked(fb): Tracked<&GhostVar<int>>) -> (r: u64)
    requires c.wf(), fa.id() == c.ida@, fb.id() == c.idb@,
    ensures r == fa@ + fb@,
{
    atomic_with_ghost!(&c.atomic => load(); ghost g => {
        g.0.agree(fa);
        g.1.agree(fb);
    })
}
fn driver() -> (r: Option<u64>)
    ensures r matches Some(v) ==> v == 2,
{
    let tracked (aa, fa) = GhostVarAuth::<int>::new(0);
    let tracked (ab, fb) = GhostVarAuth::<int>::new(0);
    let ghost ida = aa.id();
    let ghost idb = ab.id();
    let atomic = AtomicU64::new(Ghost((Ghost(ida), Ghost(idb))), 0, Tracked((aa, ab)));
    let c = Arc::new(C { atomic, ida: Ghost(ida), idb: Ghost(idb) });
    let c2 = c.clone();
    let tb: Tracked<GhostVar<int>> = Tracked(fb);
    let h = spawn(move || -> (out: Tracked<GhostVar<int>>)
        ensures out@.id() == idb, out@@ == 1,
    { inc(&*c2, false, tb) });
    let Tracked(fa1) = inc(&*c, true, Tracked(fa));
    match h.join() {
        Ok(t) => {
            let Tracked(fb1) = t;
            Some(read_total(&*c, Tracked(&fa1), Tracked(&fb1)))
        }
        Err(_) => None,
    }
}
}

use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;
use std::sync::Arc;
verus! {
pub open spec fn sum_auth(g: Map<int, GhostVarAuth<int>>, n: int) -> int decreases n
{ if n <= 0 { 0 } else { sum_auth(g, n - 1) + g[n - 1]@ } }
pub open spec fn sum_frag(g: Map<int, GhostVar<int>>, n: int) -> int decreases n
{ if n <= 0 { 0 } else { sum_frag(g, n - 1) + g[n - 1]@ } }

::vstd::prelude::struct_with_invariants!{
    pub struct C {
        pub atomic: AtomicU64<_, Map<int, GhostVarAuth<int>>, _>,
        pub ids: Ghost<Seq<Loc>>,
        pub n: Ghost<int>,
    }
    pub open spec fn wf(&self) -> bool {
        predicate { 1 <= self.n@ <= 8 && self.ids@.len() == self.n@ }
        invariant on atomic with (ids, n) is (v: u64, g: Map<int, GhostVarAuth<int>>) {
            &&& forall|i: int| #[trigger] g.dom().contains(i) <==> 0 <= i < n@
            &&& forall|i: int| 0 <= i < n@ ==> (#[trigger] g[i]).id() == ids@[i] && 0 <= g[i]@ <= 1
            &&& v == sum_auth(g, n@)
        }
    }
}
proof fn lemma_sum_update(g: Map<int, GhostVarAuth<int>>, h: Map<int, GhostVarAuth<int>>, i: int, n: int)
    requires 0 <= i, forall|j: int| 0 <= j < n && j != i ==> #[trigger] h[j]@ == g[j]@,
    ensures sum_auth(h, n) == sum_auth(g, n) + (if i < n { h[i]@ - g[i]@ } else { 0 }),
    decreases n,
{ if n > 0 { lemma_sum_update(g, h, i, n - 1); } }
proof fn lemma_sum_bound(g: Map<int, GhostVarAuth<int>>, n: int)
    requires 0 <= n, forall|j: int| 0 <= j < n ==> 0 <= #[trigger] g[j]@ <= 1,
    ensures 0 <= sum_auth(g, n) <= n,
    decreases n,
{ if n > 0 { lemma_sum_bound(g, n - 1); } }
proof fn lemma_sum_ones(fs: Map<int, GhostVar<int>>, n: int)
    requires 0 <= n, forall|j: int| 0 <= j < n ==> #[trigger] fs[j]@ == 1,
    ensures sum_frag(fs, n) == n,
    decreases n,
{ if n > 0 { lemma_sum_ones(fs, n - 1); } }
proof fn agree_all(tracked g: &Map<int, GhostVarAuth<int>>, tracked fs: &Map<int, GhostVar<int>>, n: int)
    requires 0 <= n,
        forall|j: int| 0 <= j < n ==> #[trigger] g.dom().contains(j) && fs.dom().contains(j) && g[j].id() == fs[j].id(),
    ensures sum_auth(*g, n) == sum_frag(*fs, n),
    decreases n,
{
    if n > 0 {
        assert(g.dom().contains(n - 1));
        g.tracked_borrow(n - 1).agree(fs.tracked_borrow(n - 1));
        agree_all(g, fs, n - 1);
    }
}
fn new_counter(n: u64) -> (r: (C, Tracked<Map<int, GhostVar<int>>>))
    requires 1 <= n <= 8,
    ensures r.0.wf(), r.0.n@ == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r.1@.dom().contains(i) && r.1@[i].id() == r.0.ids@[i] && r.1@[i]@ == 0,
{
    let tracked mut auths: Map<int, GhostVarAuth<int>> = Map::tracked_empty();
    let tracked mut frags: Map<int, GhostVar<int>> = Map::tracked_empty();
    let ghost mut ids: Seq<Loc> = Seq::empty();
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, ids.len() == i,
            forall|j: int| #[trigger] auths.dom().contains(j) <==> 0 <= j < i,
            forall|j: int| 0 <= j < i ==> (#[trigger] auths[j]).id() == ids[j] && auths[j]@ == 0,
            forall|j: int| 0 <= j < i ==> #[trigger] frags.dom().contains(j) && frags[j].id() == ids[j] && frags[j]@ == 0,
            sum_auth(auths, i as int) == 0,
        decreases n - i,
    {
        proof {
            let ghost before = auths;
            let tracked (a, f) = GhostVarAuth::<int>::new(0);
            ids = ids.push(a.id());
            auths.tracked_insert(i as int, a);
            frags.tracked_insert(i as int, f);
            lemma_sum_update(before, auths, i as int, i as int);
        }
        i = i + 1;
    }
    let atomic = AtomicU64::new(Ghost((Ghost(ids), Ghost(n as int))), 0, Tracked(auths));
    (C { atomic, ids: Ghost(ids), n: Ghost(n as int) }, Tracked(frags))
}
fn inc(c: &C, i: u64, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<GhostVar<int>>)
    requires c.wf(), i < c.n@, f.id() == c.ids@[i as int], f@ == 0,
    ensures out@.id() == f.id(), out@@ == 1,
{
    let tracked mut f = f;
    atomic_with_ghost!(&c.atomic => fetch_add(1); ghost g => {
        let ghost before = g; assert(false);
        assert(g.dom().contains(i as int));
        lemma_sum_bound(g, c.n@);
        let tracked mut a = g.tracked_remove(i as int);
        a.update(&mut f, 1);
        g.tracked_insert(i as int, a);
        lemma_sum_update(before, g, i as int, c.n@);
    });
    Tracked(f)
}
fn spawn_all(c: &Arc<C>, n: u64, Tracked(fs): Tracked<Map<int, GhostVar<int>>>) -> (hs: Vec<JoinHandle<Tracked<GhostVar<int>>>>)
    requires c.wf(), c.n@ == n,
        forall|i: int| 0 <= i < n ==> #[trigger] fs.dom().contains(i) && fs[i].id() == c.ids@[i] && fs[i]@ == 0,
    ensures hs.len() == n,
        forall|j: int, v: Tracked<GhostVar<int>>| 0 <= j < n && #[trigger] hs[j].predicate(v) ==> v@.id() == c.ids@[j] && v@@ == 1,
{
    let tracked mut fs = fs;
    let mut hs: Vec<JoinHandle<Tracked<GhostVar<int>>>> = Vec::new();
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, hs.len() == i, c.wf(), c.n@ == n,
            forall|j: int| i <= j < n ==> #[trigger] fs.dom().contains(j) && fs[j].id() == c.ids@[j] && fs[j]@ == 0,
            forall|j: int, v: Tracked<GhostVar<int>>| 0 <= j < i && #[trigger] hs[j].predicate(v) ==> v@.id() == c.ids@[j] && v@@ == 1,
        decreases n - i,
    {
        assert(fs.dom().contains(i as int));
        let t: Tracked<GhostVar<int>> = Tracked(fs.tracked_remove(i as int));
        let c2 = c.clone();
        let h = spawn(move || -> (out: Tracked<GhostVar<int>>)
            ensures out@.id() == c2.ids@[i as int], out@@ == 1,
        { inc(&*c2, i, t) });
        hs.push(h);
        i = i + 1;
    }
    hs
}
fn read_total(c: &C, Tracked(fs): Tracked<&Map<int, GhostVar<int>>>) -> (r: u64)
    requires c.wf(),
        forall|i: int| 0 <= i < c.n@ ==> #[trigger] fs.dom().contains(i) && fs[i].id() == c.ids@[i],
    ensures r == sum_frag(*fs, c.n@),
{
    atomic_with_ghost!(&c.atomic => load(); ghost g => {
        agree_all(&g, fs, c.n@);
    })
}
fn run(n: u64) -> (r: Option<u64>)
    requires 1 <= n <= 8,
    ensures r matches Some(v) ==> v == n,
{
    let (c, Tracked(fs)) = new_counter(n);
    let c = Arc::new(c);
    let mut hs = spawn_all(&c, n, Tracked(fs));
    let tracked mut done: Map<int, GhostVar<int>> = Map::tracked_empty();
    let ghost hs0 = hs@;
    let mut j: u64 = n;
    while j > 0
        invariant j <= n, hs.len() == j, c.wf(), c.n@ == n,
            forall|k: int, v: Tracked<GhostVar<int>>| 0 <= k < j && #[trigger] hs[k].predicate(v) ==> v@.id() == c.ids@[k] && v@@ == 1,
            forall|k: int| j <= k < n ==> #[trigger] done.dom().contains(k) && done[k].id() == c.ids@[k] && done[k]@ == 1,
        decreases j,
    {
        let h = hs.pop().unwrap();
        j = j - 1;
        match h.join() {
            Ok(t) => {
                let Tracked(f) = t;
                proof { done.tracked_insert(j as int, f); }
            }
            Err(_) => return None,
        }
    }
    proof {
        assert forall|k: int| 0 <= k < n implies #[trigger] done[k]@ == 1 by { assert(done.dom().contains(k)); }
        lemma_sum_ones(done, n as int);
        assert forall|i: int| 0 <= i < c.n@ implies #[trigger] done.dom().contains(i) && done[i].id() == c.ids@[i] by {}
    }
    Some(read_total(&*c, Tracked(&done)))
}
}

// H061 | Union-find with path compression | 1-2 h | learner-written struct invariant, Ghost fields, recursive &mut self method, decreases on Ghost fields, firing a forall at a named term, frame after Vec::set, Seq::new relabelling [R28]
// GOAL
//   Union-find (disjoint sets) on the elements 0..n-1, n = parent.len(), stored as a forest:
//   x is a root when parent[x] == x, otherwise parent[x] is x's parent. Three Ghost fields
//   (spec-only state): rep[x] is the representative of x's class, so x and y are in one class
//   when same(rep, x, y), that is rep[x] == rep[y]; rank[x] is a number you maintain that grows
//   strictly from a node to its parent, and max_rank bounds every rank, so a walk up the forest
//   must stop. ranked() states exactly that (with what it needs to make sense: rank has n
//   entries, every parent is an element), and new, find, link and union must each ensure it.
//   You write wf() (the invariant tying the four fields together, strong enough to give
//   ranked()) and the bodies of new, find, link and union. new(n): n one-element
//   classes. find(x) returns rep[x], keeps rep, and points x at that root: afterwards parent[x]
//   is the root. The ensures check x's entry only; the recursive find of the SKELETON also
//   points every node on the path at the root.
//   link(ra, rb) joins two different roots by writing ONE parent entry (ra's or rb's), which
//   rules out relabelling every element (quick-find, M113). joined(s, t, a, b) (M113's spec)
//   says t's classes are s's with the classes of a and b merged; union(a, b) must change rep
//   exactly so. old(self)/final(self) are self at entry/at return. find has no `decreases`
//   yet: termination is yours to prove.
//
// GUIDE
//   Entries R1–R6 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.
//   The two MILESTONE helpers (lemma_step_up, compress) split find's work.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct UnionFind {
    parent: Vec<usize>,
    rank: Ghost<Seq<nat>>,
    max_rank: Ghost<nat>,
    rep: Ghost<Seq<int>>,
}

spec fn same(rep: Seq<int>, x: int, y: int) -> bool {
    rep[x] == rep[y]
}

spec fn joined(s: Seq<int>, t: Seq<int>, a: int, b: int) -> bool {
    &&& t.len() == s.len()
    &&& forall|x: int, y: int| 0 <= x < s.len() && 0 <= y < s.len() ==>
            (#[trigger] same(t, x, y) <==> same(s, x, y)
                || (same(s, x, a) && same(s, y, b))
                || (same(s, x, b) && same(s, y, a)))
}
// END SPEC

impl UnionFind {
    // BEGIN SPEC
    spec fn ranked(&self) -> bool {
        &&& self.rank@.len() == self.parent.len()
        &&& forall|x: int| 0 <= x < self.parent.len() ==> {
            &&& (#[trigger] self.parent[x]) < self.parent.len()
            &&& (self.parent[x] != x ==> self.rank@[x] < self.rank@[self.parent[x] as int])
            &&& self.rank@[x] <= self.max_rank@
        }
    }
    // END SPEC

    /* SKELETON · wf
      wf() is in every requires and ensures below, and it is all a body knows about the fields at
      entry. ranked() is ensured beside it, so your wf() must imply ranked().
      Write it as two length facts and ONE forall over 0 <= x < n, triggered on self.parent[x]
      (R1), whose body is a `&&&` block. The roles of the parts; the formulas are yours:
      1. Lengths: rank and rep have n entries.
      2. Ranges: parent[x] is an element, and so is rep[x]. Make `(#[trigger] self.parent[x]) < n`
         the FIRST conjunct of the forall's block (every order tried for the others verifies).  R1
      3. Classes follow the edges: x and its parent have the same rep.
      4. Roots: x is its own parent exactly when x is its own rep. Both directions: union needs
         "own rep ==> own parent" to see that ra is still a root after find(b) (R6).           R6
      5. Ranks: a non-root's rank is below its parent's rank and below its rep's rank (compress
         points x straight at its rep), and every rank is at most max_rank (R3). ranked() says
         four of wf's facts: rank's length, parent[x] < n, the parent-rank fact and the bound.
         Write them out, or write `self.ranked()` as a part of wf in place of the length, the
         parent-rank fact and the bound (both verify). Keep parent[x] < n in your own forall
         even then (part 2). The rep-rank fact is not in ranked().                              R3
      Checkpoints (measured on the solution). The stub `true`: "assertion failed" at the asserts
      of lemma_step_up and compress; "postcondition not satisfied" on lemma_step_up's ensures, on
      the ranked() clauses of find and link, on find's `r == old(self).rep@[x as int]` and on the
      joined clauses of link and union; "precondition not satisfied" at union's link call. Without
      part 1: "postcondition not satisfied" on link's `final(self).wf()` and on the ranked()
      clauses of find and link (without rep's length alone: only the first). Without rep's
      range in part 2: "assertion failed" at compress's assert forall. With rep's range as the
      first conjunct, before parent[x] < n (or with parent[x] < n left to `self.ranked()`):
      "postcondition not satisfied" on `final(self).wf()` in compress and link, though no fact is
      missing (tree: `tmp%% <= tmp%% ✘` and `tmp%% < tmp%% ✘`, rep's range). Without part 3:
      "postcondition not satisfied" on find's `r == old(self).rep@[x as int]` and "precondition
      not satisfied" at the compress call. With part 4 as "own parent ==> own rep" only: "precondition not
      satisfied" at union's link call (tree: `….parent.view().index(tmp%) == tmp% ✘`). Without
      the parent-rank fact or the max_rank bound: "postcondition not satisfied" on
      lemma_step_up's ensures and on the ranked() clauses of find and link (tree: the missing
      fact ✘). Without the rep-rank fact: "postcondition not satisfied" on
      compress's `final(self).wf()`.
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool
    // END SPEC
    {
        let n = self.parent.len();
        &&& self.rank@.len() == n
        &&& self.rep@.len() == n
        &&& forall|x: int| 0 <= x < n ==> {
            &&& (#[trigger] self.parent[x]) < n
            &&& 0 <= self.rep@[x] < n
            &&& self.rep@[self.parent[x] as int] == self.rep@[x]
            &&& (self.parent[x] == x <==> self.rep@[x] == x)
            &&& (self.parent[x] != x ==> self.rank@[x] < self.rank@[self.parent[x] as int])
            &&& (self.rep@[x] != x ==> self.rank@[x] < self.rank@[self.rep@[x]])
            &&& self.rank@[x] <= self.max_rank@
        }
    }

    /* SKELETON · new
      1. parent: a new Vec and a for loop that pushes i (as in M037). Invariants: parent.len() == i,
         and every entry pushed so far is its own index, triggered on parent[x].
      2. Return the struct literal: rank all 0 and max_rank 0, rep[x] == x, each ghost sequence
         built with Ghost(Seq::new(n as nat, |x: int| …)) (R4, R5). wf and ranked then need no
         step.                                                                               R4, R5
      Checkpoints. Without parent.len() == i: "postcondition not satisfied" on `uf.wf()` and on
      `uf.ranked()`, and "invariant not satisfied at end of loop body" on the entries invariant.
      Without the entries invariant: "postcondition not satisfied" on `uf.wf()` and on
      `uf.ranked()`.
    */
    // BEGIN SPEC
    fn new(n: usize) -> (uf: Self)
        ensures
            uf.wf(),
            uf.ranked(),
            uf.parent.len() == n,
            forall|x: int| 0 <= x < n ==> #[trigger] uf.rep@[x] == x,
    // END SPEC
    {
        let mut parent: Vec<usize> = Vec::new();
        for i in 0..n
            invariant
                parent.len() == i,
                forall|x: int| 0 <= x < i ==> #[trigger] parent[x] == x,
        {
            parent.push(i);
        }
        UnionFind {
            parent,
            rank: Ghost(Seq::new(n as nat, |x: int| 0nat)),
            max_rank: Ghost(0),
            rep: Ghost(Seq::new(n as nat, |x: int| x)),
        }
    }

    // MILESTONE (optional: change or delete)
    // One step up the forest: a non-root's parent has a larger rank, still at most max_rank.
    // Plan: wf's forall is used only at named terms self.parent[_]; name the one at parent[x]
    // (R1). Checkpoint: without it, "postcondition not satisfied" on the ensures.
    proof fn lemma_step_up(&self, x: int)
        requires
            self.wf(),
            0 <= x < self.parent.len(),
            self.parent[x] != x,
        ensures
            self.rank@[x] < self.rank@[self.parent[x] as int] <= self.max_rank@,
    {
        // WHY: wf's forall fires only at a term self.parent[_]; this one names parent[x]'s entry.
        assert(self.parent[self.parent[x] as int] < self.parent.len());
    }

    // MILESTONE (optional: change or delete)
    // Path compression for one node: point x straight at its root r.
    // Plan (R2): name parent[x] once BEFORE the write (afterwards nothing names its old entry),
    // write it with parent.set(x, r), then name every entry with an `assert forall … by {}`
    // triggered on self.parent[y]. Checkpoints: without the first step, "assertion failed" at
    // the assert forall and "postcondition not satisfied" on `final(self).wf()`; without the
    // assert forall, "postcondition not satisfied" on `final(self).wf()`.
    fn compress(&mut self, x: usize, r: usize)
        requires
            old(self).wf(),
            x < old(self).parent.len(),
            old(self).rep@[x as int] == r,
            old(self).parent[r as int] == r,
        ensures
            final(self).wf(),
            final(self).parent@ == old(self).parent@.update(x as int, r),
            final(self).rep@ == old(self).rep@,
    {
        // WHY: fires the old wf at x (rep[x] in range, so r < n; rank[x] < rank[r]) before the write.
        assert(self.parent[x as int] < self.parent.len());
        self.parent.set(x, r);
        // WHY: names self.parent[y] for every y, so the old wf fires at each unchanged entry.
        assert forall|y: int| 0 <= y < self.parent.len() implies (#[trigger] self.parent[y]) < self.parent.len() by {}
    }

    /* SKELETON · find
      1. p = parent[x]. If p == x, x is a root, so its own rep (wf part 4): return x.
      2. Otherwise call lemma_step_up(x) in a proof block: rank[x] < rank[p] <= max_rank. So
         the measure max_rank - rank[x], written `decreases …` after END SPEC, shrinks at the
         recursive call and stays >= 0 (R3).                                                R1, R3
      3. r = self.find(p). Afterwards only find's ensures are known about self (R6): wf, ranked,
         rep unchanged, r == rep[p]; and rep[p] == rep[x] (wf part 3 on the old self).          R6, W1
      4. compress(x, r) (milestone), then return r. ranked() follows from wf().               R2
      Checkpoints. Without the decreases clause: "recursive function must have a decreases
      clause" (before verification). Without the lemma call: "could not prove termination" at
      the recursive call. Without compress: "postcondition not satisfied" on
      `final(self).parent[x as int] == r`. Without the root case: "precondition not satisfied" at
      the lemma call (`self.parent[x] != x`).
    */
    // BEGIN SPEC
    fn find(&mut self, x: usize) -> (r: usize)
        requires
            old(self).wf(),
            x < old(self).parent.len(),
        ensures
            final(self).wf(),
            final(self).ranked(),
            final(self).parent.len() == old(self).parent.len(),
            final(self).rep@ == old(self).rep@,
            r == old(self).rep@[x as int],
            final(self).parent[x as int] == r,
            final(self).parent[r as int] == r,
    // END SPEC
        decreases self.max_rank@ - self.rank@[x as int],
    {
        let p = self.parent[x];
        if p == x {
            return x;
        }
        proof {
            self.lemma_step_up(x as int);
        }
        let r = self.find(p);
        self.compress(x, r);
        r
    }

    /* SKELETON · link
      Write parent[ra] = rb (the ensures allows either direction; this one is enough), then give
      the three Ghost fields new values so that wf holds again (R4).
      1. Snapshot the ghost values you read: `let ghost rk = self.rank@;` and the same for rep.  R5
      2. parent.set(ra, rb).
      3. rank: rb's rank must end above ra's, so above everything below ra too: the larger of
         rank[rb] and rank[ra] + 1, written as a ghost if-else.                                 R4
      4. max_rank: raised to that rank when it is larger.                                       R4
      5. rep: Ghost(Seq::new(n, …)) sending every y with rep[y] == ra to rb, the rest unchanged.
         wf, ranked and joined then need no step.                                               R5
      Checkpoints. Without the rank update: "postcondition not satisfied" on `final(self).wf()`
      and on `final(self).ranked()` (wf's tree: both rank facts ✘, the parent-rank and the
      rep-rank one). Keeping rank[rb] on a tie (>= instead of > in the choice): the same two
      errors (tree: only the parent-rank fact ✘). Without the max_rank update: the same two
      errors (tree: rank[x] <= max_rank ✘).
      Without the rep update: "postcondition not satisfied" on `final(self).wf()` and on
      `joined(…)`. Without parent.set: "postcondition not satisfied" on `final(self).wf()` and on
      the `parent@ == …` clause.
    */
    // BEGIN SPEC
    fn link(&mut self, ra: usize, rb: usize)
        requires
            old(self).wf(),
            ra < old(self).parent.len(),
            rb < old(self).parent.len(),
            ra != rb,
            old(self).parent[ra as int] == ra,
            old(self).parent[rb as int] == rb,
        ensures
            final(self).wf(),
            final(self).ranked(),
            final(self).parent@ == old(self).parent@.update(ra as int, rb)
                || final(self).parent@ == old(self).parent@.update(rb as int, ra),
            joined(old(self).rep@, final(self).rep@, ra as int, rb as int),
    // END SPEC
    {
        let ghost rk = self.rank@;
        let ghost top: nat = if rk[rb as int] > rk[ra as int] { rk[rb as int] } else { rk[ra as int] + 1 };
        let ghost rp = self.rep@;
        self.parent.set(ra, rb);
        self.rank = Ghost(rk.update(rb as int, top));
        self.max_rank = Ghost(if top > self.max_rank@ { top } else { self.max_rank@ });
        self.rep = Ghost(Seq::new(rp.len(), |y: int| if rp[y] == ra { rb as int } else { rp[y] }));
    }

    /* SKELETON · union
      1. ra = self.find(a); rb = self.find(b). After the second call only find's ensures are
         known (R6): rep is unchanged, so ra == rep[a] and rep[ra] == ra still hold, but
         parent[ra] == ra is no longer stated. wf part 4 ("own rep ==> own parent") gives it
         back.                                                                                  R6
      2. If ra != rb, link(ra, rb). Otherwise a and b are already in one class, and joined holds
         with no step.
      Checkpoints. Calling link without the ra != rb test: "precondition not satisfied" at the
      call (tree: `!(tmp% == tmp%) ✘`). With wf part 4 one-directional: see wf's checkpoints.
    */
    // BEGIN SPEC
    fn union(&mut self, a: usize, b: usize)
        requires
            old(self).wf(),
            a < old(self).parent.len(),
            b < old(self).parent.len(),
        ensures
            final(self).wf(),
            final(self).ranked(),
            final(self).parent.len() == old(self).parent.len(),
            joined(old(self).rep@, final(self).rep@, a as int, b as int),
    // END SPEC
    {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.link(ra, rb);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with wf: list what each function needs to know about the fields. It must imply the
    frozen ranked(), and rep has to be tied to parent as well. find must stop
    (ranks grow upward, bounded by max_rank: R3, W1); compress points x at its rep, so x's rank
    must be below its rep's (R2); union must see that ra is still a root after find(b), from
    facts about rep alone (R6). Guide's Chain.ok() and Desk.ok() show the one-forall shape (R1),
    with the range of the trigger term as its first conjunct: keep that order.
H2. lemma_step_up names parent[parent[x]] (R1). compress: assert at x, set, assert forall (R2).
    find: root case, lemma call, recursive call, compress; decreases max_rank - rank[x] (R3, W1).
    link: parent.set(ra, rb), then rank[rb], max_rank and rep updated as ghost values (R4, R5).
    union: find, find, link when the roots differ (R6).
H3. wf:
        let n = self.parent.len();
        &&& self.rank@.len() == n
        &&& self.rep@.len() == n
        &&& forall|x: int| 0 <= x < n ==> {
            &&& (#[trigger] self.parent[x]) < n
            &&& 0 <= self.rep@[x] < n
            &&& self.rep@[self.parent[x] as int] == self.rep@[x]
            &&& (self.parent[x] == x <==> self.rep@[x] == x)
            &&& (self.parent[x] != x ==> self.rank@[x] < self.rank@[self.parent[x] as int])
            &&& (self.rep@[x] != x ==> self.rank@[x] < self.rank@[self.rep@[x]])
            &&& self.rank@[x] <= self.max_rank@
        }
    find: decreases self.max_rank@ - self.rank@[x as int]
    compress: assert(self.parent[x as int] < self.parent.len()); self.parent.set(x, r);
        assert forall|y: int| 0 <= y < self.parent.len() implies (#[trigger] self.parent[y]) < self.parent.len() by {}
    link: top = if rank[rb] > rank[ra] { rank[rb] } else { rank[ra] + 1 };
        rep' = Seq::new(rp.len(), |y: int| if rp[y] == ra { rb as int } else { rp[y] })
*/

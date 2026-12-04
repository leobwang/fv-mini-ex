// M056 | Compressed sparse row graph | 10-15 min | spec fn well_formed, impl View, Seq<Seq> view, Seq::new, subrange, copy loop, assert forall, =~=
// GOAL
//   A Csr stores a directed graph on the vertices 0, 1, ..., n-1 in compressed sparse row (CSR)
//   form, the layout used by graph and sparse-matrix libraries: adj holds every vertex's list of
//   neighbors (the vertices it has an edge to), back to back, and offs holds n + 1 boundaries, so
//   that vertex v's list is adj[offs[v]], ..., adj[offs[v+1] - 1]. The given well_formed states the
//   shape: offs[0] == 0, offs's last entry is adj.len(), offs never decreases, and every entry of
//   adj is a vertex (below n == offs.len() - 1). The view g@ is the list of neighbor lists (a
//   Seq<Seq<u32>>): g@.len() == n and g@[v] is vertex v's list.
//   Implement new (the graph with no vertices), degree(v) (the length of v's list), neighbor(v, k)
//   (entry k of v's list, counting from k == 0; it is a vertex, below n) and push_vertex(nbrs),
//   which adds vertex n with the list nbrs and leaves every other list as it was. nbrs may name
//   any vertex of the new graph, 0 ... n (n itself is an edge to the new vertex). Copy nbrs with a
//   loop.
// BANNED: append, extend_from_slice
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · new
  1. The graph with no vertices has one boundary, 0, and no neighbors: offs is a Vec holding
     only 0 (Vec::new, then push), adj is empty. Build the literal from them.                 R1
     The `ensures` are goals on the literal: every conjunct of well_formed, and a view of length
     offs.len() - 1 == 0.
  Checkpoints (measured on the solution). The stub's literal (offs empty): "postcondition not
  satisfied" twice, on g.well_formed() (✘ `spec_vec_len(g.offs) >= 1`, i.e. offs.len() >= 1) and on
  `g@ == Seq::<Seq<u32>>::empty()`. Without the push: the same. The tree's last line,
  `g.view() =~= empty() ✔`, is not a proof: after a ✘ line the tree assumes that fact, and
  offs.len() >= 1 is false here, so every later line shows ✔. Trust the error on the `g@` clause:
  with offs empty, the view's length (offs.len() - 1) as nat is not known to be 0.
*/
// BEGIN SPEC
struct Csr {
    offs: Vec<usize>,
    adj: Vec<u32>,
}

impl Csr {
    spec fn well_formed(&self) -> bool {
        &&& self.offs.len() >= 1
        &&& self.offs[0] == 0
        &&& self.offs[self.offs.len() - 1] == self.adj.len()
        &&& forall|i: int, j: int| 0 <= i <= j < self.offs.len() ==> self.offs[i] <= self.offs[j]
        &&& forall|e: int| 0 <= e < self.adj.len() ==> self.adj[e] < self.offs.len() - 1
    }
}

impl View for Csr {
    type V = Seq<Seq<u32>>;

    closed spec fn view(&self) -> Seq<Seq<u32>> {
        Seq::new(
            (self.offs.len() - 1) as nat,
            |v: int| self.adj@.subrange(self.offs[v] as int, self.offs[v + 1] as int),
        )
    }
}

impl Csr {
    fn new() -> (g: Csr)
        ensures
            g.well_formed(),
            g@ == Seq::<Seq<u32>>::empty(),
// END SPEC
    {
        let mut offs: Vec<usize> = Vec::new();
        offs.push(0);
        Csr { offs, adj: Vec::new() }
    }

    /* SKELETON · degree
      1. Read the two boundaries of v's list, offs[v] and offs[v + 1], and subtract. The
         `requires` give well_formed's conjuncts (R1), and the pairwise `forall` gives
         offs[v] <= offs[v + 1] as soon as both reads appear (R1), so the subtraction cannot
         underflow. The view's row v is a subrange, whose length is the difference (R2).      R1, R2
      Checkpoints. The stub's 0: "postcondition not satisfied" on `r == self@[v as int].len()`.
      With adj.len() - offs[v] (from v's start to the end of adj): the same.
    */
// BEGIN SPEC
    fn degree(&self, v: usize) -> (r: usize)
        requires
            self.well_formed(),
            v < self@.len(),
        ensures
            r == self@[v as int].len(),
// END SPEC
    {
        self.offs[v + 1] - self.offs[v]
    }

    /* SKELETON · neighbor
      1. Entry k of a subrange starting at offs[v] is entry offs[v] + k of adj (R2). Read it.
         offs[v] + k cannot overflow and is in bounds: k is below v's degree, so
         offs[v] + k < offs[v + 1] <= adj.len(). r < self@.len() needs no step: well_formed's
         last conjunct, a `forall` over the entries of adj, fires on the read (R1).            R2, (R1)
      Checkpoints. The stub's 0: "postcondition not satisfied" on `r == self@[v as int][k as int]`.
      With adj[offs[v + 1] + k]: "possible arithmetic underflow/overflow" on the sum and
      "precondition not satisfied" on the read.
    */
// BEGIN SPEC
    fn neighbor(&self, v: usize, k: usize) -> (r: u32)
        requires
            self.well_formed(),
            v < self@.len(),
            k < self@[v as int].len(),
        ensures
            r == self@[v as int][k as int],
            r < self@.len(),
// END SPEC
    {
        self.adj[self.offs[v] + k]
    }

    /* SKELETON · push_vertex
      1. Copy nbrs onto the end of adj with a for loop, one push per entry. Invariant (R3): adj
         so far is the old adj followed by the first i entries of nbrs (a `+` of two Seqs and a
         subrange). offs is not touched by the loop.                                          R3
      2. Push the new last boundary, adj.len(), onto offs. Vertex n's list is now the part of adj
         from the old adj.len() to the end, and well_formed holds again with nothing to add: the
         invariant says which entries adj holds, an old entry is below the old n and an entry of
         nbrs is at most the old n (the `requires`), so every entry is below the new n == old n + 1.
      3. The view (R4). final(self)@ == old(self)@.push(nbrs@) is checked row by row, but each row
         is a Seq itself and needs its own =~=. Old rows: assert forall v below the old number of
         vertices that row v of self@ =~= row v of old(self)@. It holds because v's list ends at
         offs[v + 1] <= the old adj.len(), inside the part of adj the loop did not change.     R4
      4. The new row: assert that row n of self@ =~= nbrs@.                                    R4
      Checkpoints. Without step 1's invariant: "assertion failed" on the asserts of steps 3
      and 4 (nothing is known about adj after the loop). Without step 2: "postcondition not
      satisfied" on final(self).well_formed(), and "assertion failed" on step 4's assert. Without
      step 3, or without step 4: "postcondition not satisfied" on
      `final(self)@ == old(self)@.push(nbrs@)`, with ✘ on the same clause written with =~=.
    */
// BEGIN SPEC
    fn push_vertex(&mut self, nbrs: &Vec<u32>)
        requires
            old(self).well_formed(),
            forall|k: int| 0 <= k < nbrs.len() ==> nbrs[k] <= old(self)@.len(),
        ensures
            final(self).well_formed(),
            final(self)@ == old(self)@.push(nbrs@),
// END SPEC
    {
        for i in 0..nbrs.len()
            invariant
                self.adj@ == old(self).adj@ + nbrs@.subrange(0, i as int),
        {
            self.adj.push(nbrs[i]);
        }
        self.offs.push(self.adj.len());
        // WHY: Verus compares the outer Seqs entry by entry, but not two rows element by element:
        // each row needs its own =~=.
        assert forall|v: int| 0 <= v < old(self)@.len() implies #[trigger] self@[v] =~= old(self)@[v] by {}
        assert(self@[old(self)@.len() as int] =~= nbrs@);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Row v of the view is the subrange of adj from offs[v] to offs[v + 1] (R2): degree and
    neighbor are one line each. push_vertex has W1's shape: a copy loop (R3), then one =~= per old
    row and one for the new row (R4).
H2. degree: offs[v + 1] - offs[v]. neighbor: adj[offs[v] + k]. push_vertex: loop over nbrs with
    the invariant adj@ == old adj@ + (first i of nbrs@); then push adj.len() onto offs; then an
    `assert forall … implies … =~= … by {}` over the old rows, and one assert for row n.
    well_formed's vertex bound needs no line in neighbor or in push_vertex (R1).
H3. invariant  self.adj@ == old(self).adj@ + nbrs@.subrange(0, i as int),
    after the loop:  self.offs.push(self.adj.len());
    assert forall|v: int| 0 <= v < old(self)@.len() implies #[trigger] self@[v] =~= old(self)@[v] by {}
    assert(self@[old(self)@.len() as int] =~= nbrs@);
*/

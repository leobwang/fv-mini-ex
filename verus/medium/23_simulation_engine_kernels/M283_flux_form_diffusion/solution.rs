// M283 | Flux-form diffusion conserves mass exactly | 15-20 min | ring neighbours without %, signed >> as floor division (bit_vector), a Vec equal to a spec fn entry by entry, telescoping sum (induction on a prefix)
// GOAL
//   One time step of a diffusion solver (dye spreading in water, heat in a rod), written the
//   finite-volume way. The domain is a ring of n >= 3 cells: the neighbours of cell i are i - 1 and
//   i + 1, cell n - 1 is followed by cell 0 (a "periodic boundary"). u[i] is the amount of dye in
//   cell i, in grams above a background level (so it may be negative), as Q16.16 fixed point in an
//   i32: the integer m stands for m / 0x1_0000. The predicate wf(u) below says: there are at least 3
//   cells, and every |u[i]| <= U_MAX (4096 g).
//   Between two neighbouring cells dye flows from the fuller to the emptier one:
//     flux(u, i) = (u[i] - u[i + 1]) / 4       what crosses the edge from cell i to the next cell in
//                                              one step (negative: it flows back into cell i);
//     v[i] = u[i] - flux(u, i) + flux(u, i-1)  the new amount: out over the right edge, in over the left.
//   `/` in spec code rounds down: -1 / 4 == -1. So the fluxes are rounded, and still no dye is made or
//   lost: whatever leaves a cell enters its neighbour, after the rounding.
//     diffuse_step     compute v exactly, with no i32 overflow. v is wf again, so the step can be
//                      repeated any number of times.
//     mass_conserved   prove that the total amount of dye in v equals the total in u.
//   Example (as integers): u = [8, 0, 0] has fluxes 2, 0, -2, and v = [4, 2, 2]. u = [1, 0, 0] has
//   fluxes 0, 0, -1, and v = [0, 0, 1]: total 1 before and after. The other textbook form,
//   u[i] + (u[i - 1] - 2 * u[i] + u[i + 1]) / 4, turns [1, 0, 0] into [0, 0, 0]: its rounding loses dye.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// Largest |u[i]|, in Q16.16 (one unit is 1/0x1_0000 g): 4096 g.
const U_MAX: i32 = 0x1000_0000;

// The cells after and before cell i on a ring of n cells.
spec fn nx(n: int, i: int) -> int {
    if i + 1 == n { 0 } else { i + 1 }
}

spec fn pv(n: int, i: int) -> int {
    if i == 0 { n - 1 } else { i - 1 }
}

// At least three cells, each within -U_MAX ..= U_MAX.
spec fn wf(u: Seq<i32>) -> bool {
    &&& u.len() >= 3
    &&& forall|k: int| 0 <= k < u.len() ==> -U_MAX <= #[trigger] u[k] <= U_MAX
}

// The amount that crosses the edge from cell i to the cell after it. The division rounds down.
spec fn flux(u: Seq<i32>, i: int) -> int {
    (u[i] - u[nx(u.len() as int, i)]) / 4
}

// The new amount in cell i: out over the edge after it, in over the edge before it.
spec fn diffuse(u: Seq<i32>, i: int) -> int {
    u[i] - flux(u, i) + flux(u, pv(u.len() as int, i))
}

// s[0] + ... + s[k - 1], the total amount in the first k cells.
spec fn total(s: Seq<i32>, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { total(s, k - 1) + s[k - 1] }
}
// END SPEC

/* SKELETON · diffuse_step
  1. Start with an empty Vec v. One loop, for i in 0..u.len(), with one push per pass.          R4
  2. Invariants:
       u is wf                          restated from `requires`                                R2
       how long v is                    so that the next push lands at index i                  R4
       the entries pushed so far are what `diffuse` says                                        R4
         (the second ensures clause, with the bound u.len() replaced. Rename its variable, for
         example to k: inside the loop, i is already the loop index)
  3. In the body: the indices of the two neighbours, each with an `if` for the end of the ring.  R3
  4. The two fluxes: two differences, each held in a variable, each shifted. Tell the verifier
     what each shift means.                                                                 R1, W1
     No difference overflows: wf bounds both cells.                                             R2
  5. Push the new amount. After the loop nothing is left to prove: the verifier gets wf(v@) from
     the entries being what `diffuse` says.
  Checkpoints.
  - Without wf in the invariants: "possible arithmetic underflow/overflow" on both differences.
  - Without the length of v: "postcondition not satisfied" on v.len() == u.len() and on wf(v@), and
    "invariant not satisfied at end of loop body" on the invariant about the entries.
  - Without the invariant about the entries: "postcondition not satisfied" on the clause about
    `diffuse` and on wf(v@). The same two errors with `forall|i: int| 0 <= i < i ==> …`: both i are
    the variable of the forall, so this invariant is about no entry at all.
  - With i - 1 for the left neighbour and no `if`: "possible arithmetic underflow/overflow" on i - 1.
    With i + 1 for the right one: "precondition not satisfied" where u is read there, and the
    overflow error on the difference.
  - Without the fact about one of the shifts: "possible arithmetic underflow/overflow" on the
    arithmetic that uses this shift. For some orders of the terms also "invariant not satisfied at end
    of loop body" on the invariant about the entries.
  - With `/ 4` in place of a shift, or with the other textbook form of the GOAL: no overflow error, but
    "invariant not satisfied at end of loop body" on the invariant about the entries.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn diffuse_step(u: &Vec<i32>) -> (v: Vec<i32>)
    requires
        wf(u@),
    ensures
        v.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] v[i] == diffuse(u@, i),
        wf(v@),
// END SPEC
{
    let mut v: Vec<i32> = Vec::new();
    for i in 0..u.len()
        invariant
            wf(u@),
            v.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] v[k] == diffuse(u@, k),
    {
        let next = if i + 1 == u.len() { 0 } else { i + 1 };
        let prev = if i == 0 { u.len() - 1 } else { i - 1 };
        let right = u[i] - u[next];
        let left = u[prev] - u[i];
        // WHY: exec `/ 4` rounds toward zero; `>> 2` rounds down, like `/ 4` in `flux`.
        assert((right >> 2) == right / 4) by (bit_vector);
        assert((left >> 2) == left / 4) by (bit_vector);
        v.push(u[i] - (right >> 2) + (left >> 2));
    }
    v
}

/* SKELETON · mass_conserved
  1. The totals agree only around the whole ring, and a statement about the whole ring says nothing
     about fewer cells. So write a lemma of your own about the first k cells, for every k.         R6
  2. Its ensures (the point of this exercise): total(v, k) == total(u, k) + what is left over. Add up
     `diffuse` for the cells 0, 1, 2, … on paper. Most fluxes occur twice, with opposite signs.
     Two of them occur once: they cross the two ends of this stretch of cells.                  R6, W2
     Check it at k = u.len(): there the two must cancel, because both cross the same edge.
  3. Its requires: the length of v and the rule for its entries, as below, and the range of k.
  4. Its proof: induction on k, one recursive call. The verifier unfolds `total` by itself.        R5
  5. mass_conserved: one call of the lemma, for all cells.                                         R6
  Checkpoints.
  - With an empty body: "postcondition not satisfied" on the clause of mass_conserved.
  - With total(v, k) == total(u, k) as the lemma: "postcondition not satisfied" on that clause of the
    lemma, and no error in mass_conserved.
  - With only one of the two leftover fluxes: "postcondition not satisfied" on the lemma's clause and
    on the clause of mass_conserved.
  - Without the recursive call, or without the rule for the entries in the lemma's requires:
    "postcondition not satisfied" on the lemma's clause.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn mass_conserved(u: Seq<i32>, v: Seq<i32>)
    requires
        wf(u),
        v.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] v[i] == diffuse(u, i),
    ensures
        total(v, v.len() as int) == total(u, u.len() as int),
// END SPEC
{
    partial(u, v, u.len() as int);
}

// The first k cells. Every flux between two of them is added once and subtracted once. What is left
// is the flux in over the edge before cell 0 and the flux out over the edge before cell k.
proof fn partial(u: Seq<i32>, v: Seq<i32>, k: int)
    requires
        v.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] v[i] == diffuse(u, i),
        0 <= k <= u.len(),
    ensures
        total(v, k) == total(u, k) + flux(u, u.len() - 1) - flux(u, pv(u.len() as int, k)),
    decreases k,
{
    if k > 0 {
        partial(u, v, k - 1);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. diffuse_step is W1 with two neighbours (R3) and two shifted differences (R1). mass_conserved is an
    induction (R5), but not on its own statement: first find what is true of the first k cells (R6, W2).
H2. diffuse_step: the invariants are wf(u@), the length of v and "the first i entries are right" (R4).
    Hold u[i] - u[next] and u[prev] - u[i] in variables, and assert for each that >> 2 is / 4 (R1).
    mass_conserved: cell j sends out flux(u, j), and cell j + 1 takes it in. So over the cells
    0 .. k-1 only the inflow of cell 0 and the outflow of cell k - 1 are left. The inflow of cell 0
    comes over the edge after cell n - 1. In terms of k, the outflow crosses the edge after cell
    pv(n, k), and that also makes sense for k = 0, where the induction starts.
H3. diffuse_step:
        let prev = if i == 0 { u.len() - 1 } else { i - 1 };
        let left = u[prev] - u[i];
        assert((left >> 2) == left / 4) by (bit_vector);
    mass_conserved: a lemma partial(u, v, k) with
        requires v.len() == u.len(), (the rule for the entries), 0 <= k <= u.len(),
        ensures total(v, k) == total(u, k) + flux(u, u.len() - 1) - flux(u, pv(u.len() as int, k)),
        decreases k,
    proved by if k > 0 { partial(u, v, k - 1); } and called with k = u.len() as int.
*/

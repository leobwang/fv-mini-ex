// H164 | Ring all-reduce for every n | 1-2 h | nested Seq::new step functions, learner-written window sum, induction on a step count with quantified ensures, trigger at a computed index, window sum as a difference of prefix sums, two-phase composition, wraparound without %, collectives, milestones [R49]
// GOAL
//   Model: n >= 2 nodes, numbered 0 .. n - 1, on a ring; node i receives only from the node before
//   it. Each node starts with a vector cut into n chunks, and data[i][c]: int is node i's chunk c
//   (one number per chunk). In one step all nodes exchange one chunk at once. Nothing is lost and
//   there is no timing. This is the ring schedule that GPU collective libraries such as NCCL
//   (NVIDIA Collective Communications Library) use for all-reduce: afterwards every node holds, in
//   every chunk c, the sum of chunk c over all n nodes.
//     back(i, k, n)       i - k, wrapped into 0 .. n - 1: the node k places before node i. The
//                         same function names chunks, since there are n of them too.
//     square(m, n)        m is n rows of length n.
//     rs_step(buf, n, k)  step k of phase 1, reduce-scatter: node i ADDS the copy of chunk
//                         back(i, k + 1, n) that its predecessor back(i, 1, n) holds into its own
//                         copy, and keeps its other chunks.
//     rs(data, n, k)      the buffers after reduce-scatter steps 0 .. k - 1.
//     ag_step(buf, n, k)  step k of phase 2, all-gather: node i OVERWRITES its chunk
//                         back(i, k, n) with its predecessor's copy.
//     ag(buf, n, k)       the buffers after all-gather steps 0 .. k - 1, starting from buf.
//     all_reduce(data, n) n - 1 steps of phase 1, then n - 1 steps of phase 2.
//     col_sum(data, c, m) data[0][c] + ... + data[m - 1][c].
//   Prove, for every n and every data: all_reduce(data, n) is square, and its entry [i][c] is
//   col_sum(data, c, n), for every node i and chunk c. The numbers are int, so + is exact.
//   Not frozen: `window`, the partial sum that a chunk holds in the middle of phase 1, is yours to
//   write (a MILESTONE). The other MILESTONEs lead from it to the theorem. They also use
//   fwd(i, k, n), which is i + k, wrapped into 0 .. n - 1; it is given below the theorem.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// i - k, wrapped into 0 .. n - 1: the node k places before i on the ring
spec fn back(i: int, k: int, n: int) -> int {
    if i >= k { i - k } else { i - k + n }
}

// n rows of length n
spec fn square(m: Seq<Seq<int>>, n: int) -> bool {
    m.len() == n && forall|i: int| 0 <= i < n ==> (#[trigger] m[i]).len() == n
}

// reduce-scatter step k: node i adds its predecessor's copy into chunk back(i, k + 1, n)
spec fn rs_step(buf: Seq<Seq<int>>, n: int, k: int) -> Seq<Seq<int>> {
    Seq::new(n as nat, |i: int| Seq::new(n as nat, |c: int|
        if c == back(i, k + 1, n) { buf[i][c] + buf[back(i, 1, n)][c] } else { buf[i][c] }))
}

// the buffers after reduce-scatter steps 0 .. k - 1
spec fn rs(data: Seq<Seq<int>>, n: int, k: nat) -> Seq<Seq<int>>
    decreases k,
{
    if k == 0 { data } else { rs_step(rs(data, n, (k - 1) as nat), n, k - 1) }
}

// all-gather step k: node i overwrites chunk back(i, k, n) with its predecessor's copy
spec fn ag_step(buf: Seq<Seq<int>>, n: int, k: int) -> Seq<Seq<int>> {
    Seq::new(n as nat, |i: int| Seq::new(n as nat, |c: int|
        if c == back(i, k, n) { buf[back(i, 1, n)][c] } else { buf[i][c] }))
}

// the buffers after all-gather steps 0 .. k - 1
spec fn ag(buf: Seq<Seq<int>>, n: int, k: nat) -> Seq<Seq<int>>
    decreases k,
{
    if k == 0 { buf } else { ag_step(ag(buf, n, (k - 1) as nat), n, k - 1) }
}

// both phases, n - 1 steps each
spec fn all_reduce(data: Seq<Seq<int>>, n: int) -> Seq<Seq<int>> {
    ag(rs(data, n, (n - 1) as nat), n, (n - 1) as nat)
}

// chunk c summed over the nodes 0 .. m - 1
spec fn col_sum(data: Seq<Seq<int>>, c: int, m: nat) -> int
    decreases m,
{
    if m == 0 { 0 } else { col_sum(data, c, (m - 1) as nat) + data[m - 1][c] }
}
// END SPEC

/* SKELETON · ring_all_reduce
  Try n = 4 on paper first: follow one chunk through phase 1 and write down which nodes'
  numbers it has collected after each step. The MILESTONEs below are steps 1-4.
  1. window(data, n, c, i, k): chunk c summed over the k + 1 nodes i, back(i, 1, n), ...,
     back(i, k, n). Recursive in k: peel off node i, and let the predecessor's shorter window
     be the rest, because that is what rs_step adds.                                         R5
  2. lemma_reduced: phase 1 after k steps, by induction on k. Three clauses: the shape, the
     chunk just reduced is a window, and the chunks still to come are untouched. The third is
     what the next step reads. The recursive call is the only step.                    R1 R2 W1
  3. lemma_window_prefix: a window as differences of col_sum, one clause if it has not passed
     node 0 (k <= i) and one if it has (i < k). Induction on k with a moving i. For
     i == 0 the goal mentions col_sum at 1, so col_sum at 0 has to be unfolded.           R4 R5
  4. lemma_gathered: phase 2 after k steps, by induction on k, for any buf that already holds
     the right sum in chunk fwd(i, 1, n) of every node i. Step 0 is special: it copies the
     predecessor's REDUCED chunk, every later step a chunk that was itself copied. Tell the
     verifier which chunk of the predecessor that is, as an equation with fwd.         R2 R3 R6
  5. The theorem. Phase 1: lemma_reduced at n - 1 steps. An `assert forall` over the nodes,
     with one lemma_window_prefix call inside, turns each full window into a column sum: this
     is the requires of lemma_gathered. Then lemma_gathered at n - 1 steps.                  R6
  6. Last, an `assert forall` over i and c. The lemmas speak about chunks back(i, t, n), the
     theorem about a plain c: name the t that gives c. One t is not covered by "already
     gathered": say which chunk that is.                                                  R3 W2
  Checkpoints (on a copy, `tools/check-file <copy>`).
  - window left as `0`, or going round the wrong way: "postcondition not satisfied" on the
    window clause of lemma_reduced and on both clauses of lemma_window_prefix.
  - lemma_reduced without its third ensures: "postcondition not satisfied" on the window clause.
  - lemma_window_prefix without col_sum at 0: "postcondition not satisfied" on `i < k ==> …` only.
  - lemma_gathered without the fwd equation: "assertion failed" on the assert forall about
    back(i, t, n). Without the recursive call: the same, plus "postcondition not satisfied" on
    the clause about fwd(i, 1, n).
  - The theorem without the assert forall between the phases: "precondition not satisfied" on
    lemma_gathered's `forall`. Without the lemma_reduced or the lemma_window_prefix call:
    "assertion failed" on that assert forall. Without the lemma_gathered call, or either half
    of step 6: "assertion failed" on the last assert forall.
*/
// BEGIN SPEC
proof fn ring_all_reduce(data: Seq<Seq<int>>, n: int)
    requires
        2 <= n,
        square(data, n),
    ensures
        square(all_reduce(data, n), n),
        forall|i: int, c: int| 0 <= i < n && 0 <= c < n
            ==> #[trigger] all_reduce(data, n)[i][c] == col_sum(data, c, n as nat),
// END SPEC
{
    let last = (n - 1) as nat;
    let buf = rs(data, n, last);
    lemma_reduced(data, n, last);
    assert forall|i: int| 0 <= i < n implies
        #[trigger] buf[i][fwd(i, 1, n)] == col_sum(data, fwd(i, 1, n), n as nat) by {
        lemma_window_prefix(data, n, fwd(i, 1, n), i, last);
    }
    lemma_gathered(data, buf, n, last);
    assert forall|i: int, c: int| 0 <= i < n && 0 <= c < n implies
        #[trigger] all_reduce(data, n)[i][c] == col_sum(data, c, n as nat) by {
        let t = back(i, c, n);
        assert(back(i, t, n) == c);
        // WHY: phase 2 has n - 1 steps, t = 0 .. n - 2. Chunk t = n - 1 is the one node i reduced.
        assert(t == n - 1 ==> c == fwd(i, 1, n));
    }
}

// GIVEN (a helper, not part of the spec): i + k, wrapped into 0 .. n - 1. After phase 1, node i's
// finished chunk is back(i, n - 1, n), which is fwd(i, 1, n).
spec fn fwd(i: int, k: int, n: int) -> int {
    if i + k < n { i + k } else { i + k - n }
}

// MILESTONE (optional: change or delete; lemma_reduced and lemma_window_prefix use window)
// The partial sum of phase 1: chunk c summed over the k + 1 nodes i, back(i, 1, n), ...,
// back(i, k, n). You write the body.
spec fn window(data: Seq<Seq<int>>, n: int, c: int, i: int, k: nat) -> int
    decreases k,
{
    if k == 0 { data[i][c] } else { data[i][c] + window(data, n, c, back(i, 1, n), (k - 1) as nat) }
}

// MILESTONE (optional: change or delete)
// Phase 1 after k steps: node i's chunk back(i, k, n) is a window, and the chunks that later
// steps will write still hold data[i].
proof fn lemma_reduced(data: Seq<Seq<int>>, n: int, k: nat)
    requires
        2 <= n,
        square(data, n),
        k <= n - 1,
    ensures
        square(rs(data, n, k), n),
        forall|i: int| 0 <= i < n ==>
            #[trigger] rs(data, n, k)[i][back(i, k as int, n)] == window(data, n, back(i, k as int, n), i, k),
        forall|i: int, t: int| 0 <= i < n && k < t < n ==>
            rs(data, n, k)[i][#[trigger] back(i, t, n)] == data[i][back(i, t, n)],
    decreases k,
{
    if k > 0 {
        lemma_reduced(data, n, (k - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
// A window as differences of prefix sums: nodes i - k .. i, or, once it has passed node 0,
// nodes 0 .. i and i - k + n .. n - 1. At k = n - 1 both are the whole column.
proof fn lemma_window_prefix(data: Seq<Seq<int>>, n: int, c: int, i: int, k: nat)
    requires
        0 <= i < n,
        k < n,
    ensures
        k <= i ==> window(data, n, c, i, k)
            == col_sum(data, c, (i + 1) as nat) - col_sum(data, c, (i - k) as nat),
        i < k ==> window(data, n, c, i, k)
            == col_sum(data, c, (i + 1) as nat) + col_sum(data, c, n as nat)
                - col_sum(data, c, (i - k + n) as nat),
    decreases k,
{
    if k > 0 {
        lemma_window_prefix(data, n, c, back(i, 1, n), (k - 1) as nat);
        // WHY: for i == 0 the call is about node n - 1, and the goal has col_sum(data, c, 1).
        assert(col_sum(data, c, 0) == 0);
    }
}

// MILESTONE (optional: change or delete)
// Phase 2 after k steps, from any buf whose chunk fwd(i, 1, n) is a full column sum on every
// node i: that chunk still is, and so is every chunk back(i, t, n) with t < k.
proof fn lemma_gathered(data: Seq<Seq<int>>, buf: Seq<Seq<int>>, n: int, k: nat)
    requires
        2 <= n,
        square(buf, n),
        k <= n - 1,
        forall|i: int| 0 <= i < n ==>
            #[trigger] buf[i][fwd(i, 1, n)] == col_sum(data, fwd(i, 1, n), n as nat),
    ensures
        square(ag(buf, n, k), n),
        forall|i: int| 0 <= i < n ==>
            #[trigger] ag(buf, n, k)[i][fwd(i, 1, n)] == col_sum(data, fwd(i, 1, n), n as nat),
        forall|i: int, t: int| 0 <= i < n && 0 <= t < k ==>
            ag(buf, n, k)[i][#[trigger] back(i, t, n)] == col_sum(data, back(i, t, n), n as nat),
    decreases k,
{
    if k > 0 {
        lemma_gathered(data, buf, n, (k - 1) as nat);
        assert forall|i: int, t: int| 0 <= i < n && 0 <= t < k implies
            ag(buf, n, k)[i][#[trigger] back(i, t, n)] == col_sum(data, back(i, t, n), n as nat) by {
            // WHY: step 0 copies the predecessor's reduced chunk, which the invariant calls fwd.
            assert(fwd(back(i, 1, n), 1, n) == i);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. With n = 4, follow the chunk that node 2 finishes in phase 1, chunk 3: node 3 starts it, node
    0 adds to it in step 0, node 1 in step 1, node 2 in step 2. After k steps a chunk is a sum over
    k + 1 consecutive nodes ending at its holder. That is `window` (R5 shows a recursive range
    count), and W1 is the shape of both phase invariants.
H2. window peels off node i and continues at back(i, 1, n) with k - 1. lemma_reduced is W1: just the
    recursive call. lemma_window_prefix is R5 (one recursive call at the predecessor) plus R4 at
    0. lemma_gathered: the recursive call, then an assert forall with the clause about
    back(i, t, n), whose body says that the predecessor's fwd(_, 1, n) is chunk i (R3). In the
    theorem, R6 between the phases, then W2 with t = back(i, c, n); t == n - 1 is chunk
    fwd(i, 1, n).
H3. window:    if k == 0 { data[i][c] }
               else { data[i][c] + window(data, n, c, back(i, 1, n), (k - 1) as nat) }
    gathered:  … by { assert(fwd(back(i, 1, n), 1, n) == i); }
    theorem:   between the phases, for each i, with last = (n - 1) as nat:
               lemma_window_prefix(data, n, fwd(i, 1, n), i, last);
*/

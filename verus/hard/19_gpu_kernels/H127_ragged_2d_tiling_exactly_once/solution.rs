// H127 | 2D ragged tiling covers the matrix once | 1-2 h | fully frozen 16x16 tile launch (invariants and proof calls included), loop_isolation(false), an invariant inv you define over a non-prefix written set, lexicographic done predicate, a step lemma about the state after a store (Seq::update), k / n and k % n by vstd lemmas, assert forall with a lemma per element, ragged edges in both dimensions, milestones
// GOAL
//   Model: a CUDA 2D launch with dim3 block(16, 16) and dim3 grid(gx, gy) (blockIdx.x/y and
//   threadIdx.x/y only) of an elementwise ReLU over an m x n i32 matrix stored row by row: the
//   element in row r, column c is inp[r * n + c]. relu(x) = max(x, 0). The grid has
//   gy = (m + 15) / 16 rows and gx = (n + 15) / 16 columns of blocks (ceiling division), so the
//   last block row and block column stick out past the matrix (ragged edges). Thread (ty, tx)
//   (ty, tx < 16) of block (by, bx) handles row r = by * 16 + ty and column c = bx * 16 + tx and,
//   when r < m && c < n (the mask), stores out[k] = relu(inp[k]) at k = r * n + c. The launch is
//   a sequential simulation: blocks in row-major order (by outer, bx inner), and in each block
//   its threads in row-major order (ty outer, tx inner). Every store goes through the frozen
//   module gmem (as in M230): out.data() is the output and out.writes()[k] counts the stores to
//   element k; both are closed (known only through store's ensures), out.wf() is open. Prove
//   that after the launch every element k < m * n is right and was written exactly once:
//   out.data()[k] == relu(inp[k]) and out.writes()[k] == 1.
//   The whole launch is frozen, its loop invariants and its two proof calls included. Each of
//   its four loops keeps out.wf(), out.data().len() == m * n and
//   inv(inp@, out.data(), out.writes(), m, n, by, bx, ty, tx), with 0 for the counters of the
//   loops inside it (inp@ is the contents of the Vec inp as a Seq). You write inv (its body is
//   the hole) and prove the two lemmas the launch calls: lemma_step, called by every thread
//   before its mask test, and lemma_finish, called after the last block row. Their signatures
//   are given: you may change them, but keep each name and parameter list, since the frozen
//   calls use them. The #[verifier::loop_isolation(false)] above the launch (outside the spec;
//   keep it) lets every loop see the requires and the guards of the loops around it, so the
//   frozen invariants need not repeat them. The launch has no proof slot before its loops or
//   at a loop exit: inv must follow from the requires at counters (0, 0, 0, 0), and when a
//   loop exits (tx == 16, say), its inv must already be the next one (ty + 1, tx == 0).
//   The milestones (done, lemma_flatten, lemma_unflatten) are a suggested route.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used. Start with
//   done and the two milestone lemmas, then inv, lemma_step and lemma_finish.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_multiply_divide_lt,
};
use vstd::arithmetic::mul::{
    lemma_mul_inequality, lemma_mul_is_distributive_add_other_way, lemma_mul_is_commutative,
};

verus! {

// BEGIN SPEC
// The global-memory buffer: every store goes through `store`, which counts it in writes.
pub mod gmem {
    use vstd::prelude::*;

    pub struct Buf {
        data: Vec<i32>,
        writes: Ghost<Seq<nat>>,
    }

    impl Buf {
        pub closed spec fn data(&self) -> Seq<i32> {
            self.data@
        }

        pub closed spec fn writes(&self) -> Seq<nat> {
            self.writes@
        }

        pub open spec fn wf(&self) -> bool {
            self.data().len() == self.writes().len()
        }

        // MODELS: CUDA global store: out[r * N + c] = v;
        pub fn store(&mut self, i: usize, x: i32)
            requires
                old(self).wf(),
                i < old(self).data().len(),
            ensures
                final(self).wf(),
                final(self).data() == old(self).data().update(i as int, x),
                final(self).writes() == old(self).writes().update(i as int, old(self).writes()[i as int] + 1),
        {
            self.data.set(i, x);
            self.writes = Ghost(self.writes@.update(i as int, self.writes@[i as int] + 1));
        }
    }
}

use gmem::Buf;

// MODELS: elementwise ReLU kernel: out[i] = in[i] > 0 ? in[i] : 0;
pub open spec fn relu(x: int) -> int {
    if x > 0 { x } else { 0 }
}
// END SPEC


/* SKELETON · done
  done(k, n, by, bx, ty, tx): element k has been stored when the launch is about to run
  thread (ty, tx) of block (by, bx). Element k is row k / n, column k % n, so its thread is
  thread (row % 16, col % 16) of block (row / 16, col / 16). The launch runs the threads in
  the order of (by, bx, ty, tx) compared like words in a dictionary (lexicographic order): k
  is done when its own four coordinates come strictly before the current ones.
  1. Name row and col with `let`, then: row / 16 < by, or it is equal and col / 16 < bx, or
     that is equal too and row % 16 < ty, or that is equal too and col % 16 < tx.
  / and % by the literal 16 need no proof anywhere. At a loop exit the counter has reached
  its bound (tx >= 16, say), and done(k, n, by, bx, ty, tx) then says the same as
  done(k, n, by, bx, ty + 1, 0), since col % 16 < 16. That is the carry from one loop to the
  next, which the launch has no proof slot for: with this shape it needs no proof and no
  range invariant.
  Checkpoints (once the rest is done). With the stub's body `false`: "assertion failed" on
  the assert forall of lemma_step and on that of lemma_finish.
*/
// MILESTONE (optional: change or delete)
pub open spec fn done(k: int, n: int, by: int, bx: int, ty: int, tx: int) -> bool {
    let row = k / n;
    let col = k % n;
    row / 16 < by || (row / 16 == by && (col / 16 < bx || (col / 16 == bx && (row % 16 < ty
        || (row % 16 == ty && col % 16 < tx)))))
}

/* SKELETON · lemma_flatten
  The element (r, c) of the matrix: its index is in range, and it decodes back to (r, c).
  1. r * n + c < m * n: one row more still fits, (r + 1) * n <= m * n, and (r + 1) * n is
     r * n + 1 * n. Two vstd lemmas, as in R4.                                              R4
  2. (r * n + c) / n == r and (r * n + c) % n == c: the converse lemma, whose requires is
     already in the order r * n + c.                                                         R3
  Checkpoints. Without step 2: "postcondition not satisfied" on the two decode clauses.
  Without either call of step 1: "postcondition not satisfied" on r * n + c < m * n.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_flatten(m: int, n: int, r: int, c: int)
    requires
        0 <= r < m,
        0 <= c < n,
    ensures
        r * n + c < m * n,
        (r * n + c) / n == r,
        (r * n + c) % n == c,
{
    lemma_mul_inequality(r + 1, m, n);
    lemma_mul_is_distributive_add_other_way(n, r, 1);
    lemma_fundamental_div_mod_converse(r * n + c, n, r, c);
}

/* SKELETON · lemma_unflatten
  Every index k < m * n is an element: its row k / n is a row of the matrix, and k is put
  back together from its row and column.
  1. k / n < m: the vstd lemma of R2. Its requires is k < n * m, with the divisor first; the
     requires here says m * n. In this file the solver does not see that they are equal, so
     turn the product round first with lemma_mul_is_commutative.                            R2
  2. k == (k / n) * n + k % n: the division identity.                                       R1
  Checkpoints. Without the turn-round: "precondition not satisfied" at the R2 call. Without
  step 2: "postcondition not satisfied" on k == (k / n) * n + k % n.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_unflatten(m: int, n: int, k: int)
    requires
        0 < n,
        0 <= k < m * n,
    ensures
        k / n < m,
        k == (k / n) * n + k % n,
{
    lemma_mul_is_commutative(m, n);
    lemma_multiply_divide_lt(k, n, m);
    lemma_fundamental_div_mod(k, n);
}

/* SKELETON · inv
  inv(inp, data, writes, m, n, by, bx, ty, tx): what holds of out when the launch is about to
  run thread (ty, tx) of block (by, bx); the launch passes out.data() as data and
  out.writes() as writes. Why M230's split does not work here: in launch order the elements
  stored so far are not a prefix of 0 .. m*n-1. On a 20 x 20 matrix, after block (0, 0) the
  stored elements are rows 0..15, columns 0..15: index 16 (row 0, column 16) is not stored,
  index 20 (row 1) is. The stored set is "k's thread comes before the current thread", the
  milestone done. inv has two parts, both over every k with 0 <= k < m * n:
    the counter: writes[k] is 1 when k is done, else 0 (the 0 is what makes the next
    store's count 0 + 1)                                                                     R6
    the value: when k is done, data[k] == relu(inp[k])                                       R6
  Trigger each part on its indexed term: #[trigger] writes[k] in the counter, #[trigger]
  data[k] in the value, never done(..). Where inv is used (the next loop's inv at a loop
  exit, lemma_finish's ensures) the goal mentions writes[k] or data[k], but done with other
  counters than the inv it comes from (done(.., by, bx + 1, 0, 0) against done(.., by, bx,
  ty, 0) with ty >= 16), so a trigger on done(..) never fires there.                        R8
  Nothing else: out.wf() and the length are frozen invariants of their own, and the loops
  see the requires and the outer guards (R7). No counter range either: done treats tx >= 16
  like tx == 16 (see done), so the inv a loop exits with is the inv of the next step.
  Checkpoints, with every other body from the solution. Without the counter: "postcondition
  not satisfied" on lemma_finish's `writes[k] == 1` only (the store's requires does not need
  the counts). Without the value: the same on lemma_finish's `data[k] == relu(..)` only.
  The value part triggered on `#[trigger] done(k, ..)`: the same error on lemma_finish, and
  besides it the launch reports "invariant not satisfied at end of loop body" on the inv of
  the by loop and of the bx loop. The counter part triggered on done(..): the same pair on
  `writes[k] == 1`, plus "postcondition not satisfied" on lemma_step's first ensures clause.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
pub open spec fn inv(inp: Seq<i32>, data: Seq<i32>, writes: Seq<nat>, m: int, n: int, by: int, bx: int, ty: int, tx: int) -> bool {
    // WHY: each part is triggered on its indexed term; done(..) appears with other counters
    // in the goals that use inv, so a trigger on it would not fire there.
    &&& forall|k: int| 0 <= k < m * n ==> #[trigger] writes[k] == if done(k, n, by, bx, ty, tx) { 1nat } else { 0nat }
    &&& forall|k: int| 0 <= k < m * n && done(k, n, by, bx, ty, tx) ==> #[trigger] data[k] == relu(inp[k] as int)
}

/* SKELETON · lemma_step
  One thread's step, called before its mask test. Let r = by * 16 + ty, c = bx * 16 + tx and
  k0 = r * n + c. The ensures is inv at tx + 1 for the state after the thread: after the
  store (data and writes updated at k0, exactly as store's ensures say) when the mask is on,
  unchanged when it is off. This is W1 and W2 with tiles instead of columns.
  1. If r < m && c < n: lemma_flatten at (r, c). The index is in range, and it decodes to
     (r, c), whose thread is the current one: k0 is not done at tx, so its count is 0.     W1
  2. The done set at tx + 1: an assert forall over k with 0 <= k < m * n, implies
     done(k, .., tx + 1) <==> (done(k, .., tx) || (the mask && k == k0)), whose by-block
     calls lemma_unflatten at k. Then k's thread is the current one exactly when
     (k / n, k % n) == (r, c), which means k == k0, and needs r < m (k's row is a row) and
     c < n (k % n < n is known by itself).                                                R5 W1
  After step 2, inv at tx + 1 follows by itself: an update at k0 changes element k0 only.  W2
  Checkpoints. Without step 1: "postcondition not satisfied" on the first ensures clause (the
  masked-on case), and "assertion failed" on the assert forall. Without the lemma_unflatten
  call: "assertion failed" on the assert forall only. Without step 2 altogether:
  "postcondition not satisfied" on both ensures clauses.
*/
proof fn lemma_step(inp: Seq<i32>, data: Seq<i32>, writes: Seq<nat>, m: int, n: int, by: int, bx: int, ty: int, tx: int)
    requires
        0 < n,
        0 <= by,
        0 <= bx,
        0 <= ty < 16,
        0 <= tx < 16,
        inp.len() == m * n,
        data.len() == m * n,
        writes.len() == m * n,
        inv(inp, data, writes, m, n, by, bx, ty, tx),
    ensures
        by * 16 + ty < m && bx * 16 + tx < n ==> {
            let k = (by * 16 + ty) * n + bx * 16 + tx;
            &&& k < m * n
            &&& inv(inp, data.update(k, if inp[k] > 0 { inp[k] } else { 0 }), writes.update(k, writes[k] + 1),
                    m, n, by, bx, ty, tx + 1)
        },
        !(by * 16 + ty < m && bx * 16 + tx < n) ==> inv(inp, data, writes, m, n, by, bx, ty, tx + 1),
{
    let r = by * 16 + ty;
    let c = bx * 16 + tx;
    if r < m && c < n {
        lemma_flatten(m, n, r, c);
    }
    assert forall|k: int| 0 <= k < m * n implies (#[trigger] done(k, n, by, bx, ty, tx + 1) <==> (done(k, n, by, bx, ty, tx)
        || (r < m && c < n && k == r * n + c))) by {
        lemma_unflatten(m, n, k);
    }
}

/* SKELETON · lemma_finish
  After the last block row: by >= gy = (m + 15) / 16, and inv holds at (by, 0, 0, 0). inv
  says writes[k] == 1 and data[k] == relu(inp[k]) exactly when done(k, n, by, 0, 0, 0), that
  is, when k's block row (k / n) / 16 is below by. That needs k's row below m, for every k.
  1. An assert forall over k with 0 <= k < m * n, implies done(k, n, by, 0, 0, 0), whose
     by-block calls lemma_unflatten at k.                                                R5 W2
  Checkpoints. Without the lemma_unflatten call: "assertion failed" on the assert forall.
  Without the assert forall: "postcondition not satisfied" on both ensures clauses.
*/
proof fn lemma_finish(inp: Seq<i32>, data: Seq<i32>, writes: Seq<nat>, m: int, n: int, by: int)
    requires
        0 < n,
        (m + 15) / 16 <= by,
        inp.len() == m * n,
        data.len() == m * n,
        writes.len() == m * n,
        inv(inp, data, writes, m, n, by, 0, 0, 0),
    ensures
        forall|k: int| 0 <= k < m * n ==> data[k] == relu(inp[k] as int),
        forall|k: int| 0 <= k < m * n ==> writes[k] == 1,
{
    assert forall|k: int| 0 <= k < m * n implies done(k, n, by, 0, 0, 0) by {
        lemma_unflatten(m, n, k);
    }
}

/* SKELETON · relu_2d_launch
  Frozen: nothing to fill here. Its errors point at inv, done or a lemma:
    "invariant not satisfied before loop" on the outer inv: inv at (0, 0, 0, 0) does not
    follow from the requires (nothing may be done yet);
    "invariant not satisfied at end of loop body" on an outer loop's inv: the inv that the
    loop inside it exits with does not give this loop's next inv. Two causes: done is not
    in launch order (a carry fails; every lemma still verifies), or a forall in inv is
    triggered on done(..), which does not fire at a carry (lemma_finish fails too; see inv);
    "possible arithmetic underflow/overflow" on `let k = r * n + c;`: lemma_step's ensures
    does not give k0 < m * n.
  Checkpoints, with every other body from the solution. lemma_step's ensures without
  `k < m * n`: the overflow on `let k = r * n + c;`, and nothing else. done in row-major
  order of the element (row < r, or row == r and col < c, with r = by * 16 + ty and
  c = bx * 16 + tx): every lemma verifies, and the launch reports "invariant not satisfied at
  end of loop body" on the inv of the by loop and of the bx loop. done with `col % 16 <= tx`:
  lemma_step fails (its first ensures clause and its assert forall), and the launch reports
  "invariant not satisfied before loop" and "invariant not satisfied at end of loop body" on
  the by loop's inv. inv with a forall triggered on done(..): see inv's checkpoints.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>`
  verifies it as it stands.
*/
#[verifier::loop_isolation(false)]
// BEGIN SPEC
// MODELS: CUDA 2D elementwise kernel: int c = blockIdx.x * blockDim.x + threadIdx.x; int r = blockIdx.y * blockDim.y + threadIdx.y; if (r < M && c < N) out[r * N + c] = relu(in[r * N + c]);
// MODELS: CUDA 2D launch: dim3 block(16, 16); dim3 grid((N + 15) / 16, (M + 15) / 16);
fn relu_2d_launch(inp: &Vec<i32>, out: &mut Buf, m: usize, n: usize)
    requires
        0 < m,
        0 < n,
        inp.len() == m * n,
        m + 16 <= usize::MAX,
        n + 16 <= usize::MAX,
        old(out).wf(),
        old(out).data().len() == m * n,
        forall|k: int| 0 <= k < m * n ==> old(out).writes()[k] == 0,
    ensures
        final(out).wf(),
        final(out).data().len() == m * n,
        forall|k: int| 0 <= k < m * n ==> final(out).data()[k] == relu(inp[k] as int),
        forall|k: int| 0 <= k < m * n ==> final(out).writes()[k] == 1,
{
    let gy = (m + 15) / 16;
    let gx = (n + 15) / 16;
    let mut by: usize = 0;
    while by < gy
        invariant
            out.wf(),
            out.data().len() == m * n,
            inv(inp@, out.data(), out.writes(), m as int, n as int, by as int, 0, 0, 0),
        decreases gy - by,
    {
        let mut bx: usize = 0;
        while bx < gx
            invariant
                out.wf(),
                out.data().len() == m * n,
                inv(inp@, out.data(), out.writes(), m as int, n as int, by as int, bx as int, 0, 0),
            decreases gx - bx,
        {
            let mut ty: usize = 0;
            while ty < 16
                invariant
                    out.wf(),
                    out.data().len() == m * n,
                    inv(inp@, out.data(), out.writes(), m as int, n as int, by as int, bx as int, ty as int, 0),
                decreases 16 - ty,
            {
                let mut tx: usize = 0;
                while tx < 16
                    invariant
                        out.wf(),
                        out.data().len() == m * n,
                        inv(inp@, out.data(), out.writes(), m as int, n as int, by as int, bx as int, ty as int, tx as int),
                    decreases 16 - tx,
                {
                    let r = by * 16 + ty;
                    let c = bx * 16 + tx;
                    proof {
                        lemma_step(inp@, out.data(), out.writes(), m as int, n as int, by as int, bx as int, ty as int, tx as int);
                    }
                    if r < m && c < n {
                        let k = r * n + c;
                        let v = inp[k];
                        out.store(k, if v > 0 { v } else { 0 });
                    }
                    tx = tx + 1;
                }
                ty = ty + 1;
            }
            bx = bx + 1;
        }
        by = by + 1;
    }
    proof {
        lemma_finish(inp@, out.data(), out.writes(), m as int, n as int, by as int);
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Replace M230's two halves "below the split / from the split on" by one predicate done(k,
    ...) that says whether k's thread has run, and build inv from R6's counter shape with it.
    Write the milestones first: lemma_flatten and lemma_unflatten are R1–R4. lemma_step is W1
    with tiles for columns, plus the step to inv at tx + 1 of W2; lemma_finish is an assert
    forall (R5) that calls lemma_unflatten.
H2. done compares (row / 16, col / 16, row % 16, col % 16), with row = k / n and col = k % n,
    against (by, bx, ty, tx) lexicographically. inv: over 0 <= k < m * n,
    writes[k] == if done(..) { 1nat } else { 0nat }, and done(..) ==> data[k] == relu(inp[k]),
    each part triggered on its indexed term (writes[k], data[k]), not on done(..) (R8).
    lemma_unflatten: lemma_mul_is_commutative(m, n), then lemma_multiply_divide_lt(k, n, m) and
    lemma_fundamental_div_mod(k, n).
H3. done: let row = k / n; let col = k % n; row / 16 < by || (row / 16 == by && (col / 16 < bx
        || (col / 16 == bx && (row % 16 < ty || (row % 16 == ty && col % 16 < tx)))))
    inv: &&& forall|k: int| 0 <= k < m * n ==> #[trigger] writes[k] == if done(k, n, by, bx, ty, tx)
                { 1nat } else { 0nat }
         &&& forall|k: int| 0 <= k < m * n && done(k, n, by, bx, ty, tx) ==> #[trigger] data[k]
                == relu(inp[k] as int)
    lemma_step: let r = by * 16 + ty; let c = bx * 16 + tx;
        if r < m && c < n { lemma_flatten(m, n, r, c); }
        assert forall|k: int| 0 <= k < m * n implies (#[trigger] done(k, n, by, bx, ty, tx + 1)
            <==> (done(k, n, by, bx, ty, tx) || (r < m && c < n && k == r * n + c))) by {
            lemma_unflatten(m, n, k); }
    lemma_finish: assert forall|k: int| 0 <= k < m * n implies done(k, n, by, 0, 0, 0) by {
        lemma_unflatten(m, n, k); }
*/

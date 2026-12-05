// M230 | vectorAdd launch writes each output once | 10-15 min | frozen write-counting buffer (closed accessors, open wf), nested loop invariants in the gaps of a frozen kernel body, restated requires in an inner loop, masked tail, overflow of blk * 128 + t
// GOAL
//   Model: cuda-samples vectorAdd.cu, a 1D launch of g blocks of 128 threads (blockIdx.x and
//   threadIdx.x only, blockDim.x = 128), run as a sequential simulation: blocks blk = 0 .. g-1 in
//   order, and in each block threads t = 0 .. 127. Thread t of block blk has the global index
//   i = gid(blk, t, 128) = blk * 128 + t and, when i < n (the mask), stores c[i] = a[i] + b[i].
//   Here n = a.len() = b.len(), and g = cdiv(n, 128) = (n + 127) / 128 blocks (gid and cdiv as
//   in M229). Every store goes through the frozen module gmem: c.data() is the output, and
//   c.writes()[k] counts the stores to element k. Both are closed (known only through store's
//   contracts); c.wf() is open. Prove that after the launch every output is right and was
//   written exactly once: c.data()[k] == a[k] + b[k] and c.writes()[k] == 1 for every k < n.
//   (M229 shows that each element has exactly one owner thread; the counters here show that it
//   is written once. With threads that read only a and b, never c, that is the informal reason a
//   GPU may run them in any order; this problem does not state that reduction.) The kernel body
//   is frozen: add only invariant clauses, in the two gaps after the `invariant` keyword of each
//   loop. The BANNED words keep a gap from closing the frozen loop header and adding code.
// BANNED: decreases, while, loop, return, verifier
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: cuda-samples vectorAdd.cu: int i = blockDim.x * blockIdx.x + threadIdx.x;
pub open spec fn gid(b: int, t: int, bd: int) -> int {
    b * bd + t
}

// MODELS: cuda-samples vectorAdd.cu: int blocksPerGrid = (numElements + threadsPerBlock - 1) / threadsPerBlock;
pub open spec fn cdiv(n: int, bd: int) -> int {
    (n + bd - 1) / bd
}
// END SPEC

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

        // MODELS: cuda-samples vectorAdd.cu: C[i] = A[i] + B[i];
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
// END SPEC

/* SKELETON · vector_add_launch
  The body is frozen. You write two invariant lists, one in each gap after a frozen `invariant`
  keyword, as comma-separated clauses. Why it holds: thread (blk, t) writes only element blk * 128 + t, each element
  below n has one such thread, and each count goes 0 -> 1 exactly when its thread runs.
  1. Outer gap, in `while blk < g`. Blocks 0 .. blk-1 are finished. The invariant says:
       what the loops need from the `requires`, restated: n is the length of a and of b, how
       g relates to n, and the range of a[k] + b[k] as a forall whose body writes that value
       range as two comparisons joined by && (not the chained lo <= x <= hi)               R5
       c stays well formed and keeps n elements                                             R2
       below the first index of block blk (and below n) every element is done: the right
       value, and one write; from that index up to n every count is still 0              R3 W1
  2. Inner gap, in `while t < 128`. The inner loop sees nothing of the outer one, so it
     restates the same facts and c's shape, plus the outer guard blk < g. With g's relation
     to n, that guard is what keeps blk * 128 + t from overflowing usize                  R4
       the range of t, so that t == 128 when the inner loop exits                          W2
       the same split, now at the current thread's index gid(blk, t, 128)               R3 W2
  3. The body needs no proof lines: store's contracts, the untouched half and the mask do it.
     After the outer loop, blk >= g, and g * 128 >= n is automatic (division by a literal),
     so the done half covers every k < n.
  Checkpoints. Without the outer guard, or without g's relation to n, in the inner invariant:
  "possible arithmetic underflow/overflow" on `let i = blk * 128 + t;`. Without the range of
  a[k] + b[k] in the inner invariant: "possible arithmetic underflow/overflow" on the store
  line. Without the inner untouched half: "invariant not satisfied at end of loop body" on the
  inner one-write invariant and on the outer untouched half. Without the range of t:
  "invariant not satisfied at end of loop body" on the outer untouched half. Try a checkpoint
  on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
// MODELS: cuda-samples vectorAdd.cu: if (i < numElements) { C[i] = A[i] + B[i]; }
fn vector_add_launch(a: &Vec<i32>, b: &Vec<i32>, c: &mut Buf, g: usize)
    requires
        a.len() == b.len(),
        g == cdiv(a.len() as int, 128),
        forall|k: int| 0 <= k < a.len() ==> i32::MIN <= a[k] + b[k] && a[k] + b[k] <= i32::MAX,
        old(c).wf(),
        old(c).data().len() == a.len(),
        forall|k: int| 0 <= k < a.len() ==> old(c).writes()[k] == 0,
    ensures
        final(c).wf(),
        final(c).data().len() == a.len(),
        forall|k: int| 0 <= k < a.len() ==> final(c).data()[k] == a[k] + b[k],
        forall|k: int| 0 <= k < a.len() ==> final(c).writes()[k] == 1,
{
    let n = a.len();
    let mut blk: usize = 0;
    while blk < g
        invariant
// END SPEC
            n == a.len(),
            n == b.len(),
            g == cdiv(n as int, 128),
            forall|k: int| 0 <= k < n ==> i32::MIN <= a[k] + b[k] && a[k] + b[k] <= i32::MAX,
            c.wf(),
            c.data().len() == n,
            forall|k: int| 0 <= k < n && k < blk * 128 ==> c.data()[k] == a[k] + b[k],
            forall|k: int| 0 <= k < n && k < blk * 128 ==> c.writes()[k] == 1,
            forall|k: int| blk * 128 <= k < n ==> c.writes()[k] == 0,
// BEGIN SPEC
        decreases g - blk,
    {
        let mut t: usize = 0;
        while t < 128
            invariant
// END SPEC
                n == a.len(),
                n == b.len(),
                g == cdiv(n as int, 128),
                forall|k: int| 0 <= k < n ==> i32::MIN <= a[k] + b[k] && a[k] + b[k] <= i32::MAX,
                // WHY: the inner loop does not see the outer guard; blk * 128 + t needs it.
                blk < g,
                t <= 128,
                c.wf(),
                c.data().len() == n,
                forall|k: int| 0 <= k < n && k < gid(blk as int, t as int, 128) ==> c.data()[k] == a[k] + b[k],
                forall|k: int| 0 <= k < n && k < gid(blk as int, t as int, 128) ==> c.writes()[k] == 1,
                // WHY: the untouched half makes the store's count 0 + 1, so exactly one write.
                forall|k: int| gid(blk as int, t as int, 128) <= k < n ==> c.writes()[k] == 0,
// BEGIN SPEC
            decreases 128 - t,
        {
            let i = blk * 128 + t;
            if i < n {
                c.store(i, a[i] + b[i]);
            }
            t = t + 1;
        }
        blk = blk + 1;
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two invariant lists of W2's shape, with W1's mask: both halves of the split stop at n. The
    inner list repeats what the outer one knows, plus the outer guard (R4) and the range of t.
H2. Restated (R5): n == a.len(), n == b.len(), g == cdiv(n as int, 128), and the
    forall on a[k] + b[k] copied from the `requires` with n for a.len(). Shape (R2): c.wf(),
    c.data().len() == n. Split (R3): done (data and writes) for k < n and k < blk * 128,
    resp. k < gid(blk as int, t as int, 128); writes 0 from that index up to n. Inner extra (R4,
    W2): blk < g and t <= 128.
H3. outer: invariant
            n == a.len(), n == b.len(), g == cdiv(n as int, 128),
            forall|k: int| 0 <= k < n ==> i32::MIN <= a[k] + b[k] && a[k] + b[k] <= i32::MAX,
            c.wf(), c.data().len() == n,
            forall|k: int| 0 <= k < n && k < blk * 128 ==> c.data()[k] == a[k] + b[k],
            forall|k: int| 0 <= k < n && k < blk * 128 ==> c.writes()[k] == 1,
            forall|k: int| blk * 128 <= k < n ==> c.writes()[k] == 0,
    inner: invariant
            the first four lines of the outer list, then blk < g, t <= 128,
            and its last three lines with gid(blk as int, t as int, 128) for blk * 128.
*/

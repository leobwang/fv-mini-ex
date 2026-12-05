// H132 | Stream compaction scatter is race-free | 1-1.5 h | frozen scatter kernel body, Seq::filter with reveal, recursive count spec, induction on drop_last and on a prefix end, write-once counter split at a scanned offset, loop_isolation(false), milestones
// GOAL
//   Model: the classic flag / exclusive-scan / scatter formulation of stream compaction
//   (GPU Gems 3 ch. 39; CUB's DeviceSelect::If, which Thrust's copy_if calls, fuses the three
//   steps per tile in one kernel): flag each element (keep(v) = v > 0), an exclusive scan of
//   the flags (pos[i] = how many of x[0], ..., x[i-1] are kept), then the scatter: thread i
//   stores out[pos[i]] = x[i] when keep(x[i]). This problem is the scatter; the scan's output
//   pos is an input that meets its spec. Notation: n = x.len(); x[0..i) = x@.subrange(0, i),
//   the first i elements; cnt(s) = the number of kept elements of s; kept(s) = s.filter(keep),
//   the kept elements of s in their order (vstd's Seq::filter), so kept(x@) is the compacted
//   output. The launch is one thread per element, run as a sequential simulation in the order
//   i = 0 .. n-1. The grid is flattened to the global index i = blockIdx.x * blockDim.x +
//   threadIdx.x (M229's gid, for i < n): a thread's work depends only on i, so the block
//   split does not matter here. out is a gmem::Buf, M230's frozen buffer, with cnt(x@) slots:
//   out.data() is the output and out.writes()[k] counts the stores to slot k; both are
//   closed, out.wf() is open. n <= u32::MAX, so every offset fits a u32.
//   Prove that after the launch out.data() == kept(x@) and out.writes()[k] == 1 for every slot
//   k < cnt(x@). Exactly one store per slot means no two threads store to one slot: the
//   scatter has no write-write race, so its threads may run in any order or in parallel.
//   The kernel body is frozen, and store is banned outside it, so every store to out is the
//   frozen scatter's. You fill one invariant gap and two proof blocks. Of the two
//   given attributes above it (outside the spec; keep them), #[verifier::loop_isolation(false)]
//   lets the loop see the requires, so the invariant describes only i and out, and
//   #[verifier::spinoff_prover] checks the kernel in a fresh solver, so a failed lemma above it
//   cannot make it run out of resources. The four milestones are a suggested route.
// BANNED: store
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each milestone and the kernel below have a SKELETON: the order in which those entries are
//   used. Start with the four lemmas, then the kernel.

use vstd::prelude::*;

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

        // MODELS: stream compaction scatter, the global store: out[pos[i]] = x[i];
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

// MODELS: stream compaction flag step (GPU Gems 3 ch. 39): flag[i] = (x[i] > 0);
pub open spec fn keep(v: i32) -> bool {
    v > 0
}

// MODELS: exclusive scan of the flags (e.g. cub::DeviceScan::ExclusiveSum): pos[i] = flag[0] + ... + flag[i-1];
pub open spec fn cnt(s: Seq<i32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { cnt(s.drop_last()) + if keep(s.last()) { 1nat } else { 0nat } }
}

// MODELS: thrust::copy_if(x.begin(), x.end(), out.begin(), is_positive) output
pub open spec fn kept(s: Seq<i32>) -> Seq<i32> {
    s.filter(|v: i32| keep(v))
}
// END SPEC

/* SKELETON · lemma_step
  One more element: how cnt and kept of the prefix s[0..i) change when s[i] joins it. Both
  spec fns peel off the last element; kept goes through filter, which is opaque.
  1. Make filter's definition visible.                                                     R1
  2. Tell the solver that s[0..i+1) without its last element is s[0..i).                  R2
  Both are W1, with kept for the guide's strip.
  Checkpoints. Without step 1: "postcondition not satisfied" on the kept clause. Without
  step 2: "postcondition not satisfied" on the cnt clause and on the kept clause.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_step(s: Seq<i32>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        cnt(s.subrange(0, i + 1)) == cnt(s.subrange(0, i)) + if keep(s[i]) { 1nat } else { 0nat },
        kept(s.subrange(0, i + 1)) == if keep(s[i]) { kept(s.subrange(0, i)).push(s[i]) } else { kept(s.subrange(0, i)) },
{
    reveal(Seq::filter);
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));
}

/* SKELETON · lemma_kept_len
  The compacted sequence has one entry per kept element: an induction on s that peels off
  the last element, like both spec fns.
  1. Make filter's definition visible.                                                     R1
  2. When s is not empty: the induction hypothesis for the shorter sequence.              R3
  W2 is the same shape for another identity.
  Checkpoints. Without step 1, or without the recursive call: "postcondition not satisfied"
  on the ensures.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_kept_len(s: Seq<i32>)
    ensures
        kept(s).len() == cnt(s),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_kept_len(s.drop_last());
    }
}

/* SKELETON · lemma_cnt_mono
  A longer prefix has at least as many kept elements. Induct on the distance j - i (the
  decreases), moving the end j down by one.
  1. When i < j: the hypothesis for the shorter distance, then the one-element lemma that
     carries it to the end j; here that is your lemma_step.                               R4
  Checkpoints. Without either call: "postcondition not satisfied" on the ensures.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_cnt_mono(s: Seq<i32>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        cnt(s.subrange(0, i)) <= cnt(s.subrange(0, j)),
    decreases j - i,
{
    if i < j {
        lemma_cnt_mono(s, i, j - 1);
        lemma_step(s, j - 1);
    }
}

/* SKELETON · lemma_cnt_strict
  The race-freedom fact. A kept element i comes strictly before every later end j. With j a
  later kept thread's index, the two threads get different slots (pos[i] < pos[j]); with
  j = n, thread i's slot is inside out.
  1. Element i itself adds one: lemma_step at i.                                    (Part 1)
  2. The rest cannot take it away: lemma_cnt_mono, from the prefix that includes i.  (Part 3)
  Checkpoints. Without either call: "postcondition not satisfied" on the ensures.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_cnt_strict(s: Seq<i32>, i: int, j: int)
    requires
        0 <= i < j <= s.len(),
        keep(s[i]),
    ensures
        cnt(s.subrange(0, i)) < cnt(s.subrange(0, j)),
{
    lemma_step(s, i);
    lemma_cnt_mono(s, i + 1, j);
}

/* SKELETON · compact_scatter
  Why it holds: pos[i] == cnt(x[0..i)) is the number of slots that threads 0 .. i-1 have
  filled, so a kept thread i always stores into the first free slot. After threads
  0 .. i-1 the filled slots are exactly a prefix of out, and they hold kept(x[0..i)). This
  is W3's argument, but this kernel has no cursor variable.
  1. The invariant gap. The loop already sees the requires (loop_isolation(false)). Write
     W3's invariant for this kernel. You decide
       what plays the part of W3's cursor j: a spec value, since there is no variable     W3
       what range the counter's forall covers: out has cnt(x@) slots, not n
       what keeps store's requires true from one store to the next                 (M230 R2)
     and keep the range of i, so that i == n when the loop exits.
  2. Proof block in the loop, before the mask test. One pass needs three facts about
     thread i; each is one of your milestones, at arguments you choose:
       (a) what cnt and kept of the next prefix x[0..i+1) are                        (Part 1)
       (b) pos[i] is the length of kept(x[0..i)), so it is the index at which
           kept(x[0..i+1)) holds x[i]                                                (Part 2)
       (c) only when thread i stores (the mask test is keep): pos[i] < cnt(x@), which
           store requires. Your lemmas speak of prefixes, so the solver must also see
           that the whole prefix is x@ (W3's last step)                              (Part 4)
  3. Proof block after the launch: turn the invariant at i == n into the ensures. Again the
     whole prefix is x@, and kept(x@) must have exactly the cnt(x@) slots of out (Part 2).
     No assert out.data() =~= kept(x@) is needed: the ensures' == is proved element by
     element by itself once the lengths and the entries are known.
  Checkpoints. Without (a): "invariant not satisfied at end of loop body" on the counter and
  on the values. Without (c)'s lemma call, or without its "whole prefix is x@" line:
  "precondition not satisfied" at the store (i < old(self).data().len()), and "invariant not
  satisfied at end of loop body" on the values. Without (b): "invariant not satisfied at end
  of loop body" on the values. After the launch, without the "whole prefix is x@" line:
  "postcondition not satisfied" on the data and on the writes ensures; without the length
  fact: on the data ensures only. Without the range of i: "postcondition not satisfied" on
  the data and on the writes ensures.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
// BEGIN SPEC
// MODELS: stream compaction scatter kernel (GPU Gems 3 ch. 39): if (flag[i]) out[pos[i]] = x[i];
fn compact_scatter(x: &Vec<i32>, pos: &Vec<u32>, out: &mut Buf)
    requires
        pos.len() == x.len(),
        x.len() <= u32::MAX,
        forall|i: int| 0 <= i < x.len() ==> pos[i] == cnt(x@.subrange(0, i)),
        old(out).wf(),
        old(out).data().len() == cnt(x@),
        forall|k: int| 0 <= k < cnt(x@) ==> old(out).writes()[k] == 0,
    ensures
        final(out).wf(),
        final(out).data() == kept(x@),
        forall|k: int| 0 <= k < cnt(x@) ==> final(out).writes()[k] == 1,
{
    let n = x.len();
    let mut i: usize = 0;
    while i < n
// END SPEC
        invariant
            i <= n,
            out.wf(),
            out.data().len() == cnt(x@),
            forall|k: int| 0 <= k < cnt(x@) ==> out.writes()[k] == if k < cnt(x@.subrange(0, i as int)) { 1nat } else { 0nat },
            forall|k: int| 0 <= k < cnt(x@.subrange(0, i as int)) ==> out.data()[k] == kept(x@.subrange(0, i as int))[k],
// BEGIN SPEC
        decreases n - i,
    {
        proof {
// END SPEC
            lemma_step(x@, i as int);
            lemma_kept_len(x@.subrange(0, i as int));
            if keep(x[i as int]) {
                // WHY: the store's requires is pos[i] < cnt(x@); the lemma speaks of x[0..n).
                lemma_cnt_strict(x@, i as int, n as int);
                assert(x@.subrange(0, n as int) =~= x@);
            }
// BEGIN SPEC
        }
        if x[i] > 0 {
            out.store(pos[i] as usize, x[i]);
        }
        i = i + 1;
    }
    proof {
// END SPEC
        assert(x@.subrange(0, n as int) =~= x@);
        lemma_kept_len(x@);
// BEGIN SPEC
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. pos[i] is the first free slot: after threads 0 .. i-1 the filled slots are exactly
    0 .. cnt(x[0..i))-1, and they hold kept(x[0..i)). That is W3's invariant with
    cnt(x@.subrange(0, i as int)) for W3's cursor. The milestones: lemma_step is W1,
    lemma_kept_len is W2's induction (R3), lemma_cnt_mono is R4's, and lemma_cnt_strict is
    two calls. The kernel's proof blocks call the milestones.
H2. Invariant: i <= n, out.wf(), out.data().len() == cnt(x@), writes[k] == if k < cnt(x[0..i))
    { 1nat } else { 0nat } for k < cnt(x@), and data[k] == kept(x[0..i))[k] for
    k < cnt(x[0..i)). In the loop: lemma_step at i, lemma_kept_len at x[0..i), and, when
    keep(x[i]), lemma_cnt_strict from i to n plus x@.subrange(0, n as int) =~= x@. After the
    launch: the same =~= and lemma_kept_len(x@). lemma_cnt_strict: lemma_step(s, i) and
    lemma_cnt_mono(s, i + 1, j).
H3. lemma_step: reveal(Seq::filter); assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));
    lemma_kept_len: reveal(Seq::filter); if s.len() > 0 { lemma_kept_len(s.drop_last()); }
    lemma_cnt_mono: if i < j { lemma_cnt_mono(s, i, j - 1); lemma_step(s, j - 1); }
    lemma_cnt_strict: lemma_step(s, i); lemma_cnt_mono(s, i + 1, j);
    invariant
        i <= n,
        out.wf(),
        out.data().len() == cnt(x@),
        forall|k: int| 0 <= k < cnt(x@) ==> out.writes()[k] == if k < cnt(x@.subrange(0, i as int)) { 1nat } else { 0nat },
        forall|k: int| 0 <= k < cnt(x@.subrange(0, i as int)) ==> out.data()[k] == kept(x@.subrange(0, i as int))[k],
    proof block in the loop:
        lemma_step(x@, i as int);
        lemma_kept_len(x@.subrange(0, i as int));
        if keep(x[i as int]) {
            lemma_cnt_strict(x@, i as int, n as int);
            assert(x@.subrange(0, n as int) =~= x@);
        }
    proof block after the launch:
        assert(x@.subrange(0, n as int) =~= x@);
        lemma_kept_len(x@);
*/

// M238 | Store the mma accumulator fragment | 15-20 min | mma.m16n8k16 accumulator store (PTX and CUTLASS epilogue), frozen write-counting buffer, nested loop invariants in the gaps of a frozen kernel body, invariant through the inverse layout, lane-major order is not a prefix, values tied to the write counter, #![trigger] on a buffer read (the alternative form), Vec<Vec<i32>> indexing
// GOAL
//   Model: PTX ISA warp-level mma.sync, shape m16n8k16, and the store of its accumulator C/D
//   (16 rows x 8 columns, 128 elements) to global memory, as in a CUTLASS direct epilogue. The
//   warp has 32 lanes; register i (0 <= i < 4) of lane l (0 <= l < 32) holds tile element
//   (crow(l, i), ccol(l, i)), with crow(l, i) = l / 4 + 8 * (i / 2) and
//   ccol(l, i) = 2 * (l % 4) + i % 2 (the layout of E138). frag[l][i] is that register's value.
//   The tile is stored row-major: element (r, c) goes to out[r * 8 + c]. The store runs as a
//   sequential simulation, lane-major: lanes l = 0 .. 31 in order, and in each lane registers
//   i = 0 .. 3. Every store goes through the frozen module gmem (as in M230): out.data() is the
//   output, out.writes()[k] counts the stores to element k, both closed; out.wf() is open.
//   Prove that afterwards every element holds its register, out.data()[crow(l, i) * 8 +
//   ccol(l, i)] == frag[l][i], and was written exactly once, out.writes()[k] == 1 for k < 128.
//   (Exactly once is why the lanes may run in this order or in parallel with the same result:
//   no two lanes store to the same element.) The kernel body is frozen: add only the two
//   loops' invariants, in the two gaps after `while l < 32` and `while i < 4`, and any spec fns
//   of your own outside the frozen regions. The frozen body's stores must be the only ones, so
//   `store` may not appear outside the frozen regions.
// BANNED: store
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: PTX ISA, "Matrix Fragments for mma.m16n8k16", accumulator C/D: groupID = %laneid >> 2;
//   row = groupID for c0, c1 and groupID + 8 for c2, c3
pub open spec fn crow(lane: int, i: int) -> int {
    lane / 4 + 8 * (i / 2)
}

// MODELS: same table: threadID_in_group = %laneid % 4; col = threadID_in_group * 2 + (i & 0x1)
pub open spec fn ccol(lane: int, i: int) -> int {
    2 * (lane % 4) + i % 2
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

        // MODELS: CUTLASS direct epilogue, one global store per register: D[row * ldd + col] = c[i];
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

// The owner of output element k: row k / 8, column k % 8, then the inverse of the layout.
spec fn olane(k: int) -> int {
    (k / 8) % 8 * 4 + (k % 8) / 2
}

spec fn oreg(k: int) -> int {
    (k / 8) / 8 * 2 + (k % 8) % 2
}

// k's owner comes before (l, i) in lane-major order: k has been stored once lane l reaches i.
spec fn before(k: int, l: int, i: int) -> bool {
    olane(k) < l || (olane(k) == l && oreg(k) < i)
}

/* SKELETON · store_c_fragment
  The body is frozen. You write two invariant lists, one in each gap; start each with the
  keyword `invariant`. Spec fns of your own go outside the frozen regions (above this comment).
  Why M230's split does not work here: after (l, i) the stored elements are those whose owner
  pair comes earlier in lane-major order, and that set is not a prefix of 0 .. 127 (lane 0
  alone stores elements 0, 1, 64 and 65). So describe each element k by its owner.
  1. The owner of element k: its row is k / 8 and its column k % 8; read the layout backwards
     from there, as in E138. Two spec fns of k, the owner lane and the owner register.       R1
  2. A spec fn "k's owner comes before (l, i)": an earlier lane, or the same lane and an
     earlier register.                                                                    R2 W1
  3. Outer gap, after `while l < 32`:
       what the loops need, restated: frag's length, the length of every frag[j] (a forall
       with a trigger on frag[j]), out is well formed and has 128 elements                   R4
       the counter, for every k < 128: writes()[k] is 1 if k's owner comes before (l, 0)
       and 0 otherwise, as one `if` formula                                                  R2
       the values: wherever the counter is 1, data()[k] is frag at k's owner. This line
       does not mention (l, i), so it is the same in both loops, and its default trigger is
       fine. (Conditioning on "comes before" works too, but then the forall needs the
       trigger out.data()[k].)                                                             R3 W1
  4. Inner gap, after `while i < 4`: the same lines at (l, i), plus the outer guard l < 32
     (M230 R4).                                                                              W1
  5. No proof lines: with literal divisors the layout facts are automatic. At the inner exit
     i >= 4, and every owner register is below 4, so "before (l, i)" is "before (l + 1, 0)";
     after the outer loop every owner lane is below l.
  Checkpoints. Values conditioned on "comes before" without the trigger: "invariant not
  satisfied at end of loop body" on both values invariants, and "postcondition not satisfied"
  on the data ensures. M230's split at the current element crow(l, i) * 8 + ccol(l, i)
  instead of the counter formula, values line unchanged: "invariant not satisfied at end of
  loop body" on the inner done half and on the outer untouched half, and "postcondition not
  satisfied" on both foralls of the ensures. Without the inner counter: "invariant not satisfied at end of loop
  body" on the outer counter. Without the outer guard in the inner invariant: "possible
  arithmetic underflow/overflow" and "precondition not satisfied" on the store line. Without
  either frag length in the inner invariant: "precondition not satisfied" on the store line.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
// MODELS: CUTLASS direct epilogue on the PTX m16n8k16 C/D fragment: each lane writes its 4
//   accumulator registers, D[row * ldd + col] = c[i], here with ldd = 8
fn store_c_fragment(frag: &Vec<Vec<i32>>, out: &mut Buf)
    requires
        frag.len() == 32,
        forall|l: int| 0 <= l < 32 ==> (#[trigger] frag[l]).len() == 4,
        old(out).wf(),
        old(out).data().len() == 128,
        forall|k: int| 0 <= k < 128 ==> old(out).writes()[k] == 0,
    ensures
        final(out).wf(),
        final(out).data().len() == 128,
        forall|l: int, i: int| 0 <= l < 32 && 0 <= i < 4 ==> final(out).data()[crow(l, i) * 8 + ccol(l, i)] == frag[l][i],
        forall|k: int| 0 <= k < 128 ==> final(out).writes()[k] == 1,
{
    let mut l: usize = 0;
    while l < 32
// END SPEC
        invariant
            frag.len() == 32,
            forall|j: int| 0 <= j < 32 ==> (#[trigger] frag[j]).len() == 4,
            out.wf(),
            out.data().len() == 128,
            forall|k: int| 0 <= k < 128 ==> out.writes()[k] == if before(k, l as int, 0) { 1nat } else { 0nat },
            // WHY: the values need no "before": the counter already says which k were written
            forall|k: int| 0 <= k < 128 && out.writes()[k] == 1 ==> out.data()[k] == frag[olane(k)][oreg(k)],
// BEGIN SPEC
        decreases 32 - l,
    {
        let mut i: usize = 0;
        while i < 4
// END SPEC
            invariant
                l < 32,
                frag.len() == 32,
                forall|j: int| 0 <= j < 32 ==> (#[trigger] frag[j]).len() == 4,
                out.wf(),
                out.data().len() == 128,
                forall|k: int| 0 <= k < 128 ==> out.writes()[k] == if before(k, l as int, i as int) { 1nat } else { 0nat },
                forall|k: int| 0 <= k < 128 && out.writes()[k] == 1 ==> out.data()[k] == frag[olane(k)][oreg(k)],
// BEGIN SPEC
            decreases 4 - i,
        {
            let r = l / 4 + 8 * (i / 2);
            let c = 2 * (l % 4) + i % 2;
            out.store(r * 8 + c, frag[l][i]);
            i = i + 1;
        }
        l = l + 1;
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The stored set is not a prefix, so describe element k by the pair that stores it (R1) and
    split by "that pair comes before (l, i)" (R2), as W1 does for a tile painted column by
    column. Tie the values to the counter, as W1 does.
H2. Owner of k: row = k / 8, column = k % 8; lane = (row % 8) * 4 + column / 2, register =
    (row / 8) * 2 + column % 2 (E138's inverse). before(k, l, i): lane < l, or lane == l and
    register < i. Counter: writes()[k] == if before(k, l, i) { 1 } else { 0 }. Values:
    writes()[k] == 1 implies data()[k] == frag[lane(k)][register(k)]. Restate frag's shape
    (R4) and out's; the inner list adds l < 32.
H3. spec fn olane(k: int) -> int { (k / 8) % 8 * 4 + (k % 8) / 2 }
    spec fn oreg(k: int) -> int { (k / 8) / 8 * 2 + (k % 8) % 2 }
    spec fn before(k: int, l: int, i: int) -> bool { olane(k) < l || (olane(k) == l && oreg(k) < i) }
    outer: invariant
            frag.len() == 32, forall|j: int| 0 <= j < 32 ==> (#[trigger] frag[j]).len() == 4,
            out.wf(), out.data().len() == 128,
            forall|k: int| 0 <= k < 128 ==> out.writes()[k] == if before(k, l as int, 0) { 1nat } else { 0nat },
            forall|k: int| 0 <= k < 128 && out.writes()[k] == 1 ==> out.data()[k] == frag[olane(k)][oreg(k)],
    inner: invariant
            l < 32, then the same six lines, with i as int for 0 in the counter.
    The values line needs no explicit trigger. Only if you condition it on before(k, l, i)
    instead of the counter does it need #![trigger out.data()[k]] (R3).
*/

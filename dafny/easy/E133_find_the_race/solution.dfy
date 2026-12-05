// E133 | Find the race in a warp-synchronous tail | 2-3 min | lemma, set comprehension, set union, datatype, negated forall, witness, data race, warp, CUDA
// GOAL
//   Models the last-warp tail of the CUDA samples' shared-memory reduction (Harris, kernel 6,
//   warpReduce): `if (tid < 32) { ... sdata[tid] += sdata[tid + 8]; ... }`. It was written for
//   GPUs that ran a warp's 32 lanes in lockstep, so it has no __syncwarp; since Volta, lanes are
//   scheduled independently. CUDA subset: one warp of WARP = 32 lanes (threads), shared memory
//   only, and __syncwarp, which this code leaves out.
//   Race model (a GPUVerify subset): Access(tid, addr, write) is thread tid reading
//   (write == false) or writing (write == true) shared address addr. Two accesses Conflict when
//   they come from different threads, use the same address, and at least one writes. A phase is
//   the set of all accesses its threads make between two barriers; it is RaceFree when no two of
//   its accesses conflict. The topic's synchronous semantics (every thread reads the memory as it
//   was before the phase, and all writes land together) are valid only for a race-free phase.
//   TailStep8() is the phase of the line `sdata[tid] += sdata[tid + 8];`: lane t writes address
//   Wr(t) = t and reads Rd(t) = t + 8 (its read of its own address t is left out: a thread never
//   conflicts with itself). Prove Racy: TailStep8() is not RaceFree.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Racy
  1. On paper: a race is two accesses of the phase that Conflict. Lane t writes address t
     and lane u reads address u + 8, so pick a lane u, and the lane whose write hits the
     address u reads.                                                                     R2
  2. Assert that each of the two accesses is in TailStep8(), written the way the
     comprehension writes it, with Rd(..) or Wr(..) as the address.                    R1, W1
  3. Nothing else: with both accesses in the proof, RaceFree's forall is tried on that
     pair, Conflict holds there, and the postcondition follows.                          R2
  Checkpoints. The stub's empty body, or only one of the two asserts: "a postcondition
  could not be proved on this return path" on ensures !RaceFree(TailStep8()). An access
  written with a plain number as its address (Access(0, 8, false)): "assertion might not
  hold" on that assert. Two accesses that do not conflict (lane 0's write and lane 0's
  read): both asserts hold, and the postcondition error remains.
*/

// BEGIN SPEC
datatype Access = Access(tid: int, addr: int, write: bool)

predicate Conflict(a: Access, b: Access) {
  a.tid != b.tid && a.addr == b.addr && (a.write || b.write)
}

predicate RaceFree(ph: set<Access>) {
  forall a, b :: a in ph && b in ph ==> !Conflict(a, b)
}

const WARP := 32

// warpReduce, line `sdata[tid] += sdata[tid + 8];`: lane t writes sdata[Wr(t)], reads sdata[Rd(t)].
function Wr(t: int): int { t }
function Rd(t: int): int { t + 8 }

// The accesses of that line by lanes 0 .. WARP - 1, with no __syncwarp around it.
function TailStep8(): set<Access> {
  (set t | 0 <= t < WARP :: Access(t, Wr(t), true)) + (set t | 0 <= t < WARP :: Access(t, Rd(t), false))
}

lemma Racy()
  ensures !RaceFree(TailStep8())
// END SPEC
{
  assert Access(0, Rd(0), false) in TailStep8();   // lane 0 reads sdata[8]
  assert Access(8, Wr(8), true) in TailStep8();    // lane 8 writes sdata[8]
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. RaceFree says no two accesses of the phase conflict. To refute it, the verifier needs two
    that do, and it never searches the set for them: name them (R2).
H2. Lane u reads sdata[u + 8], and lane u + 8 writes that address. Assert that both accesses
    are in TailStep8(), in the comprehension's own form (R1, W1).
H3. assert Access(0, Rd(0), false) in TailStep8();   and lane 8's write, Access(8, Wr(8), true),
    the same way.
*/

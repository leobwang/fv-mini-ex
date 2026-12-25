// M224 | Bitonic compare-exchange partners via xor | 15-20 min | lemma, bit vectors, bv8, xor, as conversions, opaque/reveal, forall statement, witness, set comprehension, data races, CUDA, bitonic sort
// GOAL
//   One compare-exchange step of bitonic sort in its xor form, run by one block of
//   BLOCK = 128 threads on a shared array s. For a compare distance j (ValidJ: a power of
//   two from 1 to 64), thread t computes its partner `ixj = t ^ j` (^ is bitwise xor, so ixj
//   is t with the one bit that is set in j flipped: j = 2^k flips bit k) and, when ixj > t,
//   compare-exchanges s[t] and s[ixj], so it may write both cells. Dafny's ^ works on bit
//   vectors: bv8 is the type of 8-bit patterns, `t as bv8` turns an int in 0 .. 255 into
//   one and `x as int` turns one back. The model wraps the two conversions in the opaque
//   functions ToBv and ToInt (their bodies are known only after `reveal ToBv();` /
//   `reveal ToInt();`), so Partner(t, j) = ToInt(ToBv(t) ^ j), and an active thread t writes
//   Own(t) = t and Partner(t, j). An Access is (tid, addr, write): which thread, which index
//   of s, a write or a read. Two accesses Conflict when different threads touch the same
//   address and at least one writes; a phase (the set of all accesses between two barriers,
//   i.e. __syncthreads() calls, where every thread of the block waits until all have
//   arrived) is RaceFree when no two of its accesses conflict.
//   Prove (1) BitonicRaceFree: the step is race-free, and (2) BitonicCovers: every cell
//   0 .. BLOCK - 1 is Written by some active thread, so no element is skipped. Race freedom
//   is what lets a phase run synchronously (every thread reads the memory as it was before
//   the phase, and all writes land together).
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// The race model (a GPUVerify subset): one Access per shared-memory read or write of a phase.
const BLOCK: int := 128   // threads per block (blockDim.x)

datatype Access = Access(tid: int, addr: int, write: bool)

predicate Conflict(a: Access, b: Access) {
  a.tid != b.tid && a.addr == b.addr && (a.write || b.write)
}

ghost predicate RaceFree(ph: set<Access>) {
  forall a, b :: a in ph && b in ph ==> !Conflict(a, b)
}

// The compare distance of one step. Bitonic sort runs j = size/2, size/4, ..., 1 for each
// size = 2, 4, ..., BLOCK, so j is a power of two below BLOCK.
predicate ValidJ(j: bv8) { j in {1, 2, 4, 8, 16, 32, 64} }

// CUDA computes tid ^ j on unsigned machine words. The model moves between int (thread ids,
// addresses) and bv8 (where ^ works) only through these two opaque conversions.
opaque function ToBv(t: int): bv8
  requires 0 <= t < 256
{
  t as bv8
}

opaque function ToInt(x: bv8): int
{
  x as int
}

// The shared-memory xor variant of the widely copied bitonic_sort_step kernel (that kernel
// works on global memory with one launch per (j, k); this variant keeps the array in shared
// memory, one block, one thread per element of s, a barrier after each value of j):
//   unsigned int ixj = tid ^ j;              -> Partner(tid, j)
//   if (ixj > tid)                           -> active: Partner(t, j) > t
//     compare-exchange(s[tid], s[ixj]);      -> writes s[Own(t)] and s[Partner(t, j)]
//   __syncthreads();
function Own(t: int): int { t }

function Partner(t: int, j: bv8): int
  requires 0 <= t < BLOCK
{
  ToInt(ToBv(t) ^ j)
}

// The accesses of one phase. Compare-exchange reads both cells and may write both; the model
// counts both writes. That covers the reads too: a read can conflict only where the same
// thread's write to the same cell already does.
ghost function BitonicStep(j: bv8): set<Access>
{
  (set t | 0 <= t < BLOCK && Partner(t, j) > t :: Access(t, Own(t), true))
  + (set t | 0 <= t < BLOCK && Partner(t, j) > t :: Access(t, Partner(t, j), true))
}

// Some thread writes address a in the phase ph.
ghost predicate Written(ph: set<Access>, a: int) {
  exists t :: Access(t, a, true) in ph
}
// END SPEC

lemma IntToBv(t: int)
  requires 0 <= t < BLOCK
  ensures ToBv(t) < 128 && ToInt(ToBv(t)) == t
{
  reveal ToBv(), ToInt();
  assert t % 256 == t;
}

lemma BvToInt(x: bv8)
  requires x < 128
  ensures 0 <= ToInt(x) < BLOCK && ToBv(ToInt(x)) == x
{
  reveal ToBv(), ToInt();
}

lemma PartnerFacts(t: int, j: bv8)
  requires 0 <= t < BLOCK && ValidJ(j)
  ensures 0 <= Partner(t, j) < BLOCK
  ensures Partner(Partner(t, j), j) == t
  ensures Partner(t, j) != t
{
  // WHY: no reveal here. With ToBv and ToInt opaque the two calls make this pure rewriting;
  // revealing them instead makes the verifier mix int and bit-vector arithmetic, and it runs
  // out of resource.
  IntToBv(t);
  BvToInt(ToBv(t) ^ j);
}

/* SKELETON · BitonicRaceFree
  The proof rests on one fact about Partner: flipping the same bit twice gives t back,
  Partner(Partner(t, j), j) == t. Prove it as helper lemmas of your own (outside the spec
  regions, e.g. just above this SKELETON), with every reveal in a small helper of its own.
  1. Two crossing helpers, each proved by `reveal ToBv(), ToInt();` (the first one also
     takes R2's step, which makes it cheap):                                            R1, R2
       int to bv8 and back: for 0 <= t < BLOCK, ToBv(t) < 128 and ToInt(ToBv(t)) == t;
       bv8 to int and back: for x < 128, 0 <= ToInt(x) < BLOCK and ToBv(ToInt(x)) == x.
  2. PartnerFacts(t, j), for 0 <= t < BLOCK and ValidJ(j): 0 <= Partner(t, j) < BLOCK,
     Partner(Partner(t, j), j) == t, and Partner(t, j) != t. Body: the two crossing helpers,
     the second at ToBv(t) ^ j, and no reveal. The xor facts about bv8 values (staying
     below 128, flipping twice) come by themselves, and with the conversions opaque the
     rest is rewriting.                                                                  R3, R4
  3. In BitonicRaceFree: one forall statement over two accesses a, b of BitonicStep(j), whose
     ensures is that they do not conflict, as in W1. Its body: PartnerFacts for each of the two
     threads, a.tid and b.tid. Nothing else: from those the verifier derives that equal partner
     cells give equal threads, and that an active thread's own cell is no active thread's
     partner cell (t == Partner(u, j) would give Partner(t, j) == u < t).               R5, W1
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub), or a single call such as PartnerFacts(0, j) instead of the forall statement: one
  error, "a postcondition could not be proved on this return path" (related location: the
  forall in RaceFree). Step 3 without either of its two calls: "possible violation of
  postcondition of forall statement". Step 1 without the reveal: the same error on that helper's ensures;
  without ToBv(t) < 128: "a precondition for this call could not be proved" at the
  bv8-to-int call in PartnerFacts (ToBv(t) ^ j stays below 128 only if ToBv(t) does). Step 2
  with only `reveal ToBv(), ToInt();` as its body instead of the helper calls: "Verification
  out of resource" on PartnerFacts.
*/

// BEGIN SPEC
lemma BitonicRaceFree(j: bv8)
  requires ValidJ(j)
  ensures RaceFree(BitonicStep(j))
// END SPEC
{
  // WHY: over pairs of accesses, not over threads: with a forall over every thread the verifier
  // has to find the two threads of a pair by itself, and it does so only now and then.
  forall a, b | a in BitonicStep(j) && b in BitonicStep(j)
    ensures !Conflict(a, b)
  {
    PartnerFacts(a.tid, j);
    PartnerFacts(b.tid, j);
  }
}

/* SKELETON · BitonicCovers
  1. A forall statement over the a with 0 <= a < BLOCK, whose ensures is
     Written(BitonicStep(j), a).                                                         R5, R6
  2. In its body: PartnerFacts(a, j), then a case split on Partner(a, j) > a. Written is an
     exists, so each case names the access that writes a, by asserting it is in the step: R6
       Partner(a, j) > a: thread a is active and writes a as its own cell;
       otherwise: thread p = Partner(a, j) is active (its partner is a, and a > p) and
       writes a as its partner cell, the access Access(p, Partner(p, j), true).
  Checkpoints (on a copy, as above). The empty body (the stub): "a postcondition could not
  be proved on this return path" (related location: the ensures). The forall statement with
  an empty body, or with either case's assert missing: "possible violation of postcondition
  of forall statement" (related location: the exists in Written). PartnerFacts without
  Partner(t, j) != t: "assertion might not hold" on the second case's assert.
*/

// BEGIN SPEC
lemma BitonicCovers(j: bv8)
  requires ValidJ(j)
  ensures forall a :: 0 <= a < BLOCK ==> Written(BitonicStep(j), a)
// END SPEC
{
  forall a | 0 <= a < BLOCK ensures Written(BitonicStep(j), a) {
    PartnerFacts(a, j);
    if Partner(a, j) > a {
      assert Access(a, Own(a), true) in BitonicStep(j);
    } else {
      var p := Partner(a, j);
      assert Access(p, Partner(p, j), true) in BitonicStep(j);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything rests on "Partner is its own inverse". Prove it once, as a helper built from
    two small conversion lemmas (R1, R2), and compose them without revealing (R3, R4).
H2. BitonicRaceFree: one forall statement over two accesses of the step, with the helper called
    at both threads (R5, W1); the cases follow by themselves. BitonicCovers: a forall statement over the cells, a case
    split on Partner(a, j) > a, and one membership assert per case (R6).
H3. The composition and the pairs, if the crossing helpers are IntToBv(t) and BvToInt(x):
      IntToBv(t); BvToInt(ToBv(t) ^ j);              // the whole body of PartnerFacts
      forall a, b | a in BitonicStep(j) && b in BitonicStep(j) ensures !Conflict(a, b)
      { PartnerFacts(a.tid, j); PartnerFacts(b.tid, j); }   // the whole body of BitonicRaceFree
    and the second case of BitonicCovers:
      var p := Partner(a, j); assert Access(p, Partner(p, j), true) in BitonicStep(j);
*/

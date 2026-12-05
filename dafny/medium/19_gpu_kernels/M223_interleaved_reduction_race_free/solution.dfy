// M223 | Interleaved-addressing reduction step is race-free | 12-18 min | lemma, set comprehension, forall statement, opaque/reveal, nonlinear arithmetic, data races, CUDA reduction
// GOAL
//   One barrier phase of Harris's CUDA reduction kernel #2, which Harris calls "interleaved
//   addressing": thread t works on element 2*s*t, so the active threads touch every 2s-th
//   element of the array and the element s past it. A block of BLOCK = 128 threads shares an
//   array sdata, and for a stride s >= 1 thread t (0 <= t < BLOCK) runs
//   `sdata[2*s*t] += sdata[2*s*t + s];`. Harris guards it with `if (2*s*t < blockDim.x)`; the
//   model tightens the guard to "the read 2*s*t + s is in bounds", which is the same guard for
//   the power-of-two strides s < BLOCK that the kernel runs. In addresses, thread t
//   writes Base(s, t) = 2*s*t and reads Base(s, t) and Other(s, t) = 2*s*t + s. An Access is
//   (tid, addr, write): which thread, which sdata index, a write or a read. Two accesses
//   Conflict when different threads touch the same address and at least one writes; a phase
//   (the set of all accesses between two barriers) is RaceFree when no two of its accesses
//   conflict. Prove the step is race-free for EVERY stride s >= 1, not only powers of two. A
//   race-free phase is what lets later problems run it synchronously (every thread reads the
//   memory before the phase, and all writes land together). Base and Other are opaque: their
//   bodies are known only after `reveal Base();` / `reveal Other();`.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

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

// Harris, "Optimizing Parallel Reduction in CUDA", kernel #2 (interleaved addressing):
//   int index = 2 * s * tid;                      -> Base(s, tid)
//   if (index < blockDim.x)                       -> tightened below to Other(s, tid) < BLOCK
//     sdata[index] += sdata[index + s];           -> reads Base and Other, writes Base
// For power-of-two s < BLOCK the two guards agree. For some other s they differ, and Harris's
// guard reads past sdata (s = 3: thread 21 reads sdata[129]).
opaque function Base(s: int, t: int): int { 2 * s * t }
opaque function Other(s: int, t: int): int { 2 * s * t + s }

// The accesses of one phase (between two __syncthreads): thread t is active when its read
// Other(s, t) is inside the block's sdata.
ghost function InterleavedStep(s: int): set<Access>
  requires s >= 1
{
  (set t | 0 <= t < BLOCK && Other(s, t) < BLOCK :: Access(t, Base(s, t), true))
  + (set t | 0 <= t < BLOCK && Other(s, t) < BLOCK :: Access(t, Base(s, t), false))
  + (set t | 0 <= t < BLOCK && Other(s, t) < BLOCK :: Access(t, Other(s, t), false))
}
// END SPEC

lemma BaseInjective(s: int, t: int, u: int)
  requires s >= 1 && Base(s, t) == Base(s, u)
  ensures t == u
{
  reveal Base();
}

lemma BaseNotOther(s: int, t: int, u: int)
  requires s >= 1
  ensures Base(s, t) != Other(s, u)
{
  reveal Base(), Other();
  // WHY: s * t is nonlinear, and without this factored form the verifier runs out of resource.
  // The difference is s times an odd number, so it is never 0.
  assert Other(s, u) - Base(s, t) == s * (2 * (u - t) + 1);
}

/* SKELETON · InterleavedRaceFree
  The verifier splits the three comprehension parts and the pairs of accesses by itself (R4).
  What it lacks are two facts about the opaque addresses. Prove each as a helper lemma of your
  own (outside the spec regions), then put it into the context for every pair of threads.
  1. Writes vs writes, and a write vs a read of a Base address: two different threads never
     share a Base address. Helper: Base(s, t) == Base(s, u) ==> t == u, after revealing Base. R1
  2. A write vs a read of an Other address: no Base address is an Other address, for any two
     threads (the same thread included). Helper: Base(s, t) != Other(s, u), after revealing
     both and one factoring step: Other(s, u) - Base(s, t) is s times an odd number.      R1, R2
  3. In InterleavedRaceFree: lift each helper to all pairs (t, u) with a forall statement, as
     in W1. Nothing else is needed: with both facts known, every pair of accesses checks. R3, W1
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub), or step 3 with either forall statement missing: one error, "a postcondition could
  not be proved on this return path" (related location: the forall in RaceFree). Step 1 without
  the reveal: the same error on your helper's `ensures t == u`. Step 2 without the factoring
  step: "Verification out of resource" on your helper; without the reveal: "assertion might not
  hold" on the factoring assert. Only `reveal Base(), Other();` in InterleavedRaceFree instead
  of steps 1-3: "Verification out of resource".
*/

// BEGIN SPEC
lemma InterleavedRaceFree(s: int)
  requires s >= 1
  ensures RaceFree(InterleavedStep(s))
// END SPEC
{
  forall t, u | Base(s, t) == Base(s, u) ensures t == u { BaseInjective(s, t, u); }
  forall t, u ensures Base(s, t) != Other(s, u) { BaseNotOther(s, t, u); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every conflict is two different threads at one address, and one of the two accesses is a
    write to a Base address. So two facts suffice: different threads have different Base
    addresses, and no Base address is an Other address (R1, R2).
H2. Prove the two facts as helper lemmas: reveal Base (and Other) first, and give the second a
    factoring assert (R2). Then lift both to all pairs with forall statements in
    InterleavedRaceFree (R3, as in W1).
H3. The factoring step of the second helper, after `reveal Base(), Other();`:
      assert Other(s, u) - Base(s, t) == s * (2 * (u - t) + 1);
    and its lift in InterleavedRaceFree, if the helper is BaseNotOther(s, t, u):
      forall t, u ensures Base(s, t) != Other(s, u) { BaseNotOther(s, t, u); }
*/

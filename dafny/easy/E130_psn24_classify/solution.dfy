// E130 | 24-bit PSN classification | 2-3 min | datatype result, if-then-else function body, Euclidean % on a difference, hex literals, given lemmas as checks, InfiniBand RC, 24-bit PSN wrap-around
// GOAL
//   InfiniBand RC transport, responder side; only the PSN check is modeled. Every request packet
//   carries a 24-bit PSN (packet sequence number): the true count t: int (t >= 0) travels as
//   t % PSN_MOD, PSN_MOD = 2^24, so wire PSNs are the ints in [0, PSN_MOD), with 0 after
//   PSN_MOD - 1. The responder keeps the ePSN (expected PSN) e. Write the body of Classify24(p, e)
//   for a wire PSN p: Expected when p == e; Duplicate when p is one of the PSN_HALF = 2^23 PSNs
//   just before e (e - 1 back to e - PSN_HALF, going backwards past 0); Ahead otherwise (a gap:
//   the responder answers with a NAK sequence error). ClassifyInt compares true counts. The given
//   lemmas, with bodies frozen, are the checks: Agrees says Classify24 on wire PSNs equals
//   ClassifyInt on the true counts whenever t lies at most PSN_HALF before e and less than
//   PSN_HALF after it, and Tests checks two packets across the wrap.
//
// GUIDE
//   Entries R1–R2 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Classify24
  1. The body is one expression, if … then … else if … else …, with a Kind in every branch.
     First the case p == e.                                                                    R1
  2. Otherwise measure, around the circle of PSN_MOD values, the distance from p forward to
     e: a % PSN_MOD on a difference, as in W1. It lies in 1 .. PSN_MOD - 1 here, also when the
     PSNs wrapped past 0.                                                                  R2, W1
  3. Compare that distance with PSN_HALF. A distance of exactly PSN_HALF is the far end of the
     half space before e: decide which side of your comparison it falls on.                    W1
  Checkpoints. The stub body Expected: two errors "a postcondition could not be proved on this
  return path", related locations the ensures of Agrees and the first ensures of Tests.
  Comparing p and e directly (p < e is a Duplicate): the same two errors (0xFF_FFFF lies just
  before 0, not after it). A distance of exactly PSN_HALF classified as Ahead: one such error,
  on Agrees. No p == e case (distance 0 counted as a Duplicate): one such error, on Agrees.
*/

// BEGIN SPEC
// InfiniBand RC, 24-bit PSNs.
const PSN_MOD: int := 0x100_0000    // 2^24: how many PSN values there are
const PSN_HALF: int := 0x80_0000    // 2^23 = PSN_MOD / 2

datatype Kind = Expected | Duplicate | Ahead

// The same classification on true (unwrapped) counts, where no wrap-around happens.
ghost function ClassifyInt(t: int, e: int): Kind
{
  if t == e then Expected else if t < e then Duplicate else Ahead
}

function Classify24(p: int, e: int): Kind
  requires 0 <= p < PSN_MOD && 0 <= e < PSN_MOD
// END SPEC
{
  if p == e then Expected
  // WHY: <=, not <: Agrees's window includes t - e == -PSN_HALF, a distance of exactly PSN_HALF
  else if (e - p) % PSN_MOD <= PSN_HALF then Duplicate
  else Ahead
}

// BEGIN SPEC
// Given checks. Their bodies are frozen: the body of Classify24 must make them verify.
lemma Agrees(t: int, e: int)
  requires 0 <= t && 0 <= e
  requires -PSN_HALF <= t - e < PSN_HALF
  ensures Classify24(t % PSN_MOD, e % PSN_MOD) == ClassifyInt(t, e)
{
}

lemma Tests()
  ensures Classify24(0xFF_FFFF, 0) == Duplicate
  ensures Classify24(0, 0xFF_FFFF) == Ahead
{
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at W1: Steer is the same kind of function on a compass. There the clockwise distance
    from h to g, (g - h) % FULL, decides; here the distance from p forward to e decides
    (R2: % on a difference never goes negative and ignores the wrap).
H2. Expected when p == e. Otherwise d = (e - p) % PSN_MOD is how far p lies before e; a
    Duplicate is 1 <= d <= PSN_HALF, Ahead the rest. The window of Agrees includes
    t - e == -PSN_HALF, so the tie d == PSN_HALF is a Duplicate: <=, not <.
H3. if p == e then Expected else if (e - p) % PSN_MOD <= PSN_HALF then Duplicate else Ahead
*/

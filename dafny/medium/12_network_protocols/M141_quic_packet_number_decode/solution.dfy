// M141 | QUIC packet-number decoding | 8-12 min | method, int %, constant modulus, closest-candidate postcondition, edge cases, wrap-around, RFC 9000 packet numbers
// GOAL
//   QUIC (RFC 9000) numbers packets from 0 upward (in each packet-number space), always below
//   LIMIT = 2^62, but a header carries only the low bits: here one byte, truncated = pn % W, with
//   the window W = 2^8 = 256 and HALF = W / 2 = 128. largest is the largest packet number received
//   so far (-1 if none), and expected = largest + 1. Implement Decode (RFC 9000 Appendix A.3):
//   return a packet number pn (0 <= pn < LIMIT) with pn % W == truncated that is closest to
//   expected (ties: either is right); Abs is the absolute value. The given lemma Recovers says why
//   this is right: if the true number is less than HALF from expected, it is the closest one.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// RFC 9000 Appendix A.3, with a 1-byte packet number field (pn_nbits = 8).
const W: int := 0x100                        // 2^8: the window, how many values one byte carries
const HALF: int := 0x80                      // W / 2
const LIMIT: int := 0x4000_0000_0000_0000    // 2^62: every packet number is below it

function Abs(x: int): int { if x < 0 then -x else x }

// Given: a true number x less than HALF from expected is the closest candidate with its low byte.
lemma Recovers(largest: int, x: int, pn: int)
  requires 0 <= x < LIMIT && Abs(x - (largest + 1)) < HALF
  requires pn % W == x % W && Abs(pn - (largest + 1)) <= Abs(x - (largest + 1))
  ensures pn == x
{
}
// END SPEC

/* SKELETON · Decode
  1. expected := largest + 1, the number the receiver expects next (0 when nothing has
     arrived yet).
  2. A first candidate in expected's own window of W numbers: the multiple of W at or below
     expected (clear the low byte, as R1 does with K), plus truncated. Its low byte is right,
     but it can lie up to W - 1 away from expected, below or above.                           R1
  3. The closest candidate is this one or its neighbour one window (W) up or down. Decide when
     a neighbour is closer by comparing the candidate's distance from expected with HALF, as R2
     decides when to round up. Both directions are needed.                                    R2
  4. A move must keep pn inside [0, LIMIT). Near either edge the neighbour is not a packet
     number, and then the candidate itself is the closest one. Each move needs its own edge
     condition.                                                                          R3, W1
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): five errors, four "a postcondition could not be proved on this return path"
  (related locations: the `0 <=` and the `<` of 0 <= pn < LIMIT, pn % W == truncated, and the
  forall) and "out-parameter 'pn', which is subject to definite-assignment rules, might be
  uninitialized at this return point". Steps 1–2 only (pn is the first candidate): one
  postcondition error, related location the forall. Steps 1–4 with only one of the two moves:
  the same error. Step 4 without the edge condition on the move up: one postcondition error,
  related location the `<` of 0 <= pn < LIMIT; without the one on the move down: the same
  error at the `0 <=`.
*/

// BEGIN SPEC
method Decode(largest: int, truncated: int) returns (pn: int)
  requires -1 <= largest < LIMIT - 1
  requires 0 <= truncated < W
  ensures 0 <= pn < LIMIT
  ensures pn % W == truncated
  ensures forall q :: 0 <= q < LIMIT && q % W == truncated ==> Abs(pn - (largest + 1)) <= Abs(q - (largest + 1))
// END SPEC
{
  var expected := largest + 1;
  // WHY: int has no bit masks; with W a literal, the verifier knows x - x % W is the multiple of W
  // at or below x (R1).
  var candidate := expected - expected % W + truncated;
  // WHY: each move has its own edge condition: candidate + W must stay below LIMIT, and
  // candidate - W must stay at least 0 (a missing one breaks 0 <= pn < LIMIT).
  if candidate <= expected - HALF && candidate < LIMIT - W {
    pn := candidate + W;
  } else if candidate > expected + HALF && candidate >= W {
    pn := candidate - W;
  } else {
    pn := candidate;
  }
  // WHY: only an edge can leave pn more than HALF from expected. Saying so keeps the search for the
  // last ensures short; without it the proof may run out of resource on another solver seed.
  assert pn > expected + HALF ==> pn < W;
  assert pn < expected - HALF ==> pn >= LIMIT - W;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. pn is the first candidate (expected's window, low byte truncated) or its neighbour one
    window above or below, whichever is closest (R2), as long as it stays in [0, LIMIT) (R3).
H2. candidate := expected - expected % W + truncated (R1). Move up by W when the candidate is
    HALF or more below expected, down by W when it is more than HALF above; take a move only
    if its result is still below LIMIT, or still at least 0.
H3. The move up, edge condition included:
      if candidate <= expected - HALF && candidate < LIMIT - W { pn := candidate + W; }
    The move down mirrors it (more than HALF above, with its own edge condition); on every other
    path pn is the candidate.
*/

// E122 | Tick-grid rounding | 1-3 min | const, Euclidean / and %, if statement, predicate, tick grid, trading systems
// GOAL
//   Prices are ints in the smallest price unit, and may be negative (spreads, and some futures,
//   trade below zero). An exchange accepts only prices on its tick grid: the multiples of the
//   tick size TICK (here 5). OnGrid(p) says p is on the grid. Round a client's limit price p onto
//   the grid PASSIVELY, so that rounding never makes the order more aggressive: RoundBuy (a bid,
//   the most the buyer will pay) returns the grid price r at or below p, and RoundSell (an ask,
//   the least the seller will take) the grid price r at or above p. Each pair of ensures pins r
//   to exactly one value.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have a SKELETON each: the order in which those entries are used.

// BEGIN SPEC
const TICK: int := 5
predicate OnGrid(p: int) { p % TICK == 0 }
// END SPEC

/* SKELETON · RoundBuy
  1. p % TICK is how far p sits above the grid price just below it: 0 <= p % TICK < TICK,
     also for a negative p (Dafny's % is Euclidean).                                       R1
  2. One assignment: r is p minus that distance. No case split on the sign of p and no
     assert: the verifier proves both ensures from R1's facts and OnGrid's body.       R1, R2
  Checkpoints. The empty body: four errors. Three are "a postcondition could not be proved on
  this return path", related locations OnGrid(r), r <= p and p < r + TICK; the fourth is
  "out-parameter 'r' … might be uninitialized". Rounding toward zero, as C's % does
  (if p < 0 { r := -((-p) - (-p) % TICK); } else { … }): one error "a postcondition could not
  be proved on this return path", related location the r <= p half of r <= p < r + TICK
  (p = -7 gives -5, a bid above the client's limit).
*/

// BEGIN SPEC
method RoundBuy(p: int) returns (r: int)
  ensures OnGrid(r)
  ensures r <= p < r + TICK
// END SPEC
{
  r := p - p % TICK;    // WHY: % is Euclidean, so this rounds down for a negative p too
}

/* SKELETON · RoundSell
  1. Start from the grid price at or below p, as in RoundBuy.                              R1
  2. Only when p is off the grid (p % TICK != 0), move up one tick. An on-grid p is its own
     answer: no other grid price r has r - TICK < p <= r.                                  R3
  Checkpoints. Adding TICK without the test: one error "a postcondition could not be proved
  on this return path", related location the r - TICK < p half of r - TICK < p <= r (p = 10
  gives 15). Testing p % TICK == 0 instead of != 0: two such errors, one for each half of
  r - TICK < p <= r.
*/

// BEGIN SPEC
method RoundSell(p: int) returns (r: int)
  ensures OnGrid(r)
  ensures r - TICK < p <= r
// END SPEC
{
  r := p - p % TICK;
  if p % TICK != 0 {
    r := r + TICK;      // WHY: only an off-grid ask moves; an on-grid one is already the answer
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both answers are grid prices next to p. The distance from p down to the grid is p % TICK,
    and R1 says it lies in 0 .. TICK - 1 even for a negative p.
H2. RoundBuy: subtract that distance, with no split on the sign of p. RoundSell: the same start,
    then one tick more only when p is off the grid, an if statement as in R3 and W1.
H3. RoundBuy: r := p - p % TICK;
    RoundSell: r := p - p % TICK; if p % TICK != 0 { r := r + TICK; }
*/

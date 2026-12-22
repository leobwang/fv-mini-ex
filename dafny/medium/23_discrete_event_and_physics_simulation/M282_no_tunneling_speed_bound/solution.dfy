// M282 | No tunneling: a speed bound below the wall thickness | 10-15 min | induction on a sequence, case split, existential postcondition, your own helper lemma, exists witness by a sequence literal, collision detection
// GOAL
//   A physics engine moves an object once per frame (one step of the simulation) and looks at its
//   position only then. Positions are integers on a line; the samples are the sequence xs, one
//   position per frame. A wall fills the positions lo..hi, both ends included, so it is
//   hi - lo + 1 positions thick. The engine notices a collision when some sample lies in the wall;
//   standing on lo or on hi counts. An object tunnels if its samples start before the wall, end
//   behind it and are never in it. SpeedOK(xs, vmax) says that consecutive samples differ by at
//   most vmax, in either direction.
//   Detect: if vmax is at most the thickness, an object that starts before the wall and ends
//   behind it is seen in the wall in some frame.
//   ClampSafe: the engine enforces the bound itself. The player asks for one velocity per frame,
//   the sequence vs (positions per frame, any integers); Clamp(v, vmax) cuts a velocity to the
//   range -vmax..vmax, and Path(x, vs, vmax) is the list of samples from the start x, one more
//   than there are velocities. If vmax is at least 0 and at most the thickness, then whatever the
//   requests, an object that starts before the wall and ends behind it is seen in the wall in some
//   frame.
//   Tight: one more position per frame than the thickness is too fast, for every wall. Exhibit
//   samples that tunnel.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// Consecutive samples differ by at most vmax.
ghost predicate SpeedOK(xs: seq<int>, vmax: int)
{
  forall i :: 0 <= i < |xs| - 1 ==> -vmax <= xs[i + 1] - xs[i] <= vmax
}

// The velocity v, cut to the range -vmax..vmax.
function Clamp(v: int, vmax: int): int
{
  if v > vmax then vmax else if v < -vmax then -vmax else v
}

// The samples of an object that starts at x and is asked to move by vs[0], vs[1], ...
function Path(x: int, vs: seq<int>, vmax: int): seq<int>
  ensures |Path(x, vs, vmax)| == |vs| + 1
  decreases |vs|
{
  if vs == [] then [x] else [x] + Path(x + Clamp(vs[0], vmax), vs[1..], vmax)
}
// END SPEC

/* SKELETON · Detect
  1. The speed bound speaks about neighbours, the claim about the two ends. Bridge the gap by
     induction: look at the second sample xs[1]. It exists, because xs[0] and the last sample
     lie on different sides of the wall.                                                       R2
  2. Ask where xs[1] can be. One place is behind the wall; the speed bound excludes it, with
     nothing to write. Two places remain, so split on them with an if.                         R3
  3. In one of the two cases the frame you are looking for is 1. The if has mentioned xs[1], so
     the verifier has its witness: nothing to write.                                           R1
  4. In the other case call Detect on the samples without the first one. The call gives a frame
     of the shorter sequence; that this is also a frame of xs, one place later, needs nothing
     written.                                                                              R2, R3
  Checkpoints. Each of these gives one error. The empty body (the stub), and the if without the
  call inside it: "a postcondition could not be proved on this return path"; Dafny's automatic
  induction does not make this call for you. The call without the if: "a precondition for this
  call could not be proved", related location xs[0] < lo. The if with <= lo for < lo: the same
  precondition error, because a sample on lo is already in the wall.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Detect(xs: seq<int>, vmax: int, lo: int, hi: int)
  requires lo <= hi && vmax <= hi - lo + 1
  requires |xs| >= 1 && SpeedOK(xs, vmax)
  requires xs[0] < lo && xs[|xs| - 1] > hi
  ensures exists i :: 0 <= i < |xs| && lo <= xs[i] <= hi
// END SPEC
{
  // xs[1] <= hi: a step from before the wall is at most the thickness long.
  if xs[1] < lo {
    Detect(xs[1..], vmax, lo, hi);
  }
}

/* SKELETON · ClampSafe
  1. No new induction about walls: the samples Path(x, vs, vmax) are a sequence like any other,
     and Detect speaks about every sequence. Call it there.                                    W1
  2. One precondition of that call is not known, because it is a fact about every frame of a
     recursive function. State it as a lemma of your own, outside the spec regions (after
     ClampSafe's body, say). Which hypothesis on vmax does it need?                        R4, W1
  3. Its body: induction along vs. The next call starts from another x, so the lemma needs its
     own decreases clause.                                                                     R4
  4. In ClampSafe, call your lemma first, then Detect.                                         W1
  Checkpoints. The empty body (the stub), and your lemma called without Detect: one error, "a
  postcondition could not be proved on this return path". Detect without your lemma: "a
  precondition for this call could not be proved", twice, related location SpeedOK (once for
  each of its two inequalities). In your lemma, no decreases clause: two errors at the recursive
  call, "cannot prove termination; try supplying a decreases clause" and "decreases expression
  at index 0 must be bounded below by 0". No hypothesis on vmax: the postcondition error, twice.
  Without the recursive call it still verifies: Dafny's automatic induction makes that call for
  you, as long as the decreases clause is there.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma ClampSafe(x: int, vs: seq<int>, vmax: int, lo: int, hi: int)
  requires lo <= hi && 0 <= vmax <= hi - lo + 1
  requires x < lo && Path(x, vs, vmax)[|vs|] > hi
  ensures exists i :: 0 <= i <= |vs| && lo <= Path(x, vs, vmax)[i] <= hi
// END SPEC
{
  PathOK(x, vs, vmax);
  Detect(Path(x, vs, vmax), vmax, lo, hi);
}

// The clamped path respects the speed bound.
lemma PathOK(x: int, vs: seq<int>, vmax: int)
  requires 0 <= vmax
  ensures SpeedOK(Path(x, vs, vmax), vmax)
  decreases |vs|   // WHY: the default measure puts x first, and x changes
{
  if vs != [] {
    PathOK(x + Clamp(vs[0], vmax), vs[1..], vmax);
  }
}

/* SKELETON · Tight
  1. Look for the shortest samples that jump over the wall at speed hi - lo + 2: how many
     frames do they need, and how close to the wall must they be?                              R5
  2. Name them as a sequence literal, var xs := [ … ];. The entries may use lo and hi. The
     verifier checks every condition of the exists on it: nothing more to write.               R5
  Checkpoints. The empty body (the stub), a literal whose first entry is on lo, and one that takes
  off too far from the wall for its speed: one error each, "a postcondition could not be proved
  on this return path". The message does not say which condition fails: assert them one by one
  on your literal.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Tight(lo: int, hi: int)
  requires lo <= hi
  ensures exists xs: seq<int> ::
    |xs| >= 1 && SpeedOK(xs, hi - lo + 2) && xs[0] < lo && xs[|xs| - 1] > hi
    && forall i :: 0 <= i < |xs| ==> !(lo <= xs[i] <= hi)
// END SPEC
{
  var xs := [lo - 1, hi + 1];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Detect: from xs[0] < lo, how far can xs[1] be? Draw the wall and one step of length vmax (R2,
    R3). ClampSafe: which requires of Detect does the verifier not know about Path(x, vs, vmax)?
    Call Detect there and read the related location (W1). Tight: two frames are enough (R5).
H2. Detect: xs[1] <= hi, so either xs[1] is still before the wall, and Detect(xs[1..], …) applies,
    or it is in the wall. ClampSafe: prove by induction on |vs| that a clamped path satisfies
    SpeedOK (R4), then apply Detect to the path. Tight: the last position before the wall and the
    first one behind it.
H3. Detect: the call is Detect(xs[1..], vmax, lo, hi); under an if that says xs[1] has not
    reached the wall. No else.
    ClampSafe: lemma PathOK(x: int, vs: seq<int>, vmax: int)
      requires 0 <= vmax  ensures SpeedOK(Path(x, vs, vmax), vmax)  decreases |vs|
    whose recursive call has the arguments of Path's own recursive call.
    Tight: a literal of two entries, one step outside the wall on each side.
*/

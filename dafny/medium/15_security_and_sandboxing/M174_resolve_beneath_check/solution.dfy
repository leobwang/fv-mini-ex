// M174 | RESOLVE_BENEATH checker | 10-15 min | front-recursive spec, snoc induction lemma, prefix invariant, early return, sandboxing
// GOAL
//   Linux openat2(dirfd, path, &how, sizeof(how)) with RESOLVE_BENEATH set in how.resolve opens
//   path relative to dirfd (an open file descriptor of the start directory), and fails with the
//   error EXDEV if resolving path would climb above that directory at any point. Model: only
//   that rule (no symlinks, no absolute paths), on a path already parsed into Segs by M172's
//   Classify: Dot (stay), Up (".."), Name(n) (enter the child n; n is a real name, never "",
//   "." or "..", which Classify makes Dot or Up, and never contains '/'). D(s) is one Seg's
//   change in depth: Name +1, Up -1, Dot 0. Depth(p) is the total change of the path p, defined
//   from the FRONT: D(p[0]) + Depth(p[1..]). Beneath(p) says every prefix p[..k], k = 0 … |p|,
//   has Depth >= 0: no prefix ever goes above the start directory (so [Up, Name("a")] is
//   refused even though it ends at depth 0). Write CheckBeneath: in ONE pass over p with a
//   running depth, return ok exactly when Beneath(p) holds (a checker that refuses everything,
//   or accepts everything, fails one direction of <==>). D, Depth and Beneath are ghost: specs,
//   invariants, asserts and lemmas may use them, code may not, so the code looks at p[i] itself.
//   You will need a helper lemma of your own, outside the spec.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CheckBeneath
  1. First, outside the spec: a helper lemma that says how Depth changes when ONE Seg is added
     at the END of a path. Depth peels off the FIRST Seg, so the verifier cannot see this alone.
     Prove it by induction on the path: the R1 step to unfold, then the lemma on the shorter
     path.                                                                                    R1, R2
  2. A running depth d, starting at 0, and one loop: for i := 0 to |p|.                       W1
  3. Two invariants:
       the running depth is the depth of the part already read                            R3, W1
       every prefix read so far, the empty one included, stays at or above the start          W1
  4. In the body, in this order: the two R3 steps that relate the next prefix to the one
     before it (helper lemma included; W1's take-of-take assert is not enough, since Depth
     peels off the front); update d with one case per constructor of Seg (a `match` followed
     by more statements needs braces around its cases); then, if d is now below 0, return
     false at once. Test d after updating it: the prefix that may fail is the one that
     includes p[i].                                                                    R3, R4
  5. After the loop the second invariant at i = |p| is Beneath(p) as written: set ok := true.  R4
  Checkpoints, each a step deleted from the solution. The empty body: "a postcondition could not
  be proved on this return path" (related location: the ensures), and "out-parameter 'ok' …
  might be uninitialized". ok := true alone: that postcondition error. In the helper lemma,
  without the R1 step or without the recursive call: the postcondition error at its
  `if |q| > 0 {`, related location the lemma's ensures. Without the helper lemma call, without
  the assert before it, or with W1's take-of-take assert in their place: "this invariant could
  not be proved to be maintained by the loop" on the running-depth invariant, and the
  postcondition error at the `return false`. Without the prefix invariant: the postcondition
  error at the method body's opening `{`. Testing d before updating it, or a `match` without
  braces (the test becomes part of its last case): "this invariant could not be proved to be
  maintained by the loop" on the prefix invariant. M172's done + remaining form for d (no
  lemma): the same error on the prefix invariant, and the postcondition error at the
  `return false`.
*/

// BEGIN SPEC
datatype Seg = Dot | Up | Name(n: string)

ghost function D(s: Seg): int
{
  match s
  case Dot => 0
  case Up => -1
  case Name(_) => 1
}

ghost function Depth(p: seq<Seg>): int
  decreases |p|
{
  if |p| == 0 then 0 else D(p[0]) + Depth(p[1..])
}

ghost predicate Beneath(p: seq<Seg>)
{
  forall k :: 0 <= k <= |p| ==> Depth(p[..k]) >= 0
}

method CheckBeneath(p: seq<Seg>) returns (ok: bool)
  ensures ok <==> Beneath(p)
// END SPEC
{
  var d := 0;
  for i := 0 to |p|
    invariant d == Depth(p[..i])
    invariant forall k :: 0 <= k <= i ==> Depth(p[..k]) >= 0
  {
    assert p[..i + 1] == p[..i] + [p[i]];
    DepthSnoc(p[..i], p[i]);  // WHY: Depth peels off the FIRST Seg; this links p[..i + 1] to p[..i]
    match p[i] {
      case Dot =>
      case Up => d := d - 1;
      case Name(_) => d := d + 1;
    }
    if d < 0 { return false; }
  }
  ok := true;
}

lemma {:induction false} DepthSnoc(q: seq<Seg>, s: Seg)
  ensures Depth(q + [s]) == Depth(q) + D(s)
  decreases |q|
{
  if |q| > 0 {
    assert (q + [s])[1..] == q[1..] + [s];
    DepthSnoc(q[1..], s);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Depth does the FIRST Seg first, so "d is the depth of p[..i]" cannot be kept by the loop
    until you have a lemma about one Seg added at the END: write it first, like R2_snoc (R1, R2).
H2. Two invariants: d is the depth of the part read (R3), and every prefix so far is >= 0 (W1).
    In the body: R3's two steps, then d by cases, then return false if d < 0 (R4). The exercise
    is W1 with Depth in place of Sum: R3's steps replace W1's take-of-take assert.
H3. lemma {:induction false} DepthSnoc(q: seq<Seg>, s: Seg)
      ensures Depth(q + [s]) == Depth(q) + D(s)  decreases |q|
    { if |q| > 0 { assert (q + [s])[1..] == q[1..] + [s]; DepthSnoc(q[1..], s); } }
    invariant d == Depth(p[..i])   invariant forall k :: 0 <= k <= i ==> Depth(p[..k]) >= 0
    (body: assert p[..i + 1] == p[..i] + [p[i]]; DepthSnoc(p[..i], p[i]); then match p[i] { … })
*/

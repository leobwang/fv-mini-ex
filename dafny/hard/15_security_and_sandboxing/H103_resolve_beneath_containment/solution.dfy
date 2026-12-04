// H103 | RESOLVE_BENEATH paths cannot escape | 30-60 min | generalized induction, slack term, forall statement, seq equality assert, quantifier instantiation, existential witness, seq prefix, path resolution, sandboxing
// GOAL
//   Why Linux openat2(dirfd, path, RESOLVE_BENEATH) keeps a path inside dirfd. Paths use the
//   topic's model (M172-M174): a directory is the list of names from the real root ([] is the
//   root itself); a Seg is Dot (stay), Up ("..": go to the parent; at [] it stays at [], as
//   POSIX "/.." is "/") or Name(n) (enter the child n). Step(cur, s) does one Seg s from
//   directory cur, and Resolve(cur, p) does the Segs of p from cur, front to back: plain
//   resolution. JailStep(root, cur, s) is Step(cur, s) except that Up at root stays at root, and
//   Jail(root, cur, p) does the Segs of p with JailStep (a chroot jail, M173). D(s) is one Seg's
//   change in depth (Name +1, Up -1, Dot 0), Depth(p) is the total change, defined from the FRONT
//   (D(p[0]) + Depth(p[1..])), and Beneath(p) says every prefix p[..k], k = 0 … |p|, has
//   Depth >= 0: no prefix climbs above the start (M174's checker). On sequences, u <= v says u
//   is a prefix of v. Prove BeneathContained: a path that Beneath accepts, resolved from any
//   directory root, never meets the jail's clamp (plain resolution equals Jail from root), stays
//   under root after every prefix (the kernel checks each component, not only the last), ends
//   under root, and ends exactly Depth(p) names below root. Then prove ContainedNotBeneath: the
//   converse fails, even for a nonempty root; some path ends under root but is not Beneath (it
//   climbs out and comes back, which RESOLVE_BENEATH refuses). Model: no file tree, no symlinks
//   (H104 adds them), no absolute paths. Everything is ghost: you write proofs only, and may
//   add helper lemmas outside the spec. The milestones below are optional; Gen carries
//   {:induction false}, so its call on p[1..] is the only induction hypothesis.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

/* SKELETON · BeneathContained
  1. Do not induct on BeneathContained itself. It starts at root, and one Seg later the walk
     is at some directory cur below root; worse, the tail p[1..] need not be Beneath on its
     own ([Name("a"), Up] is, [Up] is not). Prove a general lemma for a start cur under root
     (the milestone Gen). Its hypothesis adds a slack, how many levels cur sits below root, to
     every prefix depth; its conclusions are BeneathContained's four, from cur.           W1
  2. TailPrefixes moves that hypothesis one Seg along: the tail's prefixes, with the slack
     after p[0]. Prove it with a forall statement over k. In its body, one sequence-equality
     assert says that the prefix of p of length k + 1, with its first Seg dropped, is the
     prefix of p[1..] of length k, so that Depth unfolds once on it.                  R2, R3
  3. Gen by induction on p (decreases |p|): for a nonempty p, in this order: call
     TailPrefixes with Gen's slack; then instantiate Gen's hypothesis at k = 1 with an assert
     that mentions the prefix p[..1] (its role: the first Seg does not climb above root, so an
     Up is never clamped and the next start is still under root); then call Gen on p[1..]
     from the directory after one Seg. That proves the first three conclusions.       R1, W1
  4. The every-prefix conclusion is the part W1 does not have. Prove it AFTER the recursive
     call, whose own every-prefix conclusion (from the next directory, over the prefixes of
     p[1..]) is what you use. A forall statement over the nonempty prefixes of p (the empty
     one leaves the walk at cur, which the verifier already knows is under root). In its body
     Resolve unfolds once by itself, from the next directory, on the prefix with its first Seg
     dropped; one sequence-equality assert in the style of R2 says that this is a prefix of
     p[1..], and so puts the term in at which the call's conclusion is used (R1).  R1, R2, R3
  5. BeneathContained: call Gen with the start root itself (slack 0).                       W1
  Checkpoints, each a step deleted from the solution (the counts are the editor's; ./check
  prints only the last lines of the output). The empty BeneathContained body: four errors "a
  postcondition could not be proved on this return path", related locations all three
  ensures. Recursing on BeneathContained directly (on p[1..] from the next directory): three
  of those errors, plus "cannot prove termination; try supplying a decreases clause" and "a
  precondition for this call could not be proved", related location inside Beneath. In Gen
  without the TailPrefixes call: the precondition error at the recursive call, related
  location the slack requires. Without the k = 1 assert: the precondition error root <= cur
  at the recursive call and the postcondition error at Gen's if, related location the length
  in its second ensures; with the assert after the recursive call, only that precondition
  error. Asserting the first Seg's slack + D(p[0]) >= 0 directly instead: "assertion might not
  hold". Without the recursive call: three postcondition errors at Gen's if and "possible
  violation of postcondition of forall statement". A Gen that requires Beneath(p) instead of
  a slack: the precondition error at its recursive call, related location inside Beneath.
  Without the step-4 forall statement: the postcondition error at Gen's if, related location
  the every-prefix ensures. That forall statement before the recursive call, or with an empty
  body block: "possible violation of postcondition of forall statement". Its range with the
  empty prefix included: "lower bound out of range" and "upper bound below lower bound or
  above length of sequence" at the assert, which also "might not hold". In TailPrefixes
  without the sequence-equality assert: "possible violation of postcondition of forall
  statement".
*/

// BEGIN SPEC
datatype Seg = Dot | Up | Name(n: string)

ghost function Step(cur: seq<string>, s: Seg): seq<string>
{
  match s
  case Dot => cur
  case Up => if |cur| == 0 then [] else cur[..|cur| - 1]
  case Name(n) => cur + [n]
}

ghost function Resolve(cur: seq<string>, p: seq<Seg>): seq<string>
  decreases |p|
{
  if |p| == 0 then cur else Resolve(Step(cur, p[0]), p[1..])
}

ghost function JailStep(root: seq<string>, cur: seq<string>, s: Seg): seq<string>
{
  if s.Up? && cur == root then cur else Step(cur, s)
}

ghost function Jail(root: seq<string>, cur: seq<string>, p: seq<Seg>): seq<string>
  decreases |p|
{
  if |p| == 0 then cur else Jail(root, JailStep(root, cur, p[0]), p[1..])
}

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

lemma BeneathContained(root: seq<string>, p: seq<Seg>)
  requires Beneath(p)
  ensures Resolve(root, p) == Jail(root, root, p)
  ensures root <= Resolve(root, p) && |Resolve(root, p)| == |root| + Depth(p)
  ensures forall k :: 0 <= k <= |p| ==> root <= Resolve(root, p[..k])
// END SPEC
{
  Gen(root, root, p);
}

// MILESTONE (optional: change or delete)
// The hypothesis of Gen, moved one Seg along: if every prefix of p, plus a slack, has depth
// >= 0, then every prefix of the tail p[1..] does too, plus the slack after p[0]. A forall
// statement over k; in its body one sequence-equality assert about the prefix of length k + 1.
lemma TailPrefixes(p: seq<Seg>, slack: int)
  requires |p| > 0
  requires forall k :: 0 <= k <= |p| ==> slack + Depth(p[..k]) >= 0
  ensures forall k :: 0 <= k <= |p| - 1 ==> slack + D(p[0]) + Depth(p[1..][..k]) >= 0
{
  forall k | 0 <= k <= |p| - 1
    ensures slack + D(p[0]) + Depth(p[1..][..k]) >= 0
  {
    assert p[..k + 1][1..] == p[1..][..k];
  }
}

// MILESTONE (optional: change or delete)
// BeneathContained from any start cur under root, with the slack |cur| - |root| (how many
// levels cur sits below root) added to every prefix depth. Induction on p: TailPrefixes, the
// hypothesis at k = 1, the call on p[1..] from Step(cur, p[0]), then a forall statement for
// the every-prefix conclusion. At cur == root the slack is 0 and the hypothesis is Beneath(p).
lemma {:induction false} Gen(root: seq<string>, cur: seq<string>, p: seq<Seg>)
  requires root <= cur
  requires forall k :: 0 <= k <= |p| ==> |cur| - |root| + Depth(p[..k]) >= 0
  ensures Resolve(cur, p) == Jail(root, cur, p)
  ensures root <= Resolve(cur, p) && |Resolve(cur, p)| == |cur| + Depth(p)
  ensures forall k :: 0 <= k <= |p| ==> root <= Resolve(cur, p[..k])
  decreases |p|
{
  if |p| > 0 {
    TailPrefixes(p, |cur| - |root|);
    // WHY: a forall hypothesis is used only at terms in the proof; mentioning p[..1] gives the
    // first Seg's bound, so an Up is never clamped and Step(cur, p[0]) is still under root
    assert |cur| - |root| + Depth(p[..1]) >= 0;
    Gen(root, Step(cur, p[0]), p[1..]);
    forall k | 0 < k <= |p|
      ensures root <= Resolve(cur, p[..k])
    {
      assert p[..k][1..] == p[1..][..k - 1];
    }
  }
}

/* SKELETON · ContainedNotBeneath
  1. Pick the witness: a nonempty root, and a path that first climbs out of root and then
     comes back into it (M174's GOAL names one such path). Name both with var.               R4
  2. The verifier never invents a witness, and it does not work out Resolve or Depth on it far
     enough by itself. Two asserts, both needed: where Resolve takes the witness from root, and
     the Depth of the shortest prefix that goes below 0.                                    R4
  Checkpoints. The empty body, or either of the two asserts alone: "a postcondition could not
  be proved on this return path", related location the ensures. Asserting !Beneath(p) instead
  of the prefix's Depth: "assertion might not hold". A path that climbs out and stays out
  (one Up from a one-name root), or the root []: the postcondition error again.
*/

// BEGIN SPEC
lemma ContainedNotBeneath()
  ensures exists root: seq<string>, p: seq<Seg> :: |root| > 0 && root <= Resolve(root, p) && !Beneath(p)
// END SPEC
{
  var root, p := ["a"], [Up, Name("a")];
  assert Resolve(root, p) == ["a"];
  assert Depth(p[..1]) == -1;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Beneath(p) is about depths measured from root, and it is not inherited by p[1..]. Prove
    the claim from every start cur under root, with a slack |cur| - |root| added to every
    prefix depth (W1 is this on integers); BeneathContained is that lemma at cur == root.
    W1 has no every-prefix conclusion: that one comes from the recursive call's own.
H2. Moving the hypothesis to the tail is a forall statement (R3) whose body unfolds Depth on
    the prefix of length k + 1 after a sequence-equality assert (R2). The first Seg's own bound
    comes from the hypothesis at k = 1, which the verifier uses only if you mention p[..1]
    (R1). The every-prefix conclusion is a second forall statement, over 0 < k, whose body
    relates p[..k] with its first Seg dropped to the prefix of p[1..] of length k - 1 (R2
    again). The witness needs two asserts (R4).
H3. TailPrefixes body:  forall k | 0 <= k <= |p| - 1
                          ensures slack + D(p[0]) + Depth(p[1..][..k]) >= 0
                        { assert p[..k + 1][1..] == p[1..][..k]; }
    Gen body, for |p| > 0:  TailPrefixes(p, |cur| - |root|);
                            assert |cur| - |root| + Depth(p[..1]) >= 0;
                            Gen(root, Step(cur, p[0]), p[1..]);
                            forall k | 0 < k <= |p|
                              ensures root <= Resolve(cur, p[..k])
                            { assert p[..k][1..] == p[1..][..k - 1]; }
    Witness: root ["a"], p [Up, Name("a")]; assert Resolve(root, p) == ["a"]; and
    assert Depth(p[..1]) == -1;
*/

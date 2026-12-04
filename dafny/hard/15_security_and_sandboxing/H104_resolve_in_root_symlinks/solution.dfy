// H104 | RESOLVE_IN_ROOT with symlinks | 30-50 min | lexicographic decreases, fuel-bounded recursive spec, done + remaining invariant, early return, generalized induction, fuel monotonicity, map lookup, seq prefix, path resolution, symlinks, sandboxing [R51]
// GOAL
//   Linux openat2(dirfd, path, RESOLVE_IN_ROOT) resolves path as if dirfd were "/": ".." at
//   that root stays there, and an absolute symlink restarts at that root instead of the real
//   "/". Paths use the topic's model (M172, M173): a directory is the list of names from the
//   real root; a Seg is Dot (stay), Up ("..") or Name(n) (enter the child n). Step(cur, s) does
//   one Seg from directory cur (Up at [] stays at []); JailStep(root, cur, s) is Step(cur, s)
//   except that Up at root stays at root; Jail(root, cur, p) does the Segs of p with JailStep
//   (M173's chroot). The file tree fs maps full paths to Nodes: Dir, File, or Link(target,
//   absolute), a symlink whose target is already parsed into Segs. InRoot(fs, root, cur,
//   pending, fuel) resolves the Segs pending from cur to Ok(path) or ELOOP: Dot and Up by
//   JailStep; a Name(n) with cur + [n] a Link costs one fuel (ELOOP when none is left) and
//   continues with the link's target IN FRONT of the rest, from root if the link is absolute,
//   else from cur (the link's own directory); any other Name is entered (Dir, File or absent
//   alike). MAXSYMLINKS = 40, as in Linux. On sequences, s <= t says s is a prefix of t. Write
//   ResolveInRoot: a loop over a work list that returns exactly InRoot from root with
//   MAXSYMLINKS, and whose Ok path lies under root. Prove InRootContained (every Ok result of
//   InRoot from root lies under root, for any fuel), FuelMono (more fuel never changes a
//   successful result) and NoLinksIsJail (with no links in fs, InRoot is the chroot jail).
//   Model: no mount points, no magic links, no ".." races, no ENOENT or ENOTDIR. Step,
//   JailStep, Jail, InRoot and NoLinks are ghost: the code tests fs and the Segs itself.
//   FuelMono carries {:induction false} (Dafny would find that induction by itself), so its own
//   recursive calls are its only induction hypotheses; its decreases may go between its spec
//   region and its body. You may add helper lemmas outside the spec. Two shortcuts pass the
//   checker but skip the exercise, so do not take them: a lemma without {:induction false}
//   (Dafny's automatic induction closes the milestones, and a helper copy of FuelMono, once
//   their decreases is written) and a compiled copy of InRoot (a non-ghost function or a
//   recursive method) in place of the loop.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and lemmas below have SKELETONs: the order in which those entries are used.

/* SKELETON · ResolveInRoot
  1. State: the current directory cur := root, a work list pending := p and the budget
     fuel := MAXSYMLINKS; one loop, while |pending| > 0. A link hop makes pending LONGER, so
     the loop needs the measure that InRoot itself uses.                                      R1
  2. Two invariants:
       finishing from here gives the answer: InRoot from (cur, pending, fuel) is the result
       for the whole input (M172's done + remaining, with the budget as one more piece of
       state)                                                                                 R2
       the current directory never leaves the root (it gives the second ensures, and it is
       one way to keep the Up slice in range)
  3. Body, one case per constructor of pending[0] (a match statement with braces, as in
     M174), each doing what InRoot does: Dot is dropped; Up is dropped and, unless cur is
     root, cur goes to its parent; Name(n) with cur + [n] in fs and a Link: with no fuel left
     return ELOOP at once, else restart cur at root if the link is absolute, put the link's
     target IN FRONT of the rest, and spend one fuel; any other Name is entered and dropped.  R2
  4. After the loop nothing is pending: r := Ok(cur).
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related locations both ensures, and "out-parameter 'r' … might be uninitialized". Without
  the decreases: "cannot prove termination; try supplying a decreases clause for the loop",
  at the while. With the target put AFTER the rest, or without the restart at root: "this
  invariant could not be proved to be maintained by the loop", on the done + remaining
  invariant. Without the root invariant: the postcondition error on the second ensures, at
  the method's opening brace, and "upper bound below lower bound or above length of
  sequence" at the Up slice. Going to the parent at root too (testing only |cur| > 0): the
  "maintained" error on both invariants. The loop with no invariants: the postcondition
  error on the second ensures at the opening brace, the slice error, and the postcondition
  error on the first ensures at `return ELOOP`.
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

ghost function JailStep(root: seq<string>, cur: seq<string>, s: Seg): seq<string>
{
  if s.Up? && cur == root then cur else Step(cur, s)
}

ghost function Jail(root: seq<string>, cur: seq<string>, p: seq<Seg>): seq<string>
  decreases |p|
{
  if |p| == 0 then cur else Jail(root, JailStep(root, cur, p[0]), p[1..])
}

datatype Node = Dir | File | Link(target: seq<Seg>, absolute: bool)

datatype Res = Ok(path: seq<string>) | ELOOP

const MAXSYMLINKS: nat := 40

ghost function InRoot(fs: map<seq<string>, Node>, root: seq<string>, cur: seq<string>,
                      pending: seq<Seg>, fuel: nat): Res
  decreases fuel, |pending|
{
  if |pending| == 0 then Ok(cur)
  else if pending[0].Name? && cur + [pending[0].n] in fs && fs[cur + [pending[0].n]].Link? then
    var l := fs[cur + [pending[0].n]];
    if fuel == 0 then ELOOP
    else InRoot(fs, root, if l.absolute then root else cur, l.target + pending[1..], fuel - 1)
  else InRoot(fs, root, JailStep(root, cur, pending[0]), pending[1..], fuel)
}

method ResolveInRoot(fs: map<seq<string>, Node>, root: seq<string>, p: seq<Seg>) returns (r: Res)
  ensures r == InRoot(fs, root, root, p, MAXSYMLINKS)
  ensures r.Ok? ==> root <= r.path
// END SPEC
{
  var cur := root;
  var pending := p;
  var fuel := MAXSYMLINKS;
  while |pending| > 0
    invariant InRoot(fs, root, cur, pending, fuel) == InRoot(fs, root, root, p, MAXSYMLINKS)
    invariant root <= cur
    // WHY: a link hop makes pending longer; only the pair (fuel, |pending|) goes down every pass
    decreases fuel, |pending|
  {
    match pending[0] {
      case Dot =>
        pending := pending[1..];
      case Up =>
        if cur != root {
          cur := cur[..|cur| - 1];
        }
        pending := pending[1..];
      case Name(n) =>
        var q := cur + [n];
        if q in fs && fs[q].Link? {
          if fuel == 0 {
            return ELOOP;
          }
          var l := fs[q];
          if l.absolute {
            cur := root;
          }
          pending := l.target + pending[1..];
          fuel := fuel - 1;
        } else {
          cur := q;
          pending := pending[1..];
        }
    }
  }
  r := Ok(cur);
}

/* SKELETON · InRootContained
  1. Do not induct on InRootContained itself: it starts AT root, and one Seg later (or after a
     relative link) the walk is at a directory below root, so a call on the rest speaks about
     the wrong start. Prove the milestone Contained first: the same claim from ANY cur under
     root (its requires is the invariant the walk keeps).                                     R4
  2. Contained by induction. It recurses where InRoot does, so it needs InRoot's own measure
     as its decreases (write it under the ensures).                                           R3
  3. Its body has one branch per case of InRoot, with InRoot's own tests: nothing for an
     empty path; for a Name that is a link, only when fuel is left, call Contained on the
     directory the link restarts at and the target in front of the rest, with one fuel less;
     otherwise call it on JailStep's directory and the rest. Each call's requires (the new
     directory is under root) is proved by the verifier itself.                               R3
  4. InRootContained: call Contained with the start root itself.                              R4
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location the ensures. In Contained without the decreases: "cannot prove
  termination; try supplying a decreases clause", at both calls. Without the link call: the
  postcondition error at `if fuel > 0`; without the other call, at its `else`. Without
  Contained's requires: the postcondition error at its outer if (from a cur above root the
  claim is false).
*/

// BEGIN SPEC
lemma InRootContained(fs: map<seq<string>, Node>, root: seq<string>, p: seq<Seg>, fuel: nat)
  ensures InRoot(fs, root, root, p, fuel).Ok? ==> root <= InRoot(fs, root, root, p, fuel).path
// END SPEC
{
  Contained(fs, root, root, p, fuel);
}

// MILESTONE (optional: change or delete)
// InRootContained from any start cur under root. Induction with InRoot's case split; it
// carries {:induction false} so that your calls are its only induction hypotheses.
lemma {:induction false} Contained(fs: map<seq<string>, Node>, root: seq<string>,
                                   cur: seq<string>, p: seq<Seg>, fuel: nat)
  requires root <= cur
  ensures InRoot(fs, root, cur, p, fuel).Ok? ==> root <= InRoot(fs, root, cur, p, fuel).path
  decreases fuel, |p|
{
  if |p| > 0 {
    if p[0].Name? && cur + [p[0].n] in fs && fs[cur + [p[0].n]].Link? {
      var l := fs[cur + [p[0].n]];
      if fuel > 0 {
        Contained(fs, root, if l.absolute then root else cur, l.target + p[1..], fuel - 1);
      }
    } else {
      Contained(fs, root, JailStep(root, cur, p[0]), p[1..], fuel);
    }
  }
}

/* SKELETON · FuelMono
  1. Induction with InRoot's measure on the SMALLER budget f, written under the END SPEC line
     (before the body).                                                                       R3
  2. One branch per case of InRoot, as in Contained. At a link the f-run is Ok, so it did not
     stop with ELOOP: f > 0, and so g > 0. Both budgets pay for the same hop, so the call has
     both one lower. Elsewhere the call has the same two budgets.                             R5
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location the ensures. Without the decreases: "cannot prove termination; try
  supplying a decreases clause", at both calls. With g instead of g - 1 in the link call, or
  without the link call: the postcondition error at the link test; without the other call,
  at its `else`.
*/

// BEGIN SPEC
lemma {:induction false} FuelMono(fs: map<seq<string>, Node>, root: seq<string>,
                                  cur: seq<string>, p: seq<Seg>, f: nat, g: nat)
  requires f <= g && InRoot(fs, root, cur, p, f).Ok?
  ensures InRoot(fs, root, cur, p, g) == InRoot(fs, root, cur, p, f)
// END SPEC
  decreases f, |p|
{
  if |p| > 0 {
    if p[0].Name? && cur + [p[0].n] in fs && fs[cur + [p[0].n]].Link? {
      var l := fs[cur + [p[0].n]];
      // WHY: both budgets pay for this hop; the hypothesis compares the two runs one hop later
      FuelMono(fs, root, if l.absolute then root else cur, l.target + p[1..], f - 1, g - 1);
    } else {
      FuelMono(fs, root, JailStep(root, cur, p[0]), p[1..], f, g);
    }
  }
}

/* SKELETON · NoLinksIsJail
  This is W1. NoLinks(fs) says no node of fs is a Link, so InRoot never takes its link case
  and never spends fuel.
  1. As in InRootContained, first the milestone NoLinksFrom: the same claim from ANY cur,
     where the jail too starts at cur.                                                        W1
  2. NoLinksFrom by induction on p alone (the fuel never changes): for a nonempty p, one call
     on JailStep's directory and the rest. NoLinks is used at the looked-up path by itself.   W1
  3. NoLinksIsJail: call NoLinksFrom with the start root.                                     W1
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location the ensures. In NoLinksFrom without the call: that error at its if.
  NoLinksFrom without its decreases: "cannot prove termination; try supplying a decreases
  clause", at the call.
*/

// BEGIN SPEC
ghost predicate NoLinks(fs: map<seq<string>, Node>)
{
  forall q :: q in fs ==> !fs[q].Link?
}

lemma NoLinksIsJail(fs: map<seq<string>, Node>, root: seq<string>, p: seq<Seg>, fuel: nat)
  requires NoLinks(fs)
  ensures InRoot(fs, root, root, p, fuel) == Ok(Jail(root, root, p))
// END SPEC
{
  NoLinksFrom(fs, root, root, p, fuel);
}

// MILESTONE (optional: change or delete)
// NoLinksIsJail from any start cur (the jail starting at cur too).
lemma {:induction false} NoLinksFrom(fs: map<seq<string>, Node>, root: seq<string>,
                                     cur: seq<string>, p: seq<Seg>, fuel: nat)
  requires NoLinks(fs)
  ensures InRoot(fs, root, cur, p, fuel) == Ok(Jail(root, cur, p))
  decreases |p|
{
  if |p| > 0 {
    NoLinksFrom(fs, root, JailStep(root, cur, p[0]), p[1..], fuel);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every part follows InRoot's own shape. The loop does one InRoot step per pass (R2), with
    InRoot's measure (R1). Each lemma has one branch per case of InRoot and calls itself where
    InRoot continues (R3). The two lemmas fixed at root need a general start first (R4, W1).
H2. Loop: decreases fuel, |pending|, the done + remaining invariant (R2) and root <= cur. In
    the link case the target goes in front of the rest. Contained (a milestone) by induction
    with InRoot's measure, NoLinksFrom (the other) by induction on p alone (decreases |p|),
    each then called at cur = root (R3, R4, W1).
    FuelMono: at a link both budgets drop by one (R5).
H3. invariant InRoot(fs, root, cur, pending, fuel) == InRoot(fs, root, root, p, MAXSYMLINKS)
    invariant root <= cur      decreases fuel, |pending|
    link case: if fuel == 0 { return ELOOP; }  if l.absolute { cur := root; }
               pending := l.target + pending[1..]; fuel := fuel - 1;
    FuelMono at a link: FuelMono(fs, root, if l.absolute then root else cur,
                                 l.target + p[1..], f - 1, g - 1);
*/

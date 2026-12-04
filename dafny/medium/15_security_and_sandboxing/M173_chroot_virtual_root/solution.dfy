// M173 | A chroot jail is a virtual root | 12-18 min | generalized induction, lemma call as induction hypothesis, seq equality assert, seq prefix, path resolution, sandboxing [R50]
// GOAL
//   chroot(2) makes a directory root act as "/" for a sandboxed process. Paths use the topic's
//   model (M172): a directory is the list of names from the real root ([] is the root itself);
//   a Seg is Dot (stay), Up (go to the parent; at [] it stays at [], as POSIX "/.." is "/") or
//   Name(n) (enter the child n). Step(cur, s) does one Seg from directory cur, and
//   Resolve(cur, p) does the Segs of p from cur, front to back. Inside the jail, Up at root
//   stays at root: JailStep(root, cur, s) is Step(cur, s) except there, and Jail(root, cur, p)
//   does the Segs of p from cur with JailStep. On sequences, s <= t says s is a prefix of t.
//   Prove ChrootIsVirtualRoot: resolving p in the jail gives root followed by what p resolves
//   to from an empty namespace ([]), so the result always lies under root and a ".." can never
//   leave the jail. Names are not looked up (no file tree, no symlinks; H104 adds links). All
//   four functions are ghost; you write proofs only, and may add helper lemmas outside the spec.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · ChrootIsVirtualRoot
  1. Do not induct on the frozen lemma itself: it starts the jail AT root, and one Seg later
     the jail is somewhere below root, so a call on p[1..] speaks about the wrong start.
     Write a helper lemma outside the spec (after END SPEC, or before BEGIN SPEC; not
     between Jail and the frozen lemma) for a jail started at ANY directory below root,
     written as root followed by an arbitrary path c. Its role: the jail from there behaves
     like ordinary resolution from c, mounted under root.                                R2, W1
  2. Prove the helper by induction on p (decreases |p|): for a nonempty p, call it on p[1..],
     with c replaced by the virtual directory after one Seg. Mark it {:induction false} so
     that this call is the only induction hypothesis, as in R1.                          R1, W1
  3. Before that call, one sequence-equality assert: a single step commutes with mounting
     under root (the same claim as the helper, for one Seg instead of p). One assert about
     p[0] covers all three constructors, including Up at the jail root (c empty).        R3
  4. In ChrootIsVirtualRoot: call the helper with the empty start, then tell the verifier
     that root + [] is root. The prefix conjunct then needs nothing more.                R4
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location the == of the ensures. Recursing on the frozen lemma directly
  (ChrootIsVirtualRoot(root, p[1..]) under if |p| > 0): the same error. In the helper,
  without the step 3 assert, or with only the Up case's slice equation asserted (under
  if |c| > 0, where its slices exist; unguarded, that assert also fails with "upper bound
  below lower bound or above length of sequence"), or calling it with c unchanged instead
  of the directory after one Seg, or without the call: that error at the helper's if,
  related location the helper's ensures. Steps 1-3 and the helper call, without the step 4
  assert: that error on ChrootIsVirtualRoot again.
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

lemma ChrootIsVirtualRoot(root: seq<string>, p: seq<Seg>)
  ensures Jail(root, root, p) == root + Resolve([], p) && root <= Jail(root, root, p)
// END SPEC
{
  MountedJail(root, [], p);
  assert root + [] == root;
}

lemma {:induction false} MountedJail(root: seq<string>, c: seq<string>, p: seq<Seg>)
  ensures Jail(root, root + c, p) == root + Resolve(c, p)
  decreases |p|
{
  if |p| > 0 {
    // WHY: the two sides are different terms to the verifier until an assert of their equality
    // makes it compare them element by element; this covers Dot, Name and Up (at root: c == [])
    assert JailStep(root, root + c, p[0]) == root + Step(c, p[0]);
    MountedJail(root, Step(c, p[0]), p[1..]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. After one Seg the jail is no longer at root, so ChrootIsVirtualRoot cannot call itself
    usefully (R2). Prove a stronger helper first: the jail started at root + c, for every c
    (W1 does this on integers).
H2. The helper: from root + c the jail ends at root followed by what p resolves to from c.
    Induction on p with an explicit call on p[1..] and the next c (R1). Before the call, the
    one-step fact as a single sequence-equality assert (R3). The frozen lemma is the helper
    at c = [] plus R4's assert.
H3. lemma {:induction false} MountedJail(root: seq<string>, c: seq<string>, p: seq<Seg>)
      ensures Jail(root, root + c, p) == root + Resolve(c, p)  decreases |p|
    key line, for |p| > 0: assert JailStep(root, root + c, p[0]) == root + Step(c, p[0]);
    (then R1's call on p[1..], and in the frozen lemma the helper at c = [] and R4's assert)
*/

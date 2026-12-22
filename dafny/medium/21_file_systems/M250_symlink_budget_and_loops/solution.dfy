// M250 | Symlinks: ELOOP is a budget, not a cycle detector | 10-15 min | induction on fuel, step-2 induction, seq identity assert, recursive predicate, lemma instantiation, error datatype, symlinks, file systems
// GOAL
//   A file system is an inode table fs: FS, a map from inode numbers (Ino, a nat) to inodes. An
//   inode is a directory Dir(entries), whose entries map names (Name, a string) to inode numbers,
//   a regular file File(size), or a symbolic link Symlink(target), whose target is an absolute
//   path: a sequence of names, resolved from ROOT = 0, the root directory. Resolve(fs, cur, p,
//   fuel) resolves the path p from directory cur one name at a time and gives Found(i) (p names
//   inode i), ENOENT (a name is missing), ENOTDIR (a name is looked up in a non-directory) or
//   ELOOP: these four make up the result type Res. Reaching a symlink replaces it by its target
//   followed by the rest of p, restarts at ROOT and costs one unit of fuel; reaching one with no
//   fuel left gives ELOOP. Linux starts with fuel MAXSYMLINKS = 40 and keeps no record of the
//   links it has visited, so ELOOP means "the budget ran out", not "there is a cycle". Prove both
//   halves of that. Loop is a file system whose root holds the links /a -> /b and /b -> /a:
//   resolving /a gives ELOOP at every fuel (LoopIsELOOP). IsChain(fs, ns, f) says the names ns
//   form a chain /ns[0] -> /ns[1] -> ... whose last name is an entry for the file f, so resolving
//   /ns[0] takes |ns| - 1 expansions: it gives Found(f) exactly when the fuel covers them, and
//   ELOOP otherwise (ChainBudget). Chain is a file system whose root holds /a -> /b -> /c -> /f,
//   with /f the file 4: an acyclic chain that still gives ELOOP below fuel 3, and resolves with
//   MAXSYMLINKS (ChainNeedsBudget). The two inductive lemmas carry {:induction false}: Dafny's
//   automatic induction is off, so the induction hypothesis is known only through a recursive
//   call you write.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Ino = nat
type Name = string
const ROOT: Ino := 0
const MAXSYMLINKS: nat := 40

datatype Inode = Dir(entries: map<Name, Ino>) | File(size: nat) | Symlink(target: seq<Name>)
type FS = map<Ino, Inode>
datatype Res = Found(ino: Ino) | ENOENT | ENOTDIR | ELOOP

ghost function Resolve(fs: FS, cur: Ino, p: seq<Name>, fuel: nat): Res
  decreases fuel, |p|
{
  if |p| == 0 then Found(cur)
  else if cur !in fs then ENOENT
  else if !fs[cur].Dir? then ENOTDIR
  else if p[0] !in fs[cur].entries then ENOENT
  else
    var c := fs[cur].entries[p[0]];
    if c !in fs then ENOENT
    else if fs[c].Symlink? then
      if fuel == 0 then ELOOP else Resolve(fs, ROOT, fs[c].target + p[1..], fuel - 1)
    else Resolve(fs, c, p[1..], fuel)
}

const Loop: FS := map[ROOT := Dir(map["a" := 1, "b" := 2]), 1 := Symlink(["b"]), 2 := Symlink(["a"])]

const Chain: FS := map[ROOT := Dir(map["a" := 1, "b" := 2, "c" := 3, "f" := 4]),
                       1 := Symlink(["b"]), 2 := Symlink(["c"]), 3 := Symlink(["f"]), 4 := File(0)]

ghost predicate IsChain(fs: FS, ns: seq<Name>, f: Ino)
  decreases |ns|
{
  |ns| >= 1 && ROOT in fs && fs[ROOT].Dir? && ns[0] in fs[ROOT].entries &&
  var l := fs[ROOT].entries[ns[0]];
  if |ns| == 1 then l == f && f in fs && fs[f].File?
  else l in fs && fs[l] == Symlink([ns[1]]) && IsChain(fs, ns[1..], f)
}
// END SPEC

/* SKELETON · LoopIsELOOP
  1. Follow Resolve on Loop by hand: from /a, one expansion (one unit of fuel) reaches /b and a
     second one reaches /a again. So the answer at fuel is the answer at fuel - 2: an induction
     with a step of 2, the length of the cycle. With fuel 0 or 1 the budget runs out on the
     way, and the verifier sees that by unfolding Resolve by itself: no step.               R1
  2. In the case fuel >= 2, call LoopIsELOOP on fuel - 2: the induction hypothesis.         R1
  3. That hypothesis is about the literal path ["a"]. Each expansion rebuilds the path as
     target + rest, so after two expansions the verifier holds Resolve at fuel - 2 on a
     rebuilt path: the target of /b followed by what is left of the path /b (nothing). It
     reaches that call by itself but does not see that the rebuilt path is ["a"]. One assert
     of that sequence identity, for the path the SECOND expansion builds, does it.           R2
  Checkpoints (try them on a copy with tools/check-file <copy>). Steps 1-2 without the
  identity: "a postcondition could not be proved on this return path" at `if fuel >= 2 {`,
  related location the ensures. The same error with the identity for the FIRST expansion
  (the path /a rebuilds into, which is ["b"]) instead of the second. The same error with a
  step of 1 (the call on fuel - 1, under `if fuel >= 1`). The identity and the call without
  the guard `if fuel >= 2`: "value does not satisfy the subset constraints of 'nat'" on
  fuel - 2 in the call.
*/

// BEGIN SPEC
lemma {:induction false} LoopIsELOOP(fuel: nat)
  ensures Resolve(Loop, ROOT, ["a"], fuel) == ELOOP
// END SPEC
{
  if fuel >= 2 {
    // WHY: two expansions from /a reach Resolve at fuel - 2 on the rebuilt path: the target of
    // /b, then the empty rest of the path /b. The verifier gets there by itself but does not see
    // that this sequence is ["a"], where the hypothesis speaks; asking for the identity does it.
    // (An equation between two calls of Resolve on the way round also works: proving it makes
    // the verifier compare the paths.)
    assert ["a"] + ["b"][1..] == ["a"];
    LoopIsELOOP(fuel - 2);
  }
}

/* SKELETON · ChainBudget
  1. Induction on the chain. When ns has more than one name, IsChain(fs, ns, f) says that the
     link /ns[0] has the target [ns[1]] and that IsChain(fs, ns[1..], f) holds; the verifier
     unfolds the predicate one level by itself. One expansion moves Resolve from ns to ns[1..]
     and from fuel to fuel - 1: both shrink together.                                        R3
  2. In the case where Resolve expands a link with fuel left (|ns| > 1 and fuel > 0), call
     ChainBudget on ns[1..] and fuel - 1. Its threshold fuel - 1 >= |ns[1..]| - 1 is the
     goal's fuel >= |ns| - 1. In the other cases (the last name, which is the file, or a link
     with no fuel left) Resolve finishes in one unfolding, with no call.                     R3
  Checkpoints. The guard without |ns| > 1: "a precondition for this call could not be
  proved" on the recursive call, related locations the requires and `|ns| >= 1` in IsChain
  (ns[1..] may be empty). The guard without fuel > 0: "value does not satisfy the subset
  constraints of 'nat'" on fuel - 1. The call on fuel instead of fuel - 1: "a postcondition
  could not be proved on this return path" at the `if`: that hypothesis has the wrong
  threshold.
*/

// BEGIN SPEC
lemma {:induction false} ChainBudget(fs: FS, ns: seq<Name>, f: Ino, fuel: nat)
  requires IsChain(fs, ns, f)
  ensures Resolve(fs, ROOT, [ns[0]], fuel) == (if fuel >= |ns| - 1 then Found(f) else ELOOP)
// END SPEC
{
  if |ns| > 1 && fuel > 0 {
    ChainBudget(fs, ns[1..], f, fuel - 1);
  }
}

/* SKELETON · ChainNeedsBudget
  1. Chain is a chain: its names from /a to /f, in order, ending at the file 4. The verifier
     checks IsChain on these literal arguments by itself.                                    R4
  2. Call ChainBudget on them once for each fuel an ensures speaks about: fuel, and
     MAXSYMLINKS. A lemma call gives its ensures at its own arguments only.                  R4
  Checkpoints. Only the call at fuel: "a postcondition could not be proved on this return
  path", related location the MAXSYMLINKS ensures; only the call at MAXSYMLINKS: the same
  error, related location the first ensures. A list that is not a chain of Chain (stopping at
  /c, with 3): "a precondition for this call could not be proved".
*/

// BEGIN SPEC
lemma ChainNeedsBudget(fuel: nat)
  ensures Resolve(Chain, ROOT, ["a"], fuel) == (if fuel >= 3 then Found(4) else ELOOP)
  ensures Resolve(Chain, ROOT, ["a"], MAXSYMLINKS) == Found(4)
// END SPEC
{
  ChainBudget(Chain, ["a", "b", "c", "f"], 4, fuel);
  ChainBudget(Chain, ["a", "b", "c", "f"], 4, MAXSYMLINKS);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each lemma follows Resolve. LoopIsELOOP goes once round the cycle /a -> /b -> /a per
    induction step (R1, as W1 does on a queue of two), with one sequence identity for the path
    the round trip rebuilds (R2). ChainBudget follows the chain one link at a time (R3).
    ChainNeedsBudget is ChainBudget on Chain (R4).
H2. LoopIsELOOP: if fuel >= 2, a recursive call on fuel - 2 (R1) and one assert that the target
    of /b followed by the empty rest of the path /b is ["a"] (R2). ChainBudget: if
    |ns| > 1 && fuel > 0, a recursive call on ns[1..] and fuel - 1 (R3). ChainNeedsBudget: two
    calls of ChainBudget (R4).
H3. LoopIsELOOP: if fuel >= 2 { assert ["a"] + ["b"][1..] == ["a"]; LoopIsELOOP(fuel - 2); }
    ChainBudget: if |ns| > 1 && fuel > 0 { ChainBudget(fs, ns[1..], f, fuel - 1); }
    ChainNeedsBudget: ChainBudget(Chain, ["a", "b", "c", "f"], 4, fuel); and the same at
    MAXSYMLINKS.
*/

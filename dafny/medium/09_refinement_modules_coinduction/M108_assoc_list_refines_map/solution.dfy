// M108 | Association list refines a map spec | 15-20 min | abstract module, refines, abstraction function, ghost invariant, recursive helper, cardinality lemma
// GOAL
//   MapSpec is the interface of a finite map from int keys to int values. Its type M (how a map
//   is stored) is abstract. Interp(m), the abstraction function, is the Dafny map<int, int> that m
//   stands for, and Inv(m) is an invariant that every operation requires and must keep. Get(m, k)
//   is Some(v) when k is a key with value v and None when k is not a key (Option is in module
//   Opt). Remove(m, k) deletes key k: its result stands for Interp(m) - {k}, the map Interp(m)
//   without the key k. Put(m, k, v) sets k to v: Interp(m)[k := v] is the map Interp(m) with k
//   added or overwritten to have value v. Size(m) is the number of keys, |Interp(m).Keys| (.Keys
//   is a map's set of keys, |A| the size of a finite set A). MapSpec's frozen OverwriteKeepsSize
//   follows from these contracts: setting key 1 twice leaves one key. AssocList refines MapSpec
//   with M = seq<(int, int)>, a list of (key, value) pairs. Its Interp is given: ToMap(s) reads
//   the list front to back, and the FIRST pair with a key gives that key's value. AssocList also
//   freezes the lemma SizeIsLength: under Inv, the list has exactly as many pairs as there are
//   keys, so Inv must rule out a key appearing twice. Write Inv, the five bodies and the proof of
//   SizeIsLength, adding helper functions and lemmas outside the frozen regions. Interp and ToMap
//   are ghost: code cannot call them. A refining declaration keeps MapSpec's parameter names and
//   may not add a requires or a decreases.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Inv
  1. Inv is yours to design. MapSpec's contracts make it a token (R1): each body may assume it of
     its argument and must give it back for its result, and Empty must establish it, so
     Inv := false is ruled out.                                                               R1
  2. SizeIsLength (frozen below) says that under Inv the number of keys is |m|, the number of
     pairs. That holds only when no key appears twice, so Inv says exactly that. Write it
     recursively, in a helper predicate over seq<(int, int)> (R2): the empty list qualifies;
     otherwise the first key is not a key of the rest (use ToMap: k in ToMap(s[1..])), and the
     rest qualifies again. Inv calls it.                                                       R2
  Checkpoints. The stub true, with every other body written and the helpers requiring your
  predicate: two errors. "function precondition could not be proved" at Remove's call of its
  helper (related location: the helper's requires), and "a postcondition could not be proved on
  this return path" at SizeIsLength's body (at |Interp(m).Keys| == |m|): a list that may repeat
  a key has more pairs than keys. The other natural form, forall i, j :: 0 <= i < j < |s| ==>
  s[i].0 != s[j].0, gives three errors, "a postcondition could not be proved on this return
  path": at the Remove helper's no-duplicates ensures, at Put's body (Inv(Put(m, k, v))) and at
  SizeIsLength's body. The recursive form is the one whose facts line up with ToMap's.
*/

// BEGIN SPEC
module Opt {
  datatype Option = None | Some(v: int)
}

abstract module MapSpec {
  import opened Opt

  type M

  ghost function Interp(m: M): map<int, int>

  ghost predicate Inv(m: M)

  function Empty(): M
    ensures Inv(Empty()) && Interp(Empty()) == map[]

  function Get(m: M, k: int): Option
    requires Inv(m)
    ensures Get(m, k).Some? == (k in Interp(m))
    ensures Get(m, k).Some? ==> Get(m, k).v == Interp(m)[k]

  function Remove(m: M, k: int): M
    requires Inv(m)
    ensures Inv(Remove(m, k)) && Interp(Remove(m, k)) == Interp(m) - {k}

  function Put(m: M, k: int, v: int): M
    requires Inv(m)
    ensures Inv(Put(m, k, v)) && Interp(Put(m, k, v)) == Interp(m)[k := v]

  function Size(m: M): nat
    requires Inv(m)
    ensures Size(m) == |Interp(m).Keys|

  lemma OverwriteKeepsSize()
    ensures Size(Put(Put(Empty(), 1, 10), 1, 20)) == 1
  {}
}

module AssocList refines MapSpec {
  type M = seq<(int, int)>

  ghost function ToMap(s: seq<(int, int)>): map<int, int>
  {
    if |s| == 0 then map[] else ToMap(s[1..])[s[0].0 := s[0].1]
  }

  ghost function Interp(m: M): map<int, int>
  {
    ToMap(m)
  }

  ghost predicate Inv(m: M)
// END SPEC
  {
    Distinct(m)
  }

  // No key appears twice: the first key is not a key of the rest, and the rest is distinct.
  ghost predicate Distinct(s: seq<(int, int)>)
  {
    |s| == 0 || (s[0].0 !in ToMap(s[1..]) && Distinct(s[1..]))
  }

/* SKELETON · Empty
  1. The empty list. Nothing new to learn here.
  Checkpoint. The stub [(0, 0)]: one error, "a postcondition could not be proved on this return
  path", at Empty's body (related location: Inv(Empty()) && Interp(Empty()) == map[]).
*/

// BEGIN SPEC
  function Empty(): M
// END SPEC
  {
    []
  }

/* SKELETON · Get
  1. Get cannot call itself on m[1..] (R2): M is abstract in MapSpec, so the default measure
     fails, and a refining function may not add a decreases. Write a helper Find(s, k) over
     seq<(int, int)> that scans for the first pair with key k, as ToMap reads the list.        R2
  2. Give Find its own ensures: Get's two clauses with ToMap(s) for Interp(m) (R3). Dafny then
     proves Find by induction on its recursive call, and Get's body is one call to Find.      R3
  Checkpoints. Find without its ensures: two errors at Get's body, "a postcondition could not
  be proved on this return path", one per ensures of Get (related locations: Get(m, k).Some?
  == (k in Interp(m)), and the .v clause). Get calling itself on m[1..]: one error, "decreases
  clause might not decrease".
*/

// BEGIN SPEC
  function Get(m: M, k: int): Option
// END SPEC
  {
    Find(m, k)
  }

  // WHY: a helper over the concrete type; Get itself cannot recurse on m (M is abstract in MapSpec).
  function Find(s: seq<(int, int)>, k: int): Option
    ensures Find(s, k).Some? == (k in ToMap(s))
    ensures Find(s, k).Some? ==> Find(s, k).v == ToMap(s)[k]
  {
    if |s| == 0 then None else if s[0].0 == k then Some(s[0].1) else Find(s[1..], k)
  }

/* SKELETON · Remove
  1. A helper Drop(s, k) over seq<(int, int)> that leaves out the pairs with key k (R2).
  2. Its contract, as in W1: requires the no-duplicates predicate of s; ensures it for the
     result, and ensures ToMap(Drop(s, k)) == ToMap(s) - {k}. Each ensures is used at the
     recursive call of the next level: the map clause gives "the first key is not in the rest"
     there.                                                                                  R3, W1
  Checkpoint. Drop without the map ensures: two errors, "a postcondition could not be proved
  on this return path": at Drop's own no-duplicates ensures (related location: your
  predicate's body) and at Remove's body (at Interp(Remove(m, k)) == Interp(m) - {k}).
*/

// BEGIN SPEC
  function Remove(m: M, k: int): M
// END SPEC
  {
    Drop(m, k)
  }

  function Drop(s: seq<(int, int)>, k: int): seq<(int, int)>
    requires Distinct(s)
    ensures Distinct(Drop(s, k))
    ensures ToMap(Drop(s, k)) == ToMap(s) - {k}
  {
    if |s| == 0 then [] else if s[0].0 == k then Drop(s[1..], k) else [s[0]] + Drop(s[1..], k)
  }

/* SKELETON · Put
  1. Prepending (k, v) alone would keep an old pair for k: a duplicate, so Inv breaks (W2).
     Remove k first, then prepend: Remove's ensures already say what it does.                  W2
  Checkpoint. [(k, v)] + m: one error, "a postcondition could not be proved on this return
  path", at Put's body (at Inv(Put(m, k, v)); related locations: Inv's body and your
  predicate's body).
*/

// BEGIN SPEC
  function Put(m: M, k: int, v: int): M
// END SPEC
  {
    [(k, v)] + Remove(m, k)
  }

/* SKELETON · SizeIsLength
  1. Induction on the list: if |m| > 0, call SizeIsLength(m[1..]) (R4). Its requires,
     Inv(m[1..]), is one unfolding of your predicate at m. Each level then adds exactly one new
     key: Interp(m).Keys is ToMap(m[1..]).Keys plus m[0].0, which is not among them.           R4
  Checkpoint. The stub { }: one error, "a postcondition could not be proved on this return
  path", at the lemma's body (related location: |Interp(m).Keys| == |m|). Dafny does not find
  this induction by itself, so the recursive call is the proof.
*/

// BEGIN SPEC
  lemma SizeIsLength(m: M)
    requires Inv(m)
    ensures |Interp(m).Keys| == |m|
// END SPEC
  {
    if |m| > 0 {
      SizeIsLength(m[1..]);
    }
  }

/* SKELETON · Size
  1. The answer is |m|: call SizeIsLength(m) in Size's body, before |m| (R5).                  R5
  Checkpoint. The body |m| without the call: one error, "a postcondition could not be proved
  on this return path", at Size's body (related location: Size(m) == |Interp(m).Keys|).
*/

// BEGIN SPEC
  function Size(m: M): nat
// END SPEC
  {
    SizeIsLength(m);
    |m|
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every recursion goes in a helper over seq<(int, int)> (R2), and each helper carries an
    ensures that ties it to ToMap (R3). Inv is "no key appears twice", written the way ToMap
    is written: first element, then the rest.
H2. Helpers: Distinct(s) (the invariant), Find(s, k) for Get and Drop(s, k) for Remove (W1).
    Put is Remove, then prepend (W2). SizeIsLength is one recursive call on m[1..] (R4), and
    Size calls it before |m| (R5).
H3. Distinct(s): |s| == 0 || (s[0].0 !in ToMap(s[1..]) && Distinct(s[1..]))
    Drop(s, k) requires Distinct(s) ensures Distinct(Drop(s, k)) && ToMap(Drop(s, k)) == ToMap(s) - {k}
    Put: [(k, v)] + Remove(m, k)    SizeIsLength: if |m| > 0 { SizeIsLength(m[1..]); }
    Size: SizeIsLength(m); |m|
*/

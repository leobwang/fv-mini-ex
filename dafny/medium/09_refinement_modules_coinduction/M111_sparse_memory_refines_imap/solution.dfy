// M111 | Sparse memory refines total memory | 10-15 min | refines, bodiless lemma, canonical invariant, imap, map comprehension, map minus, forall statement, map extensionality
// GOAL
//   A memory maps nat addresses to int values, and an address never written reads 0. In
//   MemorySpec, Abs(m) (a total imap<nat, int>) is what memory m means. Read, Write and ZeroRange
//   (set every address a with lo <= a < hi to 0, a memset) must match Abs and keep the invariant
//   Inv. Canon(m1, m2): two memories that satisfy Inv and mean the same imap are equal. From it,
//   UndoWrite: writing v and then 0 to an address that reads 0 gives back the same stored m.
//   SparseMemory stores m as a finite map<nat, int>; its Abs and Empty() (map[]) are given. Design
//   Inv, write the three bodies, prove Canon. Keep MemorySpec's parameter names; add no requires.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
abstract module MemorySpec {
  type C

  ghost function Abs(m: C): imap<nat, int>
    ensures forall a: nat :: a in Abs(m)

  ghost predicate Inv(m: C)

  function Empty(): C
    ensures Inv(Empty())
    ensures forall a: nat :: Abs(Empty())[a] == 0

  function Read(m: C, a: nat): int
    ensures Read(m, a) == Abs(m)[a]

  function Write(m: C, a: nat, v: int): C
    requires Inv(m)
    ensures Inv(Write(m, a, v))
    ensures Abs(Write(m, a, v)) == Abs(m)[a := v]

  function ZeroRange(m: C, lo: nat, hi: nat): C
    requires Inv(m)
    ensures Inv(ZeroRange(m, lo, hi))
    ensures Abs(ZeroRange(m, lo, hi)) == imap a: nat | true :: if lo <= a < hi then 0 else Abs(m)[a]

  lemma Canon(m1: C, m2: C)
    requires Inv(m1) && Inv(m2) && Abs(m1) == Abs(m2)
    ensures m1 == m2

  lemma UndoWrite(m: C, a: nat, v: int)
    requires Inv(m) && Read(m, a) == 0
    ensures Write(Write(m, a, v), a, 0) == m
  {
    Canon(Write(Write(m, a, v), a, 0), m);
  }
}

module SparseMemory refines MemorySpec {
  type C = map<nat, int>

  ghost function Abs(m: C): imap<nat, int>
  {
    imap a: nat | true :: if a in m then m[a] else 0
  }

  function Empty(): C { map[] }
// END SPEC

/* SKELETON · Inv
  1. Abs reads a missing address as 0, so one meaning has many maps: map[] and map[5 := 0]
     both mean "every address reads 0". Canon needs exactly one map per meaning, and Inv
     chooses it: the canonical form (R2). Ask which stored entries Abs could do without.
     Shape: forall a :: a in m ==> <a condition on m[a]>.                                    R2
  2. Inv is pinned from both sides: too weak and Canon fails, too strong and the frozen
     Empty() (map[]) breaks it, or Write cannot keep it for some v.                          R2
  Checkpoints (with the other four holes solved). The stub true: one error, "possible
  violation of postcondition of forall statement", in Canon at the <==> of the forall's
  ensures. false: one error, "a postcondition could not be proved on this return path", at
  Empty's body map[] (related locations: Inv(Empty()) and false). Only positive values
  (m[a] > 0): that error at Write's m[a := v] (related locations: Inv(Write(m, a, v)) and the
  forall of Inv).
*/

// BEGIN SPEC
  ghost predicate Inv(m: C)
// END SPEC
  {
    forall a :: a in m ==> m[a] != 0
  }

/* SKELETON · Read
  1. Read must equal Abs(m)[a], and Abs reads a missing address as 0. Nothing new here.
  Checkpoints. The stub 0: one error, "a postcondition could not be proved on this return
  path" (related location: Read(m, a) == Abs(m)[a]). m[a] alone: "element might not be in
  domain".
*/

// BEGIN SPEC
  function Read(m: C, a: nat): int
// END SPEC
  {
    if a in m then m[a] else 0
  }

/* SKELETON · Write
  1. The meaning after the write is Abs(m)[a := v]: a reads v, every other address keeps its
     value (E103's imap update).
  2. Two cases on v. A v that your Inv lets you store goes in with an update m[a := v]. For
     any other v, remove the key with m - {a}, and check that a then reads what
     Abs(m)[a := v] says it reads.                                                       R2, R3
  Checkpoints. m[a := v] in every case: one error, "a postcondition could not be proved on
  this return path", at m[a := v] (related locations: Inv(Write(m, a, v)) and the forall of
  your Inv). m - {a} in every case, or the stub m: one error, the same message, related
  location Abs(Write(m, a, v)) == Abs(m)[a := v].
*/

// BEGIN SPEC
  function Write(m: C, a: nat, v: int): C
// END SPEC
  {
    if v == 0 then m - {a} else m[a := v]
  }

/* SKELETON · ZeroRange
  1. The result keeps the entries of m outside lo <= a < hi, with their values, and has no
     key inside: a filtered map comprehension, map a | a in m && <a is kept> :: m[a]. The
     conjunct a in m comes first: it makes the map finite and the lookup m[a] safe.          R4
  2. For the addresses in the range, store nothing your Inv forbids.                         R2
  Checkpoints. Zeros stored (map a | a in m :: if lo <= a < hi then 0 else m[a]): one error,
  "a postcondition could not be proved on this return path", at the map comprehension
  (related locations: Inv(ZeroRange(m, lo, hi)) and the forall of your Inv). Keeping the wrong
  side (lo <= a < hi), or the stub m: the same message, related location the == of the imap
  ensures. Without a in m: rejected before verification, "the result of a map comprehension
  must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of
  values for 'a'".
*/

// BEGIN SPEC
  function ZeroRange(m: C, lo: nat, hi: nat): C
// END SPEC
  {
    map a | a in m && !(lo <= a < hi) :: m[a]
  }

/* SKELETON · Canon
  Canon is a bodiless lemma of MemorySpec (R1): its requires and ensures are inherited, and
  the redeclaration below needs a body that proves them for maps.
  1. Two maps are equal when they have the same keys and the same value at every key; the
     verifier proves m1 == m2 from those two facts (R5). Same keys alone is not enough.     R5
  2. Prove both facts for every address at once with a forall statement over a: nat, whose
     ensures is the pair of facts at a.                                                      R6
  3. In its body, one assert that compares the two meanings at a. Abs(m1) == Abs(m2) is
     known, but the verifier uses it at a only once a term Abs(m1)[a] appears; then Abs
     unfolds at a, and your Inv must rule out "a key in one map only".                   R6, W1
  Checkpoints. The empty body: one error, "a postcondition could not be proved on this return
  path" (related location: m1 == m2). A forall whose ensures has the keys only: the same
  error. The forall without the assert: two errors, "possible violation of postcondition of
  forall statement", at the <==> and at the value ==. forall a without : nat (or a: int): two
  errors, "element might not be in domain", at the two lookups Abs(m1)[a] and Abs(m2)[a].
*/

// BEGIN SPEC
  lemma Canon(m1: C, m2: C)
// END SPEC
  {
    forall a: nat
      ensures (a in m1 <==> a in m2) && (a in m1 ==> m1[a] == m2[a])
    {
      assert Abs(m1)[a] == Abs(m2)[a];  // WHY: Abs(m1) == Abs(m2) is used only at a term Abs(m1)[a]
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Abs reads a missing address as 0, so map[] and map[5 := 0] mean the same memory. Canon is
    the test of Inv (R2): Inv must allow only one of them. Write and ZeroRange must then never
    store what Inv forbids (R3, R4).
H2. Inv: no stored value is 0. Write: if v is 0, remove the key (R3), else update. ZeroRange: a
    filtered map comprehension keeping the keys outside the range (R4). Canon: a forall
    statement over a: nat (R6) whose ensures gives map equality's two facts (R5), with one
    assert comparing the meanings at a, as in W1.
H3. Inv: forall a :: a in m ==> m[a] != 0   (0 !in m.Values also works)
    Write: if v == 0 then m - {a} else m[a := v]
    ZeroRange: map a | a in m && !(lo <= a < hi) :: m[a]
    Canon: forall a: nat ensures (a in m1 <==> a in m2) && (a in m1 ==> m1[a] == m2[a])
           with SKELETON · Canon step 3's assert as its body.
*/

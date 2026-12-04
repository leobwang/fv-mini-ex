/* Guide for E103 (Infinite sets and total maps).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E103_iset_imap_basics/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E103` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (multiples of 3, not parity
and squares).
Assumed: ghost functions with `ensures`, lemmas; `set<int>` and `map<K, V>`, their comprehensions
with a bounding range (E013, E041), `x in s`, `m[k]` with `k in m`.
*/
module E103Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the functions each entry declares. They describe infinite sets and maps of
  // plain `int`s through `%` (remainder, never negative: -1 % 3 == 2) and `/`.

  // ==== Part R ===============================================================================

  // R1 · the iset comprehension `iset x: int | P(x)` changes the CONTEXT: afterwards the verifier
  // knows, for every y, that y is in the iset exactly when P(y) holds. An iset may be infinite,
  // so unlike a `set` comprehension the range need not bound x: every conjunct of the range is a
  // membership condition, nothing more. The type is `iset<int>`, and like every iset it is ghost.
  ghost function R1_NonNegMult3(): iset<int>
    ensures forall y :: y in R1_NonNegMult3() <==> y % 3 == 0 && y >= 0
  {
    // ? assert 6 in (iset x: int | x % 3 == 0);
    // ? assert -6 in (iset x: int | x % 3 == 0);
    // ? assert 7 !in (iset x: int | x % 3 == 0);
    iset x: int | x % 3 == 0
      && x >= 0                     // ◀ R1
  }

  // R2 · `A + B` (union), `A * B` (intersection), `A - B` (difference) and the empty iset `iset{}`
  // change the CONTEXT: membership in each is known element by element (in A or in B, in both,
  // in A but not in B). Two isets are equal when they have the same members, and the verifier
  // compares them that way by itself, so `A * B == iset{}` follows from "no x is in both".
  lemma R2_Disjoint(A: iset<int>, B: iset<int>)
    requires forall x :: x in A ==> x > 0
    requires forall x :: x in B ==> x < 0     // ◀ R2
    ensures A * B == iset{}
  {
    // ? assert forall x :: x in A + B <==> x in A || x in B;
    // ? assert forall x :: x in A * B <==> x in A && x in B;
    // ? assert A - B == A;
    // ? assert forall x :: x in A + B;
  }

  // R3 · the imap comprehension `imap x: int | P(x) :: v(x)` changes the CONTEXT: afterwards the
  // verifier knows that the keys are exactly the x allowed by the range (`k in m` <==> P(k)), and
  // that looking up a key k gives v(k). The range need not be bounded; without a range
  // (`imap x: int :: v(x)`) every int is a key, so the map is total. A lookup `m[k]` still needs
  // `k in m` to be known.
  ghost function R3_Third(): imap<int, int>
    ensures forall x :: x in R3_Third() <==> x % 3 == 0
    ensures forall x :: x in R3_Third() ==> 3 * R3_Third()[x] == x
  {
    // ? assert 6 in (imap x: int | x % 3 == 0 :: x / 3);
    // ? assert (imap x: int | x % 3 == 0 :: x / 3)[6] == 2;
    // ? assert (imap x: int | x % 3 == 0 :: x / 3)[7] == 2;
    // ? assert 7 in (imap x: int :: x / 3);
    imap x: int
      | x % 3 == 0                  // ◀ R3
      :: x / 3
  }

  // R4 · the update `m[k := v]` changes the CONTEXT: it is a new imap in which k is a key mapped to
  // v, and every other key of m keeps its value. It adds k to the keys and nothing else, so a key
  // j != k is in m[k := v] only if it was in m.
  lemma R4_Update(m: imap<int, int>)
    requires 5 in m                           // ◀ R4
    ensures 3 in m[3 := 0] && m[3 := 0][3] == 0
    ensures 5 in m[3 := 0]
  {
    // ? assert m[3 := 0][5] == m[5];
    // ? assert 4 in m[3 := 0];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the union of the three remainder classes mod 3 is every int. Each class is an
  // iset comprehension (R1); `+` joins them (R2). Leave one class out and some ints are missing.
  ghost function W1_All(): iset<int>
    ensures forall y :: y in W1_All()
  {
    (iset x: int | x % 3 == 0)
    + (iset x: int | x % 3 == 1)
    + (iset x: int | x % 3 == 2)    // ◀ W1
  }

  // W2 · R3 + R4: a total imap built by a comprehension with no range (R3), then updated at one
  // key (R4). The update changes key 1 only; key 2 still holds 3 * 2.
  ghost function W2_TripleExcept1(): imap<int, int>
    ensures forall x :: x in W2_TripleExcept1()
    ensures W2_TripleExcept1()[1] == 0 && W2_TripleExcept1()[2] == 6
  {
    // ? assert (imap x: int :: 3 * x)[1 := 0][2] == 6;
    (imap x: int :: 3 * x)
      [1 := 0]                      // ◀ W2
  }
}

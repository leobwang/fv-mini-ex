/* Guide for M151 (Range scan on a sorted secondary index).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M151_sorted_index_range_scan/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M151` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a bookshelf, not an index).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, sequences and slices,
datatypes).
*/
module M151Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Clamp(x, lo, hi) pulls a thermostat setting x into [lo, hi]. Its body is visible here, but a
  // caller sees only its contract.
  // A bookshelf is a seq<int> ht of book heights, position 0 on the left.
  // A locker bank is a seq<int> fl (fl[p] is the floor of locker p) plus a roster ro: seq<nat> of
  // locker numbers, in any order.
  method Clamp(x: int, lo: int, hi: int) returns (y: int)
    requires lo <= hi
    ensures lo <= y <= hi
  {
    if x < lo { y := lo; } else if x > hi { y := hi; } else { y := x; }
  }

  // ==== Part R ===============================================================================

  // R1 · a method call `y := M(args)` changes the CONTEXT: it adds M's ensures, with the
  // arguments put in for the parameters, and nothing else. The body of M is never looked at
  // from the caller, so a fact that only the body gives (here: 5 is already in range, so y is 5)
  // is unknown. The caller must also prove M's requires at the call.
  method R1_call() {
    var y := Clamp(5, 0, 10);
    // ? assert 0 <= y <= 10;
    // ? assert y == 5;
  }

  // R2 · `if c < a { assert ht[c] < 10; }` changes the CONTEXT: a `forall` fact is used only at
  // terms that appear in the proof (the term `ht[i]` here, its trigger). The goal a <= c names
  // no book, so neither requires is applied anywhere. In the case c < a, the assert names the
  // book at c: the first requires (c < a) says it is shorter than 10, the second (c <= c) says it
  // is at least 15, so the case is impossible, and after the `if` the verifier knows a <= c.
  method R2_heights(ht: seq<int>, a: nat, c: nat)
    requires a <= |ht| && c <= |ht|
    requires forall i :: 0 <= i < a ==> ht[i] < 10
    requires forall i :: c <= i < |ht| ==> ht[i] >= 15
    ensures a <= c
  {
    // ? assert a <= c;
    // ? assert c < a ==> ht[c] < 10;
    if c < a { assert ht[c] < 10; }                        // ◀ R2
  }

  // R3 · an `exists` goal changes the GOAL: the verifier proves it when a witness appears as a
  // term of the same shape. After t := s[a..c] the term s[a..c] is there, so a, c are found
  // with no step. The slice s[a..|s|] equals s[a..], but it is not written as s[i..], so that
  // exists is not found until something names s[a..].
  method R3_witness(s: seq<int>, a: nat, c: nat)
    requires a <= c <= |s|
  {
    var t := s[a..c];
    var u := s[a..|s|];
    // ? assert exists i, j :: 0 <= i <= j <= |s| && t == s[i..j];
    // ? assert exists i :: 0 <= i <= |s| && u == s[i..];
  }

  // R4 · `forall p | P(p) ensures Q(p) { … }` changes the GOAL LIST: it proves the fact
  // `forall p :: P(p) ==> Q(p)` by proving Q(p) for one arbitrary p with P(p) known, and then
  // adds that fact to the context. Its body is the place to name a term for this p: here
  // `p in ro`, the trigger of the requires "every locker is on the roster". The goal (a position
  // of p in ro) mentions ro[i], not `p in ro`, so without the assert that requires never applies.
  // Once `p in ro` is known, a position of p is known to exist.
  method R4_lockers(fl: seq<int>, ro: seq<nat>)
    requires forall p :: 0 <= p < |fl| ==> p in ro
    ensures forall p :: 0 <= p < |fl| && fl[p] == 2 ==> exists i :: 0 <= i < |ro| && ro[i] == p
  {
    forall p | 0 <= p < |fl| && fl[p] == 2
      ensures exists i :: 0 <= i < |ro| && ro[i] == p
    {
      // ? var k :| 0 <= k < |ro| && ro[k] == p;
      assert p in ro;                                      // ◀ R4
      // ? var j :| 0 <= j < |ro| && ro[j] == p;
    }
  }

  // ==== Part W ===============================================================================

  // Below(ht, x): on a shelf sorted by height, the number of books shorter than x, i.e. the first
  // position whose book is at least x tall.
  method Below(ht: seq<int>, x: int) returns (c: nat)
    requires forall i, j :: 0 <= i < j < |ht| ==> ht[i] <= ht[j]
    ensures c <= |ht|
    ensures forall i :: 0 <= i < c ==> ht[i] < x
    ensures forall i :: c <= i < |ht| ==> ht[i] >= x
  {
    c := 0;
    while c < |ht| && ht[c] < x
      invariant c <= |ht|
      invariant forall i :: 0 <= i < c ==> ht[i] < x
    {
      c := c + 1;
    }
  }

  // W1 · R1 + R2: two cuts of a sorted shelf, at x <= y. Each call adds only its ensures (R1);
  // c <= d then needs the book at d named in the case d < c (R2): the first call says it is
  // shorter than x, the second that it is at least y.
  method W1_two_cuts(ht: seq<int>, x: int, y: int) returns (c: nat, d: nat)
    requires forall i, j :: 0 <= i < j < |ht| ==> ht[i] <= ht[j]
    requires x <= y
    ensures c <= d <= |ht|
  {
    c := Below(ht, x);
    d := Below(ht, y);
    if d < c { assert ht[d] < x; }                         // ◀ W1
  }
}

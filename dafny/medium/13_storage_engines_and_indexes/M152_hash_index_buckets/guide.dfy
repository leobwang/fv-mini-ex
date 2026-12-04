/* Guide for M152 (Hash index refines map<K, set<RowId>>).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M152_hash_index_buckets/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M152` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (shelves and a coat rail, not
buckets).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, sets).
*/
module M152Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A bookcase sh is a seq of shelves; a shelf is a seq of books (author, title). Books(sh) is the
  // set of every book on every shelf, and Titles(sh, a) the titles by author a.
  // A coat rail s is a seq of hangers (guest, coat). Coats(s, g) lists guest g's coats in rail
  // order; like most recursive spec functions on sequences it peels off the LAST element.
  ghost function Books(sh: seq<seq<(int, int)>>): set<(int, int)> {
    set i, j | 0 <= i < |sh| && 0 <= j < |sh[i]| :: sh[i][j]
  }

  ghost function Titles(sh: seq<seq<(int, int)>>, a: int): set<int> {
    set e | e in Books(sh) && e.0 == a :: e.1
  }

  ghost function Coats(s: seq<(int, int)>, g: int): seq<int> {
    if |s| == 0 then []
    else Coats(s[..|s| - 1], g) + (if s[|s| - 1].0 == g then [s[|s| - 1].1] else [])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert t[r][n] == x;` (a witness term) changes the CONTEXT. A member of a set
  // comprehension `set i, j | … :: t[i][j]` is known only at a term t[i][j] that occurs in the
  // proof: the verifier never guesses the indices. Asserting `x in Books(t)` itself does not help;
  // writing the position down does. Here x was just appended to shelf r, so it sits at index
  // |sh[r]| of t[r].
  method R1_witness(sh: seq<seq<(int, int)>>, r: nat, x: (int, int)) returns (t: seq<seq<(int, int)>>)
    requires r < |sh|
    ensures x in Books(t)
  {
    t := sh[r := sh[r] + [x]];
    // ? assert x in Books(t);
    assert t[r][|sh[r]|] == x;                    // ◀ R1
  }

  // R2 · `forall e | e in A ensures e in B { var i, j :| …; … }` changes the CONTEXT: it proves
  // the body's `ensures` for an arbitrary e, then `forall e :: e in A ==> e in B` (that is,
  // A <= B) is known. Inside, `var i, j :| P(i, j);` turns "e is in the comprehension A" into
  // named indices with P(i, j); then R1 at the same position in the new bookcase finishes.
  // The other direction, "every book of t is old or x", needs no step: there the indices come
  // from t's comprehension, and t[i][j] is a term the verifier can rewrite.
  method R2_old_stay(sh: seq<seq<(int, int)>>, r: nat, x: (int, int)) returns (t: seq<seq<(int, int)>>)
    requires r < |sh|
    ensures Books(sh) <= Books(t)
  {
    t := sh[r := sh[r] + [x]];
    // ? assert Books(sh) <= Books(t);
    forall e | e in Books(sh) ensures e in Books(t) {
      var i, j :| 0 <= i < |sh| && 0 <= j < |sh[i]| && sh[i][j] == e;
      // ? assert e in Books(t);
      assert t[i][j] == e;                        // ◀ R2
    }
    // ? assert Books(t) <= Books(sh) + {x};
  }

  // R3 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. To unfold Coats(s[..k + 1], g)
  // one element, the verifier needs "s[..k + 1] without its last element is s[..k]". It does not
  // see that by itself: the assert makes it compare the two sequences element by element
  // (extensionality). The same kind of step, `assert s[..|s|] == s;`, turns a fact about the
  // scanned prefix at the end of a loop into a fact about s.
  lemma R3_unfold(s: seq<(int, int)>, g: int, k: nat)
    requires k < |s|
    ensures Coats(s[..k + 1], g) == Coats(s[..k], g) + (if s[k].0 == g then [s[k].1] else [])
  {
    assert s[..k + 1][..k] == s[..k];             // ◀ R3
  }

  // R4 · `invariant forall x :: x in c <==> (g, x) in s[..i]` changes the GOAL LIST: the loop
  // carries the membership fact the `ensures` needs, so no lemma about the recursive function is
  // needed. It holds at i = 0 (both sides empty) and one pass keeps it: either c gains s[i].1 and
  // the prefix gains (g, s[i].1), or neither changes. Both directions of <==> are needed when the
  // `ensures` is a set equality.
  method R4_members(s: seq<(int, int)>, g: int) returns (c: seq<int>)
    ensures forall x :: x in c <==> (g, x) in s
  {
    c := [];
    for i := 0 to |s|
      invariant forall x :: x in c <==> (g, x) in s[..i]   // ◀ R4
    {
      assert s[..i + 1][..i] == s[..i];
      if s[i].0 == g {
        c := c + [s[i].1];
      }
    }
    assert s[..|s|] == s;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: put book x on shelf r; every author's titles grow by exactly x's title.
  // The per-author `ensures` needs no step of its own once Books(t) == Books(sh) + {x} is known:
  // the new book is a member (R1), the old ones stay (R2), and nothing else is new (no step).
  method W1_shelve(sh: seq<seq<(int, int)>>, r: nat, x: (int, int)) returns (t: seq<seq<(int, int)>>)
    requires r < |sh|
    ensures forall a :: Titles(t, a) == Titles(sh, a) + (if a == x.0 then {x.1} else {})
  {
    t := sh[r := sh[r] + [x]];
    assert t[r][|sh[r]|] == x;                    // ◀ W1
    forall e | e in Books(sh) ensures e in Books(t) {
      var i, j :| 0 <= i < |sh| && 0 <= j < |sh[i]| && sh[i][j] == e;
      assert t[i][j] == e;                        // ◀ W1
    }
    // ? assert Books(t) == Books(sh) + {x};
  }

  // W2 · R3 + R4: list guest g's coats on rail s, keeping c in step with the scanned prefix.
  //   invariants: c is Coats of the prefix, and c holds exactly g's coats in it (R4);
  //   in the body: unfold Coats one element first (R3);
  //   after the loop: the scanned prefix s[..|s|] is s (R3 again).
  method W2_coats(s: seq<(int, int)>, g: int) returns (c: seq<int>)
    ensures c == Coats(s, g)
    ensures forall x :: x in c <==> (g, x) in s
  {
    c := [];
    for i := 0 to |s|
      invariant c == Coats(s[..i], g)                         // ◀ W2
      invariant forall x :: x in c <==> (g, x) in s[..i]     // ◀ W2
    {
      assert s[..i + 1][..i] == s[..i];                       // ◀ W2
      if s[i].0 == g {
        c := c + [s[i].1];
      }
    }
    // ? assert c == Coats(s, g);
    assert s[..|s|] == s;                                     // ◀ W2
  }
}

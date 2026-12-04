/* Guide for M158 (Nested-loop join computes Join in nested-loop order).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M158_nested_loop_join/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M158` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (shelves of books, not tables).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, lemmas).
*/
module M158Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A shelf is a seq<int> of book heights; a bookcase is a seq of shelves. Fits(s, h) is the books
  // of shelf s no taller than h, in shelf order. AllBooks(sh) is every book of the bookcase, shelf
  // by shelf. Like the exercise's Matches and Join, both are defined from the FRONT: the first
  // element, then the rest s[1..]. Both are ghost: code cannot call them.
  ghost function Fits(s: seq<int>, h: int): seq<int> {
    if |s| == 0 then [] else (if s[0] <= h then [s[0]] else []) + Fits(s[1..], h)
  }

  ghost function AllBooks(sh: seq<seq<int>>): seq<int> {
    if |sh| == 0 then [] else sh[0] + AllBooks(sh[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (s + [x])[1..] == s[1..] + [x];` changes the CONTEXT. A loop grows its output at
  // the BACK, but Fits recurses from the FRONT, so "one more book at the back" is a lemma, proved by
  // induction on s. Dafny supplies the induction by itself (the lemma at s[1..]), but that speaks
  // of s[1..] + [x], while unfolding Fits(s + [x], h) gives (s + [x])[1..]. The assert compares the
  // two element by element; then they are the same term and the induction hypothesis applies.
  // It sits under `if |s| > 0`: unguarded, s[1..] may be out of range ("lower bound out of range").
  lemma R1_FitsAppend(s: seq<int>, x: int, h: int)
    ensures Fits(s + [x], h) == Fits(s, h) + (if x <= h then [x] else [])
  {
    if |s| > 0 {
      // ? assert (s + [x])[0] == s[0];
      assert (s + [x])[1..] == s[1..] + [x];               // ◀ R1
    }
  }

  // R2 · a lemma call `R1_FitsAppend(s[..j], s[j], h);` with `assert s[..j + 1] == s[..j] + [s[j]];`
  // changes the CONTEXT. The call makes R1's ensures known at those arguments: a fact about
  // Fits(s[..j] + [s[j]], h). A loop invariant speaks of the prefix s[..j + 1] instead, and the
  // verifier does not see that the two sequences are equal until the assert compares them. Both
  // steps are needed: the lemma gives the fact, the assert moves it to the prefix.
  lemma R2_prefix(s: seq<int>, j: nat, h: int)
    requires j < |s|
    ensures Fits(s[..j + 1], h) == Fits(s[..j], h) + (if s[j] <= h then [s[j]] else [])
  {
    // ? assert Fits(s[..j] + [s[j]], h) == Fits(s[..j], h) + (if s[j] <= h then [s[j]] else []);
    R1_FitsAppend(s[..j], s[j], h);                         // ◀ R2
    // ? assert Fits(s[..j + 1], h) == Fits(s[..j] + [s[j]], h);
    assert s[..j + 1] == s[..j] + [s[j]];                   // ◀ R2
  }

  // R3 · `assert s[..|s|] == s;` changes the CONTEXT. After `for j := 0 to |s|` the invariant holds
  // at j = |s|, so it speaks of Fits(s[..|s|], h). The postcondition speaks of Fits(s, h). Those are
  // different terms to the verifier until the assert compares the two sequences.
  method R3_whole(s: seq<int>, h: int) returns (out: seq<int>)
    ensures out == Fits(s, h)
  {
    out := [];
    for j := 0 to |s|
      invariant out == Fits(s[..j], h)
    {
      R2_prefix(s, j, h);
      if s[j] <= h { out := out + [s[j]]; }
    }
    // ? assert out == Fits(s[..|s|], h);
    // ? assert out == Fits(s, h);
    assert s[..|s|] == s;                                   // ◀ R3
  }

  // R4 · the inner loop's invariant changes the GOAL LIST. A loop forgets every fact about the
  // variables it assigns, so the inner loop forgets what the outer invariant said about c. Its
  // invariant must restate it, plus the inner progress: c == i * m + j. At j = m that is the outer
  // invariant at i + 1. Without it the error is reported on the OUTER invariant.
  method R4_grid(n: nat, m: nat) returns (c: nat)
    ensures c == n * m
  {
    c := 0;
    for i := 0 to n
      invariant c == i * m
    {
      for j := 0 to m
        invariant c == i * m + j                            // ◀ R4
      {
        // ? assert c == i * m;
        c := c + 1;
      }
      // ? assert c == i * m + m;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: copy every book of the bookcase, shelf by shelf, one book at a time.
  //   the outer invariant: out is every book of the shelves already copied;
  //   the inner invariant: that, then the books of shelf i already copied (R4);
  //   after the inner loop: the append lemma for AllBooks (R1, proved the same way) and the
  //   prefix step for the outer loop (R2);
  //   after the outer loop: the whole bookcase (R3).
  // The inner loop needs no R2 or R3 step: its invariant has the bare slice sh[i][..j], not a
  // function of it, and an equation between sequences (A + B[..j]) + [B[j]] == A + B[..j + 1] is
  // proved element by element with no help. The steps are needed only where a slice is the
  // ARGUMENT of a function (Fits, AllBooks, the exercise's Matches and Join).
  lemma W1_AllAppend(sh: seq<seq<int>>, s: seq<int>)
    ensures AllBooks(sh + [s]) == AllBooks(sh) + s
  {
    if |sh| > 0 {
      assert (sh + [s])[1..] == sh[1..] + [s];              // ◀ W1
    }
  }

  method W1_all_books(sh: seq<seq<int>>) returns (out: seq<int>)
    ensures out == AllBooks(sh)
  {
    out := [];
    for i := 0 to |sh|
      invariant out == AllBooks(sh[..i])                    // ◀ W1
    {
      for j := 0 to |sh[i]|
        invariant out == AllBooks(sh[..i]) + sh[i][..j]     // ◀ W1
      {
        out := out + [sh[i][j]];
      }
      W1_AllAppend(sh[..i], sh[i]);                         // ◀ W1
      assert sh[..i + 1] == sh[..i] + [sh[i]];              // ◀ W1
    }
    assert sh[..|sh|] == sh;                                // ◀ W1
  }
}

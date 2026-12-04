/* Guide for M150 (Slotted page compaction keeps RowIds stable).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M150_slotted_page_compaction/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M150` runs every experiment and
    prints what it says. `tools/check-file <file>` also verifies a scratch copy outside the repo
    (verifier only, no spec check). To see every error, not a shortened tail, run
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (books on a shelf, not records).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, sequences and slices,
datatypes, lemmas).
*/
module M150Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A shelf holds books of widths ws. Used(ws, n) is the total width of the first n books,
  // ws[0] + ... + ws[n - 1]. It recurses on n, not on a slice of ws, and it is ghost: specs,
  // invariants, asserts and lemmas may use it, code may not.
  ghost function Used(ws: seq<nat>, n: nat): nat
    requires n <= |ws|
  { if n == 0 then 0 else Used(ws, n - 1) + ws[n - 1] }

  // A book is on the shelf at cell `at`, `w` cells wide, or it is lent out.
  datatype Book = Shelved(at: nat, w: nat) | Lent

  // A tray of cells is Tall when it has at least 4 cells; Fourth(q) may be read only then.
  ghost predicate Tall(q: seq<int>) { |q| >= 4 }
  ghost function Fourth(q: seq<int>): int
    requires Tall(q)
  { q[3] }

  // ==== Part R ===============================================================================

  // R1 · a ghost sum that recurses on an index, `Used(ws, n)` built from `Used(ws, n - 1)`,
  // changes the CONTEXT with no step: wherever `Used(ws, i + 1)` appears, the verifier unfolds it
  // one level to `Used(ws, i) + ws[i]`. Nothing relates `Used(ws, i)` to the total
  // `Used(ws, |ws|)` that many levels away: that needs an induction (R2).
  method R1_unfold(ws: seq<nat>, i: nat)
    requires i < |ws|
  {
    // ? assert Used(ws, i + 1) == Used(ws, i) + ws[i];
    // ? assert Used(ws, i) <= Used(ws, i + 1);
    // ? assert Used(ws, i) <= Used(ws, |ws|);
  }

  // R2 · a lemma by induction that counts k UP to |ws| changes the GOAL LIST. Dafny's automatic
  // induction only steps a parameter down, so here the body does it: the recursive call at
  // k + 1 is the induction hypothesis, and `decreases |ws| - k` is the measure that shrinks
  // (the default, the parameters in order, grows with k).
  lemma R2_prefix_le(ws: seq<nat>, k: nat)
    requires k <= |ws|
    ensures Used(ws, k) <= Used(ws, |ws|)
    decreases |ws| - k                                     // ◀ R2
  {
    if k < |ws| {
      R2_prefix_le(ws, k + 1);                             // ◀ R2
    }
  }

  // R3 · a lemma call in a loop body changes the CONTEXT: from that line on, the lemma's ensures
  // at the arguments given are known. Here it shows that the next book still fits, so the room
  // f stays >= 0 after it drops by the book's width. The invariants say nothing about
  // Used(ws, i + 1); only the call brings in that bound.
  method R3_pack(ws: seq<nat>) returns (f: int)
    requires Used(ws, |ws|) <= 32
    ensures f == 32 - Used(ws, |ws|)
  {
    f := 32;
    var i := 0;
    while i < |ws|
      invariant i <= |ws|
      invariant f == 32 - Used(ws, i)
      invariant 0 <= f
    {
      // ? assert Used(ws, i + 1) <= 32;
      R2_prefix_le(ws, i + 1);                             // ◀ R3
      f := f - ws[i];
      i := i + 1;
    }
  }

  // R4 · `invariant Tall(q)` before `invariant Fourth(q) == 7` changes the GOAL LIST. An invariant
  // that applies a function with a `requires` is well-formed only if that `requires` is known
  // where the invariant is assumed: from the invariants ABOVE it. So the validity invariant goes
  // first, and the order of invariants matters.
  method R4_valid_first(n: nat) returns (q: seq<int>)
    ensures Tall(q) && Fourth(q) == 7
  {
    q := [0, 0, 0, 7];
    var i := 0;
    while i < n
      invariant Tall(q)                                    // ◀ R4
      invariant Fourth(q) == 7
    {
      q := q + [i];
      i := i + 1;
    }
  }

  // R5 · `match b { case Shelved(at, w) => … case Lent => … }` and the update `b.(w := v)`
  // change the CONTEXT with no step. In a case, b equals that constructor applied to the bound
  // names, so `at` and `w` are b's fields. An update keeps every other field.
  method R5_match(b: Book) returns (r: Book)
  {
    match b {
      case Shelved(at, w) =>
        // ? assert b == Shelved(at, w);
        // ? assert b.w == w;
        r := b.(w := w + 1);
        // ? assert r.at == b.at;
      case Lent =>
        // ? assert b.w == 0;
        r := b;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: pack books against the right end of a 32-cell shelf, in order:
  // book 0 ends at cell 32, book 1 ends where book 0 starts, and so on. pos[k] is book k's first
  // cell and f the first cell in use. Every book placed so far lies at or above f.
  method W1_pack_right(ws: seq<nat>) returns (pos: seq<int>, f: int)
    requires Used(ws, |ws|) <= 32
    ensures |pos| == |ws| && f == 32 - Used(ws, |ws|) && 0 <= f
    ensures forall k :: 0 <= k < |ws| ==> pos[k] == 32 - Used(ws, k + 1) && f <= pos[k]
  {
    pos, f := [], 32;
    var i := 0;
    while i < |ws|
      invariant i <= |ws| && |pos| == i
      invariant f == 32 - Used(ws, i) && 0 <= f
      invariant forall k :: 0 <= k < i ==> pos[k] == 32 - Used(ws, k + 1)
      invariant forall k :: 0 <= k < i ==> f <= pos[k]     // ◀ W1
    {
      R2_prefix_le(ws, i + 1);                             // ◀ W1
      f := f - ws[i];
      pos := pos + [f];
      i := i + 1;
    }
  }
}

/* Guide for M252 (Link counts equal directory entries).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M252_link_count_equals_entries/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M252` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no directories).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, maps, sequences, sets, `forall` and
`if` statements).
*/
module M252Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A bookshop: shelf number -> (slot number -> title number). A slot missing from a shelf's map
  // is empty.
  type Shop = map<nat, map<nat, nat>>

  // Copies(sh, t) = the places (shelf, slot) that hold a copy of title t: a set of PAIRS, built by
  // a comprehension with two bound variables. Ghost: specs and lemmas may use it, code may not.
  ghost function Copies(sh: Shop, t: nat): set<(nat, nat)>
  {
    set s: nat, k: nat | s in sh && k in sh[s] && sh[s][k] == t :: (s, k)
  }

  // Shelve(sh, s, k, t) puts a copy of title t into slot k of shelf s.
  function Shelve(sh: Shop, s: nat, k: nat, t: nat): Shop
    requires s in sh
  {
    var row: map<nat, nat> := sh[s][k := t];
    sh[s := row]
  }

  // A canvas: rows of pixels, each holding a color number. Cells(g, col) = the pixels
  // (row, column) of color col; Paint(g, r, c, col) gives pixel (r, c) the color col.
  type Canvas = seq<seq<nat>>

  ghost function Cells(g: Canvas, col: nat): set<(nat, nat)>
  {
    set r: nat, c: nat | r < |g| && c < |g[r]| && g[r][c] == col :: (r, c)
  }

  function Paint(g: Canvas, r: nat, c: nat, col: nat): Canvas
    requires r < |g| && c < |g[r]|
  {
    var row: seq<nat> := g[r][c := col];
    g[r := row]
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (a, b) in S;` for a comprehension of pairs changes the CONTEXT. The verifier knows
  // what membership means: (a, b) is in Copies(sh, t) exactly when the condition holds at a and b.
  // But it never invents a member: a fact that needs one (the set is not empty, its size is at
  // least 1) needs the member written down. Asserting the membership puts it in the proof.
  lemma R1_member(sh: Shop, s: nat, k: nat, t: nat)
    requires s in sh && k in sh[s] && sh[s][k] == t
    ensures |Copies(sh, t)| > 0
  {
    // ? assert Copies(sh, t) != {};
    assert (s, k) in Copies(sh, t);         // ◀ R1
  }

  // R2 · a set equation `assert S' == S + {x};` changes the CONTEXT. After a map update the
  // verifier does not compare the old and new comprehensions by itself; the assert makes it
  // compare them member by member (extensionality), and then it knows the size: |S + {x}| is
  // |S| + 1 when x !in S, and |S - {x}| is |S| - 1 when x in S. Both side conditions matter: the
  // `requires` that slot k was empty is what makes (s, k) new.
  lemma R2_grow(sh: Shop, s: nat, k: nat, t: nat)
    requires s in sh
    requires k !in sh[s]                                                  // ◀ R2
    ensures |Copies(Shelve(sh, s, k, t), t)| == |Copies(sh, t)| + 1
  {
    // ? assert (s, k) !in Copies(sh, t);
    assert Copies(Shelve(sh, s, k, t), t) == Copies(sh, t) + {(s, k)};    // ◀ R2
  }

  // ShelveOther: shelving title t changes no other title's places. A set equation as a lemma of
  // its own, with only the facts it needs in its context: Dafny proves it with an empty body.
  lemma ShelveOther(sh: Shop, s: nat, k: nat, t: nat, u: nat)
    requires s in sh && k !in sh[s] && u != t
    ensures Copies(Shelve(sh, s, k, t), u) == Copies(sh, u)
  {
  }

  // R3 · `forall u | R(u) { L(u); }` changes the CONTEXT: it calls the lemma L at every u at once,
  // and afterwards `forall u :: R(u) ==> (L's ensures at u)` is known. The verifier never applies
  // a lemma that is not called, so the sizes of the other titles' sets are unknown until then.
  lemma R3_others(sh: Shop, s: nat, k: nat, t: nat)
    requires s in sh && k !in sh[s]
    ensures forall u: nat :: u != t ==> |Copies(Shelve(sh, s, k, t), u)| == |Copies(sh, u)|
  {
    forall u: nat | u != t {
      ShelveOther(sh, s, k, t, u);          // ◀ R3
    }
  }

  // R4 · a forall statement with an `if` and a membership assert changes the GOAL. To show that no
  // pair satisfies the condition of a set of size 0, prove it pair by pair (`forall s, k | … ensures
  // …`). In the body, the bad case would make (s, k) a member; asserting that membership puts it in
  // the proof, where it contradicts the size 0 (R1's step, used against a set).
  lemma R4_none(sh: Shop, t: nat)
    requires |Copies(sh, t)| == 0
    ensures forall s: nat, k: nat :: s in sh && k in sh[s] ==> sh[s][k] != t
  {
    // ? assert Copies(sh, t) == {};
    forall s: nat, k: nat | s in sh && k in sh[s]
      ensures sh[s][k] != t
    {
      if sh[s][k] == t {
        assert (s, k) in Copies(sh, t);     // ◀ R4
      }
    }
  }

  // ==== Part W ===============================================================================

  // PaintCells: how Paint changes the pixels of ANY color u, in one set equation with an if on u:
  // the new color gains (r, c), the old color loses it, every other color keeps its pixels. Its
  // context is small (Paint's requires and one more fact), so the empty body verifies.
  lemma PaintCells(g: Canvas, r: nat, c: nat, col: nat, u: nat)
    requires r < |g| && c < |g[r]| && g[r][c] != col
    ensures Cells(Paint(g, r, c, col), u) ==
      if u == col then Cells(g, u) + {(r, c)} else if u == g[r][c] then Cells(g, u) - {(r, c)} else Cells(g, u)
  {
  }

  // W1 · R2 + R3: painting one pixel changes TWO counts. One forall statement calls PaintCells at
  // every color (R3); each color's size then follows from its set equation (R2), with + for the
  // new color and - for the old one.
  lemma W1_repaint(g: Canvas, r: nat, c: nat, col: nat)
    requires r < |g| && c < |g[r]| && g[r][c] != col
    ensures |Cells(Paint(g, r, c, col), col)| == |Cells(g, col)| + 1
    ensures |Cells(Paint(g, r, c, col), g[r][c])| == |Cells(g, g[r][c])| - 1
    ensures forall u: nat :: u != col && u != g[r][c] ==> |Cells(Paint(g, r, c, col), u)| == |Cells(g, u)|
  {
    // ? assert |Cells(Paint(g, r, c, col), col)| == |Cells(g, col)| + 1;
    forall u: nat {
      PaintCells(g, r, c, col, u);          // ◀ W1
    }
  }

  // W2 · R2 + R4: a title with exactly one copy, at (s, k), has no copy anywhere else. Taking the
  // known copy away leaves a set of size 0 (R2, with -); then any other copy would be a member
  // of it (R4).
  lemma W2_only_copy(sh: Shop, s: nat, k: nat, t: nat)
    requires s in sh && k in sh[s] && sh[s][k] == t
    requires |Copies(sh, t)| == 1
    ensures forall s2: nat, k2: nat :: s2 in sh && k2 in sh[s2] && sh[s2][k2] == t ==> s2 == s && k2 == k
  {
    assert |Copies(sh, t) - {(s, k)}| == 0;   // ◀ W2
    forall s2: nat, k2: nat | s2 in sh && k2 in sh[s2] && sh[s2][k2] == t
      ensures s2 == s && k2 == k
    {
      assert (s2, k2) in Copies(sh, t);       // ◀ W2
    }
  }
}

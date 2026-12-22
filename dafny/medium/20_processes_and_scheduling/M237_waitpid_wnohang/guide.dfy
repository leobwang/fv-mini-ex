/* Guide for M237 (waitpid(-1, WNOHANG) on a slot table).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not an
    `assert` is a broken alternative, there to show its error.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M237_waitpid_wnohang/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M237` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (wiki pages, not processes).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
datatypes and their discriminators `d.C?`, ghost functions, `modifies` and `old`).
*/
module M237Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A wiki keeps its pages in an array, and a page's number is its index. A page is Gone, or
  // Live(up, views, retired): `up` is the number of the page its "up" link points to, `views` a
  // counter, `retired` whether the page is marked retired.
  // Look is the answer of a search: Found(at), the page number found, or Missing.
  // RetiredPages(s): the set of numbers of the live, retired pages in s (ghost: specs only).
  datatype Page = Gone | Live(up: int, views: int, retired: bool)

  datatype Look = Found(at: int) | Missing

  ghost function RetiredPages(s: seq<Page>): set<int>
  {
    set k | 0 <= k < |s| && s[k].Live? && s[k].retired
  }

  // ==== Part R ===============================================================================

  // R1 · a result datatype with one `ensures r.C? ==> …` per outcome changes the GOAL LIST. At
  // each return only the clause of the constructor returned is a real goal: the others are
  // vacuous, since r.C? is false. A field such as r.at may appear only behind its r.Found?
  // guard. So every outcome must be returned exactly when its clause holds. The probe is a
  // broken alternative: answering Found where the page is Gone.
  method R1_result(a: array<Page>, i: int) returns (r: Look)
    requires 0 <= i < a.Length
    ensures r.Found? ==> r.at == i && a[i].Live?
    ensures r.Missing? ==> a[i] == Gone
  {
    if a[i].Live? { return Found(i); }            // ◀ R1
    r := Missing;
    // ? r := Found(i);
  }

  // R2 · `return` inside a loop, with a "none so far" invariant, changes the GOAL LIST. At the
  // return every ensures is a goal (so, by R1, the returned outcome's clause is the real one),
  // and the invariant is not checked on that pass. The invariant "no slot below i matches"
  // then gives two things with no step: at the return, that i is the LOWEST match; after the
  // loop (no return happened), at i = a.Length, that nothing matches. Facts about a set comprehension (membership, being {}) follow member by
  // member from the facts about the cells.
  method R2_first(a: array<Page>) returns (r: Look)
    ensures r.Found? ==> r.at in RetiredPages(a[..]) && forall k :: k in RetiredPages(a[..]) ==> r.at <= k
    ensures r.Missing? ==> RetiredPages(a[..]) == {}
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> !(a[k].Live? && a[k].retired)   // ◀ R2
    {
      if a[i].Live? && a[i].retired {
        // ? assert forall k :: 0 <= k < i ==> k !in RetiredPages(a[..]);
        return Found(i);
      }
    }
    // ? assert forall k :: 0 <= k < a.Length ==> !(a[k].Live? && a[k].retired);
    return Missing;
  }

  // R3 · a flag invariant `b <==> exists k :: 0 <= k < i && P(k)` changes the GOAL LIST. A loop
  // forgets b at the loop head, so the invariant says what b records: whether a match was seen
  // so far. Its two directions serve two different ensures: `==>` gives the `exists` (the
  // verifier finds the witness itself, from the invariant at i = a.Length), and `<==` gives the
  // `forall` when b is false.
  method R3_flag(a: array<Page>) returns (seen: bool)
    ensures seen ==> exists k :: 0 <= k < a.Length && a[k].Live? && a[k].views > 100
    ensures !seen ==> forall k :: 0 <= k < a.Length ==> !(a[k].Live? && a[k].views > 100)
  {
    seen := false;
    for i := 0 to a.Length
      invariant seen <==> exists k :: 0 <= k < i && a[k].Live? && a[k].views > 100   // ◀ R3
    {
      if a[i].Live? && a[i].views > 100 {
        seen := true;
      }
    }
  }

  // R4 · a write followed by `return` inside a loop changes the CONTEXT less than you might
  // expect. A loop forgets the cells of an array only if some pass of the body can write it and
  // then go round again. A write on a path that leaves the loop (return or break) does not
  // count, so at the loop head a[..] == old(a[..]) is still known, with no invariant. Without
  // the return, the loop writes and goes on, and that fact is gone. Read a field you need BEFORE
  // overwriting the cell: code cannot use old(), and a read after the write sees the new cell.
  // The second probe is that broken alternative.
  method R4_take(a: array<Page>) returns (r: Look, v: int)
    modifies a
    ensures r.Found? ==> (0 <= r.at < a.Length && old(a[r.at]).Live? &&
      a[r.at] == old(a[r.at]).(views := 0) && v == old(a[r.at]).views)
    ensures r.Missing? ==> a[..] == old(a[..])
  {
    for i := 0 to a.Length
    {
      // ? assert a[..] == old(a[..]);
      if a[i].Live? && a[i].retired {
        v := a[i].views;
        a[i] := a[i].(views := 0);
        // ? v := a[i].views;
        return Found(i), v;                       // ◀ R4
      }
    }
    return Missing, 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 in a loop of another shape: the live page with the most views (the lowest
  // number among equals), or Missing if no page is live. No early return: the answer so far is
  // carried from slot to slot in best and top (its view count), and decided after the loop.
  // best == -1 is a flag in another form ("no live page seen yet", R3), and each outcome has
  // its clause (R1).
  method W1_top(a: array<Page>) returns (r: Look)
    ensures r.Missing? ==> forall k :: 0 <= k < a.Length ==> a[k] == Gone
    ensures r.Found? ==> (0 <= r.at < a.Length && a[r.at].Live? &&
      forall k :: 0 <= k < a.Length && a[k].Live? ==> a[k].views <= a[r.at].views)
  {
    var best, top := -1, 0;
    for i := 0 to a.Length
      invariant -1 <= best < i                                                    // ◀ W1
      invariant best == -1 <==> forall k :: 0 <= k < i ==> a[k] == Gone           // ◀ W1
      invariant best >= 0 ==> a[best].Live? && a[best].views == top               // ◀ W1
      invariant forall k :: 0 <= k < i && a[k].Live? ==> a[k].views <= top        // ◀ W1
    {
      if a[i].Live? && (best == -1 || a[i].views > top) {
        best, top := i, a[i].views;
      }
    }
    // ? assert best == -1 ==> forall k :: 0 <= k < a.Length ==> a[k] == Gone;
    if best == -1 {
      return Missing;
    }
    return Found(best);
  }
}

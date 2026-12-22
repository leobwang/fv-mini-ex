/* Guide for H140 (IPC Call/ReplyRecv with one-shot reply capabilities).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/20_processes_and_scheduling/H140_ipc_call_reply_caps/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H140` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy anywhere and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on a step of a different shape (a tag moves between slots).
Assumed: Dafny basics (datatypes and update syntax `d.(f := v)`, ghost predicates and functions,
lemmas, recursive lemma calls, sequences and sequence update `s[k := v]`, `exists`/`forall`), and
the topic's mediums (a protocol as Init/Next with named steps, the obligations of an inductive
invariant, a trace induction).
*/
module H140Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A cloakroom for guests 0, 1 and 2. coat[g] says guest g's coat hangs in the cloakroom. tags
  // is the attendant's drawer of claim tags, three slots, each Blank or For(g): a tag that gets
  // guest g's coat back, once.
  datatype Tag = Blank | For(g: int)
  datatype Room = Room(coat: seq<bool>, tags: seq<Tag>)

  // Honest: every tag is for a guest whose coat hangs here (a tag never hands out nothing).
  ghost predicate Honest(w: Room)
  {
    && |w.coat| == 3 && |w.tags| == 3
    && forall k :: 0 <= k < 3 && w.tags[k].For? ==> 0 <= w.tags[k].g < 3 && w.coat[w.tags[k].g]
  }

  // Covered: every guest whose coat hangs here has a tag for it (no coat is stuck).
  ghost predicate Covered(w: Room)
  {
    |w.coat| == 3 && forall g :: 0 <= g < 3 && w.coat[g] ==> For(g) in w.tags
  }

  // Hand(w, k): hand back the coat that tag k is for, and tear the tag up.
  ghost function Hand(w: Room, k: int): Room
    requires 0 <= k < |w.tags|
  {
    if w.tags[k].For? && 0 <= w.tags[k].g < |w.coat|
    then Room(w.coat[w.tags[k].g := false], w.tags[k := Blank])
    else w.(tags := w.tags[k := Blank])
  }

  // Take(w, w', g): guest g hangs a coat and gets a tag in slot 0, which must be blank.
  ghost predicate Take(w: Room, w': Room, g: int)
  {
    && 0 <= g < |w.coat| && !w.coat[g] && |w.tags| > 0 && w.tags[0] == Blank
    && w' == Room(w.coat[g := true], w.tags[0 := For(g)])
  }

  // Swap(w, w', g): one step in two halves, like a ReplyRecv: hand back the coat of slot 0's
  // tag, then take guest g's coat into slot 0. Hand(w, 0) is the room in between.
  ghost predicate Swap(w: Room, w': Room, g: int)
  {
    |w.tags| > 0 && Take(Hand(w, 0), w', g)
  }

  // Good: the invariant of the cloakroom; no two slots hold a tag for the same guest.
  ghost predicate Good(w: Room)
  {
    && Honest(w) && Covered(w)
    && forall i, j :: 0 <= i < 3 && 0 <= j < 3 && i != j && w.tags[i].For? ==> w.tags[i] != w.tags[j]
  }

  // SwapStep: some guest swaps. A run of swaps starts from the empty cloakroom.
  ghost predicate SwapStep(w: Room, w': Room) { exists g :: Swap(w, w', g) }
  ghost predicate SwapRun(r: seq<Room>)
  {
    && |r| > 0 && r[0] == Room([false, false, false], [Blank, Blank, Blank])
    && forall j :: 0 <= j < |r| - 1 ==> SwapStep(r[j], r[j + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a one-shot conjunct, "no two slots hold a tag for the same guest", changes the CONTEXT
  // of a step lemma. Honest is true on every run but Hand does not keep it alone: from a room
  // with two tags for guest 0 (no run makes one, but Honest allows it: the first probe), handing
  // back slot 0's coat leaves slot 1's tag for guest 0, whose coat is gone (the second probe:
  // the room after it is not Honest). The fix is a fact about the OLD room that rules that room
  // out.
  lemma R1_hand(w: Room, k: int)
    requires Honest(w) && 0 <= k < 3
    requires forall i, j :: 0 <= i < 3 && 0 <= j < 3 && i != j && w.tags[i].For? ==> w.tags[i] != w.tags[j]   // ◀ R1
    ensures Honest(Hand(w, k))
  {
    // ? assert Honest(Room([true, false, false], [For(0), For(0), Blank]));
    // ? assert Hand(Room([true, false, false], [For(0), For(0), Blank]), 0) == Room([false, false, false], [Blank, For(0), Blank]);
  }

  // R2 · `assert ts[k := v][j] == x;` changes the CONTEXT: it gives `x in ts[k := v]`. Dafny
  // proves a goal `x in s` only from an index that holds x. After an update it knows the losing
  // direction by itself (a member of ts[k := v] is v or was in ts: the first probe), but not the
  // keeping one, not even for the value just written. For the new value the index is k. For an
  // old member x, `var j :| 0 <= j < |ts| && ts[j] == x;` names an index of x in ts (Dafny can,
  // because x in ts is known), and ts[k] != x makes j differ from k.
  lemma R2_new(ts: seq<Tag>, k: int, v: Tag)
    requires 0 <= k < |ts|
    ensures v in ts[k := v]
  {
    // ? assert forall y :: y in ts[k := v] ==> y in ts || y == v;
    assert ts[k := v][k] == v;   // ◀ R2
  }

  lemma R2_keep(ts: seq<Tag>, k: int, v: Tag, x: Tag)
    requires 0 <= k < |ts| && x in ts && ts[k] != x
    ensures x in ts[k := v]
  {
    var j :| 0 <= j < |ts| && ts[j] == x;
    // ? assert x in ts[k := v];
    assert ts[k := v][j] == x;   // ◀ R2
  }

  // R3 · `forall h | R(h) ensures Q(h) { … }` changes the CONTEXT: it proves Q(h) for an
  // arbitrary h with R(h), then knows forall h :: R(h) ==> Q(h). Covered of the new room is
  // such a forall, and each guest's tag needs its own witness, so the body proves it for one
  // guest h: a call to R2_keep for an old tag, an assert at the written slot for the new one.
  lemma R3_hand(w: Room, k: int)
    requires Good(w) && 0 <= k < 3
    ensures Covered(Hand(w, k))
  {
    var w' := Hand(w, k);
    forall h | 0 <= h < 3 && w'.coat[h]
      ensures For(h) in w'.tags
    {
      // ? assert For(h) in w.tags;
      R2_keep(w.tags, k, Blank, For(h));   // ◀ R3
    }
  }

  lemma R3_take(w: Room, w': Room, g: int)
    requires Good(w) && Take(w, w', g)
    ensures Covered(w')
  {
    forall h | 0 <= h < 3 && w'.coat[h]
      ensures For(h) in w'.tags
    {
      if h == g {
        assert w'.tags[0] == For(h);   // ◀ R3
      } else {
        R2_keep(w.tags, 0, For(g), For(h));   // ◀ R3
      }
    }
  }

  // R4 · `var g :| Swap(w, w', g);` changes the CONTEXT: it names the parameter of a step that
  // the requires only says exists, so step lemmas can be called at it. A two-half step is then
  // two lemma calls that meet at the room in between, Hand(w, 0): the first gives the fact
  // about it that the second requires. Facts that follow from the definition of Hand need no
  // lemma: Dafny unfolds Hand at the call (the first probe), and gets Honest and the no-twins
  // line of Hand(w, 0) by itself. Covered of it is what R3_hand adds (the second probe).
  lemma R4_swap(w: Room, w': Room)
    requires Good(w) && SwapStep(w, w')
    ensures Covered(w')
  {
    var g :| Swap(w, w', g);
    // ? assert Hand(w, 0).tags[0] == Blank;
    // ? assert Good(Hand(w, 0));
    R3_hand(w, 0);                // ◀ R4
    R3_take(Hand(w, 0), w', g);   // ◀ R4
  }

  // The step lemma for the run below: Swap keeps all of Good (the cloakroom's InvNext).
  lemma SwapGood(w: Room, w': Room)
    requires Good(w) && SwapStep(w, w')
    ensures Good(w')
  {
    R4_swap(w, w');
  }

  // R5 · in a lemma by induction along a run, a recursive call on k - 1 changes the CONTEXT: it
  // is the induction hypothesis, Good at r[k - 1]. SwapRun links r[k - 1] to r[k] by a Swap,
  // and the step lemma moves the fact across. At k == 0 the empty room is Good with no step.
  // R5_all then has the shape of a trace proof: a forall statement whose body is one call, so
  // it needs no ensures.
  lemma R5_at(r: seq<Room>, k: nat)
    requires SwapRun(r) && k < |r|
    ensures Good(r[k])
  {
    if k > 0 {
      R5_at(r, k - 1);              // ◀ R5
      SwapGood(r[k - 1], r[k]);     // ◀ R5
    }
  }

  lemma R5_all(r: seq<Room>)
    requires SwapRun(r)
    ensures forall k :: 0 <= k < |r| ==> Covered(r[k])
  {
    forall k | 0 <= k < |r| {
      R5_at(r, k);                  // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 on a move: the attendant moves the tag in slot 0 into the blank slot k. Each
  // tag is still in the drawer, at a new index if it was the one moved. In the forall
  // statement, `:|` names guest h's old index j (R2), and the assert names the new one.
  lemma W1_move(w: Room, k: int)
    requires Good(w) && 0 < k < 3 && w.tags[k] == Blank
    ensures Covered(w.(tags := w.tags[k := w.tags[0]][0 := Blank]))
  {
    var w' := w.(tags := w.tags[k := w.tags[0]][0 := Blank]);
    forall h | 0 <= h < 3 && w'.coat[h]
      ensures For(h) in w'.tags
    {
      var j :| 0 <= j < 3 && w.tags[j] == For(h);
      // ? assert w'.tags[j] == For(h);
      assert w'.tags[if j == 0 then k else j] == For(h);   // ◀ W1
    }
  }
}

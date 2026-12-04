/* Guide for M171 (Crash during redo: pageLSN makes redo idempotent).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M171_idempotent_redo_pagelsn/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M171` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (running maxima of numbers).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences, maps,
datatypes).
*/
module M171Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s is a sequence of numbers. Run(x, s, i) starts at x and takes the max with s[i], s[i + 1],
  // ..., s[|s| - 1], left to right: it counts UP from i, so its measure is |s| - i. Upto(x, s, m)
  // does the same for the first m numbers only: it counts DOWN, peeling off s[m - 1]. Neither is
  // ghost. d is a map from numbers to numbers.
  function Max(a: int, b: int): int { if a < b then b else a }

  function Run(x: int, s: seq<int>, i: nat): int
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then x else Run(Max(x, s[i]), s, i + 1)
  }

  function Upto(x: int, s: seq<int>, m: nat): int
    requires m <= |s|
  {
    if m == 0 then x else Max(Upto(x, s, m - 1), s[m - 1])
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases |s| - i` on a lemma changes the CONTEXT. With an empty body, Dafny proves a
  // lemma by automatic induction: it assumes the lemma's own ensures at every argument that is
  // SMALLER under the lemma's decreases. The default measure is the parameters in order, so for a
  // lemma about a function that counts up (i to i + 1) the hypothesis it needs, at i + 1, is not
  // smaller and is not assumed. Writing the function's own measure makes i + 1 smaller.
  lemma R1_up(x: int, s: seq<int>, i: nat)
    requires i <= |s|
    ensures x <= Run(x, s, i)
    decreases |s| - i                                                     // ◀ R1
  {
    // ? assert i < |s| ==> Max(x, s[i]) <= Run(Max(x, s[i]), s, i + 1);
  }

  // R2 · a lemma stated at an arbitrary middle point m changes the CONTEXT where it is called.
  // A statement about the end (all of s) is often not provable by induction as it stands: the
  // hypothesis at a smaller argument says nothing useful. Generalize it to every m: for a function
  // that counts DOWN on m (Upto), automatic induction on m proves it with an empty body and no
  // decreases. Then call it at the end point m = |s|.
  lemma R2_mid(x: int, s: seq<int>, m: nat)
    requires m <= |s|
    ensures Run(x, s, 0) == Run(Upto(x, s, m), s, m)
  {
    // ? assert 0 < m ==> Run(x, s, 0) == Run(Upto(x, s, m - 1), s, m - 1);
  }

  lemma R2_ends(x: int, s: seq<int>)
    ensures Run(x, s, 0) == Upto(x, s, |s|)
  {
    // ? assert Run(x, s, 0) == Upto(x, s, |s|);
    R2_mid(x, s, |s|);                                                    // ◀ R2
    // ? assert Run(Upto(x, s, |s|), s, |s|) == Upto(x, s, |s|);
  }

  // R3 · `forall k | k in d { L(k); }` changes the CONTEXT: it runs the lemma L at an arbitrary
  // key k, and afterwards `forall k :: k in d ==> (L's ensures at k)` is known. That is enough
  // for an equation between two map comprehensions over the same keys: the verifier compares
  // them key by key with no further step.
  lemma R3_maps(d: map<int, int>, s: seq<int>)
    ensures (map k | k in d :: Run(d[k], s, 0)) == (map k | k in d :: Upto(d[k], s, |s|))
  {
    forall k | k in d { R2_ends(d[k], s); }                               // ◀ R3
    // ? assert forall k :: k in d ==> Run(d[k], s, 0) == Upto(d[k], s, |s|);
  }

  // R4 · `var i :| P(i);` inside a forall statement changes the CONTEXT. A requires of the form
  // `forall k :: k in d ==> exists i :: P(k, i)` gives, at the forall statement's k, an exists
  // with no name. `var i :| P(k, i);` names a witness: afterwards P(k, i) is known, and i can be
  // an argument of a lemma call. With several statements in its body the forall statement needs
  // its own `ensures`.
  lemma R4_pick(d: map<int, int>, s: seq<int>)
    requires forall k :: k in d ==> exists i :: 0 <= i <= |s| && d[k] == Run(k, s, i)
    ensures forall k :: k in d ==> k <= d[k]
  {
    forall k | k in d
      ensures k <= d[k]
    {
      // ? assert exists i :: 0 <= i <= |s| && d[k] == Run(k, s, i);
      // ? var bad :| 0 <= bad <= |s| && d[k] == Upto(k, s, bad);
      var i :| 0 <= i <= |s| && d[k] == Run(k, s, i);
      R1_up(k, s, i);                                                     // ◀ R4
    }
  }

  // R5 · a lemma call before an `exists` goal changes the CONTEXT: the verifier never invents a
  // witness, it tries only terms already in the proof. R2_ends's ensures mentions
  // Upto(x, s, |s|), so after the call the exists is found at m = |s| with no assert.
  lemma R5_witness(x: int, s: seq<int>)
    ensures exists m :: 0 <= m <= |s| && Run(x, s, 0) == Upto(x, s, m)
  {
    // ? assert exists m :: 0 <= m <= |s| && Run(x, s, 0) == Upto(x, s, m);
    R2_ends(x, s);                                                        // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R3: an equation between a map comprehension and a map, key by key, when each
  // key's value comes with an exists. The forall statement gets an ensures (its body has two
  // statements), names the witness (R4) and calls a lemma at it; the map equation then follows
  // key by key (R3).
  lemma W1_lift(d: map<int, int>, s: seq<int>)
    requires forall k :: k in d ==> exists i :: 0 <= i <= |s| && d[k] == Run(k, s, i)
    ensures (map k | k in d :: Max(k, d[k])) == d
  {
    forall k | k in d
      ensures Max(k, d[k]) == d[k]
    {
      var i :| 0 <= i <= |s| && d[k] == Run(k, s, i);
      R1_up(k, s, i);                                                     // ◀ W1
    }
    // ? assert (map k | k in d :: Max(k, d[k])).Keys == d.Keys;
  }
}

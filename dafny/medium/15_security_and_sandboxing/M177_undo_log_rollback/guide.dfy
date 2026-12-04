/* Guide for M177 (Undo log restores the file tree).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M177_undo_log_rollback/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M177` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no file trees, no paths).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive ghost functions, sequences and
slices, maps), and `{:induction false}` with a recursive lemma call as the induction hypothesis
(M032).
*/
module M177Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A counter and a log of adjustments to it. Bump(x, ks) adds the numbers of ks to x FRONT to
  // back (oldest first) and returns (final value, log): for each adjustment k it records the undo
  // -k, putting the record for ks[0] in FRONT of the log of the rest. Like the exercise's Run, it
  // returns a pair, and its log is built front-first.
  ghost function Bump(x: int, ks: seq<int>): (int, seq<int>)
    decreases |ks|
  {
    if |ks| == 0 then (x, [])
    else
      var rest := Bump(x + ks[0], ks[1..]);
      (rest.0, [-ks[0]] + rest.1)
  }

  // Unwind(x, log) adds the numbers of log to x BACK to front (newest first): it peels off the
  // LAST record and recurses on the rest, carrying the value. Like the exercise's Rollback.
  ghost function Unwind(x: int, log: seq<int>): int
    decreases |log|
  {
    if |log| == 0 then x else Unwind(x + log[|log| - 1], log[..|log| - 1])
  }

  // ==== Part R ===============================================================================

  // R1 · map update `m[k := v]` and removal `m - {k}` change the CONTEXT: k is a key of
  // m[k := v] with value v, k is not a key of m - {k}, and every other key keeps its membership
  // and value. Two maps are equal when they have the same keys with the same values, and the
  // verifier checks that key by key with no step. So a write is undone by its BEFORE-IMAGE:
  // write the old value back if k was a key, remove k if it was not. Removing k restores m only
  // when k was absent: drop the requires and the ensures is false.
  lemma R1_undo_new_key(m: map<int, int>, k: int, v: int)
    requires k !in m        // ◀ R1
    ensures m[k := v] - {k} == m
  {
  }

  method R1_maps(m: map<int, int>, k: int, v: int)
  {
    var w := m[k := v];
    // ? assert w[k] == v;
    // ? assert k in m ==> w[k := m[k]] == m;
    // ? assert w - {k} == m;
  }

  // R2 · `assert ([a] + log)[..|log|] == [a] + log[..|log| - 1];` changes the CONTEXT. A
  // function that peels off the LAST element (Unwind) unfolds on [a] + log to its last record
  // and the front part ([a] + log)[..|log|]. The verifier does not see by itself that this front
  // part is again "a record in front of a log", [a] + log[..|log| - 1]; the assert makes it
  // compare the two sequences element by element (extensionality). The last record itself is
  // known with no step.
  lemma R2_peel(x: int, a: int, log: seq<int>)
    requires |log| > 0
    ensures Unwind(x, [a] + log) == Unwind(x + log[|log| - 1], [a] + log[..|log| - 1])
  {
    // ? assert ([a] + log)[|log|] == log[|log| - 1];
    assert ([a] + log)[..|log|] == [a] + log[..|log| - 1];   // ◀ R2
  }

  // R3 · induction on a log whose STATE argument changes: `decreases |log|` changes the GOAL
  // LIST, the recursive call the CONTEXT. The recursive call passes x + log[|log| - 1], not x,
  // and the default measure compares the parameters in order, x first, so it cannot show the
  // call is smaller: `decreases |log|` replaces it by the log's length. The call itself is the
  // induction hypothesis ({:induction false}: nothing supplies it otherwise).
  lemma {:induction false} R3_shift(x: int, d: int, log: seq<int>)
    ensures Unwind(x + d, log) == Unwind(x, log) + d
    decreases |log|                                       // ◀ R3
  {
    if |log| > 0 {
      R3_shift(x + log[|log| - 1], d, log[..|log| - 1]);  // ◀ R3
    }
  }

  // R4 · induction on a front-recursive function that returns a pair. For |ks| > 0, Bump(x, ks)
  // unfolds by itself: its .0 is the .0 of the recursive result, its .1 that result's log with
  // one record put in front. That changes the CONTEXT with no step. The induction hypothesis is
  // the lemma at the recursive call's arguments, (x + ks[0], ks[1..]): a recursive call. (The
  // decreases is needed here too, as in R3.)
  lemma {:induction false} R4_log_length(x: int, ks: seq<int>)
    ensures |Bump(x, ks).1| == |ks|
    decreases |ks|
  {
    if |ks| > 0 {
      // ? assert Bump(x, ks).1 == [-ks[0]] + Bump(x + ks[0], ks[1..]).1;
      R4_log_length(x + ks[0], ks[1..]);   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: Unwind of a log with one record a put in FRONT. Unwind undoes the records
  // newest first, so the front record is applied LAST: Unwind(x, [a] + log) is Unwind(x, log)
  // and then + a. Induction on the log (R3); in the case |log| > 0 the R2 step splits [a] + log.
  lemma {:induction false} W1_front_last(x: int, a: int, log: seq<int>)
    ensures Unwind(x, [a] + log) == Unwind(x, log) + a
    decreases |log|                                                 // ◀ W1
  {
    if |log| > 0 {
      assert ([a] + log)[..|log|] == [a] + log[..|log| - 1];        // ◀ W1
      W1_front_last(x + log[|log| - 1], a, log[..|log| - 1]);       // ◀ W1
    }
  }
}

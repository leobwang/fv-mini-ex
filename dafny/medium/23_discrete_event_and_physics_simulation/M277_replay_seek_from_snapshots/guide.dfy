/* Guide for M277 (Replay seek: restore a periodic snapshot and re-simulate).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M277_replay_seek_from_snapshots/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M277` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a water tank, a paper ledger).
Assumed: Dafny basics (functions, lemmas and lemma calls, `requires`/`ensures`, `for` loops with
invariants, sequences and slices, maps, multisets).
*/
module M277Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A water tank. Pour(w, d): the litres after adding d litres (d < 0: draining) to a tank that
  // holds w; it cannot go below empty. Level(w, ds): the litres after all the changes ds, in order.
  function Pour(w: int, d: int): int { if w + d < 0 then 0 else w + d }

  // Level takes the FIRST change off, applies it to w, and goes on with the rest.
  function Level(w: int, ds: seq<int>): int
    decreases |ds|
  {
    if ds == [] then w else Level(Pour(w, ds[0]), ds[1..])
  }

  // A ruler of length n with a label at every third mark: the label at mark k reads 2 * k.
  ghost predicate Labels(m: map<int, int>, n: int)
  {
    forall k :: 0 <= k <= n && k % 3 == 0 ==> k in m && m[k] == 2 * k
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (xs + ys)[1..] == xs[1..] + ys;` changes the CONTEXT. Level(w, xs + ys) unfolds
  // to Level(Pour(w, xs[0]), (xs + ys)[1..]). To the verifier that slice and xs[1..] + ys are
  // different texts until the assert makes it compare them element by element (extensionality).
  lemma R1_unfold(w: int, xs: seq<int>, ys: seq<int>)
    requires xs != []
    ensures Level(w, xs + ys) == Level(Pour(w, xs[0]), xs[1..] + ys)
  {
    // ? assert (xs + ys)[0] == xs[0];
    // ? assert Level(w, xs + ys) == Level(Pour(w, xs[0]), (xs + ys)[1..]);
    assert (xs + ys)[1..] == xs[1..] + ys;             // ◀ R1
  }

  // R2 · a recursive lemma call at a CHANGED start value changes the CONTEXT: the lemma's ensures
  // for the shorter list ds[1..] becomes known (the induction hypothesis). Level goes on from
  // Pour(w, ds[0]), not from w, so that is the start value the call must be about.
  // ({:induction false} turns off Dafny's automatic induction, which would make the call for us.)
  lemma {:induction false} R2_more(w: int, v: int, ds: seq<int>)
    requires w <= v
    ensures Level(w, ds) <= Level(v, ds)
    decreases |ds|
  {
    if ds != [] {
      // ? assert Level(w, ds) == Level(Pour(w, ds[0]), ds[1..]);
      // ? assert Level(w, ds) <= Level(v, ds);
      R2_more(Pour(w, ds[0]), Pour(v, ds[0]), ds[1..]);   // ◀ R2
    }
  }

  // R3 · a forall about the keys of a map changes the CONTEXT. A lookup m[k] has the goal `k in m`.
  // Labels(m, n) gives it, and the value, at every key that is in range and divisible by 3.
  // x / 3 * 3 is x rounded down to a multiple of 3; the verifier knows its range and remainder.
  lemma R3_lookup(m: map<int, int>, n: int, x: int)
    requires 0 <= x <= n
    requires Labels(m, n)                              // ◀ R3
    ensures x / 3 * 3 in m && m[x / 3 * 3] == 2 * (x / 3 * 3)
  {
    // ? assert x - 2 <= x / 3 * 3 <= x;
    // ? assert x / 3 * 3 % 3 == 0;
    // ? assert x in m;
  }

  // R4 · `ghost book` (a ghost parameter) changes the GOAL LIST: compiled code may not read it, so
  // v must come from something else, here from part, a real parameter that a `requires` ties to a
  // slice of book. (Try `v := book[from + i];`: rejected before verification.)
  method R4_ghost(ghost book: seq<int>, from: nat, part: seq<int>, i: nat) returns (v: int)
    requires from + |part| <= |book| && i < |part|
    requires part == book[from .. from + |part|]       // ◀ R4
    ensures v == book[from + i]
  {
    v := part[i];
  }

  // R5 · `assert s[..k + 1] == s[..k] + [s[k]];` changes the CONTEXT. A fact about `u + [x]` (here
  // the built-in multiset(u + v) == multiset(u) + multiset(v)) applies only to a sequence written
  // in that form. The assert says that the longer prefix is one.
  lemma R5_prefix(s: seq<int>, k: nat)
    requires k < |s|
    ensures multiset(s[..k + 1]) == multiset(s[..k]) + multiset{s[k]}
  {
    assert s[..k + 1] == s[..k] + [s[k]];              // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: whatever the changes xs did before, the changes ys leave at least what they
  // would leave in a tank that was empty. Induction on xs: unfold one change off the front (R1),
  // then call the lemma at the level after that change (R2). With xs == [] only ys is left, and
  // R2_more compares the start values 0 and w.
  lemma {:induction false} W1_tail(w: int, xs: seq<int>, ys: seq<int>)
    requires 0 <= w
    ensures Level(0, ys) <= Level(w, xs + ys)
    decreases |xs|
  {
    if xs == [] {
      assert xs + ys == ys;                            // ◀ W1
      R2_more(0, w, ys);                               // ◀ W1
    } else {
      assert (xs + ys)[1..] == xs[1..] + ys;           // ◀ W1
      W1_tail(Pour(w, xs[0]), xs[1..], ys);            // ◀ W1
    }
  }

  // W2 · R5 + a lemma call: W1_tail speaks about Level(w, xs + ys). To use it on a prefix of s,
  // write the prefix as such a sum (R5), then call it with s[..k] for xs and [s[k]] for ys.
  lemma W2_last(w: int, s: seq<int>, k: nat)
    requires 0 <= w && k < |s|
    ensures Level(0, [s[k]]) <= Level(w, s[..k + 1])
  {
    assert s[..k + 1] == s[..k] + [s[k]];              // ◀ W2
    W1_tail(w, s[..k], [s[k]]);                        // ◀ W2
  }

  // W3 · R4 + a loop: a paper ledger book is ghost. Known in code: low0, a lower bound for the
  // entries before `from`, and part, the entries from `from` up to `to`. The loop runs over part
  // from 0, but its invariant speaks about book: after i entries of part, the first from + i
  // entries of book are done. At i == 0 that is what low0 promises, at i == |part| it is the goal.
  method W3_lowest(ghost book: seq<int>, from: nat, ghost to: nat, low0: int, part: seq<int>)
    returns (low: int)
    requires from <= to <= |book| && part == book[from .. to]
    requires forall j :: 0 <= j < from ==> low0 <= book[j]
    ensures forall j :: 0 <= j < to ==> low <= book[j]
  {
    low := low0;
    for i := 0 to |part|
      invariant forall j :: 0 <= j < from + i ==> low <= book[j]   // ◀ W3
    {
      // ? assert part[i] == book[from + i];
      if part[i] < low { low := part[i]; }
    }
    // ? assert from + |part| == to;
  }
}

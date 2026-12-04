/* Guide for M078 (Subset sum).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M078_subset_sum_table/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M078` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a frog on a number line: no
items, no masks, no target).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, ghost functions, `if`), `x :| P(x)` (E026, recapped in R2),
`seq(n, i requires … => e)` (M033, recapped in R5), a `forall` statement with an `ensures` (M010).
*/
module M078Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A frog starts at 0 on a number line. Each second it rests (false) or hops d to the right
  // (true). Pos(d, h) is where it is after the choices h, in order. Like the exercise's Picked,
  // it is recursive on the LAST choice: Pos(d, h) is defined from Pos(d, h[..|h| - 1]).
  ghost function Pos(d: nat, h: seq<bool>): nat {
    if |h| == 0 then 0 else Pos(d, h[..|h| - 1]) + (if h[|h| - 1] then d else 0)
  }

  // Lands(d, k, x): some k choices take the frog to x. A predicate that wraps an `exists`.
  ghost predicate Lands(d: nat, k: nat, x: nat) {
    exists h: seq<bool> :: |h| == k && Pos(d, h) == x
  }

  // ==== Part R ===============================================================================

  // R1 · an `exists` goal changes the GOAL: some value must make the body true, and the verifier
  // tries only terms already in the proof; it never invents a witness. `assert P(t);` puts the
  // term t in, and the `exists` follows. Here Lands(d, 1, d) needs a 1-choice sequence that ends
  // at d: [true] (one hop). The probes ask about 0 choices, where the only sequence is [] and the
  // verifier needs no help in either direction.
  lemma R1_witness(d: nat)
    ensures Lands(d, 1, d)
  {
    assert Pos(d, [true]) == d;                                        // ◀ R1
    // ? assert Lands(d, 0, 0);
    // ? assert !Lands(d, 0, 1);
  }

  // R2 · `var h :| P(h);` (assign such that; recap of E026) changes the CONTEXT: from a known
  // `exists h :: P(h)` it names one such h, and afterwards P(h) is known and NOTHING else about h.
  // It first adds the goal that such an h exists (here the requires gives it).
  lemma R2_name(d: nat, k: nat, x: nat)
    requires Lands(d, k, x)
  {
    var h :| |h| == k && Pos(d, h) == x;
    // ? assert Pos(d, h) == x;
    // ? assert k > 0 ==> !h[0];
  }

  // R3 · `assert (h + [b])[..k] == h;` (with k == |h|) changes the CONTEXT: it puts the longer
  // sequence h + [b] into the proof, a witness one choice longer (R1), with its prefix h. The
  // probe shows that Pos(d, h + [b]) == Pos(d, h) + (b's hop) is known even before the step:
  // what the postcondition lacks without it is the witness term, not the arithmetic.
  lemma R3_extend(d: nat, k: nat, x: nat)
    requires Lands(d, k, x)
    ensures Lands(d, k + 1, x + d)
  {
    var h :| |h| == k && Pos(d, h) == x;
    // ? assert Pos(d, h + [true]) == x + d;
    assert (h + [true])[..k] == h;                                     // ◀ R3
  }

  // R4 · a witness one choice SHORTER. h has k + 1 choices; its prefix h[..k] is a witness for k
  // choices, at Pos(d, h[..k]). Pos(d, h) unfolds to exactly that prefix by itself, but the
  // verifier still needs the term Pos(d, h[..k]) in the proof to use it as a witness (R1). An
  // assert of the one-level unfolding puts it in. It changes the CONTEXT.
  lemma R4_shorten(d: nat, k: nat, x: nat)
    requires Lands(d, k + 1, x)
    ensures Lands(d, k, x) || (d <= x && Lands(d, k, x - d))
  {
    var h :| |h| == k + 1 && Pos(d, h) == x;
    // ? assert Lands(d, k, Pos(d, h[..k]));
    assert Pos(d, h) == Pos(d, h[..k]) + (if h[k] then d else 0);      // ◀ R4
  }

  // R5 · `seq(n, x requires … => e)` (recap of M033 R1) changes the CONTEXT: the length n and
  // every element e at x are known. The lambda body is checked on its own, for EVERY x, so
  // indexing another sequence inside it needs a `requires` that bounds x; that requires must then
  // hold for every x below n. Here each entry of b says whether a or its left neighbour in a is
  // true.
  method R5_row(a: seq<bool>) returns (b: seq<bool>)
    ensures |b| == |a|
    ensures forall x :: 0 <= x < |a| ==> (b[x] <==> a[x] || (x >= 1 && a[x - 1]))
  {
    b := seq(|a|, x
      requires 0 <= x < |a|                                            // ◀ R5
      => a[x] || (x >= 1 && a[x - 1]));
    // ? assert |a| > 2 ==> (b[2] <==> a[2] || a[1]);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: how k + 1 choices follow from k. The frog is at x after k + 1 choices
  // exactly when it was at x after k (and rested) or at x - d after k (and hopped). One `if` per
  // known fact, each naming a witness with :| (R2): the long sequence gives its prefix (R4), a
  // short one is extended by false or by true (R3).
  lemma W1_step(d: nat, k: nat, x: nat)
    ensures Lands(d, k + 1, x) <==> Lands(d, k, x) || (d <= x && Lands(d, k, x - d))
  {
    if Lands(d, k + 1, x) {
      var h :| |h| == k + 1 && Pos(d, h) == x;
      assert Pos(d, h) == Pos(d, h[..k]) + (if h[k] then d else 0);    // ◀ W1
    }
    if Lands(d, k, x) {
      var h :| |h| == k && Pos(d, h) == x;
      assert (h + [false])[..k] == h;                                  // ◀ W1
    }
    if d <= x && Lands(d, k, x - d) {
      var h :| |h| == k && Pos(d, h) == x - d;
      assert (h + [true])[..k] == h;                                   // ◀ W1
    }
  }

  // W2 · R5 + W1: one row to the next. row[x] says whether the frog can be at x after k choices;
  // next must say the same for k + 1. Build next with a comprehension (R5), then prove it right
  // for every x with ONE forall statement that calls W1 at x. Its `ensures` says what is proved
  // for each x, and that is proved with W1's ensures as a plain fact at x. Without it (the bare
  // form `forall x | … { W1_step(d, k, x); }`) Dafny concludes W1's ensures for all x as ONE
  // quantified fact, used only where its trigger matches. Dafny picks that trigger itself; hover
  // the forall (or run `dafny verify --show-hints`) to see
  //   Selected triggers: {Lands(d, k, _t#0), Lands(d, k, x)} where _t#0 := x - d
  // _t#0 is a stand-in name for the subterm x - d, and the braces hold ONE trigger of two terms:
  // both must be in the proof for the same x. The goal's term Lands(d, k + 1, x) is not in it, so
  // the goal does not fire the fact, and here the postcondition fails.
  method W2_next(d: nat, k: nat, row: seq<bool>) returns (next: seq<bool>)
    requires forall x :: 0 <= x < |row| ==> (row[x] <==> Lands(d, k, x))
    ensures |next| == |row|
    ensures forall x :: 0 <= x < |row| ==> (next[x] <==> Lands(d, k + 1, x))
  {
    next := seq(|row|, x requires 0 <= x < |row| => row[x] || (d <= x && row[x - d]));
    forall x | 0 <= x < |row|
      ensures next[x] <==> Lands(d, k + 1, x)                          // ◀ W2
    {
      W1_step(d, k, x);
    }
  }
}

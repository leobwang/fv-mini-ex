/* Guide for M259 (Physical journal replay is idempotent).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M259_journal_replay_idempotent/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M259` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a cafe's orders, no disk).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices).
*/
module M259Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A cafe's order list ns: each order is a cup size (a nat). Three ways to count the orders of
  // size x:
  // Cups(ns, x) peels the LAST order: Cups(ns[..|ns| - 1], x), plus 1 if the last order is x.
  function Cups(ns: seq<nat>, x: nat): nat {
    if |ns| == 0 then 0 else Cups(ns[..|ns| - 1], x) + (if ns[|ns| - 1] == x then 1 else 0)
  }

  // CupsF(ns, x) peels the FIRST order: 1 if ns[0] is x, plus CupsF(ns[1..], x).
  function CupsF(ns: seq<nat>, x: nat): nat {
    if |ns| == 0 then 0 else (if ns[0] == x then 1 else 0) + CupsF(ns[1..], x)
  }

  // CupsFBack, already proved (as LastWriteFront is in the exercise): CupsF peels the FRONT,
  // and this lemma peels it at the BACK instead. Its proof identifies ns[1..][..|ns| - 2] with
  // ns[..|ns| - 1][1..], the same orders ns[1] .. ns[|ns| - 2].
  lemma {:induction false} CupsFBack(ns: seq<nat>, x: nat)
    requires |ns| > 0
    ensures CupsF(ns, x) == CupsF(ns[..|ns| - 1], x) + (if ns[|ns| - 1] == x then 1 else 0)
  {
    if |ns| > 1 {
      assert ns[1..][..|ns| - 2] == ns[..|ns| - 1][1..];
      CupsFBack(ns[1..], x);
    }
  }

  // Tally(acc, ns, x) is a hand clicker that shows acc and is clicked once per order of size x,
  // front to back. The running value is the FIRST parameter and it changes:
  // Tally(acc, ns, x) is Tally(acc + (1 or 0), ns[1..], x).
  function Tally(acc: nat, ns: seq<nat>, x: nat): nat
    decreases ns
  {
    if |ns| == 0 then acc else Tally(acc + (if ns[0] == x then 1 else 0), ns[1..], x)
  }

  // A tally board: one clicker per cup size in xs, all started at 0 (Board), or the counts
  // CupsF written up directly (BoardF). Both are sequences of length |xs|.
  function Board(ns: seq<nat>, xs: seq<nat>): seq<nat> {
    seq(|xs|, j requires 0 <= j < |xs| => Tally(0, ns, xs[j]))
  }

  function BoardF(ns: seq<nat>, xs: seq<nat>): seq<nat> {
    seq(|xs|, j requires 0 <= j < |xs| => CupsF(ns, xs[j]))
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the prefix `R1_bound(ns[..|ns| - 1], x);` (induction from the BACK)
  // changes the CONTEXT: the lemma's own ensures at ns[..|ns| - 1] becomes known. A function that
  // peels the last element unfolds one step by itself (first probe), to the same function at
  // ns[..|ns| - 1]; the call supplies the fact there (second probe). The call sits under
  // `if |ns| > 0`. ns[..|ns| - 1] is a slice of ns, so Dafny's default measure accepts it: no
  // `decreases` is needed. `{:induction false}` keeps Dafny from making the call by itself.
  lemma {:induction false} R1_bound(ns: seq<nat>, x: nat)
    ensures Cups(ns, x) <= |ns|
  {
    if |ns| > 0 {
      // ? assert Cups(ns, x) == Cups(ns[..|ns| - 1], x) + (if ns[|ns| - 1] == x then 1 else 0);
      // ? assert Cups(ns[..|ns| - 1], x) <= |ns| - 1;
      R1_bound(ns[..|ns| - 1], x);   // ◀ R1
    }
  }

  // R2 · `decreases ns` changes the GOAL LIST: every recursive call must make ns smaller, in place
  // of the default measure, the parameters in order (acc first). The call passes a new acc, which
  // is not smaller (it may grow), so the default measure fails; ns[1..] is shorter than ns.
  lemma {:induction false} R2_clicker(acc: nat, ns: seq<nat>, x: nat)
    ensures Tally(acc, ns, x) == acc + CupsF(ns, x)
    decreases ns   // ◀ R2
  {
    if |ns| > 0 {
      R2_clicker(acc + (if ns[0] == x then 1 else 0), ns[1..], x);
    }
  }

  // R3 · `assert ns[..n][..k] == ns[..k];` (a prefix of a prefix) and `assert ns[..|ns|] == ns;`
  // (the prefix of full length) change the CONTEXT. The verifier knows the lengths agree (probe),
  // but to rewrite Cups of one slice into Cups of the other it needs the two sequences EQUAL.
  // The assert makes it compare them element by element (extensionality); afterwards a function
  // applied to one is the same function applied to the other.
  lemma R3_prefix(ns: seq<nat>, n: nat, k: nat, x: nat)
    requires k <= n <= |ns|
    ensures Cups(ns[..n][..k], x) == Cups(ns[..k], x)
    ensures Cups(ns[..|ns|], x) == Cups(ns, x)
  {
    // ? assert |ns[..n][..k]| == |ns[..k]|;
    assert ns[..n][..k] == ns[..k];   // ◀ R3
    assert ns[..|ns|] == ns;          // ◀ R3
  }

  // R4 · `forall j: nat | j < |xs| ensures A[j] == B[j] { … }` (a forall statement) changes the
  // CONTEXT: the body proves the ensures for one arbitrary j (here with a lemma call at j), and
  // afterwards `forall j :: j < |xs| ==> A[j] == B[j]` is known. Two sequences of the same
  // length that agree at every index are equal, and the verifier concludes `A == B` from that
  // by itself (extensionality): the lengths here are known (probe).
  lemma R4_board(ns: seq<nat>, xs: seq<nat>)
    ensures Board(ns, xs) == BoardF(ns, xs)
  {
    // ? assert |Board(ns, xs)| == |BoardF(ns, xs)|;
    forall j: nat | j < |xs|
      ensures Board(ns, xs)[j] == BoardF(ns, xs)[j]
    {
      R2_clicker(0, ns, xs[j]);   // ◀ R4
    }
  }

  // R5 · `assert P(t);` before an `exists` goal (a witness) changes the CONTEXT: the verifier
  // never invents a witness, it only tries terms already in the proof. Asserting the property at
  // a concrete list puts that list in, and the `exists` follows. The verifier computes CupsF on a
  // literal list (it peels the front of [3, 5, 3] down to []); it does not compute Cups there,
  // because it cannot see what [3, 5, 3][..2] is (probe).
  lemma R5_two()
    ensures exists ns: seq<nat> :: CupsF(ns, 3) == 2
  {
    // ? assert Cups([3, 5, 3], 3) == 2;
    assert CupsF([3, 5, 3], 3) == 2;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + a bridge lemma: the two counts agree. Induction from the back (R1), because Cups
  // peels the last order. CupsF peels the first, so the bridge CupsFBack, which peels CupsF at
  // the back, brings the goal into the shape of the induction hypothesis: both sides are then
  // "the count of ns[..|ns| - 1], plus 1 if the last order is x". Both calls are needed.
  lemma {:induction false} W1_same(ns: seq<nat>, x: nat)
    ensures Cups(ns, x) == CupsF(ns, x)
  {
    if |ns| > 0 {
      CupsFBack(ns, x);                // ◀ W1
      W1_same(ns[..|ns| - 1], x);      // ◀ W1
    }
  }

  // W2 · R1 + R3: the first k orders contain at most as many orders of size x as the whole list.
  // Induction from the back with k fixed. While k < |ns|, the prefix ns[..k] is also a prefix
  // of ns[..|ns| - 1], so the call is on that list with the same k; the slices need R3's assert.
  // At k == |ns| there is no call: the prefix is the whole list (R3's second form).
  lemma {:induction false} W2_prefix(ns: seq<nat>, k: nat, x: nat)
    requires k <= |ns|
    ensures Cups(ns[..k], x) <= Cups(ns, x)
  {
    if k < |ns| {
      assert ns[..|ns| - 1][..k] == ns[..k];   // ◀ W2
      W2_prefix(ns[..|ns| - 1], k, x);         // ◀ W2
    } else {
      assert ns[..k] == ns;                    // ◀ W2
    }
  }
}

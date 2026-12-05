/* Guide for M232 (Tiled K-loop with zero-padded tail equals the naive dot product).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M232_tiled_dot_zero_padding/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M232` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on egg cartons (no Dot, no LoadTile, no Acc).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, sequences, recursive functions, helper
lemmas called from a proof).
*/
module M232Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An egg farm weighs its eggs: w[i] is egg i's weight in grams. Mass(w, n) is the weight of the
  // first n eggs. The eggs are packed in order into cartons of CARTON = 12 slots. Carton(w, c) is
  // carton c: slot k holds egg c * CARTON + k when there is such an egg, and is empty (0 g)
  // otherwise, so the last carton may be partly empty and cartons past the end are all empty.
  // Shipped(w, c) is the weight of the first c cartons, each weighed as a whole, and Boxes(n) is
  // the number of cartons n eggs need.
  const CARTON: int := 12

  function Mass(w: seq<int>, n: int): int
    requires 0 <= n <= |w|
    decreases n
  {
    if n == 0 then 0 else Mass(w, n - 1) + w[n - 1]
  }

  function Min(x: int, y: int): int { if x < y then x else y }

  function Carton(w: seq<int>, c: int): seq<int>
    requires c >= 0
  {
    seq(CARTON, k requires 0 <= k < CARTON => if k < |w| - c * CARTON then w[c * CARTON + k] else 0)
  }

  function Shipped(w: seq<int>, c: int): int
    requires c >= 0
    decreases c
  {
    if c == 0 then 0 else Shipped(w, c - 1) + Mass(Carton(w, c - 1), CARTON)
  }

  function Boxes(n: int): int { (n + CARTON - 1) / CARTON }

  // ==== Part R ===============================================================================

  // R1 · a masked `seq(n, k requires 0 <= k < n => if … then … else 0)` changes the CONTEXT:
  // its length and every slot are known with no step. A slot is the egg when the mask holds and
  // 0 when it does not, and a carton past the last egg is all zeros.
  lemma R1_slot(w: seq<int>, c: int, k: int)
    requires c >= 0 && 0 <= k < CARTON
  {
    // ? assert |Carton(w, c)| == CARTON;
    if c * CARTON + k < |w| {
      // ? assert Carton(w, c)[k] == w[c * CARTON + k];
    } else {
      // ? assert Carton(w, c)[k] == 0;
    }
  }

  // R2 · a clamped bound `Min(n, |w|)` changes the GOAL. Every application Mass(w, n) adds the
  // goal 0 <= n <= |w| (Mass's requires), so a statement about a position that may pass the end
  // is not even well-formed. Clamping to |w| makes it hold for every n >= 0, and the clamped mass
  // grows by the next egg, or by 0 past the end, with no step.
  lemma R2_clamp(w: seq<int>, n: int)
    requires n >= 0
    ensures Mass(w, Min(n + 1, |w|)) == Mass(w, Min(n, |w|)) + (if n < |w| then w[n] else 0)
  {
    // ? var bad := Mass(w, n + 1);
    // ? assert 0 <= Min(n + 1, |w|) <= |w|;
  }

  // R3 · `{:induction false}` with a recursive call on a smaller int changes the CONTEXT. With
  // the attribute, the lemma's own ensures at a smaller argument is known only where the body
  // calls it: the call is the induction hypothesis, and `decreases n` its termination measure.
  // Here: if every egg weighs at least 50 g, the first n eggs weigh at least 50 * n.
  lemma {:induction false} R3_heavy(w: seq<int>, n: int)
    requires 0 <= n <= |w|
    requires forall i :: 0 <= i < |w| ==> w[i] >= 50
    ensures Mass(w, n) >= 50 * n
    decreases n
  {
    if n > 0 {
      // ? assert Mass(w, n - 1) >= 50 * (n - 1);
      R3_heavy(w, n - 1);   // ◀ R3
    }
  }

  // R4 · a lemma call at a chosen argument, `L(w, 24);`, changes the CONTEXT: L's ensures at
  // that argument becomes known, and L's requires there becomes a goal. A lemma proved for every
  // n is used at the one n you need.
  lemma R4_two_dozen(w: seq<int>)
    requires |w| >= 24
    requires forall i :: 0 <= i < |w| ==> w[i] >= 50
    ensures Mass(w, 24) >= 1200
  {
    R3_heavy(w, 24);   // ◀ R4
  }

  // R5 · a ceil-div count `(n + CARTON - 1) / CARTON` changes nothing you must prove: division
  // by a constant is linear arithmetic, so its bounds are known with no step. Boxes(n) cartons
  // hold at least n eggs, so clamping their slots to n gives n.
  lemma R5_boxes(n: int)
    requires n >= 0
    ensures Min(Boxes(n) * CARTON, n) == n
  {
    // ? assert Boxes(n) * CARTON >= n;
    // ? assert Boxes(n) * CARTON < n + CARTON;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: one FULL carton, slot by slot. If carton c holds 12 real eggs, its first j
  // slots weigh what eggs c * CARTON .. c * CARTON + j - 1 weigh. Induction on j: the recursive
  // call at j - 1; that slot j - 1 is the egg (R1) needs no step.
  lemma {:induction false} W1_full(w: seq<int>, c: int, j: int)
    requires c >= 0 && (c + 1) * CARTON <= |w| && 0 <= j <= CARTON
    ensures Mass(Carton(w, c), j) == Mass(w, c * CARTON + j) - Mass(w, c * CARTON)
    decreases j
  {
    if j > 0 {
      // ? assert Carton(w, c)[j - 1] == w[c * CARTON + j - 1];
      W1_full(w, c, j - 1);   // ◀ W1
    }
  }

  // W2 · R3 + R4 + W1: the first c cartons, all full, weigh what their eggs weigh. Induction on
  // c: the recursive call at c - 1, then W1 at carton c - 1 with every slot (j = CARTON).
  lemma {:induction false} W2_cartons(w: seq<int>, c: int)
    requires c >= 0 && c * CARTON <= |w|
    ensures Shipped(w, c) == Mass(w, c * CARTON)
    decreases c
  {
    if c > 0 {
      W2_cartons(w, c - 1);   // ◀ W2
      W1_full(w, c - 1, CARTON);   // ◀ W2
    }
  }

  // W3 · R5 + W2: when the eggs fill whole cartons (|w| a multiple of 12), Boxes(|w|) cartons
  // weigh all the eggs: W2 at c = Boxes(|w|). That Boxes(|w|) * CARTON == |w| needs no step.
  // For any other |w| the last carton is partly empty and W2's requires fails there.
  lemma W3_all_full(w: seq<int>)
    requires |w| % CARTON == 0
    ensures Shipped(w, Boxes(|w|)) == Mass(w, |w|)
  {
    // ? assert Boxes(|w|) * CARTON == |w|;
    W2_cartons(w, Boxes(|w|));   // ◀ W3
  }
}

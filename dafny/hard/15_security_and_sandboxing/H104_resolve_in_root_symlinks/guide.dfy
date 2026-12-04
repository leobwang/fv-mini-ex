/* Guide for H104 (RESOLVE_IN_ROOT with symlinks).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/15_security_and_sandboxing/H104_resolve_in_root_symlinks/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H104` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no paths, no strings, no maps).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops, sequences and slices,
datatypes and `match`, ghost functions), M172's done + remaining invariant, and M173's induction
by a recursive lemma call under {:induction false}, generalized to an arbitrary start.
*/
module H104Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Out: what a run on a budget returns: Done(v) with a value, or Spin when the budget ran out.
  datatype Out = Done(v: int) | Spin

  // Split(w, acc, fuel): work through the list w front to back, counting in acc. A positive
  // item k is replaced, in front of the rest, by two copies of k - 1; that costs one unit of
  // fuel, and with no fuel left the run gives Spin. Any other item adds 1 to acc. A split makes
  // the list LONGER, so only the pair (fuel, length of w) goes down at every step.
  ghost function Split(w: seq<int>, acc: int, fuel: nat): Out
    decreases fuel, |w|
  {
    if |w| == 0 then Done(acc)
    else if w[0] > 0 then
      if fuel == 0 then Spin else Split([w[0] - 1, w[0] - 1] + w[1..], acc, fuel - 1)
    else Split(w[1..], acc + 1, fuel)
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases fuel, |w|` on a while loop changes the GOAL LIST: every pass must make the
  // pair smaller in lexicographic order (fuel goes down, or fuel stays and w gets shorter). With
  // no decreases Dafny guesses |w| from the guard, which a split pass makes longer.
  method R1_count(ws: seq<int>, fuel0: nat) returns (n: int)
  {
    var w := ws;
    var fuel := fuel0;
    n := 0;
    while |w| > 0
      decreases fuel, |w|   // ◀ R1
    {
      if w[0] > 0 {
        if fuel == 0 {
          return;
        }
        w := [w[0] - 1, w[0] - 1] + w[1..];
        fuel := fuel - 1;
      } else {
        w := w[1..];
        n := n + 1;
      }
    }
  }

  // R2 · the invariant `Split(w, n, fuel) == Split(ws, 0, fuel0)` changes the GOAL LIST: it is
  // M172's done + remaining form with the budget as one more piece of state. Finishing from
  // (w, n, fuel) gives the answer; one pass is one unfolding of Split. The early return in the
  // budget-out branch is checked against the ensures, where the invariant says the run is Spin.
  method R2_count(ws: seq<int>, fuel0: nat) returns (r: Out)
    ensures r == Split(ws, 0, fuel0)
  {
    var w := ws;
    var fuel := fuel0;
    var n := 0;
    while |w| > 0
      invariant Split(w, n, fuel) == Split(ws, 0, fuel0)   // ◀ R2
      decreases fuel, |w|
    {
      if w[0] > 0 {
        if fuel == 0 {
          // ? assert Split(w, n, fuel) == Spin;
          return Spin;
        }
        w := [w[0] - 1, w[0] - 1] + w[1..];
        fuel := fuel - 1;
      } else {
        w := w[1..];
        n := n + 1;
      }
    }
    r := Done(n);
  }

  // R3 · `decreases fuel, |w|` on a lemma changes the GOAL LIST: each recursive call (an
  // induction hypothesis, M173's R1) must be at a smaller pair. Write the function's own
  // measure. Without it the default measure (the parameters in order) fails at the call on the
  // longer, split list. The body has one branch per case of Split, each calling the lemma
  // where Split continues; with no fuel left in the split case Split is Spin and nothing is due.
  lemma {:induction false} R3_nonneg(w: seq<int>, acc: int, fuel: nat)
    requires acc >= 0
    ensures Split(w, acc, fuel).Done? ==> Split(w, acc, fuel).v >= 0
    decreases fuel, |w|   // ◀ R3
  {
    if |w| > 0 {
      if w[0] > 0 {
        if fuel > 0 {
          R3_nonneg([w[0] - 1, w[0] - 1] + w[1..], acc, fuel - 1);
        }
      } else {
        R3_nonneg(w[1..], acc + 1, fuel);
      }
    }
  }

  // R4 · calling the general lemma at the fixed start changes the CONTEXT, as M173's R2: one item
  // after acc = 0 the run is at acc = 1, so a lemma about acc = 0 alone has no usable induction
  // hypothesis. The general lemma's requires is a goal at the call (acc = 0 satisfies it; the
  // second probe does not).
  lemma R4_fixed(ws: seq<int>, fuel: nat)
    ensures Split(ws, 0, fuel).Done? ==> Split(ws, 0, fuel).v >= 0
  {
    R3_nonneg(ws, 0, fuel);   // ◀ R4
    // ? R3_nonneg(ws, -1, fuel);
    if |ws| > 0 && ws[0] <= 0 {
      // ? assert Split(ws, 0, fuel) == Split(ws[1..], 0, fuel);
      // ? assert Split(ws, 0, fuel) == Split(ws[1..], 1, fuel);
    }
  }

  // R5 · the induction call `R5_mono(…, f - 1, g - 1);` in the costly case changes the CONTEXT:
  // two budgets f <= g step down together, so the hypothesis compares the two runs one hop
  // later. In that branch f > 0 is known (the f-run is Done, not Spin), hence g > 0.
  lemma {:induction false} R5_mono(w: seq<int>, acc: int, f: nat, g: nat)
    requires f <= g && Split(w, acc, f).Done?
    ensures Split(w, acc, g) == Split(w, acc, f)
    decreases f, |w|
  {
    if |w| > 0 {
      if w[0] > 0 {
        // ? assert f > 0;
        R5_mono([w[0] - 1, w[0] - 1] + w[1..], acc, f - 1, g - 1);   // ◀ R5
      } else {
        R5_mono(w[1..], acc + 1, f, g);
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4 under a hypothesis about every item: with no positive item, nothing is ever
  // split, so Split(ws, 0, fuel) is Done(|ws|) whatever the budget. Generalize the start (R4) to
  // any acc, prove that by induction on w (R3, here |w| alone goes down), then call it at 0.
  // The requires over all items is used at w[0] by itself, and holds for w[1..] at the call.
  lemma {:induction false} W1_gen(w: seq<int>, acc: int, fuel: nat)
    requires forall i :: 0 <= i < |w| ==> w[i] <= 0
    ensures Split(w, acc, fuel) == Done(acc + |w|)
    decreases |w|
  {
    if |w| > 0 {
      // ? assert w[0] <= 0;
      W1_gen(w[1..], acc + 1, fuel);   // ◀ W1
    }
  }

  lemma W1_fixed(ws: seq<int>, fuel: nat)
    requires forall i :: 0 <= i < |ws| ==> ws[i] <= 0
    ensures Split(ws, 0, fuel) == Done(|ws|)
  {
    W1_gen(ws, 0, fuel);   // ◀ W1
  }
}

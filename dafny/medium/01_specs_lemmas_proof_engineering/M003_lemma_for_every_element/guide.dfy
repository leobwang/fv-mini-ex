/* Guide for M003 (Lemma for every element).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M003_lemma_for_every_element/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M003` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers of two, no mapped seq).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences, `forall` expressions).
*/
module M003Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Twice(n) = 2 * n, written as a recursion that adds 2 per step.
  function Twice(n: nat): nat { if n == 0 then 0 else Twice(n - 1) + 2 }

  // Tri(n) = 0 + 1 + ... + n, recursing one step back.
  function Tri(n: nat): nat { if n == 0 then 0 else Tri(n - 1) + n }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `L(n - 1);` under `{:induction false}` changes the CONTEXT: the
  // lemma's `ensures` at n - 1 becomes known, which is the induction hypothesis. Dafny would
  // otherwise try induction by itself; `{:induction false}` turns that off, so the proof is the
  // call you write. The call is allowed because n - 1 < n (the lemma terminates).
  lemma {:induction false} R1_twice(n: nat)
    ensures Twice(n) == 2 * n
  {
    if n > 0 {
      // ? assert Twice(n - 1) == 2 * (n - 1);
      R1_twice(n - 1);          // ◀ R1
    }
  }

  // Without `{:induction false}` Dafny finds the same induction by itself: this lemma verifies
  // with an empty body. That is why the exercise's lemma carries the attribute.
  lemma R1_auto(n: nat)
    ensures Twice(n) == 2 * n
  {
  }

  // R2 · induction on the DISTANCE between two arguments. With `requires m <= n`, the recursive call
  // must keep the requires (so it sits under `if m < n`) and must terminate. `decreases e` changes
  // the GOAL LIST: every recursive call must make e smaller (and keep it >= 0). Dafny's default
  // for a lemma is its parameters in order (here m, then n): a call at (m, n - 1) decreases that by
  // itself, a call at (m + 1, n) does not, so this lemma names the distance n - m.
  lemma {:induction false} R2_tri_mono(m: nat, n: nat)
    requires m <= n
    ensures Tri(m) <= Tri(n)
    decreases n - m             // ◀ R2
  {
    // ? R2_tri_mono(m + 1, n);
    if m < n { R2_tri_mono(m + 1, n); }   // ◀ R2
  }

  // R3 · `forall x | R(x) ensures Q(x) { L(x); }` (a forall STATEMENT) changes the CONTEXT: it proves
  // Q(x) for an arbitrary x with R(x), using the body, and afterwards `forall x :: R(x) ==> Q(x)`
  // is known. The body is where a lemma is called "for every element": a call outside it is about
  // one element only.
  lemma R3_every(t: seq<nat>)
    ensures forall k :: 0 <= k < |t| ==> Twice(t[k]) == 2 * t[k]
  {
    // ? assert forall k :: 0 <= k < |t| ==> Twice(t[k]) == 2 * t[k];
    forall k | 0 <= k < |t| ensures Twice(t[k]) == 2 * t[k] {
      R1_twice(t[k]);           // ◀ R3
    }
  }

  // R4 · a forall statement with TWO bound variables, `forall i, j | 0 <= i < j < |t| ensures …`,
  // changes the CONTEXT the same way, for every pair. Inside the body the verifier knows
  // 0 <= i < j < |t|, and every `requires` of the lemma that quantifies over pairs holds at (i, j).
  lemma R4_pairs(t: seq<nat>)
    requires forall i, j :: 0 <= i < j < |t| ==> t[i] < t[j]
    ensures forall i, j :: 0 <= i < j < |t| ==> Twice(t[i]) + 2 <= Twice(t[j])
  {
    forall i, j | 0 <= i < j < |t| ensures Twice(t[i]) + 2 <= Twice(t[j]) {
      // ? assert t[i] < t[j];
      R1_twice(t[i]);           // ◀ R4
      R1_twice(t[j]);           // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: in a sorted seq, Tri of every element is at most Tri of the last element.
  //   one bound variable k; the requires (all pairs) at (k, |t| - 1) gives t[k] <= t[|t| - 1];
  //   the body calls the two-argument lemma of R2 at that pair.
  lemma W1_last(t: seq<nat>)
    requires |t| > 0
    requires forall i, j :: 0 <= i < j < |t| ==> t[i] <= t[j]
    ensures forall k :: 0 <= k < |t| ==> Tri(t[k]) <= Tri(t[|t| - 1])
  {
    forall k | 0 <= k < |t| ensures Tri(t[k]) <= Tri(t[|t| - 1]) {
      // ? assert t[k] <= t[|t| - 1];
      R2_tri_mono(t[k], t[|t| - 1]);   // ◀ W1
    }
  }
}

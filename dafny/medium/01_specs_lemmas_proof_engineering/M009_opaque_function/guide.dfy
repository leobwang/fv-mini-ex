/* Guide for M009 (Opaque function).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M009_opaque_function/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M009` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no AllNonNeg, no absolute values).
Assumed: Dafny basics (lemmas, methods, `requires`/`ensures`, `for` loops with invariants,
sequences).
*/
module M009Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Small(x): x is a digit pair, 0 .. 99. Opaque: outside a `reveal`, the verifier knows only the
  // name Small, not the body.
  opaque predicate Small(x: int) { 0 <= x < 100 }

  // AllBelow(s, b): every element of s is less than b. Opaque, like the exercise's predicate.
  opaque ghost predicate AllBelow(s: seq<int>, b: int) { forall i :: 0 <= i < |s| ==> s[i] < b }

  // The interface of AllBelow: two facts, each proved by revealing the body (R1). The methods
  // below reason about AllBelow through these lemmas only, never through its body.
  lemma BelowNil(b: int)
    ensures AllBelow([], b)
  {
    reveal AllBelow();
  }

  lemma BelowAppend(s: seq<int>, b: int, x: int)
    requires AllBelow(s, b) && x < b
    ensures AllBelow(s + [x], b)
  {
    reveal AllBelow();
  }

  // ==== Part R ===============================================================================

  // R1 · `reveal Small();` changes the CONTEXT: from this line on, the body of the opaque Small is
  // known, for every Small(...) in the context and in the goals. Before it, Small(x) is a fact
  // about a name only, so neither the requires nor the ensures says anything about x.
  lemma R1_half(x: int)
    requires Small(x)
    ensures Small(x / 2)
  {
    // ? assert x < 100;
    reveal Small();             // ◀ R1
    // ? assert 0 <= x;
  }

  // The same reveal for one fact only: `assert F by { reveal Small(); }` proves F with the body
  // known, and the reveal ends with the block.
  lemma R1_local()
    ensures Small(7)
  {
    assert Small(7) by { reveal Small(); }    // ◀ R1
    // ? assert Small(8);
  }

  // R2 · calling an interface lemma changes the CONTEXT: its ensures becomes known at the call,
  // and nothing else. The body of Small stays hidden in the caller, even though the lemma revealed
  // it inside its own body: a reveal never leaks out of a lemma body (to its callers) or out of
  // an `assert F by { … }`.
  lemma R2_quarter(x: int)
    requires Small(x)
    ensures Small(x / 4)
  {
    R1_half(x);                 // ◀ R2
    R1_half(x / 2);             // ◀ R2
    // ? assert x / 4 < 100;
  }

  // R3 · `r := r + [v]` changes the CONTEXT: the new r is one longer, keeps every old element at its
  // index, and has v last. A loop that builds r by appending carries `|r| == i`: without it the
  // verifier knows nothing about r's length, so r[k] in the other invariant may be out of range.
  method R3_doubles(n: nat) returns (r: seq<int>)
    ensures |r| == n
    ensures forall k :: 0 <= k < n ==> r[k] == 2 * k
  {
    r := [];
    for i := 0 to n
      invariant |r| == i                                  // ◀ R3
      invariant forall k :: 0 <= k < i ==> r[k] == 2 * k
    {
      r := r + [2 * i];
      // ? assert r[i] == 2 * i;
    }
  }

  // R4 · an invariant over an opaque predicate, `invariant AllBelow(r, b)`, changes the GOAL LIST
  // as any invariant does, but its goals can only be met through the interface lemmas: one call
  // before the loop proves it on entry, and one call on the OLD r, before the append, proves it is
  // maintained. Inside the loop, AllBelow(r, b) is known, yet its body is not.
  method R4_zeros(n: nat, b: int) returns (r: seq<int>)
    requires b > 0
    ensures AllBelow(r, b)
  {
    r := [];
    BelowNil(b);                // ◀ R4
    for i := 0 to n
      invariant AllBelow(r, b)  // ◀ R4
    {
      // ? assert forall k :: 0 <= k < |r| ==> r[k] < b;
      // ? assert AllBelow(r + [0], b);
      BelowAppend(r, b, 0);     // ◀ R4
      r := r + [0];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: keep the elements of a that are below b, in order. The result is not one
  // element per index, so the length invariant is a bound, not an equation.
  //   before the loop: the empty interface lemma (R2, R4);
  //   invariants: r is no longer than the scanned part (R3), and AllBelow(r, b) (R4);
  //   in the body: when a[i] is kept, call the append lemma on the old r, then append (R2, R4).
  method W1_keep(a: array<int>, b: int) returns (r: seq<int>)
    ensures |r| <= a.Length
    ensures AllBelow(r, b)
  {
    r := [];
    BelowNil(b);                    // ◀ W1
    for i := 0 to a.Length
      invariant |r| <= i            // ◀ W1
      invariant AllBelow(r, b)      // ◀ W1
    {
      if a[i] < b {
        BelowAppend(r, b, a[i]);    // ◀ W1
        r := r + [a[i]];
      }
    }
  }
}

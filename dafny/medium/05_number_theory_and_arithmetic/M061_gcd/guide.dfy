/* Guide for M061 (GCD by Euclid).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M061_gcd/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M061` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (congruence mod 3, not divisors).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, loops with invariants, `exists`,
`ghost predicate`, `%` and `/`).
*/
module M061Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Cong3(a, b): a and b leave the same remainder mod 3, i.e. a - b is a multiple of 3. Like the
  // exercise's predicate it is an `exists` over every int, so it is `ghost`, and the verifier never
  // finds a k for it by itself: each proof of Cong3 names k.
  ghost predicate Cong3(a: int, b: int) { exists k :: a - b == 3 * k }

  // ==== Part R ===============================================================================

  // R1 · a witness for an `exists` goal changes the GOAL. To prove `exists k :: P(k)` the verifier
  // needs a term t with P(t) in front of it; it does not invent one. `assert P(t);` puts P(t) in the
  // CONTEXT, and the `exists` follows. With `/` and `%` the witness is often the quotient: for a
  // modulus m > 0 the verifier knows x == m * (x / m) + x % m and 0 <= x % m < m.
  lemma R1_witness(x: int)
    ensures Cong3(x, x % 3)
  {
    // ? assert Cong3(x, x % 3);
    // ? assert x == 3 * (x / 3) + x % 3;
    // ? assert 0 <= x % 3 < 3;
    assert x - x % 3 == 3 * (x / 3);   // ◀ R1
  }

  // R2 · `var k :| P(k);` (assign such that) changes the CONTEXT: it names a k with P(k), which an
  // `exists k :: P(k)` in the context guarantees (the verifier checks that one exists). The probe
  // before it shows the `exists` is already known, but with no name for k. The step is the repack
  // that needs that name: the witness for b - a is a term in k (R1). Without the `:|` line, k does
  // not exist and the step would not even resolve.
  lemma R2_unpack(a: int, b: int)
    requires Cong3(a, b)
    ensures Cong3(b, a)
  {
    // ? assert exists k :: a - b == 3 * k;
    var k :| a - b == 3 * k;
    // ? assert a - b == 3 * k;
    assert b - a == 3 * (-k);          // ◀ R2
  }

  // R3 · `forall t | R(t) ensures Q(t) { L(t); }` (a forall STATEMENT) changes the CONTEXT: it
  // proves Q(t) for an arbitrary t with R(t), by calling the lemma at t, and afterwards
  // `forall t :: R(t) ==> Q(t)` is known. A lemma about ONE value becomes a fact about EVERY value.
  // Without the range `| R(t)`, it proves Q(t) for every t (Q may be an `<==>`).
  lemma R3_forall(b: int)
    ensures forall t :: Cong3(t, b) ==> Cong3(b, t)
  {
    // ? assert forall t :: Cong3(t, b) ==> Cong3(b, t);
    forall t | Cong3(t, b) ensures Cong3(b, t) {
      // ? assert Cong3(t, b);
      R2_unpack(t, b);                 // ◀ R3
    }
  }

  // R4 · using a `forall` fact at one value. A fact `forall t :: A(t) <==> B(t)` in the CONTEXT is
  // used at a value v when v's terms appear; to get A(v) from it, the verifier must know B(v).
  // Here the goal Cong3(a, x) is the left side at t = a, so the step supplies the right side
  // Cong3(a, a), with witness 0 (R1).
  lemma R4_use(a: int, x: int)
    requires forall t :: Cong3(t, x) <==> Cong3(t, a)
    ensures Cong3(a, x)
  {
    assert a - a == 3 * 0;             // ◀ R4
    // ? assert Cong3(a, a);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1, both directions of an `<==>` about ONE value t: adding 3 to x does not change
  // which t are congruent to x. Each direction sits under an `if` on its left side: unpack that
  // side's witness (R2), then repack the other side with a witness computed from it (R1).
  lemma W1_step(t: int, x: int)
    ensures Cong3(t, x) <==> Cong3(t, x + 3)
  {
    if Cong3(t, x) {
      var k :| t - x == 3 * k;
      assert t - (x + 3) == 3 * (k - 1);   // ◀ W1
    }
    if Cong3(t, x + 3) {
      var k :| t - (x + 3) == 3 * k;
      assert t - x == 3 * (k + 1);         // ◀ W1
    }
  }

  // W2 · a loop whose invariant is quantified over EVERY value t: "the set of t congruent to x
  // never changes". One pass keeps it by R3 (a forall statement calling W1 at every t, BEFORE x is
  // updated, so it talks about the old x and the new x). After the loop, R4 uses it at t = a.
  method W2_climb(a: int, n: nat) returns (x: int)
    ensures Cong3(a, x)
    ensures forall t :: Cong3(t, a) ==> Cong3(t, x)
  {
    x := a;
    var i := 0;
    while i < n
      invariant forall t :: Cong3(t, x) <==> Cong3(t, a)        // ◀ W2
    {
      forall t ensures Cong3(t, x) <==> Cong3(t, x + 3) {
        W1_step(t, x);                                          // ◀ W2
      }
      x, i := x + 3, i + 1;
    }
    // ? assert Cong3(a, x);
    assert a - a == 3 * 0;                                      // ◀ W2
  }
}

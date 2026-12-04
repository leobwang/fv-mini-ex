/* Guide for M067 (Short division of a bignum).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M067_bignum_short_division/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M067` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects (no digit values,
no division of a digit sequence). There is no Part W: the exercise itself is the combination.
Assumed: Dafny basics (methods, `for` loops with invariants, sequences and slices), M020's
extensionality step, and M060's entries (what the verifier knows about `/` and `%`, MulLe, lemma
calls at chosen arguments, a case split).
*/
module M067Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // SumSq(s) = the sum of the squares of the elements of s. Like the exercise's Val it peels off
  // the LAST element, and it is ghost: specs, invariants and asserts may use it, code may not.
  ghost function SumSq(s: seq<nat>): nat {
    if |s| == 0 then 0 else SumSq(s[..|s| - 1]) + s[|s| - 1] * s[|s| - 1]
  }

  // MulLe (from M060): multiplying by c >= 0 keeps the order. Empty body.
  lemma MulLe(a: int, b: int, c: int)
    requires a <= b && c >= 0
    ensures a * c <= b * c
  {
  }

  // Carry: move the whole units of w + x into h. An identity on bare variables, with the
  // decomposition of w + x by m as its requires. Empty body.
  lemma Carry(h: int, m: int, w: int, x: int, y: int, z: int)
    requires y * m + z == w + x
    ensures (h + y) * m + z == h * m + w + x
  {
  }

  // ==== Part R ===============================================================================

  // R1 · `q := q + [x]` changes the CONTEXT: afterwards |q| is one more, the old elements are
  // unchanged and the new last element is x. A last-peeling function such as SumSq unfolds on
  // q + [x] with no step. What the verifier does NOT keep across the loop is anything about q:
  // its length and a bound on every element built so far are invariants.
  method R1_append(n: nat, c: nat) returns (q: seq<nat>)
    requires c >= 1
    ensures |q| == n
    ensures forall k :: 0 <= k < |q| ==> q[k] < c
  {
    q := [];
    for i := 0 to n
      invariant |q| == i                                   // ◀ R1
      invariant forall k :: 0 <= k < |q| ==> q[k] < c      // ◀ R1
    {
      // ? assert (q + [i % c])[..i] == q;
      // ? assert SumSq(q + [i % c]) == SumSq(q) + (i % c) * (i % c);
      q := q + [i % c];
    }
  }

  // R2 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT (M020). A slice is not an append:
  // to unfold SumSq(a[..i + 1]) one element, the verifier needs "a[..i + 1] without its last
  // element is a[..i]", and only this extensionality assert makes it compare the two element by
  // element. After the loop, `assert a[..|a|] == a;` turns the invariant at i = |a| into a fact
  // about a itself.
  method R2_slice(a: seq<nat>) returns (s: nat)
    ensures s == SumSq(a)
  {
    s := 0;
    for i := 0 to |a|
      invariant s == SumSq(a[..i])
    {
      // ? assert SumSq(a[..i + 1]) == SumSq(a[..i]) + a[i] * a[i];
      assert a[..i + 1][..i] == a[..i];        // ◀ R2
      s := s + a[i] * a[i];
    }
    // ? assert s == SumSq(a[..|a|]);
    assert a[..|a|] == a;                      // ◀ R2
  }

  // R3 · a bound on a quotient changes the GOAL: the verifier gets `t / k <= b` by itself from a
  // PRODUCT bound with the divisor k as a factor (`t <= k * b`), and `t / k < c` from `t < k * c`.
  // So the work is that product bound, a nonlinear fact it gives up on: get it from one MulLe call
  // that compares a factor with the divisor. Here the high part of a product a * b with a < k is
  // below c. One call: a second nonlinear fact in the same place can make it give up again.
  lemma R3_quotient_bound(a: nat, b: nat, k: nat, c: nat)
    requires a < k && b < c
    ensures (a * b) / k < c
  {
    // ? assert a * b <= k * b;
    // ? MulLe(b, c, k);
    MulLe(a, k, b);                            // ◀ R3
    // ? assert (a * b) / k <= b;
  }

  // R4 · a step lemma on bare variables changes the CONTEXT at its call: write the update
  // identity with plain parameters for the quotient and the remainder (y, z in Carry) and the
  // decomposition as the requires; call it at `t / m` and `t % m`, where its requires is the
  // decomposition the verifier already knows (M060). The loop keeps u * SumSq of the prefix as h
  // whole units of m plus a remainder w < m. Like the exercise's loop, its context also holds a
  // quotient bound (here R3's fact at the loop's terms). With that bound in context, the
  // verifier gives up on the value invariant unless the step lemma supplies the identity.
  method R4_step_lemma(a: seq<nat>, u: nat, m: nat, c: nat) returns (h: nat, w: nat)
    requires m >= 1 && forall k :: 0 <= k < |a| ==> a[k] < c
    ensures w < m && h * m + w == u * SumSq(a)
  {
    h, w := 0, 0;
    for i := 0 to |a|
      invariant w < m
      invariant h * m + w == u * SumSq(a[..i])
    {
      var t := w + u * (a[i] * a[i]);
      R3_quotient_bound(w, a[i], m, c);
      assert a[..i + 1][..i] == a[..i];
      // ? Carry(h, m, w, u * (a[i] * a[i]), t % m, t / m);
      Carry(h, m, w, u * (a[i] * a[i]), t / m, t % m);   // ◀ R4
      // ? assert (h + t / m) * m + t % m == u * SumSq(a[..i + 1]);
      h, w := h + t / m, t % m;
    }
    assert a[..|a|] == a;
  }
}

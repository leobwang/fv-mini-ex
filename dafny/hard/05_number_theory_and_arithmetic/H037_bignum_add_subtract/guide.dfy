/* Guide for H037 (Bignum addition and subtraction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal:
    `tools/check-file dafny/hard/05_number_theory_and_arithmetic/H037_bignum_add_subtract/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H037` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
    To see WHICH goal ran out of resource (R5), add `--isolate-assertions` to that command.
Part R: one entry per construct the exercise needs, on the guide's own objects (no digit values,
no carries into a digit sequence).
Part W: entries combined, on objects that are not the exercise's.
Assumed: Dafny basics (methods, lemmas, `for` loops with invariants, sequences and slices), and
M060's entries (what the verifier knows about `/` and `%`, MulLe, lemma calls at chosen arguments).
*/
module H037Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tot(s) = the sum of the elements of s. Like the exercise's Value it peels off the FIRST
  // element: Tot(s) is defined from s[0] and Tot(s[1..]). It is ghost.
  ghost function Tot(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Tot(s[1..]) }

  // Prod(s) = the product of the elements of s, also peeling the first one; Prod([]) == 1.
  ghost function Prod(s: seq<nat>): nat { if |s| == 0 then 1 else s[0] * Prod(s[1..]) }

  // Pw(m, e) = m^e.
  function Pw(m: nat, e: nat): nat { if e == 0 then 1 else m * Pw(m, e - 1) }

  function Min(x: int, y: int): int { if x <= y then x else y }

  // MulLe (from M060): multiplying by c >= 0 keeps the order. Empty body.
  lemma MulLe(a: int, b: int, c: int)
    requires a <= b && c >= 0
    ensures a * c <= b * c
  {
  }

  // A fact about t / m on bare variables, with an empty body (R4).
  lemma QuotScaled(t: int, m: int, P: int)
    requires m >= 2 && 0 <= t < 3 * m && P >= 0
    ensures (t / m) * P <= 2 * P
  {
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (s + t)[1..] == s[1..] + t;` changes the CONTEXT, and with {:induction false}
  // the recursive call is the induction hypothesis. Tot peels the first element, so Tot(s + t)
  // unfolds to (s + t)[0] and Tot((s + t)[1..]) by itself, but the verifier does not see that
  // (s + t)[1..] is s[1..] + t: the assert makes it compare the two element by element. Then the
  // call on s[1..] gives Tot(s[1..] + t). For an empty s, s + t is t, again by extensionality.
  lemma {:induction false} R1_append(s: seq<int>, t: seq<int>)
    ensures Tot(s + t) == Tot(s) + Tot(t)
  {
    if |s| == 0 {
      assert s + t == t;                     // ◀ R1
    } else {
      // ? assert Tot(s + t) == (s + t)[0] + Tot((s + t)[1..]);
      assert (s + t)[1..] == s[1..] + t;     // ◀ R1
      R1_append(s[1..], t);                  // ◀ R1
    }
  }

  // R2 · `assert s[..j] == s[..i] + s[i..j];` changes the CONTEXT. A slice is not an append:
  // R1's lemma talks about `u + v`, and s[..j] is not written that way. The extensionality
  // assert says it is, and then the call at (s[..i], s[i..j]) applies.
  lemma R2_slice(s: seq<int>, i: nat, j: nat)
    requires i <= j <= |s|
    ensures Tot(s[..j]) == Tot(s[..i]) + Tot(s[i..j])
  {
    assert s[..j] == s[..i] + s[i..j];       // ◀ R2
    R1_append(s[..i], s[i..j]);              // ◀ R2
  }

  // R3 · an induction whose step is nonlinear: the hypothesis (a recursive call) gives a bound
  // on the rest, and multiplying that bound by the first element is a product of two unknowns,
  // which the verifier gives up on. One MulLe call per product: s[0] * Prod(s[1..]) is at most
  // m * Prod(s[1..]), which is at most m * Pw(m, |s| - 1).
  lemma {:induction false} R3_bound(s: seq<nat>, m: nat)
    requires forall k :: 0 <= k < |s| ==> s[k] <= m
    ensures Prod(s) <= Pw(m, |s|)
  {
    if |s| > 0 {
      var q, p := Prod(s[1..]), Pw(m, |s| - 1);
      R3_bound(s[1..], m);                   // ◀ R3
      MulLe(s[0], m, q);                     // ◀ R3
      MulLe(q, p, m);                        // ◀ R3
    }
  }

  // R4 · a call of a small lemma on bare variables changes the CONTEXT, and that can be what
  // keeps the verifier within its resource limit. The two facts below, about t % m and t / m
  // times P, hold together, but with an empty body (or as one assert) the verifier runs out of
  // resource looking for both at once. QuotScaled, which verifies with an empty body, supplies
  // the second; the verifier then finds the first by itself. One nonlinear fact per lemma, called
  // where it is needed, is the move.
  lemma R4_one_fact_each(t: int, m: int, P: int)
    requires m >= 2 && 0 <= t < 3 * m && P >= 0
    ensures (t % m) * P <= (m - 1) * P
    ensures (t / m) * P <= 2 * P
  {
    // ? assert (t % m) * P <= (m - 1) * P && (t / m) * P <= 2 * P;
    QuotScaled(t, m, P);                     // ◀ R4
  }

  // R5 · `{:isolate_assertions}` changes the GOAL LIST's packaging: every goal (each assert,
  // ensures, loop invariant, call precondition) goes to the verifier as its own task, with its own
  // resource budget. Two effects. "Out of resource" then points at the LINE of the goal that ran
  // out, not at the lemma's name. And goals that ran out only together can now pass: the two
  // ensures of R4_one_fact_each, with an empty body, verify one at a time. The command-line flag
  // --isolate-assertions does the same for every lemma and method of a file; use it on a scratch
  // copy to find which goal of a long method ran out.
  lemma
    {:isolate_assertions}                    // ◀ R5
    R5_isolate(t: int, m: int, P: int)
    requires m >= 2 && 0 <= t < 3 * m && P >= 0
    ensures (t % m) * P <= (m - 1) * P
    ensures (t / m) * P <= 2 * P
  {
    // ? assert (t * P) / m >= (t / m) * P;
  }

  // R6 · `/` and `%` of a NEGATIVE number change the CONTEXT as for a positive one: Dafny's
  // division is Euclidean, so for m > 0 the remainder is in 0 .. m - 1 and the quotient rounds
  // DOWN. For -m <= t < 0 that makes t % m == t + m and t / m == -1. C, Java and Rust truncate
  // toward zero instead (t % m == t, t / m == 0 there); those probes fail.
  lemma R6_negative(t: int, m: int)
    requires m >= 2 && -m <= t < 0
  {
    // ? assert (-7) / 3 == -3;
    // ? assert (-7) % 3 == 2;
    // ? assert t % m == t + m;
    // ? assert t / m == -1;
    // ? assert t % m == t;
    // ? assert t / m == 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 in a loop over two sequences of different lengths: s[i] is a[i] + b[i], where an
  // element past the end of the shorter one reads as 0. The invariant cuts each input's prefix at
  // the smaller of i and its length; R2 grows a prefix by one element only inside that input,
  // R1 grows s by one element, and after the loop the cut prefixes are a and b themselves.
  method W1_pairwise(a: seq<int>, b: seq<int>) returns (s: seq<int>)
    ensures |s| == (if |a| >= |b| then |a| else |b|)
    ensures Tot(s) == Tot(a) + Tot(b)
  {
    var n := if |a| >= |b| then |a| else |b|;
    s := [];
    for i := 0 to n
      invariant |s| == i
      invariant Tot(s) == Tot(a[..Min(i, |a|)]) + Tot(b[..Min(i, |b|)])   // ◀ W1
    {
      var x := if i < |a| then a[i] else 0;
      var y := if i < |b| then b[i] else 0;
      // ? R2_slice(a, i, i + 1);
      if i < |a| { R2_slice(a, i, i + 1); }                             // ◀ W1
      if i < |b| { R2_slice(b, i, i + 1); }                             // ◀ W1
      R1_append(s, [x + y]);                                            // ◀ W1
      s := s + [x + y];
    }
    // ? assert Tot(s) == Tot(a[..|a|]) + Tot(b[..|b|]);
    assert a[..|a|] == a && b[..|b|] == b;                              // ◀ W1
  }

  // W2 · R3 + a case the bound rules out. c is 0 or 1, and Prod(s) - c * (Pw(m, |s|) + 1) is not
  // negative. c == 1 would need Prod(s) > Pw(m, |s|), which R3's bound forbids. After the call
  // the verifier does the case split on c by itself.
  lemma W2_rule_out(s: seq<nat>, m: nat, c: nat)
    requires forall k :: 0 <= k < |s| ==> s[k] <= m
    requires c <= 1 && Prod(s) - c * (Pw(m, |s|) + 1) >= 0
    ensures c == 0
  {
    R3_bound(s, m);                          // ◀ W2
  }
}

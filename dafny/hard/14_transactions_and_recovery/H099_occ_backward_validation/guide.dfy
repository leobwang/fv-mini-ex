/* Guide for H099 (Optimistic concurrency control).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/14_transactions_and_recovery/H099_occ_backward_validation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H099` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (colour maps).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, datatypes, maps and sets).
*/
module H099Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Rule(tag, f) carries a FUNCTION VALUE f in a datatype field (R1).
  // A picture is a map from pixel numbers to colours; Window(m, s) keeps the pixels in the set s.
  // T(n) is a number defined from two earlier values, T(n - 1) and T(n / 2) (R4).
  // Repeats(s, n) says two positions below n hold the same number (R5).
  // Acc(xs, n) is the sum of the first n numbers of xs (R6, R7).
  datatype Rule = Rule(tag: nat, f: int -> int)

  function Window(m: map<nat, int>, s: set<nat>): map<nat, int> {
    map x | x in m && x in s :: m[x]
  }

  ghost function T(n: nat): int
  {
    if n == 0 then 1 else T(n - 1) + T(n / 2)
  }

  ghost predicate Repeats(s: seq<int>, n: nat)
    requires n <= |s|
  {
    exists q, v :: 0 <= v < q < n && s[v] == s[q]
  }

  ghost function Acc(xs: seq<int>, n: nat): int
    requires n <= |xs|
  {
    if n == 0 then 0 else Acc(xs, n - 1) + xs[n - 1]
  }

  // ==== Part R ===============================================================================

  // R1 · a function-typed field `f: int -> int` and a lambda `(x: int) => …` change the CONTEXT.
  // Code may call a function value (r.f(a)). The verifier evaluates a lambda applied to a value,
  // and knows that a function value gives equal results on equal arguments; it knows nothing
  // else about an unknown f. So r.f(a) == r.f(b) needs a == b.
  method R1_apply(r: Rule, a: int, b: int) returns (y: int)
    requires a == b                                                    // ◀ R1
    ensures y == r.f(b)
  {
    y := r.f(a);
    // ? assert Rule(0, (x: int) => x + 1).f(2) == 3;
    // ? assert r.f(a + 1) == r.f(1 + a);
    // ? assert r.f(a) == a;
  }

  // R2 · `m + w`, `Window(m, s)` and `w.Keys !! s` change the CONTEXT. m + w is m with w's
  // pixels overwritten (w wins on its keys); w.Keys is the key set; A !! B says two sets are
  // disjoint. The verifier proves the equality of two maps key by key with no step, so "a merge
  // that misses s leaves the window on s alone" is known once the disjointness is.
  lemma R2_frame(m: map<nat, int>, w: map<nat, int>, s: set<nat>)
    requires w.Keys !! s                                               // ◀ R2
    ensures Window(m + w, s) == Window(m, s)
  {
    // ? assert (m + w).Keys == m.Keys + w.Keys;
    // ? assert forall x :: x in w ==> (m + w)[x] == w[x];
  }

  // R3 · a sequence built at the back, `b := b + [x]`, with "every entry is right" changes the
  // GOAL LIST: the verifier proves the invariants at i = 0 and after one append. Two invariants
  // carry it: the length (so b[k] is in range) and the forall over the entries already there.
  // Appending keeps the old entries: (b + [x])[k] == b[k] for k < |b| is known by itself.
  method R3_squares(n: nat) returns (b: seq<int>)
    ensures |b| == n
    ensures forall k :: 0 <= k < n ==> b[k] == k * k
  {
    b := [];
    for i := 0 to n
      invariant |b| == i                                               // ◀ R3
      invariant forall k :: 0 <= k < i ==> b[k] == k * k               // ◀ R3
    {
      b := b + [i * i];
      // ? assert b[i] == i * i;
    }
  }

  // R4 · `{:trigger t[i]}` on a forall changes the CONTEXT: it says when the verifier may use
  // that fact, here only for terms t[…] that are already in the proof. Without it, Dafny picks
  // T(i) as well, and every T term that unfolding T creates (T(i - 1), T(i / 2)) fires the
  // fact again, which makes more terms: the verifier runs out of resources. The loop is a memo
  // table: entry u is computed from two earlier entries.
  method R4_memo(n: nat) returns (top: int)
    ensures top == T(n)
  {
    var t: seq<int> := [1];
    for u := 1 to n + 1
      invariant |t| == u
      invariant forall i
        {:trigger t[i]}                                                // ◀ R4
        :: 0 <= i < u ==> t[i] == T(i)
    {
      t := t + [t[u - 1] + t[u / 2]];
    }
    top := t[n];
  }

  // R5 · a bool flag through two loops changes the GOAL LIST. The outer invariant says what the
  // flag means for the part scanned (a ghost predicate with a bound n in place of |s|); the inner
  // loop assigns the flag, so its invariant must restate the outer part AND say what the inner
  // scan has found. At v = q that is the outer invariant at q + 1 (known with no step). Here the
  // flag is an "exists" (found starts false, one hit sets it); a "forall" flag is the mirror image.
  method R5_repeats(s: seq<int>) returns (found: bool)
    ensures found == Repeats(s, |s|)
  {
    found := false;
    for q := 0 to |s|
      invariant found == Repeats(s, q)                                 // ◀ R5
    {
      for v := 0 to q
        invariant found == (Repeats(s, q) || exists t :: 0 <= t < v && s[t] == s[q])   // ◀ R5
      {
        if s[v] == s[q] {
          found := true;
        }
      }
      // ? assert found == Repeats(s, q + 1);
    }
  }

  // R6 · `{:induction false}` with a recursive call changes the CONTEXT: the call R6_flat(…, n - 1)
  // adds its ensures at n - 1, which is the induction hypothesis. The induction starts at lo,
  // not 0: the base case n == lo needs no step. Without the attribute Dafny would try this
  // induction by itself (and here succeed), so the step would teach nothing.
  lemma {:induction false} R6_flat(xs: seq<int>, lo: nat, n: nat)
    requires lo <= n <= |xs|
    requires forall v :: lo <= v < n ==> xs[v] == 0
    ensures Acc(xs, n) == Acc(xs, lo)
    decreases n
  {
    if n > lo {
      R6_flat(xs, lo, n - 1);                                          // ◀ R6
      // ? assert Acc(xs, n) == Acc(xs, n - 1);
    }
  }

  // R7 · a lemma call at arguments you choose changes the CONTEXT: R6_flat(xs, 1, |xs|) adds
  // "Acc(xs, |xs|) == Acc(xs, 1)", that lemma's ensures with lo := 1 and n := |xs|. You pick
  // the instance; the verifier checks its requires there.
  lemma R7_one(xs: seq<int>)
    requires 1 <= |xs|
    requires forall v :: 1 <= v < |xs| ==> xs[v] == 0
    ensures Acc(xs, |xs|) == xs[0]
  {
    R6_flat(xs, 1, |xs|);                                              // ◀ R7
    // ? assert Acc(xs, 1) == xs[0];
    // ? R6_flat(xs, 0, |xs|);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R7: a function value applied to a window, before and after a merge that
  // misses the window. R2's equality is found with no step when it is the goal, but not when it
  // is only needed as an ARGUMENT of g: the call R2_frame(m, w, s) states it, and then g gets
  // equal arguments (R1).
  lemma W1_blind(g: map<nat, int> -> int, m: map<nat, int>, w: map<nat, int>, s: set<nat>)
    requires w.Keys !! s
    ensures g(Window(m + w, s)) == g(Window(m, s))
  {
    R2_frame(m, w, s);                                                 // ◀ W1
  }
}

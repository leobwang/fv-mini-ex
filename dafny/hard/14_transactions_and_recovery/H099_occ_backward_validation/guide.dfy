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
Part W: entries combined, on objects that are not the exercise's (numbers and colour maps).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, datatypes, maps and sets).
*/
module H099Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Rule(back, f) is one step of a growing number: step u adds f(the level after step back),
  // where back <= u (Backward). f is a FUNCTION VALUE stored in a datatype field (R1).
  // Level(x0, g, n) is the level after the first n steps from x0, and Gain(x0, g, u) is what step
  // u adds. The two are ghost and call each other; the `decreases` pairs say why that ends.
  // Now(x0, g, n) is the same growth when every step reads the CURRENT level instead.
  datatype Rule = Rule(back: nat, f: int -> int)

  predicate Backward(g: seq<Rule>) { forall u :: 0 <= u < |g| ==> g[u].back <= u }

  ghost function Level(x0: int, g: seq<Rule>, n: nat): int
    requires Backward(g) && n <= |g|
    decreases n, 0
  {
    if n == 0 then x0 else Level(x0, g, n - 1) + Gain(x0, g, n - 1)
  }

  ghost function Gain(x0: int, g: seq<Rule>, u: nat): int
    requires Backward(g) && u < |g|
    decreases u, 1
  {
    g[u].f(Level(x0, g, g[u].back))
  }

  ghost function Now(x0: int, g: seq<Rule>, n: nat): int
    requires n <= |g|
  {
    if n == 0 then x0 else Now(x0, g, n - 1) + g[n - 1].f(Now(x0, g, n - 1))
  }

  // A picture is a map from pixel numbers to colours. Window(m, w) keeps the pixels in w.
  // Paint(m0, st, n) paints the first n strokes of st over m0, each stroke a map merged with +.
  // Acc(xs, n) is the sum of the first n numbers of xs.
  function Window(m: map<nat, int>, w: set<nat>): map<nat, int> {
    map x | x in m && x in w :: m[x]
  }

  ghost function Paint(m0: map<nat, int>, st: seq<map<nat, int>>, n: nat): map<nat, int>
    requires n <= |st|
  {
    if n == 0 then m0 else Paint(m0, st, n - 1) + st[n - 1]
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

  // R2 · `m + w` and `Window(m, w)` with `w.Keys !! s` change the CONTEXT. m + w is m with w's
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

  // R4 · `{:trigger lv[i]}` on a forall changes the CONTEXT: it says when the verifier may use
  // that fact, here only for terms lv[…] that are already in the proof. Without it, Dafny picks
  // Level(x0, g, i) as well, and every Level term that unfolding Level and Gain creates fires
  // the fact again, which makes more terms: the verifier runs out of resources. The loop keeps
  // every level and every gain, as the exercise keeps every snapshot and every write set.
  method R4_levels(x0: int, g: seq<Rule>) returns (top: int)
    requires Backward(g)
    ensures top == Level(x0, g, |g|)
  {
    var lv: seq<int> := [x0];
    var gs: seq<int> := [];
    for u := 0 to |g|
      invariant |lv| == u + 1 && |gs| == u
      invariant forall i
        {:trigger lv[i]}                                               // ◀ R4
        :: 0 <= i <= u ==> lv[i] == Level(x0, g, i)
      invariant forall v :: 0 <= v < u ==> gs[v] == Gain(x0, g, v)
    {
      var x := g[u].f(lv[g[u].back]);
      gs := gs + [x];
      lv := lv + [lv[u] + x];
    }
    top := lv[|g|];
  }

  // R5 · a bool flag through two loops changes the GOAL LIST. The outer invariant says what the
  // flag means for the part scanned (a ghost predicate with a bound n in place of |s|); the inner
  // loop assigns ok, so its invariant must restate the outer part AND say what the inner scan
  // has checked. At v = q that is the outer invariant at q + 1 (known with no step).
  ghost predicate Rising(s: seq<int>, n: nat)
    requires n <= |s|
  {
    forall q, v :: 0 <= v < q < n ==> s[v] < s[q]
  }

  method R5_rising(s: seq<int>) returns (ok: bool)
    ensures ok == Rising(s, |s|)
  {
    ok := true;
    for q := 0 to |s|
      invariant ok == Rising(s, q)                                     // ◀ R5
    {
      for v := 0 to q
        invariant ok == (Rising(s, q) && forall t :: 0 <= t < v ==> s[t] < s[q])   // ◀ R5
      {
        if !(s[v] < s[q]) {
          ok := false;
        }
      }
      // ? assert ok == Rising(s, q + 1);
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

  // W1 · R6 + R1: two growths agree when every step reads the level it is at (back == u). An
  // induction on n: the call at n - 1 makes the two arguments of g[n - 1].f equal, and then the
  // two results are equal (R1). In the exercise the snapshot is older than the current state, so
  // the step also needs a frame lemma at one instance (R7) to make the arguments equal.
  lemma {:induction false} W1_fresh(x0: int, g: seq<Rule>, n: nat)
    requires Backward(g) && n <= |g|
    requires forall u :: 0 <= u < |g| ==> g[u].back == u
    ensures Level(x0, g, n) == Now(x0, g, n)
  {
    if n > 0 {
      W1_fresh(x0, g, n - 1);                                          // ◀ W1
    }
  }

  // W2 · R2 + R6: strokes that miss the window w leave it as it was. An induction from lo (R6);
  // the step from n - 1 to n is R2's frame fact for the stroke st[n - 1], found with no call.
  lemma {:induction false} W2_untouched(m0: map<nat, int>, st: seq<map<nat, int>>, w: set<nat>, lo: nat, n: nat)
    requires lo <= n <= |st|
    requires forall v :: lo <= v < n ==> st[v].Keys !! w
    ensures Window(Paint(m0, st, n), w) == Window(Paint(m0, st, lo), w)
    decreases n
  {
    if n > lo {
      W2_untouched(m0, st, w, lo, n - 1);                              // ◀ W2
      // ? assert Window(Paint(m0, st, n), w) == Window(Paint(m0, st, n - 1), w);
    }
  }
}

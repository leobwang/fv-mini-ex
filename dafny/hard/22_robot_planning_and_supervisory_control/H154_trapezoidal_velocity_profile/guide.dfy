/* Guide for H154 (Integer trapezoidal velocity profile that stops at the goal).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/22_robot_planning_and_supervisory_control/H154_trapezoidal_velocity_profile/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H154` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a count of positive entries,
runs of ones, a fitting loop; no speeds, no distance sum, no profile pieces).
Assumed: Dafny basics (methods and lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences, slices and concatenation, recursive functions, `forall` and `exists` in specs).
*/
module H154Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Count(s) = how many entries of s are positive. Like the exercise's Sum, it peels off the FIRST
  // element: Count(s) is defined from Count(s[1..]).
  // Ones(n) = n ones, a seq comprehension.
  // Run(s, a, b): s holds one value from index a to index b. LongRun(s, L): s has such a run whose
  // ends are at least L apart. LongRun's two witnesses a and b sit inside the named predicate Run,
  // which gives the `exists` a trigger.
  function Count(s: seq<nat>): nat
  {
    if |s| == 0 then 0 else (if s[0] > 0 then 1 else 0) + Count(s[1..])
  }

  function Ones(n: nat): seq<nat> { seq(n, i => 1) }

  ghost predicate Run(s: seq<nat>, a: nat, b: nat)
  {
    a <= b < |s| && forall k :: a <= k <= b ==> s[k] == s[a]
  }

  ghost predicate LongRun(s: seq<nat>, L: nat)
  {
    exists a: nat, b: nat :: Run(s, a, b) && b - a >= L
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` plus a recursive call on s[1..] changes the CONTEXT: the call adds
  // the lemma's own ensures at s[1..], the induction hypothesis. Count(s) unfolds to its first
  // entry plus Count(s[1..]) with no step (the probe), so the call is all the step needs.
  // Without {:induction false} Dafny would add that hypothesis by itself and the call would teach
  // nothing.
  lemma {:induction false} R1_le(s: seq<nat>)
    ensures Count(s) <= |s|
  {
    if |s| > 0 {
      // ? assert Count(s) == (if s[0] > 0 then 1 else 0) + Count(s[1..]);
      R1_le(s[1..]);   // ◀ R1
    }
  }

  // R2 · a concatenation under a front-recursive function needs an extensionality step, which
  // changes the CONTEXT. Count(a + b) unfolds to (a + b)[0] plus Count((a + b)[1..]), and the
  // verifier does not see that (a + b)[1..] is a[1..] + b until you assert it (it then compares the
  // two element by element). An empty a is the same: a + b == b is not known until asserted.
  lemma R2_cons(a: seq<nat>, b: seq<nat>)
    requires |a| > 0
    ensures Count(a + b) == (if a[0] > 0 then 1 else 0) + Count(a[1..] + b)
  {
    assert (a + b)[1..] == a[1..] + b;   // ◀ R2
  }

  lemma R2_empty(a: seq<nat>, b: seq<nat>)
    requires |a| == 0
    ensures Count(a + b) == Count(b)
  {
    assert a + b == b;   // ◀ R2
  }

  // R3 · a seq comprehension written as a concatenation changes the CONTEXT. The verifier knows a
  // comprehension's length and each element (the probe), but not that Ones(n) is [1] followed by
  // Ones(n - 1). Asserting that equation (extensionality) lets Count unfold Ones(n). The same goes
  // for the snoc form, e.g. Ones(n) == Ones(n - 1) + [1].
  lemma R3_split(n: nat)
    requires n > 0
    ensures Count(Ones(n)) == 1 + Count(Ones(n - 1))
  {
    // ? assert Ones(n)[0] == 1;
    assert Ones(n) == [1] + Ones(n - 1);   // ◀ R3
  }

  // R4 · a loop that climbs while the next value still fits changes the GOAL LIST. The guard is
  // "below the cap AND the next value fits"; the invariant is "the current value fits", a product
  // the verifier keeps as it is. After the loop the negated guard says the next value does not
  // fit, or the cap is reached: that is the maximality, with no step (the probe).
  method R4_fit(n: nat, cap: nat) returns (k: nat)
    ensures k <= cap && k * (k + 1) <= n
    ensures k == cap || (k + 1) * (k + 2) > n
  {
    k := 0;
    while k < cap && (k + 1) * (k + 2) <= n
      invariant k <= cap && k * (k + 1) <= n   // ◀ R4
    {
      k := k + 1;
    }
    // ? assert k == cap || (k + 1) * (k + 2) > n;
  }

  // R5 · an `exists` goal needs a witness, which changes the CONTEXT. The verifier never invents
  // one: asserting the body at concrete values (here Run at a = 0, b = n - 1) puts the term into
  // the proof, and the `exists` follows. The run itself (every entry of Ones(n) is 1) needs no
  // step.
  lemma R5_witness(n: nat)
    requires n > 0
    ensures LongRun(Ones(n), n - 1)
  {
    // ? assert LongRun(Ones(n), n - 1);
    assert Run(Ones(n), 0, n - 1);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: Count(Ones(n)) == n, by induction on n.
  //   in the body: write Ones(n) as [1] + Ones(n - 1) (R3), then call the lemma at n - 1 (R1).
  lemma {:induction false} W1_countOnes(n: nat)
    ensures Count(Ones(n)) == n
  {
    if n > 0 {
      assert Ones(n) == [1] + Ones(n - 1);   // ◀ W1
      W1_countOnes(n - 1);                   // ◀ W1
    }
  }

  // W2 · R4 + division: the largest k in 1..cap whose k * (k + 1) fits in n, then the rest of n
  // split into q >= 0 blocks of k and a remainder 0 <= r < k. The facts of / and % need no step
  // (probe); q >= 0 comes from the invariant (the rest n - k * (k + 1) is not negative).
  method W2_pack(n: nat, cap: nat) returns (k: nat, q: int, r: int)
    requires cap >= 1 && n >= 2
    ensures 1 <= k <= cap && 0 <= q && n == k * (k + 1) + q * k + r && 0 <= r < k
  {
    k := 1;
    while k < cap && (k + 1) * (k + 2) <= n
      invariant 1 <= k <= cap && k * (k + 1) <= n   // ◀ W2
    {
      k := k + 1;
    }
    q := (n - k * (k + 1)) / k;
    r := (n - k * (k + 1)) % k;
    // ? assert n - k * (k + 1) == q * k + r && 0 <= r < k;
  }
}

/* Guide for M076 (Memoized grid paths).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M076_memoized_grid_paths/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M076` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a staircase count, no grid,
no paths).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if`, ghost functions and predicates, maps
`map<K, V>` with `k in m`, `m[k]` and `m[k := v]`, pairs `(a, b)`).
*/
module M076Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tri(n) = 0 + 1 + ... + n, and Stairs(n) = the number of ways to climb n stairs taking 1 or 2
  // at a time. Both are ghost functions: specs, asserts and predicates may use them, code may not.
  // A memo is a map from arguments to results. TriOK(t) says every value stored in t is right.
  ghost function Tri(n: nat): nat { if n == 0 then 0 else Tri(n - 1) + n }

  ghost function Stairs(n: nat): nat { if n <= 1 then 1 else Stairs(n - 1) + Stairs(n - 2) }

  ghost predicate TriOK(t: map<nat, nat>) { forall k :: k in t ==> t[k] == Tri(k) }

  ghost predicate StairsOK(t: map<nat, nat>) { forall k :: k in t ==> t[k] == Stairs(k) }

  // ==== Part R ===============================================================================

  // R1 · a "the memo is right" predicate in the CONTEXT (`requires TriOK(t)`) makes a lookup
  // usable: for a key n in t, TriOK instantiates at t[n] and gives t[n] == Tri(n). The lookup
  // t[n] itself adds the GOAL n in t. Without the predicate, t[n] is just some number.
  method R1_hit(t: map<nat, nat>, n: nat) returns (r: nat)
    requires TriOK(t)                                        // ◀ R1
    requires n in t
    ensures r == Tri(n)
  {
    // ? r := Tri(n);
    // ? r := t[n + 1];
    r := t[n];
  }

  // R2 · storing `t' := t[n := v];` changes the CONTEXT: n is a key of t' with value v, every
  // other key keeps its value, and t.Keys <= t'.Keys. TriOK(t') then follows from TriOK(t) only
  // when the stored value is right, v == Tri(n).
  method R2_store(t: map<nat, nat>, n: nat, v: nat) returns (t': map<nat, nat>)
    requires TriOK(t)
    requires v == Tri(n)                                     // ◀ R2
    ensures TriOK(t') && n in t' && t.Keys <= t'.Keys
  {
    t' := t[n := v];
    // ? assert t'[n] == v;
    // ? assert t' == t;
  }

  // R3 · a recursive method call `s, t' := R3_tri(n - 1, t);` changes the CONTEXT: the callee's
  // `ensures` at those arguments become known, and nothing else (its body is never looked at).
  // It adds GOALS: the callee's `requires` at those arguments, the arguments' types (n - 1 must be
  // a nat, so the call sits after the base case), and termination (the default measure, the
  // parameters in order, here `decreases n, t`, goes down). `return e1, e2;` assigns both out-parameters and ends
  // the path: every `ensures` is a goal there, and the code after `if c { return …; }` knows !c.
  method R3_tri(n: nat, t: map<nat, nat>) returns (r: nat, t': map<nat, nat>)
    requires TriOK(t)
    ensures r == Tri(n)                                      // ◀ R3
    ensures TriOK(t') && n in t' && t.Keys <= t'.Keys
  {
    if n in t { return t[n], t; }
    // ? assert n !in t;
    // ? var s0, t0 := R3_tri(n - 1, t);
    t' := t;
    r := 0;
    if n > 0 {
      // ? var s1, t1 := R3_tri(n, t);
      var s;
      s, t' := R3_tri(n - 1, t);
      // ? assert s == Tri(n - 1);
      r := s + n;
    }
    t' := t'[n := r];
  }

  // R4 · a pair as a key: `map<(nat, nat), nat>`, looked up as m[(a, b)], with k.0 and k.1 the
  // two parts of a key k. A predicate over all keys that applies a function with a `requires`
  // must state that `requires` for every key first, or the predicate itself is ill-formed (the
  // GOAL of each application). Gap(a, b) = b - a needs a <= b.
  ghost function Gap(a: nat, b: nat): nat
    requires a <= b
  {
    b - a
  }

  ghost predicate GapOK(m: map<(nat, nat), nat>) {
    forall k :: k in m ==>
      k.0 <= k.1 &&                                          // ◀ R4
      m[k] == Gap(k.0, k.1)
  }

  method R4_pair(m: map<(nat, nat), nat>, a: nat, b: nat) returns (r: nat)
    requires GapOK(m) && (a, b) in m
    ensures r + a == b
  {
    r := m[(a, b)];
    // ? assert a <= b;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Stairs with a memo. A hit returns the stored value (R1). Otherwise the
  // base case, or two recursive calls (R3); the map the first call returns is the one passed to
  // the second, so what the first call stored is still there. Finally store the new value (R2).
  // The last ensures holds on a hit (t' is t) and says nothing after it (n !in t is known).
  method W1_stairs(n: nat, t: map<nat, nat>) returns (r: nat, t': map<nat, nat>)
    requires StairsOK(t)
    ensures r == Stairs(n)
    ensures StairsOK(t')                                     // ◀ W1
    ensures n in t' && t.Keys <= t'.Keys
    ensures n in t ==> t' == t
  {
    if n in t { return t[n], t; }
    t' := t;
    r := 1;
    if n > 1 {
      // ? t' := t'[n := 0];
      var a, b;
      a, t' := W1_stairs(n - 1, t');
      b, t' := W1_stairs(n - 2, t');
      // ? assert n - 1 in t';
      r := a + b;
    }
    t' := t'[n := r];                                        // ◀ W1
  }
}

/* Guide for H084 (Selective repeat: in-order delivery and a bounded buffer).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/12_network_protocols/H084_selective_repeat_set_network/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H084` runs every experiment and prints what it says.
  To try a step on the exercise itself, copy problem.dfy (or your solution) and run
  `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no packets, no acks, no
network, no windows of a protocol).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `d.(f := v)`, sets, maps,
sequences, `forall`/`exists`, recursive functions).
*/
module H084Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Climb(lo, a): the first number at or above lo that is not in the set a. Each recursive call
  // removes the number it passes from a, so |a| shrinks: that is its termination measure. The
  // exercise's DeliverRun has the same shape on a map.
  function Climb(lo: nat, a: set<nat>): nat
    decreases |a|
  {
    if lo in a then Climb(lo + 1, a - {lo}) else lo
  }

  // A toy state machine (names start with G): a counter lo and a set a. Put(x) adds x to a and
  // moves lo up past a with Climb; Skip moves lo up by one when the next number is free. GTrace is
  // a run from G(0, {}).
  datatype G = G(lo: nat, a: set<nat>)

  ghost predicate Put(g: G, g': G, x: nat)
  {
    g' == G(Climb(g.lo, g.a + {x}), g.a + {x})
  }

  ghost predicate Skip(g: G, g': G)
  {
    g.lo + 1 !in g.a && g' == g.(lo := g.lo + 1)
  }

  ghost predicate GNext(g: G, g': G)
  {
    (exists x: nat :: Put(g, g', x)) || Skip(g, g')
  }

  ghost predicate GTrace(t: seq<G>)
  {
    |t| >= 1 && t[0] == G(0, {}) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · map update `m[k := v]` and map removal `m - {k}` change the CONTEXT with no help: the
  // keys are m.Keys + {k} and m.Keys - {k}, and every other key keeps its value.
  lemma R1_maps(m: map<nat, int>, k: nat, v: int)
  {
    // ? assert m[k := v].Keys == m.Keys + {k};
    // ? assert (m - {k}).Keys == m.Keys - {k};
    // ? assert forall j :: j in m - {k} ==> (m - {k})[j] == m[j];
    // ? assert k !in m - {k};
  }

  // R2 · a recursive lemma call that follows a recursive function changes the CONTEXT: the
  // lemma's `ensures` at the function's next call, Climb(lo + 1, a - {lo}), becomes known (the
  // induction hypothesis). Dafny unfolds Climb(lo, a) one level by itself; the call supplies the
  // rest. `{:induction false}` keeps Dafny from finding the hypothesis on its own.
  lemma {:induction false} R2_climb(lo: nat, a: set<nat>)
    ensures lo <= Climb(lo, a) && Climb(lo, a) !in a
    decreases |a|
  {
    if lo in a {
      // ? assert Climb(lo, a) == Climb(lo + 1, a - {lo});
      // ? assert Climb(lo + 1, a - {lo}) !in a - {lo};
      R2_climb(lo + 1, a - {lo});   // ◀ R2
    }
  }

  // R3 · `decreases |a|` on the lemma changes the GOAL LIST: the recursive call must make the
  // measure smaller. With no `decreases`, the measure is the parameters in order, (lo, a), and lo
  // comes first: the call passes lo + 1, which is bigger. Use the function's own measure.
  lemma {:induction false} R3_measure(lo: nat, a: set<nat>)
    ensures Climb(lo, a) !in a && lo <= Climb(lo, a)
    decreases |a|   // ◀ R3
  {
    if lo in a {
      R3_measure(lo + 1, a - {lo});
    }
  }

  // R4 · `if x: T :| P(x) { … }` changes the CONTEXT inside its block: x is a value with P(x).
  // GNext hides x inside an `exists`, and a lemma can only be called at a named value, so the
  // binding `if` names it. The other actions fall through to the end of the lemma.
  lemma R4_next(g: G, g': G)
    requires g.lo !in g.a && GNext(g, g')
    ensures g'.lo !in g'.a
  {
    if x: nat :| Put(g, g', x) {
      // ? assert Put(g, g', x);
      R2_climb(g.lo, g.a + {x});   // ◀ R4
    }
  }

  // R5 · `var x :| x in a;` changes the CONTEXT: x is some element of the nonempty set a. Then
  // |a - {x}| == |a| - 1 is known, and a recursive call on a - {x} gives the induction
  // hypothesis for a smaller set. Dafny proves no size bound between two sets by itself.
  lemma {:induction false} R5_cover(a: set<int>, b: set<int>, c: set<int>)
    requires a <= b + c
    ensures |a| <= |b| + |c|
  {
    if a != {} {
      var x :| x in a;
      // ? assert |a - {x}| == |a| - 1;
      R5_cover(a - {x}, b - {x}, c - {x});   // ◀ R5
    }
  }

  // R6 · induction along a trace: a lemma about t[k] with `{:induction false}` that calls itself
  // at k - 1 (the previous state) and then the one-step lemma across t[k - 1] to t[k]. The base
  // case k = 0 is the initial state.
  lemma {:induction false} R6_trace(t: seq<G>, k: nat)
    requires GTrace(t) && k < |t|
    ensures t[k].lo !in t[k].a
  {
    if k > 0 {
      R6_trace(t, k - 1);           // ◀ R6
      R4_next(t[k - 1], t[k]);      // ◀ R6
    }
  }

  // R7 · `forall k | R(k) { L(k); }` changes the CONTEXT: it calls L at every k with R(k) at
  // once, and `forall k :: R(k) ==> (L's ensures at k)` becomes known.
  lemma R7_all(t: seq<G>)
    requires GTrace(t)
    ensures forall k :: 0 <= k < |t| ==> t[k].lo !in t[k].a
  {
    // ? assert forall k :: 0 <= k < |t| ==> t[k].lo !in t[k].a;
    forall k | 0 <= k < |t| { R6_trace(t, k); }   // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + a set literal: a set of numbers that all lie in [lo, lo + 3) has at most 3
  // elements. The window has a fixed size, so it can be written as a set literal; Dafny knows
  // the literal's size and that the set is inside it. R5_cover with c = {} does the counting.
  lemma W1_window(a: set<nat>, lo: nat)
    requires forall x :: x in a ==> lo <= x < lo + 3
    ensures |a| <= 3
  {
    // ? assert |{lo, lo + 1, lo + 2}| == 3;
    // ? assert a <= {lo, lo + 1, lo + 2};
    // ? assert |a| <= |{lo, lo + 1, lo + 2}|;
    R5_cover(a, {lo, lo + 1, lo + 2}, {});   // ◀ W1
  }

  // W2 · R2 + R4 + R6: lo never goes down along a run. Induction on k (R6). Across one step,
  // Skip moves lo up by itself; for Put, the binding `if` names x (R4) and R2's first `ensures`
  // at that x says Climb does not go below its start. Name the two states first: a binding `if`
  // over `Put(t[k - 1], t[k], x)` has no trigger: Dafny warns, and the checker rejects warnings.
  lemma {:induction false} W2_up(t: seq<G>, j: nat, k: nat)
    requires GTrace(t) && j <= k < |t|
    ensures t[j].lo <= t[k].lo
  {
    if j < k {
      W2_up(t, j, k - 1);                // ◀ W2
      var g, g' := t[k - 1], t[k];
      if x: nat :| Put(g, g', x) {
        R2_climb(g.lo, g.a + {x});       // ◀ W2
      }
    }
  }
}

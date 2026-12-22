/* Guide for M273 (Voxel-grid downsampling).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M273_voxel_grid_downsample/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M273` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (plain integers, no points and
no voxels).
Assumed: Dafny basics (methods, `requires`/`ensures`, datatypes, sequences, `for` loops with
invariants, `forall` and `exists` in specs).
*/
module M273Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Integer sequences, and Digit(n), the last decimal digit of n (Dafny's % is never negative
  // for a positive divisor, so Digit(-3) == 7). Digit is an ordinary function, so code may call
  // it; it plays the part of a key: many integers share one digit.
  // HasDigit(t, d): some element of t ends in the digit d. It is a ghost predicate around an
  // exists: specs, invariants and asserts may use it, code may not.
  function Digit(n: int): int { n % 10 }

  ghost predicate HasDigit(t: seq<int>, d: int)
  {
    exists k :: 0 <= k < |t| && Digit(t[k]) == d
  }

  // ==== Part R ===============================================================================

  // R1 · `seen := seen + {x}` on a compiled `set` changes the CONTEXT: afterwards x in seen, and
  // every element that was in seen still is. A loop that adds each scanned element keeps the
  // invariant "every element before i is in seen" (the postcondition with |a| replaced by i).
  method R1_seen(a: seq<int>) returns (seen: set<int>)
    ensures forall j :: 0 <= j < |a| ==> a[j] in seen
  {
    seen := {};
    for i := 0 to |a|
      invariant forall j :: 0 <= j < i ==> a[j] in seen   // ◀ R1
    {
      seen := seen + {a[i]};
      // ? assert a[i] in seen;
      // ? assert forall j :: 0 <= j < i + 1 ==> a[j] in seen;
    }
  }

  // R2 · `ghost var prev := t;` before `t := t + [v];`, then
  // `assert forall k :: 0 <= k < |prev| ==> t[k] == prev[k];` changes the CONTEXT. After the
  // append the verifier knows |t| == |prev| + 1 and t[|prev|] == v, and it works out t[k] for
  // an old index k only when the term t[k] comes up. An exists about the old part (here inside
  // HasDigit) has a witness k that no line names, so t[k] never comes up and the fact is lost.
  // The forall assert restates every old element in the new sequence. prev is ghost: a name for
  // the old value, for the proof only.
  method R2_keep(b: seq<int>, v: int) returns (t: seq<int>)
    requires HasDigit(b, 7)
    ensures HasDigit(t, 7)
  {
    t := b;
    ghost var prev := t;
    t := t + [v];
    // ? assert |t| == |prev| + 1 && t[|prev|] == v;
    assert forall k :: 0 <= k < |prev| ==> t[k] == prev[k];   // ◀ R2
  }

  // R3 · `assert P(w);` changes the GOAL of a later `exists k :: P(k)` (here inside HasDigit):
  // the verifier proves an exists by finding a term w with P(w), and it tries only terms that
  // already appear. Name the witness with an assert of P at that term. Here the witness is the
  // new last element. The probe shows that knowing its value is not enough: the assert must
  // mention Digit(t[…]), the shape inside the exists.
  method R3_witness(b: seq<int>, v: int) returns (t: seq<int>)
    ensures HasDigit(t, Digit(v))
  {
    t := b + [v];
    // ? assert t[|t| - 1] == v;
    assert Digit(t[|t| - 1]) == Digit(v);   // ◀ R3
  }

  // R4 · a membership invariant `forall q :: q in seen <==> HasDigit(out, q)` changes the
  // CONTEXT: it ties a compiled set to a ghost fact about a sequence. Read left to right, every
  // member of seen is the digit of some element of out; read right to left, a digit not in seen
  // belongs to no element of out. So the cheap set test `x !in seen` tells the verifier
  // something about every element of out.
  method R4_fresh(out: seq<int>, seen: set<int>, x: int)
    requires forall q :: q in seen <==> HasDigit(out, q)   // ◀ R4
    requires x !in seen
    ensures forall k :: 0 <= k < |out| ==> Digit(out[k]) != x
  {
    // ? assert !HasDigit(out, x);
  }

  // R5 · a named ghost predicate around an exists changes the GOAL of a "for every i there is a
  // k" fact. R5 has no step: it explains how the exercise's spec is written. Both probes ask the
  // same fact, which the requires states. Written with the predicate, the goal at i is the one
  // term HasDigit(t, Digit(a[i])), which matches the requires at once (first probe). Written
  // inline, `forall i :: … ==> exists k :: …`, it is not proved (second probe): to use the
  // requires at some i, the verifier needs the term a[i], and in the goal that term sits inside
  // the exists, where it does not look.
  lemma R5_named(a: seq<int>, t: seq<int>)
    requires forall j :: 0 <= j < |a| ==> HasDigit(t, Digit(a[j]))
  {
    // ? assert forall i :: 0 <= i < |a| ==> HasDigit(t, Digit(a[i]));
    // ? assert forall i :: 0 <= i < |a| ==> exists k :: 0 <= k < |t| && Digit(t[k]) == Digit(a[i]);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: appending v keeps every digit t had, and adds Digit(v). Restate the old part
  // (R2; t is a parameter, so it needs no ghost name), then name the new witness (R3).
  method W1_push(t: seq<int>, v: int) returns (u: seq<int>)
    ensures forall d :: HasDigit(u, d) <==> HasDigit(t, d) || d == Digit(v)
  {
    u := t + [v];
    assert forall k :: 0 <= k < |t| ==> u[k] == t[k];   // ◀ W1
    assert Digit(u[|u| - 1]) == Digit(v);               // ◀ W1
  }

  // W2 · R1 + R4: the distinct values of a, each once, in order of first appearance. A compiled
  // set seen of the values already output sits next to out. Invariants: out comes from a, out
  // has no repeats, seen is exactly the values in out (R4, with Dafny's own `in` on sequences
  // in place of a predicate), every value before i is in seen (R1).
  method W2_distinct(a: seq<int>) returns (out: seq<int>)
    ensures forall k :: 0 <= k < |out| ==> out[k] in a
    ensures forall k, l :: 0 <= k < l < |out| ==> out[k] != out[l]
    ensures forall i :: 0 <= i < |a| ==> a[i] in out
  {
    out := [];
    var seen: set<int> := {};
    for i := 0 to |a|
      invariant forall k :: 0 <= k < |out| ==> out[k] in a
      invariant forall k, l :: 0 <= k < l < |out| ==> out[k] != out[l]
      invariant forall q :: q in seen <==> q in out          // ◀ W2
      invariant forall j :: 0 <= j < i ==> a[j] in seen      // ◀ W2
    {
      if a[i] !in seen {
        out := out + [a[i]];
        seen := seen + {a[i]};
      }
    }
  }
}

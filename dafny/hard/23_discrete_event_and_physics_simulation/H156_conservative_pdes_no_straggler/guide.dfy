/* Guide for H156 (Conservative parallel DES (Chandy-Misra-Bryant) never receives a straggler).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/23_discrete_event_and_physics_simulation/H156_conservative_pdes_no_straggler/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H156` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no processes, messages, clocks
or events).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes with update `s.(f := v)`,
sequences and slices) and M275's idea of an inductive invariant.
*/
module H156Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A basket holds apples, given by their weights, and a label with their total weight. An Act
  // is one thing that happens to it: Add an apple of weight x behind the others, or Eat the
  // first one. Total(q) adds up the weights, peeling off the HEAD.
  datatype Basket = Basket(apples: seq<int>, weight: int)

  datatype Act = Add(x: int) | Eat

  ghost function Total(q: seq<int>): int
  {
    if |q| == 0 then 0 else q[0] + Total(q[1..])
  }

  lemma TotalAppend(q: seq<int>, x: int)
    ensures Total(q + [x]) == Total(q) + x
  {
    if |q| > 0 {
      assert (q + [x])[1..] == q[1..] + [x];
      TotalAppend(q[1..], x);
    }
  }

  ghost predicate Does(s: Basket, s': Basket, a: Act)
  {
    match a
    case Add(x) => s' == Basket(s.apples + [x], s.weight + x)
    case Eat => |s.apples| > 0 && s' == Basket(s.apples[1..], s.weight - s.apples[0])
  }

  // One of two gardens, 0 or 1. R2 and R5 keep one number per garden in a sequence of length 2.
  type Side = i: int | 0 <= i < 2

  // A pottery. The potter makes pots number 1, 2, 3, … and puts each at the back of a plank; the
  // painter takes the pot at the front and paints it. made and painted: the numbers of the last
  // pot made and of the last pot painted (0: none yet).
  datatype Pottery = Pottery(made: int, plank: seq<int>, painted: int)

  ghost predicate Make(s: Pottery, s': Pottery)
  {
    s' == s.(made := s.made + 1, plank := s.plank + [s.made + 1])
  }

  ghost predicate Paint(s: Pottery, s': Pottery)
  {
    |s.plank| > 0 && s' == s.(plank := s.plank[1..], painted := s.plank[0])
  }

  // ==== Part R ===============================================================================

  // R1 · `var a: Act :| Does(s, s', a);` changes the CONTEXT: a known `exists a` becomes a name
  // for the action that happened. Then `match a` changes the GOAL LIST: one goal per
  // constructor, each with its arguments named, so a case can call the lemma for that action.
  // Total peels off the head, so an append needs its lemma; eating the head needs nothing.
  lemma R1_action(s: Basket, s': Basket)
    requires Total(s.apples) == s.weight
    requires exists a: Act :: Does(s, s', a)
    ensures Total(s'.apples) == s'.weight
  {
    var a: Act :| Does(s, s', a);
    match a
    case Add(x) =>
      // ? assert s'.apples == s.apples + [x];
      TotalAppend(s.apples, x);   // ◀ R1
    case Eat =>
  }

  // R2 · `t[i := v]` on a sequence with one entry per participant changes the CONTEXT: entry i
  // is v, the other participant's entry is what it was. No step is needed for either fact.
  lemma R2_one_of_two(t: seq<int>, i: Side, v: int)
    requires |t| == 2
  {
    var t' := t[i := v];
    // ? assert t'[i] == v;
    // ? assert t'[1 - i] == t[1 - i];
  }

  // R3 · first in, first out. `q + [x]` and `q[1..]` change the CONTEXT: the verifier knows where
  // each element of the new sequence comes from (the probes), so a fact about every element of q
  // carries over with no step. How the head compares with the elements behind it is a different
  // kind of fact: it needs a statement about PAIRS of positions.
  lemma R3_take_head(q: seq<int>)
    requires |q| > 0
    requires forall i, j :: 0 <= i < j < |q| ==> q[i] != q[j]   // ◀ R3
    ensures forall k :: 0 <= k < |q[1..]| ==> q[1..][k] != q[0]
  {
    // ? assert forall k :: 0 <= k < |q[1..]| ==> q[1..][k] == q[k + 1];
    // ? assert (q + [7])[|q|] == 7 && forall k :: 0 <= k < |q| ==> (q + [7])[k] == q[k];
  }

  // R4 · a fact about every element says nothing when the sequence is empty. The writer writes
  // letters in the colour pen; the reader wants every letter on the tray in the colour lamp. A
  // letter on the tray would tell that the two agree, an empty tray does not (the probes).
  // So the relation between the two ends is a fact of its own. It changes the CONTEXT.
  lemma R4_empty_tray(tray: seq<int>, pen: int, lamp: int)
    requires forall k :: 0 <= k < |tray| ==> tray[k] == pen
    requires forall k :: 0 <= k < |tray| ==> tray[k] == lamp
    requires pen == lamp   // ◀ R4
    ensures forall k :: 0 <= k < |tray + [pen]| ==> (tray + [pen])[k] == lamp
  {
  }

  lemma R4_what_the_tray_tells(tray: seq<int>, pen: int, lamp: int)
    requires forall k :: 0 <= k < |tray| ==> tray[k] == pen
    requires forall k :: 0 <= k < |tray| ==> tray[k] == lamp
  {
    // ? if |tray| > 0 { assert tray[0] == pen; assert pen == lamp; }
    // ? assert pen == lamp;
  }

  // R5 · one `forall` per conjunct changes no goal, only where an error POINTS. When a predicate
  // fails, the related location is a whole `forall`: with everything under one `forall` you learn
  // that something in it failed; with one `forall` per fact you learn which.
  ghost predicate Grouped(t: seq<int>)
  {
    |t| == 2 && forall i: Side :: t[i] >= 0 && t[i] % 2 == 0
  }

  ghost predicate Separate(t: seq<int>)
  {
    && |t| == 2
    && (forall i: Side :: t[i] >= 0)
    && (forall i: Side :: t[i] % 2 == 0)
  }

  lemma R5_grouped(t: seq<int>)
    requires |t| == 2 && t[0] >= 0 && t[1] >= 0
    requires t[0] % 2 == 0 && t[1] % 2 == 0   // ◀ R5
    ensures Grouped(t)
  {
  }

  lemma R5_separate(t: seq<int>)
    requires |t| == 2 && t[0] >= 0 && t[1] >= 0
    requires t[1] % 2 == 0 && t[0] % 2 == 0   // ◀ R5
    ensures Separate(t)
  {
  }

  // R6 · a recursive lemma call at k - 1 changes the CONTEXT: it is induction along a run. The
  // run b starts at 0 and each number is the one before plus 2, or three times it. The fact at
  // k - 1 comes from the call, and one step carries it to k.
  ghost predicate Walk(b: seq<int>)
  {
    && |b| >= 1 && b[0] == 0
    && forall k :: 0 <= k < |b| - 1 ==> b[k + 1] == b[k] + 2 || b[k + 1] == 3 * b[k]
  }

  lemma {:induction false} R6_at(b: seq<int>, k: nat)
    requires Walk(b) && k < |b|
    ensures b[k] % 2 == 0
  {
    if k > 0 {
      // ? assert b[k - 1] % 2 == 0;
      R6_at(b, k - 1);   // ◀ R6
    }
  }

  // R7 · a `forall` statement changes the CONTEXT: its body proves the `ensures` for one arbitrary
  // k, here by calling a lemma at k; afterwards the fact is known for every k.
  lemma R7_everywhere(b: seq<int>)
    requires Walk(b)
    ensures forall k :: 0 <= k < |b| ==> b[k] % 2 == 0
  {
    forall k | 0 <= k < |b|
      ensures b[k] % 2 == 0
    {
      R6_at(b, k);   // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4 + R5: design an invariant. Wanted, in every state: the pot painted last is no
  // longer on the plank (Once). Paint does not keep Once by itself (W1_once_alone), so ask of the
  // failing step: which fact about the state before it was missing? Paint needs to know the
  // numbers on the plank; Make then needs to know how made relates to painted, also when the
  // plank is empty. With both conjuncts in Fine, every lemma here closes with an empty body.
  ghost predicate Once(s: Pottery)
  {
    forall k :: 0 <= k < |s.plank| ==> s.plank[k] != s.painted
  }

  ghost predicate Fine(s: Pottery)
  {
    && (forall k :: 0 <= k < |s.plank| ==> s.plank[k] == s.painted + 1 + k)   // ◀ W1
    && s.made == s.painted + |s.plank|   // ◀ W1
  }

  lemma W1_once_alone(s: Pottery, s': Pottery)
    requires Once(s) && Paint(s, s')
  {
    // ? assert Once(s');
  }

  lemma W1_start(s: Pottery)
    requires s == Pottery(0, [], 0)
    ensures Fine(s)
  {
  }

  lemma W1_make(s: Pottery, s': Pottery)
    requires Fine(s) && Make(s, s')
    ensures Fine(s')
  {
  }

  lemma W1_paint(s: Pottery, s': Pottery)
    requires Fine(s) && Paint(s, s')
    ensures Fine(s')
  {
  }

  lemma W1_fine_once(s: Pottery)
    requires Fine(s)
    ensures Once(s)
  {
  }

  // W2 · R6 + R7 on W1's invariant: Once holds in every state of a working day. Induction along
  // the day carries Fine, not Once; Once is read off at each index at the end.
  ghost predicate Day(b: seq<Pottery>)
  {
    && |b| >= 1 && b[0] == Pottery(0, [], 0)
    && forall k :: 0 <= k < |b| - 1 ==> Make(b[k], b[k + 1]) || Paint(b[k], b[k + 1])
  }

  lemma {:induction false} W2_at(b: seq<Pottery>, k: nat)
    requires Day(b) && k < |b|
    ensures Fine(b[k])
  {
    if k > 0 {
      W2_at(b, k - 1);   // ◀ W2
      if Make(b[k - 1], b[k]) {
        W1_make(b[k - 1], b[k]);
      } else {
        W1_paint(b[k - 1], b[k]);
      }
    }
  }

  lemma W2_all(b: seq<Pottery>)
    requires Day(b)
    ensures forall k :: 0 <= k < |b| ==> Once(b[k])
  {
    forall k | 0 <= k < |b|
      ensures Once(b[k])
    {
      W2_at(b, k);   // ◀ W2
      W1_fine_once(b[k]);
    }
  }
}

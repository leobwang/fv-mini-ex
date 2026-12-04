/* Guide for H101 (ARIES-lite: redo then undo).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/14_transactions_and_recovery/H101_aries_lite_recovery/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H101` runs every experiment and
    prints what it says.
  - To try a SKELETON checkpoint of the exercise, make a copy of problem.dfy with your proof in it
    and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on the same objects (integer sequences and a map of them; no log
records, no pages).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences and slices, maps, recursive
functions, `forall`/`exists` in specifications).
*/
module H101Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Integer sequences s: seq<int>.
  // Big(s) is the LAST element of s above 9, or 0 if there is none. Like most recursive spec
  // functions on sequences it peels off the last element: Big(s) is defined from s[..|s| - 1].
  ghost function Big(s: seq<int>): int {
    if |s| == 0 then 0 else if s[|s| - 1] > 9 then s[|s| - 1] else Big(s[..|s| - 1])
  }

  // Sweep(s, i, cur) scans s FORWARD from position i, keeping in cur the latest element above 9
  // seen so far. It counts UP, so its termination measure is |s| - i.
  function Sweep(s: seq<int>, i: nat, cur: int): int
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then cur else Sweep(s, i + 1, if s[i] > 9 then s[i] else cur)
  }

  // Rewind(v, s) walks s BACKWARD from its last element: every negative element x it meets
  // replaces the value by -x. So it ends at -x for the first negative x of s, or at v if s has
  // none.
  function Rewind(v: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then v
    else if s[|s| - 1] < 0 then Rewind(-s[|s| - 1], s[..|s| - 1])
    else Rewind(v, s[..|s| - 1])
  }

  // Rising(s): every element is at least the last element above 9 before it.
  ghost predicate Rising(s: seq<int>) {
    forall i :: 0 <= i < |s| ==> s[i] >= Big(s[..i])
  }

  // A map of sequences, and two maps of their Big values: one computed on s[..|s|].
  ghost function Bigs(m: map<nat, seq<int>>): map<nat, int> {
    map k | k in m :: Big(m[k])
  }

  ghost function BigsOfWhole(m: map<nat, seq<int>>): map<nat, int> {
    map k | k in m :: Big(m[k][..|m[k]|])
  }

  // ==== Part R ===============================================================================

  // R1 · `forall i | R(i) ensures Q(i) { … }` changes the CONTEXT: its body proves Q(i) for one
  // arbitrary i, then forall i :: R(i) ==> Q(i) is known. Here Q is about a prefix of a prefix,
  // so the body is an extensionality step: s[..k][..i] is s[..i].
  lemma R1_rising_prefix(s: seq<int>, k: nat)
    requires k <= |s| && Rising(s)
    ensures Rising(s[..k])
  {
    forall i | 0 <= i < k ensures s[i] >= Big(s[..k][..i]) {
      // ? assert s[i] >= Big(s[..i]);
      assert s[..k][..i] == s[..i];   // ◀ R1
    }
  }


  // R2 · `assert s[..i + 1][..i] == s[..i];` changes the CONTEXT. Big(s[..i + 1]) unfolds one
  // element only when the verifier sees that s[..i + 1] without its last element is s[..i]. The
  // assert makes it compare the two sequences element by element (extensionality).
  lemma R2_unfold(s: seq<int>, i: nat)
    requires i < |s|
    ensures Big(s[..i + 1]) == (if s[i] > 9 then s[i] else Big(s[..i]))
  {
    // ? assert s[..i + 1][i] == s[i];
    // ? assert Big(s[..i + 1]) == (if s[i] > 9 then s[i] else Big(s[..i]));
    assert s[..i + 1][..i] == s[..i];   // ◀ R2
  }

  // R3 · `assert s[..|s|] == s;` changes the CONTEXT. A scan that ends at i = |s| knows a fact
  // about s[..|s|]; the verifier does not treat that as s until this assert.
  lemma R3_whole(s: seq<int>)
    ensures Big(s[..|s|]) == Big(s)
  {
    assert s[..|s|] == s;   // ◀ R3
  }

  // R4 · `decreases |s| - i` on a lemma whose recursive call goes UP (i + 1) changes the GOAL
  // LIST: the termination goal of that call becomes "|s| - i goes down". The default measure
  // (the parameters in order) does not go down when i grows.
  lemma {:induction false} R4_sweep_keeps(s: seq<int>, i: nat, cur: int)
    requires i <= |s|
    requires forall j :: i <= j < |s| ==> s[j] <= 9
    ensures Sweep(s, i, cur) == cur
    decreases |s| - i   // ◀ R4
  {
    if i < |s| {
      R4_sweep_keeps(s, i + 1, cur);   // ◀ R4
    }
  }

  // R5 · a recursive lemma call on the prefix, `L(s[..|s| - 1]);`, changes the CONTEXT: the
  // lemma's own ensures becomes known for the shorter sequence (the induction hypothesis), with
  // a termination goal that decreases |s| meets. {:induction false} turns off Dafny's automatic
  // induction, which would otherwise make this call by itself; the guide needs it so the step
  // shows.
  lemma {:induction false} R5_rewind_none(v: int, s: seq<int>)
    requires forall j :: 0 <= j < |s| ==> s[j] >= 0
    ensures Rewind(v, s) == v
    decreases |s|
  {
    if |s| > 0 {
      // ? assert Rewind(v, s) == Rewind(v, s[..|s| - 1]);
      R5_rewind_none(v, s[..|s| - 1]);   // ◀ R5
    }
  }

  // R6 · `if j :| P(j) { A } else { B }` changes the CONTEXT: in A, j is a name with P(j); in B,
  // no such j exists, so forall j :: !P(j) is known.
  lemma {:induction false} R6_split(s: seq<int>)
    ensures Rewind(4, s) == 4 || exists j :: 0 <= j < |s| && s[j] < 0
  {
    if j :| 0 <= j < |s| && s[j] < 0 {
      // ? assert s[j] < 0;
    } else {
      // ? assert forall k :: 0 <= k < |s| ==> s[k] >= 0;
      R5_rewind_none(4, s);   // ◀ R6
    }
  }

  // R7 · a lemma with `returns (f: nat)` changes the CONTEXT of its caller: `var f := L(..);`
  // names the value the lemma produced, with its ensures about f. Here: from any negative
  // position g, the FIRST negative position. Its recursive call is the induction (on g).
  lemma R7_first_neg(s: seq<int>, g: nat) returns (f: nat)
    requires g < |s| && s[g] < 0
    ensures f <= g && s[f] < 0 && forall j :: 0 <= j < f ==> s[j] >= 0
  {
    f := g;
    if j :| 0 <= j < g && s[j] < 0 {
      f := R7_first_neg(s, j);   // ◀ R7
      // ? assert f <= j;
    }
  }

  // R8 · `forall k | k in m ensures A[k] == B[k] { L(k); }` changes the CONTEXT: the equation
  // holds at every key. When A and B are map comprehensions over the same keys, that is all
  // map equality needs; the keys agree by themselves.
  lemma R8_maps(m: map<nat, seq<int>>)
    ensures BigsOfWhole(m) == Bigs(m)
  {
    // ? assert BigsOfWhole(m).Keys == Bigs(m).Keys;
    forall k | k in m ensures BigsOfWhole(m)[k] == Bigs(m)[k] {
      R3_whole(m[k]);   // ◀ R8
    }
  }
  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: the forward scan computes Big. Sweep counts up, so the induction is
  // stated for EVERY start i, with a hypothesis saying what cur holds at i: the latest element
  // above 9 before i. At i == |s|: R3. At i < |s|: R2 at i, then the call at i + 1.
  lemma {:induction false} W1_sweep(s: seq<int>, i: nat, cur: int)
    requires i <= |s| && cur == Big(s[..i])
    ensures Sweep(s, i, cur) == Big(s)
    decreases |s| - i
  {
    if i == |s| {
      assert s[..|s|] == s;   // ◀ W1
    } else {
      assert s[..i + 1][..i] == s[..i];   // ◀ W1
      W1_sweep(s, i + 1, if s[i] > 9 then s[i] else cur);   // ◀ W1
    }
  }

  // The fact from the start: one call of W1 at i = 0 (s[..0] is empty, so Big is 0).
  lemma W1_from_start(s: seq<int>)
    ensures Sweep(s, 0, 0) == Big(s)
  {
    // ? assert Big(s[..0]) == 0;
    W1_sweep(s, 0, 0);   // ◀ W1
  }

  // W2 · R6 + R7: the first negative position, or |s| when there is none. The case split names
  // some negative position g; R7 turns it into the first one.
  lemma W2_first_or_end(s: seq<int>) returns (f: nat)
    ensures f <= |s| && forall j :: 0 <= j < f ==> s[j] >= 0
    ensures f < |s| ==> s[f] < 0
  {
    f := |s|;
    if g :| 0 <= g < |s| && s[g] < 0 {
      f := R7_first_neg(s, g);   // ◀ W2
    }
  }
}

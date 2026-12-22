/* Guide for M271 (ReLU policy output stays within actuator limits).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M271_relu_policy_actuator_bound/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M271` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (sums and squares of integer
sequences, not intervals and networks).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices, recursive
functions, `forall` in specs).
*/
module M271Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s) = s[0] + s[1] + ... , peeling the FIRST element, like the exercise's Dot.
  // NonNeg(s): every element of s is at least 0.
  // Sq(v) = v * v is OPAQUE, like the exercise's Scale: outside a `reveal Sq();` the verifier
  // knows nothing about its value. SqNonNeg and SqMono are the facts about it, proved once with
  // reveal; other proofs call them.
  // SumSq(s) = Sq(s[0]) + Sq(s[1]) + ... ; Sums(rows) is the seq of the row totals, built by a
  // seq comprehension like the exercise's Layer.
  function Total(s: seq<int>): int
  {
    if |s| == 0 then 0 else s[0] + Total(s[1..])
  }

  predicate NonNeg(s: seq<int>)
  {
    forall k :: 0 <= k < |s| ==> 0 <= s[k]
  }

  opaque function Sq(v: int): int { v * v }

  lemma SqNonNeg(v: int)
    ensures 0 <= Sq(v)
  {
    reveal Sq();
  }

  lemma SqMono(a: int, b: int)
    requires 0 <= a <= b
    ensures Sq(a) <= Sq(b)
  {
    reveal Sq();
  }

  function SumSq(s: seq<int>): int
  {
    if |s| == 0 then 0 else Sq(s[0]) + SumSq(s[1..])
  }

  function Sums(rows: seq<seq<int>>): seq<int>
  {
    seq(|rows|, i requires 0 <= i < |rows| => Total(rows[i]))
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `L(s[1..]);` changes the CONTEXT: the lemma's own ensures at the
  // tail becomes known (the induction hypothesis), after its requires at the tail is proved.
  // Total(s) unfolds one level by itself, so the hypothesis about Total(s[1..]) closes the goal.
  // {:induction false} turns off Dafny's automatic induction, which would otherwise make the
  // call redundant.
  lemma {:induction false} R1_total(s: seq<int>)
    requires NonNeg(s)
    ensures 0 <= Total(s)
  {
    if |s| > 0 {
      // ? assert NonNeg(s[1..]);
      R1_total(s[1..]);   // ◀ R1
      // ? assert 0 <= Total(s[1..]);
    }
  }

  // R2 · a call of a given lemma about an opaque function, `SqNonNeg(a);`, changes the CONTEXT:
  // its ensures at a becomes known. The body of Sq is hidden, so the verifier cannot compute
  // Sq(a) == a * a; the lemma is the only fact it gets. (Plain b * b is not hidden.)
  lemma R2_sq(a: int, b: int)
    ensures 0 <= Sq(a) + b * b
  {
    // ? assert Sq(a) == a * a;
    SqNonNeg(a);   // ◀ R2
  }

  // R3 · `forall x | P(x) { L(x); }` (a forall statement) changes the CONTEXT: it proves the
  // lemma's ensures for an arbitrary x with P(x), and afterwards
  // `forall x :: P(x) ==> (L's ensures at x)` is known. One call L(t) gives the fact at t only.
  // x may range over any type: here over every sequence s.
  lemma R3_all()
    ensures forall s :: NonNeg(s) ==> 0 <= Total(s)
  {
    forall s | NonNeg(s) { R1_total(s); }   // ◀ R3
  }

  // R4 · two lemma calls in a row change the CONTEXT in order: the first call's ensures is known
  // when the second call's requires is checked. Here SqMono(0, Total(s)) requires
  // 0 <= Total(s), which R1_total(s) supplies, so R1_total comes first.
  lemma R4_chain(s: seq<int>)
    requires NonNeg(s)
    ensures Sq(0) <= Sq(Total(s))
  {
    // ? assert 0 <= Total(s);
    R1_total(s);              // ◀ R4
    SqMono(0, Total(s));
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a sum of squares is at least 0, by induction on s.
  //   when |s| > 0: the first term from the given lemma (R2), the rest from the recursive call
  //   on the tail (R1). When |s| == 0, SumSq(s) unfolds to 0 by itself.
  lemma {:induction false} W1_sumSq(s: seq<int>)
    ensures 0 <= SumSq(s)
  {
    if |s| > 0 {
      SqNonNeg(s[0]);       // ◀ W1
      W1_sumSq(s[1..]);     // ◀ W1
    }
  }

  // W2 · R3 + R4: the total of the row totals is at least 0.
  //   a forall statement over the rows 0 <= i < |rows| gives every element of Sums(rows) (R3);
  //   that is the requires of R1_total at Sums(rows), so the call comes after it (R4).
  lemma W2_sums(rows: seq<seq<int>>)
    requires forall i :: 0 <= i < |rows| ==> NonNeg(rows[i])
    ensures 0 <= Total(Sums(rows))
  {
    forall i | 0 <= i < |rows| { R1_total(rows[i]); }   // ◀ W2
    // ? assert NonNeg(Sums(rows));
    R1_total(Sums(rows));
  }
}

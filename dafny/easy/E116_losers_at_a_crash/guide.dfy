/* Guide for E116 (Losers at a crash).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E116_losers_at_a_crash/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E116` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a ping/ack network log).
Assumed: Dafny basics (functions with `requires`/`ensures`, datatypes and their fields,
sequences, set literals and `x in s`).
*/
module E116Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A network log. log: seq<Ev> lists the messages in the order they were seen: Ping(id) (a
  // request numbered id was sent) and Ack(id) (request id was answered). Both have a field .id.
  // Mentioned(log, n): some message of log carries number n. Pinged(log, n): log contains Ping(n).
  // Both are ghost: specs may use them, code may not.
  datatype Ev = Ping(id: nat) | Ack(id: nat)

  ghost predicate Mentioned(log: seq<Ev>, n: nat) {
    exists i :: 0 <= i < |log| && log[i].id == n
  }

  ghost predicate Pinged(log: seq<Ev>, n: nat) {
    exists i :: 0 <= i < |log| && log[i] == Ping(n)
  }

  // ==== Part R ===============================================================================

  // R1 · `set i | 0 <= i < |s| && C(i) :: F(i)` (a set comprehension over the positions of a
  // sequence) changes the CONTEXT: y is a member exactly when y == F(i) for some i with
  // 0 <= i < |s| and C(i). The bound on i makes the set finite, so compiled code may build it.
  // Each filter condition C(i) is what the verifier knows about the members it picked.
  function R1_Positives(s: seq<int>): set<int>
    ensures forall x :: x in R1_Positives(s) ==> x > 0
  {
    set i | 0 <= i < |s|
            && s[i] > 0              // ◀ R1
          :: s[i]
  }

  // A member needs a position that picks it. The verifier tries only terms already in the
  // proof, so on a literal sequence you name the position first.
  lemma R1_member()
    ensures 7 in R1_Positives([3, 7])
  {
    assert [3, 7][1] == 7;           // ◀ R1
  }

  method R1_ranges(s: seq<int>) {
    // ? var bad := set x: int | x > 0;
    // ? var ok := set x | x in s && x > 0;
  }

  // R2 · a named result `function F(..): (r: T)` with `ensures forall x :: x in r <==> P(x)`
  // changes the GOAL LIST. In the ensures, r stands for F's value (callers see F(..) in its
  // place). `<==>` binds weakest, so the right side is all of `P(x)`, and it is two goals: every
  // member satisfies P (==>), and every x with P(x) is a member (<==). A set that is too big
  // breaks the first; a set that is too small breaks the second.
  function R2_Both(a: seq<int>, b: seq<int>): (r: set<int>)
    ensures forall x :: x in r <==> x in a || x in b
  {
    (set i | 0 <= i < |a| :: a[i])
    + (set j | 0 <= j < |b| :: b[j])  // ◀ R2
  }

  lemma R2_callers(a: seq<int>, b: seq<int>) {
    // ? assert forall x :: x in b ==> x in R2_Both(a, b);
  }

  // R3 · a `ghost predicate` with `exists` in a compiled function's ensures changes the CONTEXT
  // and the GOAL. Where it is ASSUMED (the <== direction starts from it), the exists hands the
  // verifier a position i, the witness that R1_member had to write by hand. Where it is a GOAL
  // (the ==> direction), the member's own position is the witness. Code may not call it, and a
  // comprehension cannot range over all n: nat that satisfy it.
  function R3_Ids(log: seq<Ev>): (r: set<nat>)
    ensures forall n :: n in r <==> Mentioned(log, n)
  {
    set i | 0 <= i < |log| :: log[i].id
  }

  lemma R3_witness(log: seq<Ev>, n: nat)
    requires Mentioned(log, n)
  {
    // ? assert n in (set i | 0 <= i < |log| :: log[i].id);
  }

  function R3_HasThree(log: seq<Ev>): bool {
    // ? Mentioned(log, 3) ||
    3 in R3_Ids(log)
  }

  method R3_ranges(log: seq<Ev>) {
    // ? var bad := set n: nat | Mentioned(log, n);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the requests still unanswered, the ids pinged and never acked. Range over
  // the positions (R1, R3), filter on the conditions of the ensures at log[i].id (R1); the iff
  // (R2) then needs no step.
  function W1_Unacked(log: seq<Ev>): (r: set<nat>)
    ensures forall n :: n in r <==> Pinged(log, n) && Ack(n) !in log
  {
    set i | 0 <= i < |log| && log[i].Ping?
            && Ack(log[i].id) !in log      // ◀ W1
          :: log[i].id
  }
}

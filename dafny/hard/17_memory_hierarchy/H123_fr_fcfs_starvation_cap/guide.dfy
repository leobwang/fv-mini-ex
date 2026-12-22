/* Guide for H123 (FR-FCFS with a starvation cap).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate, or one `requires`:
    commenting it out removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H123_fr_fcfs_starvation_cap/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H123` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a conveyor belt and its runs).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes with update syntax,
sequences and slices, ghost predicates, `if` in a lemma body).
*/
module H123Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A relay (R1): Push(r, v) moves mid to out and puts v into mid.
  datatype Relay = Relay(out: int, mid: int)

  ghost function Push(r: Relay, v: int): Relay
  {
    Relay(r.mid, v)
  }

  // A conveyor belt with at most 3 items (R2, R5, W1). put[k] is the clock reading when the item
  // now in slot k was loaded, so clock - put[k] is how long it has waited. Load adds an item at the
  // back; Ship sends the item in slot 0 away, every other item moves forward one slot, and the
  // clock ticks.
  datatype Belt = Belt(clock: nat, put: seq<nat>)

  ghost function Load(b: Belt): Belt
  {
    b.(put := b.put + [b.clock])
  }

  ghost function Ship(b: Belt): Belt
    requires |b.put| > 0
  {
    Belt(b.clock + 1, b.put[1..])
  }

  // The property wanted: no item has waited more than 2 ticks.
  ghost predicate Waited2(b: Belt)
  {
    forall k :: 0 <= k < |b.put| ==> b.clock - b.put[k] <= 2
  }

  // ==== Part R ===============================================================================

  // R1 · a conjunct found from a counterexample to induction changes the CONTEXT of the step
  // lemma. An invariant is assumed before a step and must hold after it. The first guess, the
  // property itself (out <= 5), is not kept: from Relay(0, 9), which satisfies it, Push gives
  // out == 9. No run reaches that state, but the step lemma does not know that. The error's
  // related location names the conjunct that broke (out <= 5); the fix is a fact about the OLD
  // state that rules the bad state out (mid <= 5), added as a new conjunct.
  ghost predicate RelayInv(r: Relay)
  {
    && r.out <= 5
    && r.mid <= 5                                           // ◀ R1
  }

  lemma R1_push(r: Relay, v: int)
    requires RelayInv(r) && v <= 5
    ensures RelayInv(Push(r, v))
  {
  }

  lemma R1_cti()
  {
    // ? assert Relay(0, 9).out <= 5 && Push(Relay(0, 9), 0).out > 5;
  }

  // R2 · a bound indexed by position changes the CONTEXT. Waited2 is not inductive: a belt whose
  // items in slots 0 and 1 have both waited 2 satisfies it, and after Ship the item now in slot 0
  // has waited 3. What is true is stronger: an item further back has waited less, because it has
  // been on the belt for fewer ships. In slot k it has waited at most 2 - k. Ship moves the item
  // in slot k + 1 to slot k and adds one tick, so the bound for slot k + 1 gives the bound for
  // slot k. The step lemmas below have empty bodies; the indexed line is what makes them true.
  // Commenting it out leaves the first guess, Waited2 alone, and R2_ship fails.
  ghost predicate BeltInv(b: Belt)
  {
    && Waited2(b)
    && (forall k :: 0 <= k < |b.put| ==> b.clock - b.put[k] <= 2 - k)   // ◀ R2
  }

  lemma R2_load(b: Belt)
    requires BeltInv(b) && |b.put| < 3
    ensures BeltInv(Load(b))
  {
  }

  lemma R2_ship(b: Belt)
    requires BeltInv(b) && |b.put| > 0
    ensures BeltInv(Ship(b))
  {
  }

  lemma R2_safe(b: Belt)
    requires BeltInv(b)
    ensures Waited2(b)
  {
  }

  // The plain bound, and the concrete belt that breaks it.
  lemma R2_plain(b: Belt)
    requires |b.put| > 0 && Waited2(b)
  {
    // ? assert Waited2(Ship(b));
  }

  lemma R2_cti()
  {
    // ? assert Waited2(Belt(5, [3, 3])) && Ship(Belt(5, [3, 3])).clock - Ship(Belt(5, [3, 3])).put[0] == 3;
  }

  // R3 · removing the element at index j, `s[..j] + s[j + 1..]`, changes the CONTEXT with no
  // step: the length drops by one, the elements before j keep their index, and the elements
  // after j move forward one index (r[k] == s[k + 1] for k >= j). An index fact about the result
  // therefore splits at j.
  lemma R3_remove(s: seq<int>, j: nat)
    requires j < |s|
  {
    var r := s[..j] + s[j + 1..];
    // ? assert |r| == |s| - 1;
    // ? assert forall k :: 0 <= k < j ==> r[k] == s[k];
    // ? assert forall k :: j <= k < |r| ==> r[k] == s[k + 1];
    // ? assert forall k :: 0 <= k < |r| ==> r[k] == s[k];
  }

  // R4 · order stated for EVERY pair of indices changes the CONTEXT: one instance of the
  // quantifier compares any two elements directly, so a bound on s[0] is a bound on every
  // element, and removing an element or appending one that is at least every element keeps the
  // order, all with no step. Order stated for neighbours only (s[k] <= s[k + 1]) is the same fact
  // mathematically, but getting s[0] <= s[k] from it is a chain of k steps, which needs an
  // induction the verifier does not do by itself.
  ghost predicate Up(s: seq<int>)
  {
    forall i, k :: 0 <= i < k < |s| ==> s[i] <= s[k]
  }

  lemma R4_front(s: seq<int>, c: int)
    requires Up(s)                                          // ◀ R4
    requires |s| > 0 && s[0] >= c
    ensures forall k :: 0 <= k < |s| ==> s[k] >= c
  {
    // ? assert forall j :: 0 <= j < |s| ==> Up(s[..j] + s[j + 1..]);
  }

  lemma R4_append(s: seq<int>, v: int)
    requires Up(s)
    requires forall k :: 0 <= k < |s| ==> s[k] <= v         // ◀ R4
    ensures Up(s + [v])
  {
  }

  lemma R4_neighbours(s: seq<int>, c: int)
    requires forall k :: 0 <= k < |s| - 1 ==> s[k] <= s[k + 1]
    requires |s| > 0 && s[0] >= c
  {
    // ? assert forall k :: 0 <= k < |s| ==> s[k] >= c;
    // ? assert Up(s);
  }

  // R5 · a recursive lemma call over a run changes the CONTEXT: it is the induction hypothesis,
  // the lemma's ensures at the call's arguments. A run is consumed one move at a time, so the
  // call is on ms[1..] from the NEXT state, and the lemma is stated for every belt where BeltInv
  // holds, not only the empty one. `decreases |ms|` is the measure: Dafny's default compares the
  // parameters in order, starting with b, which a move does not make smaller.
  // {:induction false} turns off Dafny's own induction, so the call below is needed.
  datatype Mv = Put | Send

  ghost predicate MvOK(b: Belt, m: Mv)
  {
    match m
    case Put => |b.put| < 3
    case Send => |b.put| > 0
  }

  ghost function Move(b: Belt, m: Mv): Belt
    requires MvOK(b, m)
  {
    match m
    case Put => Load(b)
    case Send => Ship(b)
  }

  ghost predicate BeltRuns(b: Belt, ms: seq<Mv>)
    decreases |ms|
  {
    ms == [] || (MvOK(b, ms[0]) && BeltRuns(Move(b, ms[0]), ms[1..]))
  }

  ghost function BeltAfter(b: Belt, ms: seq<Mv>): Belt
    requires BeltRuns(b, ms)
    decreases |ms|
  {
    if ms == [] then b else BeltAfter(Move(b, ms[0]), ms[1..])
  }

  lemma {:induction false} R5_run(b: Belt, ms: seq<Mv>)
    requires BeltInv(b) && BeltRuns(b, ms)
    ensures BeltInv(BeltAfter(b, ms))
    decreases |ms|                                          // ◀ R5
  {
    if ms != [] {
      // ? assert BeltInv(Move(b, ms[0]));
      R5_run(Move(b, ms[0]), ms[1..]);                      // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R5: from an empty belt, no item has waited more than 2 ticks after any run. The
  // empty belt satisfies BeltInv (nothing on it), R5_run carries BeltInv to the end of the run,
  // and the indexed bound gives Waited2 there (R2_safe; the verifier finds it by reading BeltInv).
  // An induction on ms inside W1_start itself would have a hypothesis about the empty belt only,
  // which says nothing after the first Load.
  lemma W1_start(t: nat, ms: seq<Mv>)
    requires BeltRuns(Belt(t, []), ms)
    ensures Waited2(BeltAfter(Belt(t, []), ms))
  {
    R5_run(Belt(t, []), ms);                                // ◀ W1
  }
}

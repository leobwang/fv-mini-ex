/* Guide for H136 (Process tree: every process reaches init).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is the step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/20_processes_and_scheduling/H136_process_tree_reaches_init/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H136` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a hiking trail and a bakery's
ticket machine, not a process table).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, sequences and sequence update
`s[i := v]`, `exists` and `forall`, `forall` statements, recursive ghost functions).
*/
module H136Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Halve(x, n): halve x (rounding down) at most n times, stopping early once x <= 1. n is fuel:
  // an upper bound on the number of steps, not the number taken.
  ghost function Halve(x: nat, n: nat): nat
  {
    if n == 0 || x <= 1 then x else Halve(x / 2, n - 1)
  }

  // A hiking trail. The signpost at spot k points to spot to[k]; spot 0 is the campsite. d[k] is
  // the number painted on the post. Marked(to, d): every spot other than the campsite points to
  // a spot on the map whose number is smaller.
  ghost predicate Marked(to: seq<int>, d: seq<nat>)
  {
    |d| == |to| && forall k :: 0 < k < |to| ==> 0 <= to[k] < |to| && d[to[k]] < d[k]
  }

  // Steps(to, d, x): how many signposts you follow from x to the campsite. The recursion goes
  // to another spot, so it terminates because the painted number goes down: decreases d[x].
  ghost function Steps(to: seq<int>, d: seq<nat>, x: int): nat
    requires Marked(to, d) && 0 <= x < |to|
    decreases d[x]
  {
    if x == 0 then 0 else 1 + Steps(to, d, to[x])
  }

  // Walk(to, x, n): follow signposts from x at most n times; stop early at the campsite or off
  // the map. Fuel again, so its decreases is n.
  ghost function Walk(to: seq<int>, x: int, n: nat): int
    decreases n
  {
    if n == 0 || x == 0 || !(0 <= x < |to|) then x else Walk(to, to[x], n - 1)
  }

  // Reaches(to, x): with SOME fuel, the walk from x ends at the campsite. (Named, so that a
  // `forall x` over it has the term Reaches(to, x) to trigger on.)
  ghost predicate Reaches(to: seq<int>, x: int)
  {
    exists n: nat :: Walk(to, x, n) == 0
  }

  // A bakery's ticket machine. tk[i] is customer i's ticket (0: none); next is the number the
  // machine prints next.
  datatype Bakery = Bakery(tk: seq<nat>, next: nat)

  ghost predicate BInit(b: Bakery)
  {
    b.next == 1 && forall i :: 0 <= i < |b.tk| ==> b.tk[i] == 0
  }

  // customer i, who holds no ticket, takes the next one
  ghost predicate Take(b: Bakery, b': Bakery, i: int)
  {
    0 <= i < |b.tk| && b.tk[i] == 0 && b' == Bakery(b.tk[i := b.next], b.next + 1)
  }

  // customer i is served and hands the ticket back
  ghost predicate Serve(b: Bakery, b': Bakery, i: int)
  {
    0 <= i < |b.tk| && b.tk[i] != 0 && b' == b.(tk := b.tk[i := 0])
  }

  ghost predicate BNext(b: Bakery, b': Bakery)
  {
    (exists i :: Take(b, b', i)) || (exists i :: Serve(b, b', i))
  }

  ghost predicate BTrace(t: seq<Bakery>)
  {
    |t| > 0 && BInit(t[0]) && forall j :: 0 <= j < |t| - 1 ==> BNext(t[j], t[j + 1])
  }

  // what the bakery guarantees: no two customers hold the same ticket
  ghost predicate BSafe(b: Bakery)
  {
    forall i, j :: 0 <= i < |b.tk| && 0 <= j < |b.tk| && i != j && b.tk[i] != 0 ==> b.tk[i] != b.tk[j]
  }

  // ==== Part R ===============================================================================

  // R1 · more fuel never hurts, by `{:induction false}` and a recursive call. A fuel-indexed
  // function that has stopped stays stopped. The proof is an induction on the fuel n: when the
  // function takes a step, call the lemma at the next argument with n - 1 and m - 1 (the
  // induction hypothesis); in every case that stops, the definition alone finishes. With
  // {:induction false} Dafny assumes nothing for you, so the call is a real step.
  lemma {:induction false} R1_more_fuel(x: nat, n: nat, m: nat)
    requires Halve(x, n) <= 1 && n <= m
    ensures Halve(x, m) <= 1
  {
    if n > 0 && x > 1 {
      // ? assert Halve(x / 2, n - 1) <= 1;
      R1_more_fuel(x / 2, n - 1, m - 1);      // ◀ R1
    }
  }

  // R2 · `decreases e` on a lemma that recurses to ANOTHER index, by a rank. The recursive call
  // goes from spot x to spot to[x], which may be a larger index, so the default measure (the
  // parameters in order) does not go down. The painted number does: `decreases d[x]` makes the
  // induction run on the rank. The call is the induction hypothesis at to[x].
  lemma {:induction false} R2_rank(to: seq<int>, d: seq<nat>, x: int)
    requires Marked(to, d) && 0 <= x < |to|
    ensures Steps(to, d, x) <= d[x]
    decreases d[x]                            // ◀ R2
  {
    if x != 0 {
      // ? assert d[to[x]] < d[x];
      R2_rank(to, d, to[x]);                  // ◀ R2
    }
  }

  // R3 · an `exists` goal needs a witness term. The verifier never invents a value for n: it
  // tries only terms already in the proof. Mentioning Halve(x, 0) puts the term in, and the
  // exists follows. A lemma whose ensures mentions F(t) does the same at the call.
  lemma R3_witness(x: nat)
    requires x <= 1
    ensures exists n: nat :: Halve(x, n) <= 1
  {
    assert Halve(x, 0) == x;                  // ◀ R3
  }

  // R4 · induction over an index, by a recursive call at k - 1. To show a fact at every index of
  // a sequence whose neighbours are linked, prove it at k from the fact at k - 1 (the call) and
  // the link between k - 1 and k. {:induction false}: the call is a real step.
  lemma {:induction false} R4_index(t: seq<int>, k: int)
    requires 0 < |t| && t[0] >= 1
    requires forall j :: 0 <= j < |t| - 1 ==> t[j + 1] >= t[j]
    requires 0 <= k < |t|
    ensures t[k] >= 1
  {
    if k > 0 {
      R4_index(t, k - 1);                     // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 on a fuel function: from every spot, walking exactly Steps(to, d, x) signposts
  // reaches the campsite. Induction on the painted number, as in R2. The probe shows what this
  // does NOT give: with fuel d[x] (a bound, not the exact count) the walk from to[x] gets more
  // fuel than its own Steps, and only an R1-style lemma for Walk would say that is enough.
  lemma {:induction false} W1_walk(to: seq<int>, d: seq<nat>, x: int)
    requires Marked(to, d) && 0 <= x < |to|
    ensures Walk(to, x, Steps(to, d, x)) == 0
    decreases d[x]                            // ◀ W1
  {
    if x != 0 {
      W1_walk(to, d, to[x]);                  // ◀ W1
      // ? assert Walk(to, x, d[x]) == 0;
    }
  }

  // W2 · R4 on a state machine, with an invariant you design. BSafe alone is not inductive:
  // nothing in it stops the machine from printing a number a customer already holds. The second
  // conjunct (every ticket handed out is below next) is the clock fact that does. With it, one
  // BNext step keeps BInv with no step lemma: the verifier opens BNext's exists and each step's
  // effect by itself, so the induction needs only the call at k - 1.
  ghost predicate BInv(b: Bakery)
  {
    && BSafe(b)
    && (forall i :: 0 <= i < |b.tk| ==> b.tk[i] < b.next)   // ◀ W2
  }

  lemma {:induction false} W2_at(t: seq<Bakery>, k: int)
    requires BTrace(t) && 0 <= k < |t|
    ensures BInv(t[k])
  {
    if k > 0 {
      // ? assert BInv(t[k - 1]);
      W2_at(t, k - 1);                        // ◀ W2
    }
  }

  // W3 · R3 inside a forall statement: every spot reaches the campsite with SOME fuel. Prove
  // Reaches (an exists) for an arbitrary spot x by calling W1 at x: its ensures mentions
  // Walk(to, x, Steps(to, d, x)), which is the witness.
  lemma W3_all_reach(to: seq<int>, d: seq<nat>)
    requires Marked(to, d)
    ensures forall x :: 0 <= x < |to| ==> Reaches(to, x)
  {
    forall x | 0 <= x < |to|
      ensures Reaches(to, x)
    {
      W1_walk(to, d, x);                      // ◀ W3
    }
  }
}

/* Guide for H114 (Escrow refunds under re-entrant interleavings).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    lemma call shows the error that call gives.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/16_trading_systems_and_ledgers/H114_escrow_reentrancy_exactly_once/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H114` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no deposits, no payments).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, `match`, datatype update
`d.(f := v)`, sequence update `s[i := v]`, `exists`), and the topic's mediums: a fold over an
event stream proved by a recursive lemma call (M185) and a sum-update lemma (M192).
*/
module H114Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A bike station: docked bikes, bikes out on a ride, and the fleet size total. Rent takes a
  // docked bike out, Back docks a riding bike. The property we want: docked <= total.
  datatype Bikes = Bikes(docked: nat, riding: nat, total: nat)
  datatype Ride = Rent | Back

  function BikeStep(b: Bikes, r: Ride): Bikes {
    match r
    case Rent => if b.docked == 0 then b else b.(docked := b.docked - 1, riding := b.riding + 1)
    case Back => if b.riding == 0 then b else b.(docked := b.docked + 1, riding := b.riding - 1)
  }

  // A cloakroom: hooks[h] coats on hook h, desk coats at the desk. The number of coats in the
  // room is not part of the state: like the exercise's init, it is a parameter of the invariant.
  // Tally adds up a sequence head first, like the exercise's Sum. TallyAt says how Tally changes
  // when one entry changes (proved here as M192 proved its lemma).
  function Tally(t: seq<nat>): nat {
    if |t| == 0 then 0 else t[0] + Tally(t[1..])
  }

  lemma TallyAt(t: seq<nat>, j: nat, x: nat)
    requires j < |t|
    ensures Tally(t[j := x]) == Tally(t) - t[j] + x
  {
    if j > 0 { TallyAt(t[1..], j - 1, x); }
  }

  datatype Cloak = Cloak(hooks: seq<nat>, desk: nat)
  datatype Coat = Hang(h: nat) | Fetch(h: nat)

  // Hang(h) moves a coat from the desk to hook h, Fetch(h) from hook h back to the desk. A step
  // whose check fails changes nothing.
  function CoatStep(c: Cloak, a: Coat): Cloak {
    match a
    case Hang(h) =>
      if h >= |c.hooks| || c.desk == 0 then c
      else c.(hooks := c.hooks[h := c.hooks[h] + 1], desk := c.desk - 1)
    case Fetch(h) =>
      if h >= |c.hooks| || c.hooks[h] == 0 then c
      else c.(hooks := c.hooks[h := c.hooks[h] - 1], desk := c.desk + 1)
  }

  // Coats folds CoatStep over a list of steps from the left, like the exercise's Run.
  function Coats(c: Cloak, cs: seq<Coat>): Cloak
    decreases |cs|
  {
    if |cs| == 0 then c else Coats(CoatStep(c, cs[0]), cs[1..])
  }

  // No coat appears or disappears: the desk and the hooks hold all total of them.
  ghost predicate CloakOK(total: nat, c: Cloak) {
    c.desk + Tally(c.hooks) == total
  }

  // No hook holds two coats.
  predicate Tidy(c: Cloak) {
    forall h :: 0 <= h < |c.hooks| ==> c.hooks[h] <= 1
  }

  // ==== Part R ===============================================================================

  // R1 · a strengthening conjunct changes the CONTEXT and the GOAL of the step lemma: the lemma
  // may assume it of the old state (context), and must prove it again of the new one (goal).
  // "docked <= total" alone holds on every run but is not inductive: from Bikes(3, 1, 3), which
  // no run reaches, Back docks a fourth bike (the first probe; a counterexample to induction).
  // The error's related location names the conjunct that broke; the fix is a fact about the
  // OLD state that rules the bad state out, here "every bike is docked or riding".
  ghost predicate BikeInv(b: Bikes) {
    && b.docked <= b.total                // what we want
    && b.docked + b.riding == b.total     // ◀ R1
  }

  lemma R1_strengthen(b: Bikes, r: Ride)
    requires BikeInv(b)
    ensures BikeInv(BikeStep(b, r))
  {
    // ? assert BikeStep(Bikes(3, 1, 3), Back) == Bikes(4, 0, 3);
    // ? assert BikeInv(Bikes(3, 1, 3));
  }

  // R2 · `match a` with a lemma call inside each guarded branch changes the GOAL LIST: one goal
  // per constructor, and in each the step function unfolds to that case. Where the step's check
  // fails the state is unchanged and nothing is needed. Where it passes, Tally of the updated
  // hooks needs TallyAt, whose `requires j < |t|` holds only inside the branch.
  lemma R2_step(total: nat, c: Cloak, a: Coat)
    requires CloakOK(total, c)
    ensures CloakOK(total, CoatStep(c, a))
  {
    match a
    case Hang(h) =>
      // ? TallyAt(c.hooks, h, 0);
      if h < |c.hooks| && c.desk > 0 {
        TallyAt(c.hooks, h, c.hooks[h] + 1);   // ◀ R2
      }
    case Fetch(h) =>
      if h < |c.hooks| && c.hooks[h] > 0 {
        TallyAt(c.hooks, h, c.hooks[h] - 1);   // ◀ R2
      }
  }

  // R3 · a recursive call on the tails changes the CONTEXT: a fact about two sequences entry
  // by entry becomes a fact about their Tallies. Tally(a) unfolds to a[0] + Tally(a[1..]), and
  // the call gives the same fact for the tails a[1..] and b[1..]; its entry-by-entry requires
  // holds for the tails with no step. {:induction false}: the call is the only induction.
  lemma {:induction false} R3_tails(a: seq<nat>, b: seq<nat>)
    requires |a| == |b|
    requires forall k :: 0 <= k < |a| ==> a[k] <= b[k]
    ensures Tally(a) <= Tally(b)
  {
    if |a| > 0 {
      // ? assert Tally(a) == a[0] + Tally(a[1..]);
      R3_tails(a[1..], b[1..]);   // ◀ R3
    }
  }

  // R4 · `assert seq(n, _ => 1)[1..] == seq(n - 1, _ => 1);` changes the CONTEXT. Tally of n
  // ones unfolds to its head plus the Tally of its TAIL, a slice of a comprehension. The
  // verifier does not see by itself that this tail is the comprehension of n - 1 ones; the
  // assert compares them element by element (extensionality), and then the recursive call at
  // n - 1 is about the same sequence.
  lemma {:induction false} R4_ones(n: nat)
    ensures Tally(seq(n, _ => 1)) == n
  {
    if n > 0 {
      // ? assert seq(n, _ => 1)[0] == 1;
      assert seq(n, _ => 1)[1..] == seq(n - 1, _ => 1);   // ◀ R4
      R4_ones(n - 1);                                     // ◀ R4
    }
  }

  // R5 · an induction over a head-first fold, generalized over the start state, changes the
  // CONTEXT. Coats(c, cs) is Coats(CoatStep(c, cs[0]), cs[1..]): the rest of the list runs from
  // the NEXT state. So the lemma is stated for every c with CloakOK(total, c), the step lemma
  // gives it at the next state, and the recursive call there is the induction hypothesis.
  lemma {:induction false} R5_run(total: nat, c: Cloak, cs: seq<Coat>)
    requires CloakOK(total, c)
    ensures CloakOK(total, Coats(c, cs))
    decreases |cs|
  {
    if |cs| > 0 {
      R2_step(total, c, cs[0]);                   // ◀ R5
      R5_run(total, CoatStep(c, cs[0]), cs[1..]);  // ◀ R5
    }
  }

  // R6 · two extensionality asserts in an induction over a concatenation change the CONTEXT.
  // Tally(a + b) unfolds to (a + b)[0] + Tally((a + b)[1..]), and the head is known to be a[0]
  // (the probe). The tail is not known to be a[1..] + b: the second assert says so, and then
  // the recursive call at a[1..] is about the same sequence. The empty case needs one too: the
  // verifier does not see by itself that a + b is b when a is empty.
  lemma {:induction false} R6_concat(a: seq<nat>, b: seq<nat>)
    ensures Tally(a + b) == Tally(a) + Tally(b)
    decreases |a|
  {
    if |a| == 0 {
      assert a + b == b;                       // ◀ R6
    } else {
      // ? assert (a + b)[0] == a[0];
      assert (a + b)[1..] == a[1..] + b;       // ◀ R6
      R6_concat(a[1..], b);                    // ◀ R6
    }
  }

  // R7 · a lemma call whose ensures has a nat on one side changes the CONTEXT: a bound. The
  // verifier does not know that one entry is at most the Tally. TallyAt(t, j, 0) says
  // Tally(t[j := 0]) == Tally(t) - t[j] + 0, and Tally(t[j := 0]) is a nat, so it is >= 0.
  lemma R7_bound(t: seq<nat>, j: nat)
    requires j < |t|
    ensures t[j] <= Tally(t)
  {
    // ? assert t[j] <= Tally(t);
    TallyAt(t, j, 0);   // ◀ R7
    // ? assert Tally(t[j := 0]) >= 0;
  }

  // R8 · a stepping-stone assert changes the CONTEXT. On a symbolic start state c the fold
  // Coats(c, [Hang(h), Fetch(h)]) does not unfold through both steps by itself (the probe). Name
  // the state after the first step and assert what the one-step rest of the list is: then
  // CoatStep unfolds by itself.
  lemma R8_stepping_stone(c: Cloak, h: nat)
    requires h < |c.hooks|
    requires c.desk > 0
    ensures Coats(c, [Hang(h), Fetch(h)]).desk == c.desk
  {
    // ? assert Coats(c, [Hang(h), Fetch(h)]) == CoatStep(CoatStep(c, Hang(h)), Fetch(h));
    var c1 := CoatStep(c, Hang(h));
    assert Coats(c1, [Fetch(h)]) == CoatStep(c1, Fetch(h));   // ◀ R8
  }

  // R9 · `assert P(t);` at a concrete witness changes the CONTEXT. The verifier never invents a
  // witness for `exists`; it tries only terms already in the proof. An assert about the fold at
  // a literal list puts the term in: the fold of a short literal unfolds by itself, and the one
  // fact asserted (hook 1 holds two coats) then breaks Tidy there.
  lemma R9_witness()
    ensures exists cs :: !Tidy(Coats(Cloak([0, 0], 2), cs))
  {
    // ? assert Coats(Cloak([0, 0], 2), [Hang(1), Fetch(1), Hang(1)]).hooks[1] == 2;
    assert Coats(Cloak([0, 0], 2), [Hang(1), Hang(1)]).hooks[1] == 2;   // ◀ R9
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5: from a start state built by a comprehension to a fact after any list of
  // steps. Opening: one coat on each of n hooks, two at the desk. The start state's invariant
  // needs the Tally of the comprehension (R4's lemma); then the fold lemma (R5) carries the
  // invariant to the end, where the wanted fact follows from it with no step.
  function Opening(n: nat): Cloak {
    Cloak(seq(n, _ => 1), 2)
  }

  lemma W1_any_steps(n: nat, cs: seq<Coat>)
    ensures Coats(Opening(n), cs).desk <= n + 2
  {
    // ? assert CloakOK(n + 2, Opening(n));
    R4_ones(n);                       // ◀ W1
    R5_run(n + 2, Opening(n), cs);    // ◀ W1
  }
}

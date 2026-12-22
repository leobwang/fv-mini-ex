/* Guide for M207 (Open-page command sequences).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be a `decreases` or `invariant` line.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M207_open_row_batch/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M207` runs every experiment and prints what it says.
  - To try a checkpoint of the exercise, work on a copy: `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lift that moves between
floors and records where its bell was rung).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, datatypes and datatype
update, sequences and slices, `for` and `while` loops with invariants, `if` in a lemma body).
*/
module M207Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A lift on floors 0..3. Lift(floor, rings): the floor it is on, and the floors at which its
  // bell was rung, oldest first. A move Mv is Up, Down or Ring. Go(l, m) is the lift after one
  // move, or Nope if the move is impossible there (Up at the top, Down at the bottom). Ride(l, ms)
  // makes the moves of ms in order: Nope as soon as one is impossible. Maybe is the guide's own
  // optional value, Nope | Just(get). Tot(s) is the sum of s, front first.
  datatype Maybe<T> = Nope | Just(get: T)
  datatype Mv = Up | Down | Ring
  datatype Lift = Lift(floor: int, rings: seq<int>)

  ghost function Go(l: Lift, m: Mv): Maybe<Lift>
  {
    match m
    case Up => if l.floor < 3 then Just(l.(floor := l.floor + 1)) else Nope
    case Down => if l.floor > 0 then Just(l.(floor := l.floor - 1)) else Nope
    case Ring => Just(l.(rings := l.rings + [l.floor]))
  }

  ghost function Ride(l: Lift, ms: seq<Mv>): Maybe<Lift>
    decreases |ms|
  {
    if ms == [] then Just(l)
    else match Go(l, ms[0])
      case Nope => Nope
      case Just(l') => Ride(l', ms[1..])
  }

  ghost function Tot(s: seq<int>): int
  {
    if s == [] then 0 else s[0] + Tot(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases |ms|` on a lemma changes the GOAL LIST: every recursive call must make |ms|
  // smaller. Without it Dafny uses the parameters in order, l first; the next lift Go(l, ms[0])
  // is not a part of l, so that measure does not go down, even though ms[1..] is shorter.
  lemma {:induction false} R1_ringonly(l: Lift, ms: seq<Mv>, l1: Lift)
    requires forall k :: 0 <= k < |ms| ==> ms[k] == Ring
    requires Ride(l, ms) == Just(l1)
    ensures l1.floor == l.floor
    decreases |ms|                                               // ◀ R1
  {
    if ms != [] {
      R1_ringonly(Go(l, ms[0]).get, ms[1..], l1);
    }
  }

  // R2 · an induction over a run that SUCCEEDED changes the CONTEXT. The requires
  // Ride(l, ms) == Just(l1) unfolds one level by itself: the first move worked, so
  // Go(l, ms[0]).Just?, and the rest ran from Go(l, ms[0]).get to the same l1. The recursive call
  // at that next lift and ms[1..] is the induction hypothesis; {:induction false} turns off
  // Dafny's own induction, so the call is needed.
  lemma {:induction false} R2_grow(l: Lift, ms: seq<Mv>, l1: Lift)
    requires Ride(l, ms) == Just(l1)
    ensures |l1.rings| >= |l.rings|
    decreases |ms|
  {
    if ms != [] {
      // ? assert Go(l, ms[0]).Just?;
      R2_grow(Go(l, ms[0]).get, ms[1..], l1);                    // ◀ R2
    }
  }

  // R3 · two sequence equations change the CONTEXT of an induction on an append a + b. A
  // front-recursive function (Tot here, Ride in W1) unfolds on (a + b)[1..], and the hypothesis
  // speaks about a[1..] + b: the verifier sees they are equal only when asked (extensionality).
  // In the base case a == [], the same for a + b and b.
  lemma {:induction false} R3_tot(a: seq<int>, b: seq<int>)
    ensures Tot(a + b) == Tot(a) + Tot(b)
  {
    if a == [] {
      assert a + b == b;                                         // ◀ R3
    } else {
      assert (a + b)[1..] == a[1..] + b;                         // ◀ R3
      R3_tot(a[1..], b);
    }
  }

  // R4 · a "done + remaining" invariant for a front-recursive function changes the GOAL LIST:
  // acc + Tot(a[i..]) == Tot(a) holds at i = 0, after the loop (a[|a|..] is empty) it is the
  // postcondition, and each pass keeps it because Tot(a[i..]) unfolds by itself to
  // a[i] + Tot(a[i + 1..]). The prefix form acc == Tot(a[..i]) would need a lemma (R3).
  method R4_sum(a: seq<int>) returns (acc: int)
    ensures acc == Tot(a)
  {
    acc := 0;
    for i := 0 to |a|
      invariant acc + Tot(a[i..]) == Tot(a)                      // ◀ R4
    {
      // ? assert Tot(a[i..]) == a[i] + Tot(a[i + 1..]);
      acc := acc + a[i];
    }
  }

  // R5 · a run of ONE move, Ride(l, [m]), changes the CONTEXT with no step: the verifier unfolds
  // Ride twice (the move, then the empty rest) and knows it is Go(l, m). Two moves need a third
  // unfolding. The verifier makes it for a constant list such as [Up, Up], but not for a list
  // whose moves are variables: [m, m] stays unknown even when m == Up. A constant [Ring, Ring]
  // fails for another reason: the verifier does not see by itself that (r + [f]) + [f] is
  // r + [f, f]. So a sequence of moves is easiest to reason about built ONE move at a time.
  lemma R5_one(l: Lift, m: Mv)
  {
    // ? assert Ride(l, [m]) == Go(l, m);
    // ? assert l.floor == 0 ==> Ride(l, [Up, Up]) == Just(l.(floor := 2));
    // ? assert m == Up && l.floor == 0 ==> Ride(l, [m, m]) == Just(l.(floor := 2));
    // ? assert Ride(l, [Ring, Ring]) == Just(l.(rings := l.rings + [l.floor, l.floor]));
  }

  // R6 · `assert a[..i + 1] == a[..i] + [a[i]];` changes the CONTEXT. A log that grew by a[i] is
  // a[..i] + [a[i]]; a spec that names it a[..i + 1] (the next pass of a loop) needs the equation,
  // here inside a datatype value, where no sequence equation is a goal.
  lemma R6_prefix(f: int, a: seq<int>, i: nat)
    requires i < |a| && a[i] == f
    ensures Go(Lift(f, a[..i]), Ring) == Just(Lift(f, a[..i + 1]))
  {
    assert a[..i + 1] == a[..i] + [a[i]];                        // ◀ R6
  }

  // R7 · `assert t == s[k := v];` changes the CONTEXT. After two updates of entry k, or none at
  // all because t[k] was already v, t equals s[k := v] element by element, but the verifier
  // compares two sequences only when an equation between them is a goal. A function of them
  // (Tot(t) and Tot(s[k := v])) is not such a goal. Inside a loop body, where the variable is
  // reassigned, a ghost snapshot `ghost var before := t;` at the top names the old value.
  method R7_set(s: seq<int>, k: nat, v: int) returns (t: seq<int>)
    requires k < |s|
    ensures Tot(t) == Tot(s[k := v])
  {
    t := s;
    if t[k] != v {
      t := t[k := 0];
      t := t[k := v];
    }
    // ? assert t[k] == v;
    // ? assert Tot(t) == Tot(s[k := v]);
    assert t == s[k := v];                                       // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: running a + b is running a, then b from where a stopped (or Nope if a
  // failed). Stated with an if instead of a requires, so the a != [] case splits on the first
  // move: when it is impossible both sides are Nope, and only the other case needs the call.
  lemma {:induction false} W1_append(l: Lift, a: seq<Mv>, b: seq<Mv>)
    ensures Ride(l, a + b) == (if Ride(l, a).Just? then Ride(Ride(l, a).get, b) else Nope)
    decreases |a|                                                // ◀ W1
  {
    if a == [] {
      assert a + b == b;                                         // ◀ W1
    } else {
      assert (a + b)[1..] == a[1..] + b;                         // ◀ W1
      if Go(l, a[0]).Just? {
        W1_append(Go(l, a[0]).get, a[1..], b);                   // ◀ W1
      }
    }
  }

  // W2 · R5 + W1: drive the lift to the top floor, building the move list one move at a time.
  // The invariant says the list so far rides from l to the lift at the current floor f. Each
  // pass calls W1 at the current list and [Up] BEFORE appending: afterwards Ride(l, ms + [Up]) is
  // Ride of the one move [Up] from that lift, which R5 unfolds by itself.
  method W2_top(l: Lift) returns (ms: seq<Mv>)
    requires 0 <= l.floor <= 3
    ensures Ride(l, ms) == Just(l.(floor := 3))
  {
    ms := [];
    var f := l.floor;
    while f < 3
      invariant f <= 3
      invariant Ride(l, ms) == Just(l.(floor := f))              // ◀ W2
    {
      W1_append(l, ms, [Up]);                                    // ◀ W2
      ms := ms + [Up];
      f := f + 1;
    }
  }
}

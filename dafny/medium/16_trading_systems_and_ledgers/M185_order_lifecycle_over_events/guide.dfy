/* Guide for M185 (Order lifecycle over any event stream).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M185_order_lifecycle_over_events/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M185` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a ride card, a running total).
Assumed: Dafny basics (datatypes, `match`, datatype update `c.(f := v)`, functions, lemmas with
`requires`/`ensures`, sequences, slices `s[1..]` and concatenation `a + b`).
*/
module M185Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A ride card for a bus: cap rides paid for, used of them taken so far, live until it is
  // voided. Apply(c, t) is the card after one tap t, with the same no-op guards as an exchange's
  // step function: a Ride counts only on a live card with a ride left, and a Void only on a live
  // card. A voided card ignores every tap. Replay(c, ts) folds Apply over the taps ts from the
  // left, the way the exercise's Run folds Step over events.
  datatype Card = Card(cap: nat, used: nat, live: bool)
  datatype Tap = Ride | Void

  function Apply(c: Card, t: Tap): Card {
    match t
    case Ride => if !c.live || c.used >= c.cap then c else c.(used := c.used + 1)
    case Void => if !c.live then c else c.(live := false)
  }

  function Replay(c: Card, ts: seq<Tap>): Card
    decreases |ts|
  {
    if |ts| == 0 then c else Replay(Apply(c, ts[0]), ts[1..])
  }

  // Total(xs): the sum of xs, peeling off the FIRST element, like Replay.
  function Total(xs: seq<int>): int {
    if |xs| == 0 then 0 else xs[0] + Total(xs[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` plus a recursive lemma call changes the CONTEXT. Without the
  // attribute Dafny tries an induction by itself, and this lemma verifies with an empty body.
  // With it, the lemma's own ensures at a smaller argument is known only where the body calls
  // the lemma: the call is the induction hypothesis. For a fold that carries a state, call it
  // at the NEXT state Apply(c, ts[0]) and the rest ts[1..]: that is what Replay(c, ts) unfolds
  // to. The call's requires (here c.used <= c.cap at the next state) is a goal.
  lemma {:induction false} R1_fits(c: Card, ts: seq<Tap>)
    requires c.used <= c.cap
    ensures Replay(c, ts).cap == c.cap && Replay(c, ts).used <= c.cap
    ensures !c.live ==> Replay(c, ts) == c
    decreases |ts|              // ◀ R2
  {
    if |ts| > 0 {
      // ? assert Apply(c, ts[0]).used <= c.cap;
      R1_fits(Apply(c, ts[0]), ts[1..]);   // ◀ R1
    }
  }

  // R2 · `decreases |ts|` on a lemma changes the GOAL LIST: the recursive call above must make
  // the measure smaller. With no decreases clause the measure is the parameters in order, c
  // first, and the next state Apply(c, ts[0]) is not smaller than c (it is not a part of c). The
  // stream gets shorter, so its length is the measure. (Toggle the R2 line in R1_fits.)

  // R3 · `assert (a + b)[1..] == a[1..] + b;` changes the CONTEXT. Total(a + b) unfolds by
  // itself to (a + b)[0] + Total((a + b)[1..]), and (a + b)[0] == a[0] is known, but the tail
  // (a + b)[1..] is not known to be a[1..] + b. The assert compares the two sequences element
  // by element (extensionality); afterwards Total((a + b)[1..]) is Total(a[1..] + b).
  lemma R3_unfold(a: seq<int>, b: seq<int>)
    requires |a| > 0
    ensures Total(a + b) == a[0] + Total(a[1..] + b)
  {
    // ? assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;   // ◀ R3
  }

  // R4 · `assert a + b == b;` for an empty a changes the CONTEXT. Total(a) == 0 is known from
  // |a| == 0, but Total(a + b) is about the sequence a + b, and the verifier does not rewrite
  // a + b to b by itself. The assert proves it by extensionality.
  lemma R4_empty(a: seq<int>, b: seq<int>)
    requires |a| == 0
    ensures Total(a + b) == Total(b)
  {
    // ? assert Total(a) == 0;
    assert a + b == b;                   // ◀ R4
  }

  // R5 · a stepping-stone assert changes the CONTEXT. On a sequence display such as [t1, t2],
  // whose elements are not all constants, the verifier unfolds Replay one level by itself
  // (from [t1, t2] to [t2] at the next state), but not the second level. Asserting the shorter
  // run, from the middle state, gives it the second level. (A display of constants only, such as
  // [Ride, Void], unfolds further by itself: the second probe.)
  lemma R5_two(c: Card, t1: Tap, t2: Tap)
    ensures Replay(c, [t1, t2]) == Apply(Apply(c, t1), t2)
  {
    // ? assert Replay(c, [t1, t2]) == Replay(Apply(c, t1), [t2]);
    // ? assert Replay(c, [Ride, Void]) == Apply(Apply(c, Ride), Void);
    assert Replay(Apply(c, t1), [t2]) == Apply(Apply(c, t1), t2);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R4: the total of a + b is the total of a plus the total of b, by induction
  // on a. Base case: R4. Step: R3, then the induction hypothesis on a[1..] (R1). Total carries
  // no state, so the call keeps b and needs no "next state".
  lemma {:induction false} W1_split(a: seq<int>, b: seq<int>)
    ensures Total(a + b) == Total(a) + Total(b)
  {
    if |a| == 0 {
      assert a + b == b;                   // ◀ W1
    } else {
      assert (a + b)[1..] == a[1..] + b;   // ◀ W1
      W1_split(a[1..], b);                 // ◀ W1
    }
  }

  // W2 · W1 used twice: two known values in the middle of any sequence. `+` groups to the left,
  // so p + [x, y] + s is (p + [x, y]) + s: split that first (at s), then p + [x, y] (at
  // [x, y]). A lemma's ensures is about the exact terms it is called on. Total([x, y]) is a
  // literal sequence, unfolded with a stepping stone (R5).
  lemma W2_middle(p: seq<int>, x: int, y: int, s: seq<int>)
    ensures Total(p + [x, y] + s) == Total(p) + x + y + Total(s)
  {
    W1_split(p + [x, y], s);   // ◀ W2
    W1_split(p, [x, y]);       // ◀ W2
    assert Total([y]) == y;    // ◀ W2
    // ? assert p + [x, y] + s == p + ([x, y] + s);
  }

  // W3 · R5 + R1: after any tap t and a void, later taps change nothing. R5 computes the card
  // after the two taps; it is voided, and R1_fits's second ensures, called AT that card, says
  // the rest of the stream leaves it alone. Its requires (used <= cap at that card) needs no
  // step: one Apply keeps it. W3 carries {:induction false} because Dafny would otherwise prove
  // the "later taps" part by its own induction on s, and the R1_fits call would teach nothing.
  // (The exercise's RaceAnywhere has no attribute, and it needs its RunGood call anyway.)
  lemma {:induction false} W3_voided(c: Card, t: Tap, s: seq<Tap>)
    requires c.used <= c.cap
    ensures Replay(Replay(c, [t, Void]), s) == Apply(Apply(c, t), Void)
  {
    assert Replay(Apply(c, t), [Void]) == Apply(Apply(c, t), Void);   // ◀ W3
    R1_fits(Replay(c, [t, Void]), s);                                // ◀ W3
  }
}

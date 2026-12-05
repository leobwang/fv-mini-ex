/* Guide for H134 (mbarrier parity waits in a 4-stage async-copy pipeline).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/19_gpu_kernels/H134_mbarrier_parity_pipeline/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H134` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a coat check and an elevator (no tiles, stages, barriers or copies).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and `s[i := v]`, `forall` and `exists` in specs), and from this topic a
state machine as Init, named actions and Next, checked by an invariant (M233).
*/
module H134Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A river ferry starts at the near bank, and every crossing moves it to the other bank. After
  // c crossings it is at bank Bank(c) = c % 2 (0 near, 1 far). Someone on the shore sees only
  // the bank, never the number of crossings.
  function Bank(c: int): int { c % 2 }

  // A calendar: day d (d = 0, 1, 2, ...) falls on weekday Weekday(d) = d % WEEK. Tally(n, w) is
  // how many of the days 0 .. n - 1 fall on weekday w, as one expression with a constant
  // divisor. RecTally counts the same days by recursion, one day at a time.
  const WEEK: int := 7

  function Weekday(d: int): int { d % WEEK }

  function Tally(n: int, w: int): int { (n + WEEK - 1 - w) / WEEK }

  ghost function RecTally(n: int, w: int): int
    decreases n
  {
    if n <= 0 then 0 else RecTally(n - 1, w) + (if Weekday(n - 1) == w then 1 else 0)
  }

  // An elevator moves up by an even number of floors (any 2 * k with k > 0) or down by 2.
  // LiftTrace(t): t starts at the ground floor and takes one LiftMove at a time.
  datatype Lift = Lift(floor: int)

  ghost predicate Ground(e: Lift) { e.floor == 0 }

  ghost predicate Up(e: Lift, e': Lift, k: int) { k > 0 && e'.floor == e.floor + 2 * k }

  ghost predicate Down(e: Lift, e': Lift) { e'.floor == e.floor - 2 }

  ghost predicate LiftMove(e: Lift, e': Lift) { (exists k :: Up(e, e', k)) || Down(e, e') }

  ghost predicate LiftTrace(t: seq<Lift>)
  {
    |t| >= 1 && Ground(t[0]) && forall i :: 0 <= i < |t| - 1 ==> LiftMove(t[i], t[i + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a parity test is an exact test only inside a window of two. Knowing Bank(c) == Bank(r)
  // and r - 1 <= c <= r changes the CONTEXT: c == r follows with no step. Parity alone leaves
  // c = r - 2, r - 4, ... open: the window's lower end (the step) is what rules them out. With a
  // constant modulus the verifier does the `%` arithmetic by itself.
  lemma R1_parity(c: int, r: int)
    requires c <= r
    requires r - 1 <= c                    // ◀ R1
    requires Bank(c) == Bank(r)
    ensures c == r
  {
    // ? assert c != r - 1;
  }

  // R2 · a count per residue class written as one expression with a constant divisor,
  // Tally(n, w) = (n + WEEK - 1 - w) / WEEK, changes the CONTEXT: its step (one more day adds one
  // to exactly the weekday of that day), its start (0 days, count 0) and its value at a day's
  // own weekday (n / WEEK: the number of full weeks) are all known with no step, but only for a
  // weekday 0 <= w < WEEK (the step: outside that range the expression counts nothing useful).
  // The recursive RecTally unfolds its step one day at a time, but its value at a symbolic n,
  // such as n / WEEK, is out of reach without an induction (the probe).
  lemma R2_tally(n: int, w: int)
    requires 0 <= n
    requires 0 <= w < WEEK                 // ◀ R2
    ensures Tally(0, w) == 0
    ensures Tally(n + 1, w) == Tally(n, w) + (if Weekday(n) == w then 1 else 0)
    ensures Tally(n, Weekday(n)) == n / WEEK
  {
    // ? assert RecTally(n + 1, w) == RecTally(n, w) + (if Weekday(n) == w then 1 else 0);
    // ? assert RecTally(n, Weekday(n)) == n / WEEK;
  }

  // R3 · a per-slot fact over a sequence, `forall w :: 0 <= w < WEEK ==> board[w] == Tally(n, w)`,
  // survives a seq update at one slot, `board' == board[Weekday(n) := board[Weekday(n)] + 1]`:
  // changes the CONTEXT. The updated slot gets R2's step; every other slot keeps its value and its count. No
  // step: every probe is known. In a larger proof the same facts can cost too much search; then
  // assert the per-slot step for all slots at once (the third probe), so its instances are there
  // before the rest of the proof needs them.
  lemma R3_board(board: seq<int>, board': seq<int>, n: int)
    requires 0 <= n && |board| == WEEK
    requires forall w :: 0 <= w < WEEK ==> board[w] == Tally(n, w)
    requires board' == board[Weekday(n) := board[Weekday(n)] + 1]
    ensures forall w :: 0 <= w < WEEK ==> board'[w] == Tally(n + 1, w)
  {
    // ? assert board'[Weekday(n)] == board[Weekday(n)] + 1;
    // ? assert Tally(n + 1, Weekday(n)) == Tally(n, Weekday(n)) + 1;
    // ? assert forall w :: 0 <= w < WEEK ==> Tally(n + 1, w) == Tally(n, w) + (if w == Weekday(n) then 1 else 0);
  }

  // R4 · fewer than WEEK consecutive days fall on different weekdays: inside a window
  // lo <= d < hi with hi <= lo + WEEK, a day x is the only day of its weekday. Changes the
  // CONTEXT; the verifier proves it with no step once the window's length bound is known (the
  // step). Without the bound, x + 7 can be in the window too.
  lemma R4_unique(lo: int, hi: int, x: int)
    requires lo <= x < hi
    requires hi <= lo + WEEK               // ◀ R4
    ensures forall d :: lo <= d < hi && Weekday(d) == Weekday(x) ==> d == x
  {
    // ? assert Weekday(x + WEEK) == Weekday(x);
  }

  // R5 · `if exists k :: Up(e, e', k) { k :| Up(e, e', k); }` changes the GOAL LIST: one goal per
  // kind of step. A `:|` needs a known `exists`. Before the `if`, LiftMove(e, e') is only a
  // disjunction, so a `:|` for the Up parameter fails (the first probe). In the first branch the
  // condition is a known `exists`, so `:|` names the step's parameter k, with Up(e, e', k) known.
  // In the else branch the first disjunct of LiftMove is false, so Down(e, e') is known. The
  // lemma returns the parameter of an Up step; k starts at 0 only so that the file still resolves
  // when the step is commented out.
  lemma R5_split(e: Lift, e': Lift) returns (k: int)
    requires LiftMove(e, e')
    ensures Down(e, e') || Up(e, e', k)
  {
    k := 0;
    // ? var k0 :| Up(e, e', k0);
    if exists k1 :: Up(e, e', k1) {
      k :| Up(e, e', k);                   // ◀ R5
    } else {
      // ? assert Down(e, e');
    }
  }

  // R6 · `{:induction false}` with a recursive call `R6_at(t, i - 1);` changes the CONTEXT: the
  // lemma's ensures at index i - 1, the induction hypothesis, becomes known, and with
  // LiftMove(t[i - 1], t[i]) (known from LiftTrace, the probe) it gives the ensures at i. Without
  // the call nothing is known about t[i - 1]. (`{:induction false}` keeps Dafny from trying an
  // induction of its own; the exercise's TraceSafe carries it.)
  lemma {:induction false} R6_at(t: seq<Lift>, i: int)
    requires LiftTrace(t) && 0 <= i < |t|
    ensures t[i].floor % 2 == 0
  {
    if i > 0 {
      // ? assert LiftMove(t[i - 1], t[i]);
      R6_at(t, i - 1);                     // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a parity check that is exact under an invariant. A coat check has
  // HOOKS = 3 hooks, and coat k goes on hook Hook(k) = k % HOOKS in lap Lap(k) = k / HOOKS. Guests
  // hang coats 0, 1, 2, ... in order (hung is the next coat to hang) and collect them in the same
  // order (gone is the next coat to collect). A bell on each hook rings once per coat collected
  // from it: rings[h] counts the rings. The attendant never looks at the hooks: coat hung may be
  // hung only when the bell of its hook has rung as often as its lap, compared by parity
  // (MayHang). W1_exact says that parity test is the real test "fewer than HOOKS coats are out".
  // W1_Ok has three conjuncts: three bells; the counters' order with the bound "at most HOOKS
  // coats out" (with it, the rings of hook Hook(hung) are its lap or one less, R1's window); and
  // each bell's rings as a count per residue class of the coats collected (R2, kept by Collect's
  // seq update as in R3). The lemmas have empty bodies.
  const HOOKS: int := 3

  function Hook(k: int): int { k % HOOKS }

  function Lap(k: int): int { k / HOOKS }

  function Rang(n: int, h: int): int { (n + HOOKS - 1 - h) / HOOKS }

  datatype Desk = Desk(hung: int, gone: int, rings: seq<int>)

  ghost predicate Open(d: Desk)
  {
    && d.hung == 0 && d.gone == 0 && |d.rings| == HOOKS
    && forall h :: 0 <= h < HOOKS ==> d.rings[h] == 0
  }

  ghost predicate MayHang(d: Desk)
    requires |d.rings| == HOOKS
  {
    d.rings[Hook(d.hung)] % 2 == Lap(d.hung) % 2
  }

  ghost predicate Hang(d: Desk, d': Desk)
  {
    |d.rings| == HOOKS && MayHang(d) && d' == d.(hung := d.hung + 1)
  }

  ghost predicate Collect(d: Desk, d': Desk)
  {
    && |d.rings| == HOOKS && d.gone < d.hung
    && d' == d.(gone := d.gone + 1, rings := d.rings[Hook(d.gone) := d.rings[Hook(d.gone)] + 1])
  }

  ghost predicate W1_Ok(d: Desk)
  {
    && |d.rings| == HOOKS
    && 0 <= d.gone <= d.hung <= d.gone + HOOKS                          // ◀ W1
    && (forall h :: 0 <= h < HOOKS ==> d.rings[h] == Rang(d.gone, h))   // ◀ W1
  }

  lemma W1_start(d: Desk)
    requires Open(d)
    ensures W1_Ok(d)
  {
  }

  lemma W1_exact(d: Desk)
    requires W1_Ok(d)
    ensures MayHang(d) <==> d.hung < d.gone + HOOKS
  {
  }

  lemma W1_keeps(d: Desk, d': Desk)
    requires W1_Ok(d) && (Hang(d, d') || Collect(d, d'))
    ensures W1_Ok(d')
  {
  }

  // W2 · R6 + a forall statement: the fact at every index of a trace. The forall statement proves
  // its ensures for an arbitrary i (here by R6 at i), and then the whole `forall i` is known.
  lemma {:induction false} W2_all(t: seq<Lift>)
    requires LiftTrace(t)
    ensures forall i :: 0 <= i < |t| ==> t[i].floor % 2 == 0
  {
    forall i | 0 <= i < |t| ensures t[i].floor % 2 == 0 {
      R6_at(t, i);                         // ◀ W2
    }
  }
}

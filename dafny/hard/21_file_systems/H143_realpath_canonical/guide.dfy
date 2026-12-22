/* Guide for H143 (realpath: resolve and canonicalize through inodes).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/21_file_systems/H143_realpath_canonical/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H143` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no paths, no stack
of names).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops, sequences and
slices, datatypes, `match`, ghost functions), M248's "what is left" invariant, and induction by a
recursive lemma call under `{:induction false}` (M249).
*/
module H143Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A print spooler with `left` pages to print and `r` retries. Whenever the page count is a
  // multiple of 3 the printer jams: with a retry left it reprints two pages (left + 2) and uses
  // the retry; with none left it gives up, Jammed. Otherwise it prints a page (left - 1).
  // Spool(left, r) is the outcome. Its recursion makes `left` LARGER on a jam, so its measure is
  // the pair `decreases r, left`: r goes down, or r stays and left goes down.
  datatype Outcome = Printed | Jammed

  ghost function Spool(left: nat, r: nat): Outcome
    decreases r, left
  {
    if left == 0 then Printed
    else if left % 3 == 0 then (if r == 0 then Jammed else Spool(left + 2, r - 1))
    else Spool(left - 1, r)
  }

  // A thermostat at temperature t receives the commands cs, each a change in degrees.
  // Temp(t, cs) is the temperature at the end. It handles the FRONT command first and calls
  // itself on the rest with the new temperature, like the exercise's PlainWalk with its cur.
  ghost function Temp(t: int, cs: seq<int>): int
    decreases |cs|
  {
    if |cs| == 0 then t else Temp(t + cs[0], cs[1..])
  }

  // A careful thermostat switches Off as soon as a command would leave 0..100 degrees. Step is
  // one command, compiled (code may call it); Clamp is the whole run, ghost.
  datatype Reading = Off | At(deg: int)

  function Step(t: int, c: int): Reading
  {
    if 0 <= t + c <= 100 then At(t + c) else Off
  }

  ghost function Clamp(t: int, cs: seq<int>): Reading
    decreases |cs|
  {
    if |cs| == 0 then At(t)
    else match Step(t, cs[0])
      case Off => Off
      case At(u) => Clamp(u, cs[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases a, b` on a loop changes the GOAL LIST: every pass must lower the pair
  // lexicographically, so `a` goes down (and `b` may then grow), or `a` stays and `b` goes down.
  // With no decreases Dafny guesses one measure from the guard, here `left`, which a jam makes
  // larger.
  method R1_lex(pages: nat, retries: nat)
  {
    var left, r := pages, retries;
    while left > 0
      decreases r, left          // ◀ R1
    {
      if left % 3 == 0 && r > 0 {
        left, r := left + 2, r - 1;
      } else {
        left := left - 1;
      }
    }
  }

  // R2 · a "what is left" invariant with a budget, `invariant Spool(left, r) == Spool(pages,
  // retries)`, changes the GOAL LIST. Spool is a tail call all the way down, so the loop state
  // (left, r) is a call of Spool part-way through, and that call has the answer of the whole
  // run. The budget r is one more argument of the call. Where Spool stops with Jammed, the loop
  // returns Jammed at once.
  method R2_rest(pages: nat, retries: nat) returns (o: Outcome)
    ensures o == Spool(pages, retries)
  {
    var left, r := pages, retries;
    while left > 0
      invariant Spool(left, r) == Spool(pages, retries)    // ◀ R2
      decreases r, left
    {
      if left % 3 == 0 {
        if r == 0 { return Jammed; }
        left, r := left + 2, r - 1;
      } else {
        left := left - 1;
      }
    }
    return Printed;
  }

  // R3 · a snoc lemma, "F on cs + [c] is F on cs, then one more step", for a function F that
  // peels the FRONT. The induction follows F, so for a nonempty cs it changes the first argument
  // (t to t + cs[0]) and shortens cs. Three steps: a decreases on the sequence, because the
  // default measure (the parameters in order) sees t change first; the slice of a concatenation,
  // which links F's unfolding on (cs + [c])[1..] to the induction hypothesis on cs[1..] + [c];
  // and the recursive call, the induction hypothesis. The first element needs no assert (probe).
  lemma {:induction false} R3_snoc(t: int, cs: seq<int>, c: int)
    ensures Temp(t, cs + [c]) == Temp(t, cs) + c
    decreases |cs|                                  // ◀ R3
  {
    if |cs| > 0 {
      // ? assert (cs + [c])[0] == cs[0];
      assert (cs + [c])[1..] == cs[1..] + [c];      // ◀ R3
      R3_snoc(t + cs[0], cs[1..], c);               // ◀ R3
    }
  }

  // R4 · splitting at the last element, `assert s[..k] + [s[k]] == s;`, changes the CONTEXT.
  // A snoc lemma speaks about a sequence written as `u + [x]`. To use it on a given s, name its
  // prefix and last element, and make the verifier see that s IS that concatenation
  // (extensionality); then the lemma's ensures, stated about s[..k] + [s[k]], is about s.
  lemma R4_last(t: int, s: seq<int>)
    requires |s| > 0
    ensures Temp(t, s) == Temp(t, s[..|s| - 1]) + s[|s| - 1]
  {
    var k := |s| - 1;
    assert s[..k] + [s[k]] == s;                    // ◀ R4
    R3_snoc(t, s[..k], s[k]);                       // ◀ R4
  }

  // R5 · `match F(x) { case Off => … case At(u) => … }` in a lemma body changes the CONTEXT: in
  // the At case the verifier knows F(x) == At(u), with u naming the value inside, so the
  // recursive call can start from u, the state that the function's own recursion moves to.
  // Before the match, which case Step takes is unknown, so Clamp(t, cs) does not unfold (probe 1).
  lemma {:induction false} R5_match(t: int, cs: seq<int>)
    ensures Clamp(t, cs).At? ==> Clamp(t, cs).deg == Temp(t, cs)
    decreases |cs|
  {
    if |cs| > 0 {
      // ? assert Clamp(t, cs) == Clamp(t + cs[0], cs[1..]);
      match Step(t, cs[0]) {
        case Off =>
        case At(u) =>
          // ? assert u == t + cs[0];
          // ? assert Clamp(t, cs) == Clamp(u, cs[1..]);
          R5_match(u, cs[1..]);                      // ◀ R5
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 inside a loop: replay the commands cmds, keeping in log the ones done so far and in
  // t the temperature they give. Before pushing cmds[i] onto log, call the snoc lemma on the OLD
  // log: afterwards the verifier knows Temp of the longer log, which is what keeps the second
  // invariant. (A lemma call adds its ensures at the arguments of that call.)
  method W1_log(t0: int, cmds: seq<int>) returns (t: int, log: seq<int>)
    ensures log == cmds && t == Temp(t0, log)
  {
    t, log := t0, [];
    var i := 0;
    while i < |cmds|
      invariant i <= |cmds| && log == cmds[..i]
      invariant t == Temp(t0, log)                  // ◀ W1
    {
      R3_snoc(t0, log, cmds[i]);                    // ◀ W1
      t, log := t + cmds[i], log + [cmds[i]];
      i := i + 1;
    }
  }

  // W2 · R4 inside a loop: undo the last n commands of a log, one at a time, from the end. Each
  // pass drops the last command and takes its change back out of t. Before the pop, R4's lemma
  // on the current log says Temp of the shorter log is t minus that last change.
  method W2_undo(t0: int, log0: seq<int>, now: int, n: nat) returns (t: int, log: seq<int>)
    requires n <= |log0| && now == Temp(t0, log0)
    ensures log == log0[..|log0| - n] && t == Temp(t0, log)
  {
    t, log := now, log0;
    var k := 0;
    while k < n
      invariant k <= n && log == log0[..|log0| - k]
      invariant t == Temp(t0, log)
    {
      R4_last(t0, log);                             // ◀ W2
      t, log := t - log[|log| - 1], log[..|log| - 1];
      k := k + 1;
    }
  }
}

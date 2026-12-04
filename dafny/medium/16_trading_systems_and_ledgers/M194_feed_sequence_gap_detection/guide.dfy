/* Guide for M194 (Feed handler with gap detection).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M194_feed_sequence_gap_detection/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M194` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a locker bank and its paper
slips; no feed, no sequence numbers to check, no duplicates).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` and `for` loops with invariants,
datatypes and `match`, sequences and slices `s[..k]`, maps `m[k := v]`, `k in m`, `m - {k}`).
*/
module M194Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A locker bank. Its state is a map from locker number to the member renting it. A command
  // Rent(k, w) gives a free locker k to member w (renting a taken locker does nothing), and
  // Free(k) empties locker k. Do applies one command; Play(cs) is the state after the commands
  // cs, starting from the empty map. Like most recursive spec functions on sequences, Play peels
  // off the LAST command: Play(cs) is defined from Play(cs[..|cs| - 1]). It is a ghost function:
  // specs, invariants and asserts may use it, code may not. A Slip is a paper copy of one command,
  // with the number no of the ledger line it was copied from.
  datatype Cmd = Rent(locker: nat, who: nat) | Free(locker: nat)

  function Do(m: map<nat, nat>, c: Cmd): map<nat, nat> {
    match c
    case Rent(k, w) => if k in m then m else m[k := w]
    case Free(k) => m - {k}
  }

  ghost function Play(cs: seq<Cmd>): map<nat, nat> {
    if |cs| == 0 then map[] else Do(Play(cs[..|cs| - 1]), cs[|cs| - 1])
  }

  datatype Slip = Slip(no: nat, c: Cmd)

  // Tickets are numbers; Top(s) is the highest ticket in s (0 if s is empty). It peels off the
  // LAST ticket, like Play.
  ghost function Top(s: seq<nat>): nat {
    if |s| == 0 then 0
    else if s[|s| - 1] > Top(s[..|s| - 1]) then s[|s| - 1]
    else Top(s[..|s| - 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a `ghost` parameter g plus a precondition that ties a code value to it changes the
  // CONTEXT. The code cannot read g at all (it is erased when the program runs), but every
  // `requires`, `ensures`, invariant and `assert` may. The only thing the code knows about g is
  // what a precondition says: here that the slip is a faithful copy of ledger line sl.no. That
  // fact, with its range 1 <= sl.no <= |g|, is what lets the ensures even mention g[sl.no - 1].
  method R1_ghost(ghost g: seq<Cmd>, sl: Slip) returns (c: Cmd)
    requires 1 <= sl.no <= |g| && sl.c == g[sl.no - 1]   // ◀ R1
    ensures c == g[sl.no - 1]
  {
    c := sl.c;
  }

  // R2 · `assert cs[..k + 1][..k] == cs[..k];` changes the CONTEXT. To unfold Play(cs[..k + 1])
  // one command, the verifier needs "cs[..k + 1] without its last element is cs[..k]". It does
  // not see that by itself: the assert makes it compare the two sequences element by element
  // (extensionality), and afterwards Play(cs[..k + 1]) unfolds to Do(Play(cs[..k]), cs[k]).
  lemma R2_unfold(cs: seq<Cmd>, k: nat)
    requires k < |cs|
    ensures Play(cs[..k + 1]) == Do(Play(cs[..k]), cs[k])
  {
    assert cs[..k + 1][..k] == cs[..k];   // ◀ R2
  }

  // R3 · a refinement invariant `m == Play(cs[..i])` changes the GOAL LIST of a loop. The code
  // keeps a concrete state m; the invariant says m is exactly the spec function of the part
  // already processed. It holds at i = 0 (Play of the empty prefix is map[]), and one pass keeps
  // it once Play(cs[..i + 1]) unfolds (the R2 step, first in the body): applying the same
  // command to equal states gives equal states. No map is ever compared key by key.
  method R3_replay(cs: seq<Cmd>, n: nat) returns (m: map<nat, nat>)
    requires n <= |cs|
    ensures m == Play(cs[..n])
  {
    m := map[];
    // ? assert m == Play(cs[..0]);
    for i := 0 to n
      invariant m == Play(cs[..i])            // ◀ R3
    {
      assert cs[..i + 1][..i] == cs[..i];     // ◀ R3
      m := Do(m, cs[i]);
    }
  }

  // R4 · a scan loop `while i < |s| && C(s[i])` changes the GOAL LIST: the invariants replace
  // the loop. `&&` short-circuits, so the guard reads s[i] only when i < |s|, and the loop stops
  // at the first element that fails C, or at the end. Two invariants carry what it learned: the
  // bound i <= |s| (write it FIRST: each invariant is checked to be well formed using only those
  // above it), and "every element passed satisfies C". After the loop the negated guard adds:
  // i == |s|, or s[i] fails C. Here C(x) is x != 0 (stop at the first void ticket, number 0).
  method R4_scan(s: seq<nat>) returns (i: nat)
    ensures i <= |s|
    ensures forall k :: 0 <= k < i ==> s[k] != 0
    ensures i < |s| ==> s[i] == 0
  {
    i := 0;
    while i < |s| && s[i] != 0
      invariant i <= |s|                               // ◀ R4
      invariant forall k :: 0 <= k < i ==> s[k] != 0   // ◀ R4
    {
      i := i + 1;
    }
    // ? assert i < |s| ==> s[i] == 0;
  }

  // R5 · a high-water mark kept equal to a spec function, `c == Top(s[..i])` plus its own range
  // c <= top, changes the GOAL LIST. Top is a fold like Play (it peels off the LAST ticket), so
  // the equality is a refinement invariant (R3) whose unfolding step is the R2 step on s. The
  // range is a separate invariant: c == Top(s[..i]) does not say c <= top, because that would
  // need an induction over Top. It is kept because the precondition bounds every element, and c
  // only ever becomes an element. Here c is the highest ticket number among the first n (0 if
  // none).
  method R5_high(s: seq<nat>, n: nat, top: nat) returns (c: nat)
    requires n <= |s|
    requires forall k :: 0 <= k < |s| ==> s[k] <= top
    ensures c <= top
    ensures c == Top(s[..n])
  {
    c := 0;
    for i := 0 to n
      invariant c <= top                     // ◀ R5
      invariant c == Top(s[..i])             // ◀ R5
    {
      // ? assert Top(s[..i + 1]) >= c;
      assert s[..i + 1][..i] == s[..i];      // ◀ R5
      if s[i] > c {
        c := s[i];
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: play the commands until the first bad one, a Free of a locker that is
  // not rented, and return the state before it. A scan (R4) whose guard reads the state, with
  // the refinement invariant (R3) and the unfolding step (R2) in the body.
  method W1_until_bad(cs: seq<Cmd>) returns (m: map<nat, nat>, i: nat)
    ensures i <= |cs|
    ensures m == Play(cs[..i])
    ensures i < |cs| ==> cs[i].Free? && cs[i].locker !in m
  {
    m := map[];
    i := 0;
    while i < |cs| && !(cs[i].Free? && cs[i].locker !in m)
      invariant i <= |cs|
      invariant m == Play(cs[..i])                 // ◀ W1
    {
      assert cs[..i + 1][..i] == cs[..i];          // ◀ W1
      m := Do(m, cs[i]);
      i := i + 1;
    }
  }

  // W2 · R1 + R3: the slips arrive in order, one per ledger line (slip k copies line k + 1), and
  // the ledger g is ghost. The code plays the slips' commands; the refinement invariant is
  // stated against the ghost ledger, and the precondition (R1) says each slip's command is the
  // ledger's.
  method W2_in_order(ghost g: seq<Cmd>, xs: seq<Slip>) returns (m: map<nat, nat>)
    requires |xs| <= |g|
    requires forall k :: 0 <= k < |xs| ==> xs[k].no == k + 1 && xs[k].c == g[k]   // ◀ W2
    ensures m == Play(g[..|xs|])
  {
    m := map[];
    for i := 0 to |xs|
      invariant m == Play(g[..i])               // ◀ W2
    {
      assert g[..i + 1][..i] == g[..i];         // ◀ W2
      m := Do(m, xs[i].c);
    }
  }
}

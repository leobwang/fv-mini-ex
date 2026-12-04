/* Guide for H109 (Limit order matching).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/16_trading_systems_and_ledgers/H109_limit_order_matching/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H109` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (cups filled from a jug).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, datatypes and
field access, sequences and slices `s[..k]`), and M184 (scan loop, all-pairs sortedness, insert).
*/
module H109Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A row of cups. A Cup has an id and a capacity cap in whole millilitres. Vol(s) is the total
  // capacity of the row s. Like the exercise's SumQ and SumF it peels off the LAST element, and it
  // is ghost: specs, invariants and asserts may use it, code may not.
  datatype Cup = Cup(id: nat, cap: nat)

  ghost function Vol(s: seq<Cup>): nat {
    if |s| == 0 then 0 else Vol(s[..|s| - 1]) + s[|s| - 1].cap
  }

  // ==== Part R ===============================================================================

  // R1 · `assert s[..i + 1][..i] == s[..i];` changes the CONTEXT. Vol(s[..i + 1]) unfolds one
  // element only when the verifier knows that s[..i + 1] without its last element is s[..i]; the
  // assert makes it compare the two element by element (extensionality). A WRITTEN append
  // t + [c] needs no step: Vol(t + [c]) unfolds by itself.
  lemma R1_unfold(s: seq<Cup>, i: nat)
    requires i < |s|
    ensures Vol(s[..i + 1]) == Vol(s[..i]) + s[i].cap
  {
    // ? assert Vol(s[..i] + [s[i]]) == Vol(s[..i]) + s[i].cap;
    assert s[..i + 1][..i] == s[..i];   // ◀ R1
  }

  // R2 · an induction lemma changes the CONTEXT at its recursive call: the call adds the lemma's
  // ensures at the smaller argument (the induction hypothesis). `{:induction false}` turns off
  // Dafny's automatic induction, so here the call is needed. Each case also needs Vol to unfold:
  // in the base case s + t is s, and in the step (s + t) without its last element is
  // s + t[..|t| - 1]. Both are extensionality steps, as in R1.
  lemma {:induction false} R2_append(s: seq<Cup>, t: seq<Cup>)
    ensures Vol(s + t) == Vol(s) + Vol(t)
  {
    if |t| == 0 {
      assert s + t == s;                                   // ◀ R2
    } else {
      R2_append(s, t[..|t| - 1]);                          // ◀ R2
      assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];   // ◀ R2
    }
  }

  // R3 · `return` inside a loop body changes the GOAL LIST: at that return every ensures is a
  // goal, proved from what is known there (the invariants, the guard, the branch taken). The
  // invariant is NOT checked at that return, so nothing has to be re-established for the pass
  // that never finishes. After the loop, a second set of goals: the ensures at the end (an error
  // there is reported at the method's opening brace).
  method R3_first_big(s: seq<Cup>, v: nat) returns (k: nat, found: bool)
    ensures found ==> k < |s| && s[k].cap > v && forall j :: 0 <= j < k ==> s[j].cap <= v
    ensures !found ==> forall j :: 0 <= j < |s| ==> s[j].cap <= v
  {
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j].cap <= v   // ◀ R3
    {
      if s[i].cap > v {
        // ? assert forall j :: 0 <= j <= i ==> s[j].cap <= v;
        return i, true;
      }
      i := i + 1;
    }
    return 0, false;
  }

  // R4 · a method call `d := M(c);` changes the CONTEXT by M's ensures only: the caller never
  // sees M's body. So a helper's contract must say everything its callers need. Dropping an
  // ensures leaves the helper verified and breaks the caller.
  method R4_half(c: Cup) returns (d: Cup)
    ensures d.id == c.id
    ensures d.cap <= c.cap        // ◀ R4
  {
    d := c.(cap := c.cap / 2);
  }

  method R4_caller(c: Cup) returns (room: nat)
    ensures room <= c.cap
  {
    var d := R4_half(c);
    // ? assert d.cap == c.cap / 2;
    room := d.cap;
  }

  // R5 · `assert s == s[..i] + s[i..];` changes the CONTEXT. multiset(u + v) splits into
  // multiset(u) + multiset(v) only on a WRITTEN u + v. To relate multiset(s) to its slices, s must
  // be known equal to their concatenation: the assert compares element by element, and then
  // multiset(s) splits.
  lemma R5_split(s: seq<Cup>, i: nat, c: Cup)
    requires i <= |s|
    ensures multiset(s[..i] + [c] + s[i..]) == multiset(s) + multiset{c}
  {
    // ? assert multiset(s) == multiset(s[..i]) + multiset(s[i..]);
    assert s == s[..i] + s[i..];     // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: pour v ml from a jug into the cups, front to back. Each cup that the jug can
  // fill whole is filled; at the first one it cannot, the rest goes into that cup and we stop
  // (an early return). n is the number of full cups and part what went into the next one (or
  // was left in the jug, if the cups ran out). The invariant keeps the water accounted for.
  method W1_pour(s: seq<Cup>, v: nat) returns (n: nat, part: nat)
    ensures n <= |s|
    ensures Vol(s[..n]) + part == v
    ensures n < |s| ==> part < s[n].cap
  {
    n, part := 0, v;
    while n < |s|
      invariant n <= |s|
      invariant Vol(s[..n]) + part == v      // ◀ W1
    {
      if part < s[n].cap {
        return;
      }
      assert s[..n + 1][..n] == s[..n];      // ◀ W1
      part := part - s[n].cap;
      n := n + 1;
    }
  }

  // W2 · R2 + R5: Vol splits at any index k. R2's append lemma at the two slices, then s written
  // as those slices (R5's step) so that Vol(s) is Vol of the written append.
  lemma W2_split(s: seq<Cup>, k: nat)
    requires k <= |s|
    ensures Vol(s) == Vol(s[..k]) + Vol(s[k..])
  {
    R2_append(s[..k], s[k..]);     // ◀ W2
    assert s == s[..k] + s[k..];   // ◀ W2
  }

  // W3 · W2 twice: take v ml out of the first cup's capacity (a datatype update of the head,
  // `c.(cap := c.cap - v)`, which changes only cap). Vol drops by exactly v. W2 at 1 splits both
  // rows into their head and the common tail s[1..].
  lemma W3_shrink_head(s: seq<Cup>, v: nat)
    requires |s| > 0 && v <= s[0].cap
    ensures Vol([s[0].(cap := s[0].cap - v)] + s[1..]) + v == Vol(s)
  {
    W2_split(s, 1);                                        // ◀ W3
    W2_split([s[0].(cap := s[0].cap - v)] + s[1..], 1);    // ◀ W3
  }
}

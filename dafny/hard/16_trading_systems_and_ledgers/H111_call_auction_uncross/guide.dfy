/* Guide for H111 (Call auction uncross).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/16_trading_systems_and_ledgers/H111_call_auction_uncross/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H111` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (picnic days, a ticket queue,
water bottles).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` and `while` loops with
invariants, datatypes, sequences and slices `s[..k]`), M020's slice step and M184's scan loop.
*/
module H111Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Picnic days. Sun(d) is day d's forecast hours of sunshine and Wind(d) its wind force (made-up
  // formulas). A day beats another with more sun, then less wind, then by being earlier.
  // NoWorse(y, d): day y does not beat day d. It is a lexicographic order on (sun, -wind, -day).
  function Sun(d: int): nat { if d % 3 == 0 then 6 else 4 }
  function Wind(d: int): nat { if d % 2 == 0 then 1 else 3 }

  predicate NoWorse(y: int, d: int) {
    Sun(y) < Sun(d) || (Sun(y) == Sun(d) && (Wind(y) > Wind(d) || (Wind(y) == Wind(d) && y >= d)))
  }

  // A ticket queue. A Ticket has a row and a fee. Fees(s) is the total fee of s and Near(s, r) the
  // total fee of the tickets in rows at most r. Both are defined from the LAST element.
  datatype Ticket = Ticket(row: int, fee: nat)

  function Fees(s: seq<Ticket>): nat {
    if |s| == 0 then 0 else Fees(s[..|s| - 1]) + s[|s| - 1].fee
  }

  function Near(s: seq<Ticket>, r: int): nat {
    if |s| == 0 then 0 else Near(s[..|s| - 1], r) + (if s[|s| - 1].row <= r then s[|s| - 1].fee else 0)
  }

  // Water bottles. caps[i] is bottle i's capacity in liters, Liters(f) the total of a list of
  // amounts poured (from the last element), Total(caps) the total capacity.
  function Liters(f: seq<nat>): nat {
    if |f| == 0 then 0 else Liters(f[..|f| - 1]) + f[|f| - 1]
  }

  function Total(caps: seq<nat>): nat {
    if |caps| == 0 then 0 else Total(caps[..|caps| - 1]) + caps[|caps| - 1]
  }

  // ==== Part R ===============================================================================

  // R1 · mentioning a term changes the CONTEXT. A forall fact (a requires, an invariant) is used
  // only at terms that are already in the proof and match its trigger, here NoWorse(y, d). The
  // goal NoWorse(y0, e) unfolds to facts about Sun and Wind at y0 and e, but never mentions
  // NoWorse(y0, d), so the first requires stays unused until the assert names that instance.
  // With it, "y0 is no better than d, and e beats d" gives "y0 is no better than e". The probe:
  // the second requires is unfolded by itself (e has at least d's sun); no forall is involved.
  lemma R1_mention(lo: int, d: int, e: int, y0: int)
    requires forall y :: lo <= y < e ==> NoWorse(y, d)
    requires !NoWorse(e, d)
    requires lo <= y0 < e
    ensures NoWorse(y0, e)
  {
    // ? assert Sun(e) >= Sun(d);
    assert NoWorse(y0, d);   // ◀ R1
  }

  // R2 · `forall y | R(y) ensures Q(y) { … }` (a forall statement) changes the CONTEXT: it proves
  // Q(y) for an arbitrary y with R(y), using its body, and afterwards forall y :: R(y) ==> Q(y)
  // is known. The body is where R1's assert goes: with an empty body the statement itself fails.
  lemma R2_forall(lo: int, d: int, e: int)
    requires forall y :: lo <= y < e ==> NoWorse(y, d)
    requires !NoWorse(e, d)
    ensures forall y :: lo <= y < e ==> NoWorse(y, e)
  {
    // ? forall y | lo <= y < e ensures NoWorse(y, e) { }
    forall y | lo <= y < e ensures NoWorse(y, e) { assert NoWorse(y, d); }   // ◀ R2
  }

  // R3 · a recursive lemma call under `{:induction false}` changes the CONTEXT: the lemma's own
  // ensures at the smaller argument (here s without its last ticket) becomes known, and that is
  // the induction hypothesis. With {:induction false} it is the ONLY way to get it: Dafny adds no
  // hypothesis of its own, so what you call is exactly what you know. The probe asks for the
  // hypothesis before the call: unknown.
  lemma {:induction false} R3_ih(s: seq<Ticket>, r: int)
    ensures Near(s, r) <= Fees(s)
  {
    if |s| > 0 {
      // ? assert Near(s[..|s| - 1], r) <= Fees(s[..|s| - 1]);
      R3_ih(s[..|s| - 1], r);   // ◀ R3
    }
  }

  // R4 · a slice equation `assert s[..|s| - 1][..k] == s[..k];` changes the CONTEXT. The verifier
  // compares the two sequences element by element (extensionality), and afterwards a function of
  // one is a function of the other. A hypothesis about the prefix of s[..|s| - 1] then speaks
  // about the goal's s[..k]. When k == |s|, s[..k] is s, but it is different text: say so too.
  // The probes: the lengths are known, the two Fees values are not, until the equation.
  lemma R4_slices(s: seq<Ticket>, k: nat)
    requires k < |s|
    ensures Fees(s[..|s| - 1][..k]) == Fees(s[..k])
  {
    // ? assert |s[..|s| - 1][..k]| == |s[..k]|;
    // ? assert Fees(s[..|s| - 1][..k]) == Fees(s[..k]);
    assert s[..|s| - 1][..k] == s[..k];   // ◀ R4
  }

  lemma R4_whole(s: seq<Ticket>, k: nat)
    requires k == |s|
    ensures Fees(s[..k]) == Fees(s)
  {
    assert s[..k] == s;   // ◀ R4
  }

  // R5 · a guarded invariant `invariant c > 0 ==> J` changes the GOAL LIST: J must hold only
  // while c > 0. A greedy loop pours min(rem, caps[i]) into bottle i, so while water remains
  // (rem > 0) every bottle so far was filled to the top: each bottle that got less than its
  // capacity emptied rem. After the loop, J is known exactly when c > 0 still holds.
  method R5_pour(caps: seq<nat>, v: nat) returns (f: seq<nat>, rem: nat)
    ensures |f| == |caps|
    ensures rem > 0 ==> forall t :: 0 <= t < |caps| ==> f[t] == caps[t]
  {
    f := [];
    rem := v;
    for i := 0 to |caps|
      invariant |f| == i
      invariant rem > 0 ==> forall t :: 0 <= t < i ==> f[t] == caps[t]   // ◀ R5
    {
      var take := if rem <= caps[i] then rem else caps[i];
      f := f + [take];
      rem := rem - take;
    }
  }

  // R6 · a pairs invariant `forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == caps[t]`
  // changes the GOAL LIST: it is the priority rule "a bottle gets water only if every bottle
  // before it is full" over the part already poured. Keeping it needs R5's guarded invariant:
  // bottle i gets water only when rem > 0, and then every earlier bottle is full.
  method R6_priority(caps: seq<nat>, v: nat) returns (f: seq<nat>)
    ensures |f| == |caps|
    ensures forall t, u :: 0 <= t < u < |caps| && f[u] > 0 ==> f[t] == caps[t]
  {
    f := [];
    var rem: nat := v;
    for i := 0 to |caps|
      invariant |f| == i
      invariant rem > 0 ==> forall t :: 0 <= t < i ==> f[t] == caps[t]   // ◀ R6
      invariant forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == caps[t]   // ◀ R6
    {
      var take := if rem <= caps[i] then rem else caps[i];
      f := f + [take];
      rem := rem - take;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the best picnic day in [lo, hi]. Keep the best so far in d. When x beats d,
  // every day passed is no better than x either: prove it (R2, with R1's assert in the body)
  // before d changes. The ensures are the invariants at x = hi + 1.
  method W1_best_day(lo: int, hi: int) returns (d: int)
    requires lo <= hi
    ensures lo <= d <= hi
    ensures forall y :: lo <= y <= hi ==> NoWorse(y, d)
  {
    d := lo;
    for x := lo to hi + 1
      invariant lo <= d <= hi
      invariant forall y :: lo <= y < x ==> NoWorse(y, d)   // ◀ W1
    {
      if !NoWorse(x, d) {
        forall y | lo <= y < x ensures NoWorse(y, x) { assert NoWorse(y, d); }   // ◀ W1
        d := x;
      }
    }
  }

  // W2 · R3 + R4: the tickets after position k do not count when they are all in rows above r.
  // Induction from the back: if the last ticket is after k, it adds nothing, so call the lemma on
  // s without it (R3, same k) and move its slice to the goal's (R4); if k == |s|, no call: s[..k]
  // is s (R4).
  lemma {:induction false} W2_tail(s: seq<Ticket>, r: int, k: nat)
    requires k <= |s|
    requires forall i :: k <= i < |s| ==> s[i].row > r
    ensures Near(s, r) == Near(s[..k], r)
  {
    if k < |s| {
      W2_tail(s[..|s| - 1], r, k);                 // ◀ W2
      assert s[..|s| - 1][..k] == s[..k];          // ◀ W2
    } else {
      assert s[..k] == s;                          // ◀ W2
    }
  }

  // W3 · R5 + R6 + M020's slice step: pour v liters, v at most the total capacity, front bottle
  // first. While water remains, the poured total is the capacity so far; at the end that leaves
  // no room for rem > 0, so all v liters are poured. The probes: Liters(f + [take]) unfolds with
  // no step, because dropping the last element of f + [take] gives f by a built-in rule for a
  // slice cut exactly at the end of the left part of a +. Total(caps[..i + 1]) does not: dropping
  // its last element gives caps[..i + 1][..i], a prefix of a prefix, which needs the slice step.
  method W3_pour_all(caps: seq<nat>, v: nat) returns (f: seq<nat>)
    requires v <= Total(caps)
    ensures |f| == |caps| && Liters(f) == v
    ensures forall t, u :: 0 <= t < u < |caps| && f[u] > 0 ==> f[t] == caps[t]
  {
    f := [];
    var rem: nat := v;
    for i := 0 to |caps|
      invariant |f| == i
      invariant Liters(f) + rem == v                                         // ◀ W3
      invariant rem > 0 ==> forall t :: 0 <= t < i ==> f[t] == caps[t]
      invariant rem > 0 ==> Liters(f) == Total(caps[..i])                    // ◀ W3
      invariant forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == caps[t]
    {
      var take := if rem <= caps[i] then rem else caps[i];
      // ? assert Liters(f + [take]) == Liters(f) + take;
      // ? assert Total(caps[..i + 1]) == Total(caps[..i]) + caps[i];
      assert caps[..i + 1][..i] == caps[..i];                                // ◀ W3
      f := f + [take];
      rem := rem - take;
    }
    assert caps[..|caps|] == caps;                                           // ◀ W3
  }
}

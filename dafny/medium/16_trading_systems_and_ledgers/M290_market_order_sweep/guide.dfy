/* Guide for M290 (Market order sweep).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M290_market_order_sweep/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M290` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (rolls of ribbon in a shop).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, datatypes and
field access `r.len`, sequences and slices `s[i..]`).
*/
module M290Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A shop keeps rolls of ribbon in a row; Roll(no, len) has a label no and len metres on it.
  // Metres(s) is the ribbon on all rolls of s. It peels off the FIRST roll (head-first).
  // Total(c) is the sum of a list c of lengths. It peels off the LAST one (last-first).
  // Both are ghost: specs, invariants and asserts may use them, code may not.
  datatype Roll = Roll(no: nat, len: nat)

  ghost function Metres(s: seq<Roll>): nat {
    if |s| == 0 then 0 else s[0].len + Metres(s[1..])
  }

  ghost function Total(c: seq<nat>): nat {
    if |c| == 0 then 0 else Total(c[..|c| - 1]) + c[|c| - 1]
  }

  // ==== Part R ===============================================================================

  // R1 · a head-first sum on what is LEFT, `t + Metres(s[i..]) == Metres(s)`, as an invariant
  // changes the GOAL LIST: proved at i = 0 (s[0..] is s), kept by one pass, and usable after the
  // loop. A pass takes roll i off the front of s[i..], the end Metres peels, so the verifier
  // unfolds it with no step. The prefix sum Metres(s[..i]) grows at the back instead: unknown.
  method R1_left(s: seq<Roll>) returns (t: nat)
    ensures t == Metres(s)
  {
    t := 0;
    for i := 0 to |s|
      invariant t + Metres(s[i..]) == Metres(s)   // ◀ R1
    {
      // ? assert Metres(s[i..]) == s[i].len + Metres(s[i + 1..]);
      // ? assert Metres(s[..i + 1]) == Metres(s[..i]) + s[i].len;
      t := t + s[i].len;
    }
  }

  // R2 · `c := c + [x]` with a last-first sum changes the CONTEXT: Total(c + [x]) is
  // Total(c) + x with no step, because the new element sits at the end Total peels. So a list
  // that grows at the back keeps an invariant about its Total. A head-first sum over an append
  // is not known.
  method R2_grow(n: nat) returns (c: seq<nat>)
    ensures Total(c) == 2 * n
  {
    c := [];
    for i := 0 to n
      invariant Total(c) == 2 * i                 // ◀ R2
    {
      // ? assert Total(c + [2]) == Total(c) + 2;
      c := c + [2];
    }
  }

  lemma R2_front(s: seq<Roll>, r: Roll)
  {
    // ? assert Metres(s + [r]) == Metres(s) + r.len;
  }

  // R3 · a list built next to a `while` loop needs three invariants, in this order: the bound of
  // i (never inferred from the guard), the length of the list, and what every entry written so
  // far IS. Each changes the CONTEXT of the lines below it: s[k] is in range because of the
  // first, c[k] because of the second.
  method R3_labels(s: seq<Roll>) returns (c: seq<nat>)
    ensures |c| == |s|
    ensures forall k :: 0 <= k < |s| ==> c[k] == s[k].no
  {
    c := [];
    var i := 0;
    while i < |s|
      invariant i <= |s|                                  // ◀ R3
      invariant |c| == i                                  // ◀ R3
      invariant forall k :: 0 <= k < i ==> c[k] == s[k].no   // ◀ R3
    {
      c := c + [s[i].no];
      i := i + 1;
    }
  }

  // R4 · the TYPE of a local changes the CONTEXT at the loop head: `var left: nat := n` is known
  // to be >= 0 there, and every assignment to it must prove that. With `var left := n` Dafny
  // infers the type from every use of left, and subtracting a field (left - s[i].len) makes it an
  // int even though n is a nat: left >= 0 is forgotten, unless an invariant says it.
  method R4_nat(s: seq<Roll>, n: nat) returns (r: int)
    ensures r >= 0
  {
    var left: nat := n;
    var i := 0;
    while i < |s| && left > 0
    {
      if s[i].len <= left { left := left - s[i].len; }
      i := i + 1;
    }
    // ? assert left >= 0;
    r := left;
  }

  method R4_int(s: seq<Roll>, n: nat) returns (left: int)
    ensures left >= 0
  {
    left := n;
    var i := 0;
    while i < |s| && left > 0
      invariant left >= 0                         // ◀ R4
    {
      if s[i].len <= left { left := left - s[i].len; }
      i := i + 1;
    }
  }

  // R5 · `return;` inside a loop changes the GOAL LIST: every ensures becomes a goal at that
  // point, from the invariants, the guard and the `if` condition; the invariants are not checked
  // on that pass. After the `if`, its condition is known to be false.
  method R5_first(s: seq<Roll>, k: nat) returns (i: nat)
    ensures i <= |s|
    ensures i < |s| ==> s[i].len > k
    ensures forall j :: 0 <= j < i ==> s[j].len <= k
  {
    i := 0;
    while i < |s|
      invariant i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j].len <= k
    {
      if s[i].len > k {
        return;                                   // ◀ R5
      }
      // ? assert s[i].len <= k;
      i := i + 1;
    }
  }

  // R6 · `r.(len := e)` (datatype update) changes the CONTEXT: field len is e, every other field
  // is r's. It also adds a GOAL when the field is a nat: e >= 0. Here k <= r.len supplies it; the
  // probe subtracts the wrong way round.
  method R6_shorten(r: Roll, k: nat) returns (q: Roll)
    requires k <= r.len
    ensures q.len + k == r.len && q.no == r.no
  {
    q := r;
    // ? q := r.(len := k - r.len);
    q := r.(len := r.len - k);                    // ◀ R6
  }

  // R7 · two balances and "one side ran out" change the GOAL `used == the smaller of the two`
  // into plain arithmetic: of n metres wanted, used + left == n; of q metres in stock,
  // used + kept == q; and left or kept is 0. All of them are nats.
  lemma R7_smaller(n: nat, q: nat, used: nat, left: nat, kept: nat)
    requires used + left == n                     // ◀ R7
    requires used + kept == q                     // ◀ R7
    requires left == 0 || kept == 0               // ◀ R7
    ensures used == (if n <= q then n else q)
  {
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: use up whole rolls from the front while the next one still fits into
  // the n metres wanted. c lists the lengths used, kept is the row that stays. Two balances run
  // through the loop, one per quantity: the metres wanted, and the metres on the rolls.
  method W1_whole(s: seq<Roll>, n: nat) returns (c: seq<nat>, kept: seq<Roll>)
    ensures |c| <= |s| && kept == s[|c|..]
    ensures forall k :: 0 <= k < |c| ==> c[k] == s[k].len
    ensures Total(c) <= n
    ensures Total(c) + Metres(kept) == Metres(s)
    ensures |kept| > 0 ==> Total(c) + kept[0].len > n
  {
    c := [];
    var left: nat := n;
    var i := 0;
    while i < |s| && s[i].len <= left
      invariant i <= |s|
      invariant |c| == i
      invariant forall k :: 0 <= k < i ==> c[k] == s[k].len
      invariant Total(c) + left == n                        // ◀ W1
      invariant Total(c) + Metres(s[i..]) == Metres(s)      // ◀ W1
    {
      c := c + [s[i].len];
      left := left - s[i].len;
      i := i + 1;
    }
    kept := s[i..];
  }

  // W2 · R1 + R6, no loop: cut k metres off the first roll. The shortened roll goes back to the
  // front, where the head-first Metres sees it at once, so the ribbon balance needs no step.
  method W2_cut(s: seq<Roll>, k: nat) returns (kept: seq<Roll>)
    requires |s| > 0 && k < s[0].len
    ensures |kept| == |s| && kept[0].no == s[0].no
    ensures k + Metres(kept) == Metres(s)
  {
    kept := s[1..];
    // ? assert k + Metres(kept) == Metres(s);
    kept := [s[0].(len := s[0].len - k)] + kept;            // ◀ W2
  }
}

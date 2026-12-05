/* Guide for M195 (Order throttle and kill switch).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M195_order_throttle_and_kill_switch/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M195` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (ticket numbers and buckets of
ten; no requests, no latch, no throttle).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, datatypes and
`match`, sequences and slices `s[..k]`).
*/
module M195Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tally(a, c) = how many entries of a are equal to c. Like most recursive spec functions on
  // sequences, it peels off the LAST entry: Tally(a) is defined from Tally(a[..|a| - 1]).
  ghost function Tally(a: seq<nat>, c: nat): nat {
    if |a| == 0 then 0 else Tally(a[..|a| - 1], c) + (if a[|a| - 1] == c then 1 else 0)
  }

  // Kept(xs, keep) = the entries xs[k] with keep[k] true, in order, for the first |keep| entries
  // of xs. It peels off the last flag.
  ghost function Kept(xs: seq<nat>, keep: seq<bool>): seq<nat>
    requires |keep| <= |xs|
  {
    if |keep| == 0 then []
    else Kept(xs, keep[..|keep| - 1]) + (if keep[|keep| - 1] then [xs[|keep| - 1]] else [])
  }

  // A shop door's log: Open, Shut, or a Guest who walks up. OpenAt(ds, i) says the shop is open
  // just before entry i: some earlier entry is an Open with no Shut after it.
  datatype Door = Open | Shut | Guest(name: nat)

  ghost predicate OpenAt(ds: seq<Door>, i: nat)
    requires i <= |ds|
  {
    exists j :: 0 <= j < i && ds[j].Open? && (forall m :: j < m < i ==> !ds[m].Shut?)
  }

  // Rising(xs): the numbers never go down.
  predicate Rising(xs: seq<nat>) {
    forall a, b :: 0 <= a < b < |xs| ==> xs[a] <= xs[b]
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the prefix, `L(a[..|a| - 1], c);`, inside a lemma marked
  // {:induction false}, changes the CONTEXT: the lemma's own ensures becomes known for the
  // prefix (the induction hypothesis), and Tally(a, c) unfolds to Tally(a[..|a| - 1], c) plus
  // the last entry's share. {:induction false} stops Dafny from assuming the hypothesis by
  // itself, so the call is needed. The call's requires holds with no step: every entry of the
  // prefix is an entry of a. A call on a[1..] gives the hypothesis for the wrong sequence:
  // Tally peels off the LAST entry.
  lemma {:induction false} R1_none(a: seq<nat>, c: nat)
    requires forall k :: 0 <= k < |a| ==> a[k] < c
    ensures Tally(a, c) == 0
  {
    if |a| > 0 {
      // ? assert Tally(a[..|a| - 1], c) == 0;
      R1_none(a[..|a| - 1], c);   // ◀ R1
    }
  }

  // R2 · a refinement invariant on two growing outputs, `p == Kept(xs, keep)`, changes the
  // GOAL LIST: it holds at the start (Kept of no flags is []) and appending to both keeps it,
  // because the verifier unfolds Kept(xs, keep + [b]) one flag by itself. Two facts make that
  // unfolding work: the longer flag list without its last flag is the old one, and so is the
  // longer output without its last entry. The verifier knows both by itself (the probes).
  method R2_keep_evens(xs: seq<nat>) returns (p: seq<nat>, keep: seq<bool>)
    ensures |keep| == |xs|
    ensures p == Kept(xs, keep)
    ensures forall k :: 0 <= k < |xs| ==> keep[k] == (xs[k] % 2 == 0)
  {
    p, keep := [], [];
    for i := 0 to |xs|
      invariant |keep| == i
      invariant p == Kept(xs, keep)                                          // ◀ R2
      invariant forall k :: 0 <= k < i ==> keep[k] == (xs[k] % 2 == 0)
    {
      var b := xs[i] % 2 == 0;
      // ? assert (keep + [b])[..i] == keep;
      // ? assert (p + [xs[i]])[..|p|] == p;
      if b {
        p := p + [xs[i]];
      }
      keep := keep + [b];
    }
  }

  // R3 · a quantified assert over every prefix of the flag list,
  // `assert forall k :: 0 <= k <= i ==> (keep + [b])[..k] == keep[..k];`, changes the CONTEXT.
  // An invariant about each earlier entry k that looks at the flags BEFORE k (keep[..k]) must
  // survive the append. That needs keep[..k] unchanged for every k at once. The verifier proves
  // one prefix when asked (the probe), but it does not produce the fact for all k by itself;
  // the quantified assert puts it in the context for every k. Here keep marks the first three
  // even entries: entry k is kept exactly when it is even and fewer than three entries were
  // kept before it.
  method R3_first3_evens(xs: seq<nat>) returns (p: seq<nat>, keep: seq<bool>)
    ensures |keep| == |xs|
    ensures p == Kept(xs, keep)
    ensures forall k :: 0 <= k < |xs| ==> keep[k] == (xs[k] % 2 == 0 && |Kept(xs, keep[..k])| < 3)
  {
    p, keep := [], [];
    for i := 0 to |xs|
      invariant |keep| == i
      invariant p == Kept(xs, keep)
      invariant forall k :: 0 <= k < i ==> keep[k] == (xs[k] % 2 == 0 && |Kept(xs, keep[..k])| < 3)
    {
      var b := xs[i] % 2 == 0 && |p| < 3;
      if b {
        p := p + [xs[i]];
      }
      // ? assert i > 0 ==> (keep + [b])[..i - 1] == keep[..i - 1];
      assert forall k :: 0 <= k <= i ==> (keep + [b])[..k] == keep[..k];   // ◀ R3
      keep := keep + [b];
    }
  }

  // R4 · a flag kept equal to an existential spec predicate, `open <==> OpenAt(ds, i)`, changes
  // the GOAL LIST. Each pass must show the flag after the entry equals OpenAt(ds, i + 1). The
  // verifier finds this with no step in every case: after an Open the witness is j = i itself;
  // after a Shut every earlier Open has a Shut after it; after a Guest the witnesses for i and
  // i + 1 are the same (the probes).
  method R4_door(ds: seq<Door>) returns (open: bool)
    ensures open <==> OpenAt(ds, |ds|)
  {
    open := false;
    for i := 0 to |ds|
      invariant open <==> OpenAt(ds, i)        // ◀ R4
    {
      match ds[i] {
        case Open =>
          open := true;
          // ? assert OpenAt(ds, i + 1);
        case Shut =>
          open := false;
          // ? assert !OpenAt(ds, i + 1);
        case Guest(_) =>
          // ? assert OpenAt(ds, i + 1) == OpenAt(ds, i);
      }
    }
  }

  // R5 · a counter tied to a spec count, `n == Tally(p, c)`, changes the GOAL LIST. The code
  // can test only its own n (Tally is ghost); the invariant turns the test n < 3 into a fact
  // about Tally(p, c), which is what the ensures speaks about. Here p collects at most three
  // entries equal to c.
  method R5_take3(xs: seq<nat>, c: nat) returns (p: seq<nat>)
    ensures Tally(p, c) <= 3
  {
    p := [];
    var n: nat := 0;
    for i := 0 to |xs|
      invariant n == Tally(p, c)                 // ◀ R5
      invariant n <= 3
    {
      if xs[i] == c && n < 3 {
        // ? assert Tally(p + [c], c) == Tally(p, c) + 1;
        p := p + [c];
        n := n + 1;
      }
    }
  }

  // R6 · bucket bounds on a rising stream changes the GOAL LIST. Bucket x / 10 holds the
  // numbers 10 * b .. 10 * b + 9. Two invariants say where the current bucket cur sits: every
  // number seen so far is in bucket cur or before, and the next number is in bucket cur or
  // after. The second needs Rising, and floor division by a constant keeps order with no step
  // (x <= y gives x / 10 <= y / 10, the probe). It is what shows that a CHANGED bucket is a
  // LATER one (the assert in the body); without it the loop forgets where the next number
  // lies relative to cur.
  method R6_buckets(xs: seq<nat>) returns (cur: nat)
    requires Rising(xs)
    ensures forall k :: 0 <= k < |xs| ==> xs[k] / 10 <= cur
  {
    cur := 0;
    for i := 0 to |xs|
      invariant forall k :: 0 <= k < i ==> xs[k] / 10 <= cur   // ◀ R6
      invariant i < |xs| ==> cur <= xs[i] / 10                 // ◀ R6
    {
      // ? assert i + 1 < |xs| ==> xs[i] / 10 <= xs[i + 1] / 10;
      // ? assert xs[i] / 10 <= cur;
      if xs[i] / 10 != cur {
        assert cur < xs[i] / 10;
        cur := xs[i] / 10;
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R5 + R6: walk a rising stream of ticket numbers, writing each one's bucket
  // (x / 10) into bs and counting in n how many tickets the current bucket cur has. When the
  // bucket changes, the new bucket is still empty in bs: R1's lemma, called BEFORE cur moves
  // (its requires is the R6 bound on bs, with the new bucket above cur). Then n restarts at 0.
  method W1_bucket_count(xs: seq<nat>) returns (bs: seq<nat>, cur: nat, n: nat)
    requires Rising(xs)
    ensures |bs| == |xs|
    ensures n == Tally(bs, cur)
  {
    bs, cur, n := [], 0, 0;
    for i := 0 to |xs|
      invariant |bs| == i
      invariant n == Tally(bs, cur)
      invariant forall k :: 0 <= k < |bs| ==> bs[k] <= cur
      invariant i < |xs| ==> cur <= xs[i] / 10
    {
      if xs[i] / 10 != cur {
        // ? assert Tally(bs, xs[i] / 10) == 0;
        R1_none(bs, xs[i] / 10);                 // ◀ W1
        cur, n := xs[i] / 10, 0;
      }
      bs := bs + [cur];
      n := n + 1;
    }
  }
}

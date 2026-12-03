/* Guide for H013 (Quickselect).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H013_quickselect/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H013` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no partition, no window
[lo, hi): a suffix, and a fence that puts the BIG elements first).
Assumed: Dafny basics (methods, lemmas, loops with invariants, arrays, slices, `multiset`), method
contracts on array ranges (H012), a membership assert at a multiset (H002's R2).
*/
module H013Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Over(s, m)   a fence at m, mirrored: every element left of m is >= every element from m on.
  // Turn(b, lo)  rearranges the suffix b[lo..] somehow and leaves b[..lo] alone. Callers see only
  //              its contract (the body swaps two cells, but a caller never sees a body).
  ghost predicate Over(s: seq<int>, m: int)
  {
    forall i, j :: 0 <= i < m <= j < |s| ==> s[i] >= s[j]
  }

  method Turn(b: array<int>, lo: int)
    requires 0 <= lo < b.Length
    modifies b
    ensures multiset(b[lo..]) == multiset(old(b[lo..]))
    ensures forall k :: 0 <= k < lo ==> b[k] == old(b[k])
  {
    b[lo], b[b.Length - 1] := b[b.Length - 1], b[lo];
  }

  // ==== Part R ===============================================================================

  // R1 · `while true` with `decreases e` and a `return` inside changes the GOAL LIST. The guard
  // never fails, so the only way out is the return, where every ensures is a goal; the invariants
  // are not checked on that pass. After the loop the verifier knows `!true`: that code is
  // unreachable. Dafny guesses no measure for the guard `true`, so termination needs `decreases`:
  // every pass that does not return must make e smaller and keep it >= 0.
  method R1_narrow(n: int, t: int) returns (r: int)
    requires 0 <= t < n
    ensures r == t
  {
    var lo, hi := 0, n;
    while true
      invariant 0 <= lo <= t < hi <= n
      decreases hi - lo          // ◀ R1
    {
      // ? assert lo < hi;
      var mid := (lo + hi) / 2;
      if mid == t {
        return mid;
      } else if t < mid {
        hi := mid;
      } else {
        lo := mid + 1;
      }
    }
    // ? assert false;
  }

  // R2 · `assert t[j] in multiset(s[lo..]);` changes the CONTEXT. t[lo..] is a permutation of
  // s[lo..], and t[j] (with j >= lo) is one of t[lo..]'s elements. The verifier sees the first
  // half (t[j] is in t[lo..]) but does not by itself carry it across the multiset equation.
  // Asserting the membership AT THE MULTISET makes it connect the two: afterwards t[j] is known to
  // be some element of s[lo..], so a fact about all of them applies to t[j].
  lemma R2_from_suffix(s: seq<int>, t: seq<int>, lo: int, j: int, x: int)
    requires |s| == |t| && 0 <= lo <= j < |t|
    requires multiset(t[lo..]) == multiset(s[lo..])
    requires forall k :: lo <= k < |s| ==> s[k] <= x
    ensures t[j] <= x
  {
    // ? assert t[j] in t[lo..];
    // ? assert t[j] in s[lo..];
    assert t[j] in multiset(s[lo..]);   // ◀ R2
  }

  // R3 · `assert s == s[..lo] + s[lo..];` changes the CONTEXT. multiset(u + v) == multiset(u) +
  // multiset(v) is known only on a written `u + v`. Writing s and t as two pieces (one assert each)
  // splits both multisets; the pieces left of lo are equal by a third, pointwise step; the pieces
  // from lo on have equal multisets by the requires. Then the whole multisets are equal.
  lemma R3_whole(s: seq<int>, t: seq<int>, lo: int)
    requires |s| == |t| && 0 <= lo <= |s|
    requires multiset(t[lo..]) == multiset(s[lo..])
    requires forall k :: 0 <= k < lo ==> t[k] == s[k]
    ensures multiset(t) == multiset(s)
  {
    assert s == s[..lo] + s[lo..];      // ◀ R3
    assert t == t[..lo] + t[lo..];      // ◀ R3
    assert t[..lo] == s[..lo];          // ◀ R3
  }

  // R4 · `ghost var before := b[..];` at the start of a loop pass changes the CONTEXT: it names the
  // array's contents at that point. A call that modifies b states its ensures with old(…) = "just
  // before the call", but in YOUR code old(…) always means the start of the method. So to pass
  // "the array before the call" to a lemma, snapshot it first, then call the lemma with before and
  // b[..].
  method R4_snapshot(b: array<int>, n: nat)
    requires 1 < b.Length
    modifies b
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    for i := 0 to n
      invariant multiset(b[..]) == multiset(old(b[..]))
    {
      ghost var before := b[..];
      Turn(b, 1);
      // ? assert multiset(b[1..]) == multiset(old(b[1..]));
      // ? assert multiset(b[1..]) == multiset(before[1..]);
      R3_whole(before, b[..], 1);          // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 inside a forall statement over two indices: rearranging the suffix from lo on keeps a
  // fence at any m <= lo. A pair i < m <= j with j left of lo is unchanged. When j is in the suffix,
  // R2 names t[j] as some element of s's suffix, which lies right of m: the old fence applies.
  lemma W1_keep_over(s: seq<int>, t: seq<int>, lo: int, m: int)
    requires |s| == |t| && 0 <= m <= lo <= |s|
    requires multiset(t[lo..]) == multiset(s[lo..])
    requires forall k :: 0 <= k < lo ==> t[k] == s[k]
    requires Over(s, m)
    ensures Over(t, m)
  {
    forall i, j | 0 <= i < m <= j < |t| ensures t[i] >= t[j] {
      if lo <= j {
        assert t[j] in multiset(s[lo..]);   // ◀ W1
      }
    }
  }

  // W2 · R1 + R4 + W1 + R3: a `while true` loop that calls Turn on a shrinking suffix and keeps a
  // fence at m and the whole multiset. Each pass: snapshot (R4), the call, then one lemma per fact
  // the call made the verifier forget.
  method W2_shuffle_tail(b: array<int>, m: int)
    requires 0 <= m < b.Length && Over(b[..], m)
    modifies b
    ensures Over(b[..], m)
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    var lo := m;
    while true
      invariant m <= lo < b.Length
      invariant Over(b[..], m)
      invariant multiset(b[..]) == multiset(old(b[..]))
      decreases b.Length - lo               // ◀ W2
    {
      ghost var before := b[..];
      Turn(b, lo);
      W1_keep_over(before, b[..], lo, m);   // ◀ W2
      R3_whole(before, b[..], lo);          // ◀ W2
      if lo == b.Length - 1 {
        return;
      }
      lo := lo + 1;
    }
  }
}

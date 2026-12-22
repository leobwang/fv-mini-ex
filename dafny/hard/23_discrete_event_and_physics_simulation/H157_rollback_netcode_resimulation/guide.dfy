/* Guide for H157 (Rollback netcode: re-simulating after a misprediction reproduces the authoritative state).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/23_discrete_event_and_physics_simulation/H157_rollback_netcode_resimulation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H157` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a bakery, a wall of hooks, a
shop's tab).
Assumed: M277's moves (unfolding a front-recursive function on xs + ys, a recursive lemma call at a
changed start value, splitting a prefix) and E107's induction over a run.
*/
module H157Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A bakery. Day(w, b, s): the loaves left after a day that starts with w loaves, bakes b and has
  // orders for s; unsold demand is lost, so the stock stops at 0. Stock(w, bs, ss): the loaves
  // left after the days with bakings bs[0], bs[1], … and orders ss[0], ss[1], …
  function Day(w: int, b: int, s: int): int { if w + b < s then 0 else w + b - s }

  // Stock takes the FIRST day off both lists and goes on with the rest.
  function Stock(w: int, bs: seq<int>, ss: seq<int>): int
    requires |bs| == |ss|
    decreases |bs|
  {
    if bs == [] then w else Stock(Day(w, bs[0], ss[0]), bs[1..], ss[1..])
  }

  // A wall with 7 hooks. The note of day d hangs on hook d % 7, so a new note replaces the one of
  // 7 days before.
  function Hook(d: nat): nat { d % 7 }

  // Hang the notes of the next m days after day d, one after the other. The note of day n says
  // 10 * n.
  function HangAll(wall: seq<int>, d: nat, m: nat): (res: seq<int>)
    requires |wall| == 7
    ensures |res| == 7
    decreases m
  {
    if m == 0 then wall else HangAll(wall[Hook(d + 1) := 10 * (d + 1)], d + 1, m - 1)
  }

  // A shop's tab: the unpaid bills, oldest first. Owed adds them up from the front.
  function Owed(tab: seq<int>): int
    decreases |tab|
  {
    if tab == [] then 0 else tab[0] + Owed(tab[1..])
  }

  // The shop keeps the list of unpaid bills and a running total. Buy puts a bill of n at the end;
  // Pay settles the oldest bill.
  datatype Shop = Shop(tab: seq<int>, total: int)

  datatype Deed = Buy(n: int) | Pay

  ghost predicate Did(s: Shop, s': Shop, d: Deed)
  {
    match d
    case Buy(n) => s' == Shop(s.tab + [n], s.total + n)
    case Pay => s.tab != [] && s' == Shop(s.tab[1..], s.total - s.tab[0])
  }

  // One deed, whichever it was.
  ghost predicate Later(s: Shop, s': Shop)
  {
    exists d: Deed :: Did(s, s', d)
  }

  // What the shop promises: with no bill open, the running total is 0.
  ghost predicate Settled(s: Shop)
  {
    s.tab == [] ==> s.total == 0
  }

  // What a proof by induction over the deeds needs (W2).
  ghost predicate Books(s: Shop)
  {
    && Settled(s)
    && s.total == Owed(s.tab)                                 // ◀ W2
  }

  // A run of the shop: it opens with no bills, and each state follows from the one before.
  ghost predicate IsDiary(r: seq<Shop>)
  {
    && |r| >= 1
    && r[0] == Shop([], 0)
    && (forall j :: 0 <= j < |r| - 1 ==> Later(r[j], r[j + 1]))
  }

  // ==== Part R ===============================================================================

  // R1 · one extensionality assert per list changes the CONTEXT. A front-recursive function on
  // bs + cs and ss + ts goes on with the slices (bs + cs)[1..] and (ss + ts)[1..]. To the verifier
  // these are not yet the sums bs[1..] + cs and ss[1..] + ts; each assert makes it compare one pair
  // element by element. (f is any function of two lists: the verifier knows nothing about it, so
  // two calls agree only when both arguments are known to be the same lists.)
  lemma R1_glued(f: (seq<int>, seq<int>) -> int, bs: seq<int>, ss: seq<int>, cs: seq<int>, ts: seq<int>)
    requires bs != [] && ss != []
    ensures f((bs + cs)[1..], (ss + ts)[1..]) == f(bs[1..] + cs, ss[1..] + ts)
  {
    // ? assert (bs + cs)[0] == bs[0];
    assert (bs + cs)[1..] == bs[1..] + cs;                    // ◀ R1
    assert (ss + ts)[1..] == ss[1..] + ts;                    // ◀ R1
  }

  // R2 · the same for a PREFIX changes the CONTEXT. Stock over the first j days goes on with
  // bs[..j][1..]: cut to j, then drop the first. That is bs[1..][..j - 1]: drop the first, then
  // cut to j - 1. The verifier needs to be told, once per list.
  lemma R2_prefix(w: int, bs: seq<int>, ss: seq<int>, j: nat)
    requires |bs| == |ss| && 1 <= j <= |bs|
    ensures Stock(w, bs[..j], ss[..j]) == Stock(Day(w, bs[0], ss[0]), bs[1..][..j - 1], ss[1..][..j - 1])
  {
    // ? assert bs[..j][0] == bs[0];
    assert bs[..j][1..] == bs[1..][..j - 1];                  // ◀ R2
    assert ss[..j][1..] == ss[1..][..j - 1];                  // ◀ R2
  }

  // R3 · a window shorter than the ring changes the CONTEXT. Days lo .. hi hang on the wall, and
  // the note of day hi + 1 is added. It takes the hook of day hi + 1 - 7. With hi - lo < 6 that
  // day is before lo, so no note of the window is lost: the verifier does the % 7 arithmetic by
  // itself, but it needs the bound.
  lemma R3_window(wall: seq<int>, lo: nat, hi: nat)
    requires |wall| == 7 && lo <= hi
    requires forall n :: lo <= n <= hi ==> wall[Hook(n)] == 10 * n
    requires hi - lo < 6                                      // ◀ R3
    ensures forall n :: lo <= n <= hi + 1 ==> wall[Hook(hi + 1) := 10 * (hi + 1)][Hook(n)] == 10 * n
  {
    // ? assert Hook(lo) != Hook(hi + 1);
  }

  // R4 · `assert Hook(d) == Hook(d + 7);` changes the CONTEXT. The requires speaks about the days
  // after d, and it is used only at a day n for which the proof mentions Hook(n). Day d is not one
  // of them, but its hook is also the hook of day d + 7, which is: the assert mentions it.
  lemma R4_mention(wall: seq<int>, later: seq<int>, d: nat)
    requires |wall| == 7 && |later| == 7
    requires forall n :: d < n <= d + 7 ==> later[Hook(n)] == wall[Hook(n)]
    ensures later[Hook(d)] == wall[Hook(d)]
  {
    // ? assert later[Hook(d)] == wall[Hook(d)];
    assert Hook(d) == Hook(d + 7);                            // ◀ R4
  }

  // R5 · a second `ensures` about what is NOT written changes the CONTEXT of the induction. HangAll
  // hangs the note of day d + 1 first and the later ones afterwards. The recursive call says which
  // later notes hang, but whether the first one is still there is known only if the lemma also says
  // that the other hooks keep their notes.
  lemma {:induction false} R5_kept(wall: seq<int>, d: nat, m: nat)
    requires |wall| == 7 && m <= 6
    ensures forall n :: d < n <= d + m ==> HangAll(wall, d, m)[Hook(n)] == 10 * n
    ensures forall n :: d + m < n <= d + 7 ==> HangAll(wall, d, m)[Hook(n)] == wall[Hook(n)]   // ◀ R5
    decreases m
  {
    if m > 0 {
      var wall' := wall[Hook(d + 1) := 10 * (d + 1)];
      R5_kept(wall', d + 1, m - 1);                           // ◀ R5
      forall n | d < n <= d + m ensures HangAll(wall, d, m)[Hook(n)] == 10 * n {
        if n == d + 1 {
          assert Hook(d + 1) == Hook(d + 1 + 7);              // ◀ R5
        }
      }
    }
  }

  // R6 · a `forall` statement with a case split changes the CONTEXT: a table of the values f(s[..k])
  // gets one more entry. An old k needs "this prefix has not changed", the new k needs "this prefix
  // is the whole list". (f is any function on lists, as in R1.)
  lemma R6_table(f: seq<int> -> int, s: seq<int>, t: seq<int>, x: int)
    requires |t| == |s| + 1
    requires forall k :: 0 <= k <= |s| ==> t[k] == f(s[..k])
    ensures forall k :: 0 <= k <= |s| + 1 ==> (t + [f(s + [x])])[k] == f((s + [x])[..k])
  {
    forall k | 0 <= k <= |s| + 1
      ensures (t + [f(s + [x])])[k] == f((s + [x])[..k])
    {
      if k <= |s| {
        // ? assert (t + [f(s + [x])])[k] == f(s[..k]);
        assert (s + [x])[..k] == s[..k];                      // ◀ R6
      } else {
        assert (s + [x])[..k] == s + [x];                     // ◀ R6
      }
    }
  }

  // R7 · writing a list the way a lemma wants it changes the CONTEXT. A prefix that reaches past the
  // end of a is a plus a prefix of b; an element moved over the + leaves the whole list as it was.
  lemma R7_regroup(f: seq<int> -> int, a: seq<int>, b: seq<int>, j: nat)
    requires 1 <= j <= |b|
    ensures f((a + b)[..|a| + j]) == f(a + b[..j])
    ensures f((a + [b[0]]) + b[1..]) == f(a + b)
  {
    assert (a + b)[..|a| + j] == a + b[..j];                  // ◀ R7
    assert (a + [b[0]]) + b[1..] == a + b;                    // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + a recursive call at a changed start: whatever happened on the days bs/ss before, the
  // days cs/ts leave at least what they would leave in a bakery that started them with nothing.
  // With no days before, More compares the start values 0 and w. With some, unfold one day off the
  // front of both lists (R1) and call the lemma at the stock after that day.
  lemma More(v: int, w: int, cs: seq<int>, ts: seq<int>)
    requires |cs| == |ts| && v <= w
    ensures Stock(v, cs, ts) <= Stock(w, cs, ts)
    decreases |cs|
  {
    if cs != [] { More(Day(v, cs[0], ts[0]), Day(w, cs[0], ts[0]), cs[1..], ts[1..]); }
  }

  lemma {:induction false} W1_after(w: int, bs: seq<int>, ss: seq<int>, cs: seq<int>, ts: seq<int>)
    requires |bs| == |ss| && |cs| == |ts| && 0 <= w
    ensures Stock(0, cs, ts) <= Stock(w, bs + cs, ss + ts)
    decreases |bs|
  {
    if bs == [] {
      assert bs + cs == cs && ss + ts == ts;                  // ◀ W1
      More(0, w, cs, ts);                                     // ◀ W1
    } else {
      assert (bs + cs)[1..] == bs[1..] + cs;                  // ◀ W1
      assert (ss + ts)[1..] == ss[1..] + ts;                  // ◀ W1
      W1_after(Day(w, bs[0], ss[0]), bs[1..], ss[1..], cs, ts);   // ◀ W1
    }
  }

  // W2 · designing an invariant. Settled speaks only about the moment when no bill is open, so it
  // is not kept by a deed on its own: from a state with one open bill, Pay reaches the empty tab,
  // and Settled says nothing about the total before. Books adds what is true at EVERY moment. (Its
  // step line is in Books above: comment it out and see which deed fails.)
  // Buy puts the bill at the END, but Owed counts from the front: that needs a lemma by induction.
  lemma OwedAt(tab: seq<int>, n: int)
    ensures Owed(tab + [n]) == Owed(tab) + n
    decreases |tab|
  {
    if tab != [] {
      assert (tab + [n])[1..] == tab[1..] + [n];
      OwedAt(tab[1..], n);
    }
  }

  lemma W2_deed(s: Shop, s': Shop, d: Deed)
    requires Books(s) && Did(s, s', d)
    ensures Books(s')
  {
    match d
    case Buy(n) =>
      OwedAt(s.tab, n);                                       // ◀ W2
    case Pay =>
      // ? assert s.total == s.tab[0] + Owed(s.tab[1..]);
  }

  // W3 · from one deed to a whole run. Name the deed between two states with `:|`, call the lemma
  // about one deed (W2), and carry Books along the run by induction on the index. At the end a
  // `forall` statement turns it into the promise at every index.
  // `:|` first has to prove that such a deed exists. Later says so, for these two states: the probe
  // shows that it is known here. In a larger proof Dafny may not find that fact by itself; then
  // write the probe's assert as a line of the proof, just before the `:|`.
  lemma {:induction false} W3_at(r: seq<Shop>, j: nat)
    requires IsDiary(r) && j < |r|
    ensures Books(r[j])
  {
    if j > 0 {
      W3_at(r, j - 1);                                        // ◀ W3
      // ? assert Later(r[j - 1], r[j]);
      var d: Deed :| Did(r[j - 1], r[j], d);
      W2_deed(r[j - 1], r[j], d);                             // ◀ W3
    }
  }

  lemma W3_all(r: seq<Shop>)
    requires IsDiary(r)
    ensures forall j :: 0 <= j < |r| ==> Settled(r[j])
  {
    forall j | 0 <= j < |r| ensures Settled(r[j]) {
      W3_at(r, j);                                            // ◀ W3
    }
  }
}

/* Guide for H093 (Buffer pool with LRU, pins and crash safety).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/13_storage_engines_and_indexes/H093_buffer_pool_lru_crash/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H093` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (bike docks and notebooks, not
frames).
Assumed: M149 (a search loop with a bound invariant), M157 (the buffer pool, its page table, Inv
and View) and Dafny basics (datatypes, functions, predicates, `for` loops, sequences and maps).
*/
module H093Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Prices: a seq<int>, with open[k] saying whether shop k is open today.
  // A bike-share street: dock i is Empty, or Bike(id, locked, km): bike id, whether a rider has
  // locked it for a trip, and how far it has been ridden. The tow truck takes the least-ridden
  // unlocked bike, the first one on a tie.
  datatype Dock = Empty | Bike(id: nat, locked: bool, km: nat)

  // A notebook: pages[i] is what is written on page i, and notes[i] is the sticky note on it,
  // Bare (none) or Note(text, unsaved). A reader sees the note's text where there is a note, else
  // the page (Seen). Tidy: one note slot per page, and a note that is not unsaved says what the
  // page says. SaveNote(b, i) copies note i onto page i and marks it saved.
  datatype Sticky = Bare | Note(text: int, unsaved: bool)
  datatype Notebook = Notebook(pages: seq<int>, notes: seq<Sticky>)

  ghost predicate Tidy(b: Notebook) {
    && |b.notes| == |b.pages|
    && (forall i :: 0 <= i < |b.notes| && b.notes[i].Note? && !b.notes[i].unsaved ==>
          b.notes[i].text == b.pages[i])
  }

  ghost function Seen(b: Notebook): seq<int>
    requires |b.notes| == |b.pages|
  {
    seq(|b.pages|, i requires 0 <= i < |b.pages| =>
      if b.notes[i].Note? then b.notes[i].text else b.pages[i])
  }

  function SaveNote(b: Notebook, i: nat): Notebook
    requires Tidy(b) && i < |b.pages|
  {
    var n := b.notes[i];
    if n.Note? then Notebook(b.pages[i := n.text], b.notes[i := n.(unsaved := false)]) else b
  }

  // ==== Part R ===============================================================================

  // R1 · a running minimum, `if a[i] < a[b] { b := i; }` with
  // `invariant forall k :: 0 <= k < i ==> a[b] <= a[k]`, changes the GOAL LIST: the invariant
  // says b is a cheapest index among those scanned. It holds at the start (only index 0 scanned)
  // and one pass keeps it: either a[i] < a[b] and i becomes the new best, or a[b] <= a[i] already
  // (the probe). At i = |a| it is the ensures. The bound b < i lets the invariant read a[b].
  method R1_cheapest(a: seq<int>) returns (b: nat)
    requires |a| > 0
    ensures b < |a|
    ensures forall k :: 0 <= k < |a| ==> a[b] <= a[k]
  {
    b := 0;
    for i := 1 to |a|
      invariant b < i
      invariant forall k :: 0 <= k < i ==> a[b] <= a[k]        // ◀ R1
    {
      if a[i] < a[b] {
        b := i;
      }
      // ? assert forall k :: 0 <= k <= i ==> a[b] <= a[k];
    }
  }

  // R2 · a tie-break invariant `forall k :: 0 <= k < b ==> a[b] < a[k]` changes the GOAL LIST:
  // b is the FIRST cheapest index, strictly cheaper than every index before it. A strict update
  // (`<`) keeps it: on a tie b stays. The probe moves b on a tie, as `<=` would; then the
  // invariant is "not maintained": the old b is now an earlier index with the same price.
  method R2_first_cheapest(a: seq<int>) returns (b: nat)
    requires |a| > 0
    ensures b < |a|
    ensures forall k :: 0 <= k < |a| ==> a[b] <= a[k]
    ensures forall k :: 0 <= k < b ==> a[b] < a[k]
  {
    b := 0;
    for i := 1 to |a|
      invariant b < i
      invariant forall k :: 0 <= k < i ==> a[b] <= a[k]
      invariant forall k :: 0 <= k < b ==> a[b] < a[k]         // ◀ R2
    {
      if a[i] < a[b] {
        b := i;
      }
      // ? if a[i] == a[b] { b := i; }
    }
  }

  // R3 · a sentinel `b := -1` ("none yet") with a filter changes the GOAL LIST. Only open shops
  // count, and there may be none, so b is an int that starts at -1. Each fact about b is split
  // by case: `b == -1 ==> …` says no open shop was scanned, `b >= 0 ==> …` says b is open and
  // cheapest so far. The update takes shop i when it is open and beats b: b == -1, or cheaper.
  // The range invariant -1 <= b < i lets the others read a[b].
  method R3_cheapest_open(a: seq<int>, open: seq<bool>) returns (b: int)
    requires |open| == |a|
    ensures -1 <= b < |a|
    ensures b == -1 ==> forall k :: 0 <= k < |a| ==> !open[k]
    ensures b >= 0 ==> open[b] && forall k :: 0 <= k < |a| && open[k] ==> a[b] <= a[k]
  {
    b := -1;
    for i := 0 to |a|
      invariant -1 <= b < i
      invariant b == -1 ==> forall k :: 0 <= k < i ==> !open[k]                    // ◀ R3
      invariant b >= 0 ==> open[b] && forall k :: 0 <= k < i && open[k] ==> a[b] <= a[k]
    {
      if open[i] && (b == -1 || a[i] < a[b]) {
        b := i;
      }
    }
  }

  // R4 · `return i;` inside a `for` loop changes the GOAL LIST: the loop gets a second exit. At
  // that return every ensures is a goal, proved from the invariant (at this i) and the test
  // that led there; the invariant is not checked on that pass. After the loop, the invariant at
  // i = |a| covers the other exit. One invariant serves both: "no hit before i".
  method R4_first_zero(a: seq<int>) returns (r: int)
    ensures -1 <= r < |a|
    ensures r >= 0 ==> a[r] == 0 && forall k :: 0 <= k < r ==> a[k] != 0
    ensures r == -1 ==> forall k :: 0 <= k < |a| ==> a[k] != 0
  {
    for i := 0 to |a|
      invariant forall k :: 0 <= k < i ==> a[k] != 0             // ◀ R4
    {
      if a[i] == 0 {
        // ? assert forall k :: 0 <= k < i ==> a[k] != 0;
        return i;
      }
    }
    return -1;
  }

  // R5 · a loop that rewrites a sequence cell by cell, `t := t[j := G(t[j])]`, changes the GOAL
  // LIST: two invariants split t at j. Before j: cells already rewritten, G(s[k]). From j on:
  // cells not touched yet, still s[k]. The second is what tells pass j that t[j] is s[j] (the
  // probe), so that G(t[j]) is G(s[j]); without it the first is "not maintained".
  method R5_round_down(s: seq<int>) returns (t: seq<int>)
    ensures |t| == |s|
    ensures forall k :: 0 <= k < |s| ==> t[k] == s[k] - s[k] % 2
  {
    t := s;
    for j := 0 to |s|
      invariant |t| == |s|
      invariant forall k :: 0 <= k < j ==> t[k] == s[k] - s[k] % 2
      invariant forall k :: j <= k < |s| ==> t[k] == s[k]        // ◀ R5
    {
      // ? assert t[j] == s[j];
      t := t[j := t[j] - t[j] % 2];
    }
  }

  // R6 · a ghost view as a loop invariant, `invariant Seen(c) == Seen(b)`, changes the GOAL LIST.
  // The loop changes c.pages, and no invariant says what the pages are now (the probe after the
  // loop fails). It does not need to: the ensures is about what a reader sees, so the invariant
  // says that is unchanged, and each pass keeps it. It needs Tidy(c) beside it: SaveNote
  // requires Tidy, and Seen requires one note slot per page.
  method R6_save_some(b: Notebook, which: seq<nat>) returns (c: Notebook)
    requires Tidy(b)
    requires forall m :: 0 <= m < |which| ==> which[m] < |b.pages|
    ensures Tidy(c) && Seen(c) == Seen(b)
  {
    c := b;
    for m := 0 to |which|
      invariant |c.pages| == |b.pages|
      invariant Tidy(c)                                            // ◀ R6
      invariant Seen(c) == Seen(b)                                 // ◀ R6
    {
      c := SaveNote(c, which[m]);
    }
    // ? assert c.pages == b.pages;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the bike to tow. The filter is "a Bike, not locked"; the answer is -1 when
  // there is none, else the one with the least km, the first on a tie. Five invariants: the
  // range of v, the -1 case (R3), v passes the filter, least so far (R1), strictly least before
  // v (R2). The invariant "v passes the filter" is no step here: without it `d[v].km` is not
  // even well-formed.
  method W1_tow(d: seq<Dock>) returns (v: int)
    ensures -1 <= v < |d|
    ensures v == -1 ==> forall k :: 0 <= k < |d| ==> !(d[k].Bike? && !d[k].locked)
    ensures v >= 0 ==> d[v].Bike? && !d[v].locked
    ensures v >= 0 ==> forall k :: 0 <= k < |d| && d[k].Bike? && !d[k].locked ==> d[v].km <= d[k].km
    ensures v >= 0 ==> forall k :: 0 <= k < v && d[k].Bike? && !d[k].locked ==> d[v].km < d[k].km
  {
    v := -1;
    for i := 0 to |d|
      invariant -1 <= v < i                                                                       // ◀ W1
      invariant v == -1 ==> forall k :: 0 <= k < i ==> !(d[k].Bike? && !d[k].locked)            // ◀ W1
      invariant v >= 0 ==> d[v].Bike? && !d[v].locked
      invariant v >= 0 ==> forall k :: 0 <= k < i && d[k].Bike? && !d[k].locked ==> d[v].km <= d[k].km   // ◀ W1
      invariant v >= 0 ==> forall k :: 0 <= k < v && d[k].Bike? && !d[k].locked ==> d[v].km < d[k].km    // ◀ W1
    {
      if d[i].Bike? && !d[i].locked && (v == -1 || d[i].km < d[v].km) {
        v := i;
      }
    }
  }

  // W2 · R5 + R6: save every note. Each pass saves note j. Invariants: Tidy and the view (R6),
  // the number of pages, the saved prefix and the untouched rest (R5). The pages change, and
  // only the view invariant speaks about them.
  method W2_save_all(b: Notebook) returns (c: Notebook)
    requires Tidy(b)
    ensures Tidy(c) && Seen(c) == Seen(b)
    ensures |c.notes| == |b.notes|
    ensures forall k :: 0 <= k < |b.notes| ==>
              c.notes[k] == (if b.notes[k].Note? then b.notes[k].(unsaved := false) else Bare)
  {
    c := b;
    for j := 0 to |b.pages|
      invariant |c.pages| == |b.pages|
      invariant Tidy(c)                                                                          // ◀ W2
      invariant Seen(c) == Seen(b)                                                               // ◀ W2
      invariant forall k :: 0 <= k < j ==> c.notes[k] == (if b.notes[k].Note? then b.notes[k].(unsaved := false) else Bare)   // ◀ W2
      invariant forall k :: j <= k < |b.notes| ==> c.notes[k] == b.notes[k]                     // ◀ W2
    {
      c := SaveNote(c, j);
    }
  }
}

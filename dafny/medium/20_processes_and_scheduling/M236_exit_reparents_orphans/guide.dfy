/* Guide for M236 (Exit reparents orphans to init).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not an
    `assert` is a broken alternative, there to show its error.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M236_exit_reparents_orphans/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M236` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (wiki pages, not processes).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
datatypes with update syntax `d.(f := v)`, ghost predicates).
*/
module M236Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A wiki keeps its pages in an array, and a page's number is its index. A page is Gone, or
  // Live(up, views, retired): `up` is the number of the page its "up" link points to, `views` a
  // counter, `retired` whether the page is marked retired. HOME = 0 is the front page.
  // LinksTo(pg, d): pg is live and its up link points to page d (compiled, so code may call it).
  // Linked(s): every live page other than HOME links up to an in-range live page.
  // NoSelfLink(s): no live page links up to itself.
  // CountRetired(s, n): how many of s[0], ..., s[n-1] are live and retired (ghost: specs only).
  const HOME: int := 0

  datatype Page = Gone | Live(up: int, views: int, retired: bool)

  predicate LinksTo(pg: Page, d: int)
  {
    pg.Live? && pg.up == d
  }

  ghost predicate Linked(s: seq<Page>)
  {
    forall c :: 0 <= c < |s| && c != HOME && s[c].Live? ==> 0 <= s[c].up < |s| && s[s[c].up].Live?
  }

  ghost predicate NoSelfLink(s: seq<Page>)
  {
    forall c :: 0 <= c < |s| && s[c].Live? ==> s[c].up != c
  }

  ghost function CountRetired(s: seq<Page>, n: int): nat
    requires 0 <= n <= |s|
  {
    if n == 0 then 0 else CountRetired(s, n - 1) + (if s[n - 1].Live? && s[n - 1].retired then 1 else 0)
  }

  // ==== Part R ===============================================================================

  // R1 · `modifies a`, `old(a[k])` and a cell update `a[i] := a[i].(f := v)` change the CONTEXT.
  // `modifies a` lets the method write a's cells; `old(a[k])` is cell k when the method started
  // (the index k is read now, the cell then). After the update, cell i has the new field value and
  // its other fields; every other cell is unchanged. `old` is for specs and ghost code only.
  method R1_cell(a: array<Page>, i: int)
    requires 0 <= i < a.Length && a[i].Live?
    modifies a
    ensures a[i].Live? && a[i].retired
  {
    a[i] := a[i].(retired := true);                 // ◀ R1
    // ? assert a[i].up == old(a[i]).up;
    // ? assert forall k :: 0 <= k < a.Length && k != i ==> a[k] == old(a[k]);
    // ? assert a[i] == old(a[i]);
  }

  // R2 · a loop that rewrites the array in place needs two invariants about old(a[k]), and both
  // change the GOAL LIST. A loop that writes a forgets every cell of a at the loop head, so:
  //   the visited cells are what the postcondition says    (the postcondition with i for a.Length)
  //   the cells not yet visited are untouched              (a[k] == old(a[k]) for i <= k)
  // Without the second, the body cannot read old(a[i]) out of a[i].
  method R2_clamp(a: array<Page>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==>
      if old(a[k]).Live? && old(a[k]).views < 0 then a[k] == old(a[k]).(views := 0) else a[k] == old(a[k])
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> if old(a[k]).Live? && old(a[k]).views < 0 then a[k] == old(a[k]).(views := 0) else a[k] == old(a[k])   // ◀ R2
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])                                                                             // ◀ R2
    {
      if a[i].Live? && a[i].views < 0 {
        a[i] := a[i].(views := 0);
      }
    }
  }

  // R3 · one more write AFTER the loop changes the CONTEXT: after the loop the invariants hold at
  // i = a.Length, and the write then changes cell d only. Written BEFORE the loop instead, cell d
  // no longer equals old(a[d]), so "untouched" (which covers every k, d included) is false on
  // entry. The probe line is that broken alternative.
  method R3_last_write(a: array<Page>, d: int)
    requires 0 <= d < a.Length && a[d].Live?
    modifies a
    ensures a[d] == old(a[d]).(retired := true)
    ensures forall k :: 0 <= k < a.Length && k != d ==>
      if old(a[k]).Live? then a[k] == old(a[k]).(retired := false) else a[k] == old(a[k])
  {
    // ? a[d] := a[d].(retired := true);
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> if old(a[k]).Live? then a[k] == old(a[k]).(retired := false) else a[k] == old(a[k])
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])
    {
      if a[i].Live? {
        a[i] := a[i].(retired := false);
      }
    }
    a[d] := a[d].(retired := true);                 // ◀ R3
  }

  // R4 · a predicate of the whole table, P(a[..]), in a `requires` changes the CONTEXT. It is a
  // forall over the sequence a[..], and a[..][k] is a[k], so it gives facts about single cells
  // with no step (here: page d does not link to itself). In an `ensures` it works the other way:
  // P(a[..]) is proved from facts about the cells.
  method R4_table(a: array<Page>, d: int)
    requires 0 <= d < a.Length && a[d].Live?
    requires NoSelfLink(a[..])                      // ◀ R4
    ensures !LinksTo(a[d], d)
  {
    // ? assert a[d].up != d;
  }

  // R5 · a counter invariant c == F(s, i), where F is a recursive ghost function of the first i
  // cells, changes the GOAL LIST. A loop forgets c at the loop head, so the invariant says what c
  // counts so far; at i = a.Length it is the postcondition. The verifier unfolds F(s, i + 1) one
  // step, to F(s, i) plus cell i, with no lemma. F is ghost, so code cannot call it, and a count
  // computed some other way (a set's size) is not connected to F: the probe after the loop is
  // that broken alternative.
  method R5_count(a: array<Page>) returns (c: nat)
    ensures c == CountRetired(a[..], a.Length)
  {
    c := 0;
    for i := 0 to a.Length
      invariant c == CountRetired(a[..], i)         // ◀ R5
    {
      // ? assert CountRetired(a[..], i + 1) == CountRetired(a[..], i) + (if a[i].Live? && a[i].retired then 1 else 0);
      if a[i].Live? && a[i].retired {
        c := c + 1;
      }
    }
    // ? c := |set k | 0 <= k < a.Length && a[k].Live? && a[k].retired|;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: delete page d (not HOME). Every page that linked up to d now links to
  // d's own up page g instead; then d becomes Gone. Read g BEFORE the loop: code cannot use old(),
  // and a local keeps the value. The loop leaves d alone because d does not link to itself (R4).
  // Linked afterwards needs no step: g is a live page in range by Linked at d, and g != d.
  method W1_delete(a: array<Page>, d: int)
    requires 0 <= d < a.Length && d != HOME && a[d].Live?
    requires Linked(a[..]) && NoSelfLink(a[..])
    modifies a
    ensures a[d] == Gone
    ensures forall k :: 0 <= k < a.Length && k != d ==>
      if LinksTo(old(a[k]), d) then a[k] == old(a[k]).(up := old(a[d]).up) else a[k] == old(a[k])
    ensures forall k :: 0 <= k < a.Length ==> !LinksTo(a[k], d)
    ensures Linked(a[..])
  {
    var g := a[d].up;
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> if LinksTo(old(a[k]), d) then a[k] == old(a[k]).(up := g) else a[k] == old(a[k])   // ◀ W1
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])                                                       // ◀ W1
    {
      if LinksTo(a[i], d) {
        a[i] := a[i].(up := g);
      }
    }
    // ? assert Linked(a[..]);
    // ? assert a[d] == old(a[d]);
    a[d] := Gone;                                   // ◀ W1
  }
}

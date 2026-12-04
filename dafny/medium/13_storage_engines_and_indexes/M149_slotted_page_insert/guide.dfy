/* Guide for M149 (Slotted page insert).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M149_slotted_page_insert/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M149` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (seats, not slots).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, sequences and slices,
datatypes).
*/
module M149Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A row of theatre seats: seat i is Taken(guest) or Open. Like the exercise's Live/Dead, every
  // value is built by exactly one constructor, so `!s[i].Taken?` and `s[i].Open?` say the same.
  // A buffer is a plain seq<int> of cells.
  datatype Seat = Taken(guest: int) | Open

  // ==== Part R ===============================================================================

  // R1 · `while i < |s| && s[i].Taken?` with `invariant i <= |s|` changes the GOAL LIST. The guard
  // is read left to right, so s[i] is checked only when i < |s|: inside the body both halves are
  // known. After the loop the verifier knows the guard is false and the invariants, and nothing
  // else about i. Without the bound it does not even know i <= |s| there: a bound that comes
  // from the guard is never inferred.
  method R1_scan(s: seq<Seat>) returns (i: nat)
    ensures i <= |s|
    ensures i < |s| ==> s[i].Open?
  {
    i := 0;
    while i < |s| && s[i].Taken?
      invariant i <= |s|                                   // ◀ R1
    {
      // ? assert s[i].Taken?;
      i := i + 1;
    }
    // ? assert i == |s| || !s[i].Taken?;
  }

  // R2 · `invariant forall k :: 0 <= k < i ==> Q(a[k])` changes the GOAL LIST: it records that
  // every element the search passed failed the test. It holds at i = 0 (nothing passed) and one
  // pass keeps it, because the guard said a[i] failed. It is the only way the code after the loop
  // knows that i is the FIRST hit. It reads a[k] for k < i, so it needs the bound invariant too.
  method R2_first(a: seq<int>, x: int) returns (i: nat)
    ensures i <= |a|
    ensures forall k :: 0 <= k < i ==> a[k] != x
  {
    i := 0;
    while i < |a| && a[i] != x
      invariant i <= |a|
      invariant forall k :: 0 <= k < i ==> a[k] != x       // ◀ R2
    {
      i := i + 1;
    }
  }

  // R3 · `s[j := v]` and `s + [v]` change the CONTEXT, with no step: an update keeps the length,
  // has v at j and every other element unchanged; an append adds one element, v, at the end and
  // keeps s as its prefix. Chosen by an `if … then … else` expression, the verifier knows each
  // case under its condition.
  method R3_place(s: seq<Seat>, j: nat, g: int) returns (t: seq<Seat>)
    requires j <= |s|
  {
    t := if j < |s| then s[j := Taken(g)] else s + [Taken(g)];
    // ? assert |t| == (if j < |s| then |s| else |s| + 1);
    // ? assert t[j] == Taken(g);
    // ? assert forall k :: 0 <= k < |s| && k != j ==> t[k] == s[k];
    // ? assert |t| == |s| + 1;
  }

  // R4 · slice assembly `d[..a] + r + d[b..]` (with a + |r| == b) changes the CONTEXT: it is d
  // with the cells a .. b - 1 replaced by r. The length, the new cells and the untouched cells
  // below a and from b on (the frame) are all known with no step; the replaced cells are not
  // known to equal d's.
  method R4_assemble(d: seq<int>, r: seq<int>, b: nat) returns (t: seq<int>)
    requires |r| <= b <= |d|
  {
    var a := b - |r|;
    t := d[..a] + r + d[b..];
    // ? assert |t| == |d|;
    // ? assert t[a..b] == r;
    // ? assert forall k :: 0 <= k < a ==> t[k] == d[k];
    // ? assert forall k :: b <= k < |d| ==> t[k] == d[k];
    // ? assert t[b..] == d[b..];
    // ? assert forall x, y :: b <= x <= y <= |d| ==> t[x..y] == d[x..y];
    // ? assert forall k :: a <= k < b ==> t[k] == d[k];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the first Open seat, or |s| if every seat is taken. The bound (R1) gives the
  // first ensures and makes the second invariant well-formed; the second invariant (R2) gives the
  // second ensures; the negated guard gives the third.
  method W1_first_open(s: seq<Seat>) returns (i: nat)
    ensures i <= |s|
    ensures forall k :: 0 <= k < i ==> s[k].Taken?
    ensures i < |s| ==> s[i].Open?
  {
    i := 0;
    while i < |s| && s[i].Taken?
      invariant i <= |s|                                   // ◀ W1
      invariant forall k :: 0 <= k < i ==> s[k].Taken?     // ◀ W1
    {
      i := i + 1;
    }
  }
}

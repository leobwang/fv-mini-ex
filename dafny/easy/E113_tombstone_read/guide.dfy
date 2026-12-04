/* Guide for E113 (Read through a memtable).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E113_tombstone_read/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E113` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (an office directory).
Assumed: Dafny basics (functions with `requires`/`ensures`, `if-then-else` expressions,
datatypes, maps and map literals `map[k := v]`).
*/
module E113Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An office directory. dir: map<int, Status> maps a badge number to where that person is:
  // Desk(room) (at their desk in room `room`) or Away (on leave: do not look anywhere else).
  // A badge that is not a key of dir belongs to nobody. Maybe<T> is the guide's own option type:
  // Nothing (no answer) or Just(x) (the answer x).
  datatype Maybe<T> = Nothing | Just(x: T)
  datatype Status = Desk(room: int) | Away

  // ==== Part R ===============================================================================

  // R1 · `m[k]` (a map lookup) changes the GOAL: it adds `k in m` at the place it is written.
  // `k in m` is a test that is always allowed; behind it (`if k in m then m[k] else …`) the
  // lookup is legal. After `m[k := v]` the key k is in the map with value v.
  lemma R1_lookup(m: map<int, int>, k: int) {
    // ? var p := m[k];
    // ? var p := if k in m then m[k] else 0;
    // ? assert k in m[k := 5] && m[k := 5][k] == 5;
  }

  // R2 · `match e { case C(x) => … case _ => … }` (a match expression on a datatype value)
  // changes the GOAL LIST: one branch per case, and every ensures is a goal on every branch. In
  // `case Desk(r)`, e == Desk(r) is known and r names the field. `case _` catches every
  // constructor not listed above it. A field read `s.room` adds the goal s.Desk?.
  function R2_RoomOr(s: Status, d: int): int
    ensures s.Desk? ==> R2_RoomOr(s, d) == s.room
    ensures s.Away? ==> R2_RoomOr(s, d) == d
  {
    match s
    case Desk(r) => r                 // ◀ R2
    case _ => d
  }

  lemma R2_cases(s: Status) {
    // ? var r := s.room;
    // ? var r := if s.Desk? then s.room else 0;
    // ? assert !s.Desk? ==> s.Away?;
    // ? assert Just(7).x == 7 && Just(7) != Nothing;
  }

  // R3 · `if c1 then e1 else if c2 then e2 else e3` (a chain of tests) changes the CONTEXT:
  // e2 is checked knowing !c1, and e3 knowing !c1 && !c2. So the FIRST test that holds decides,
  // and the order of the tests is the priority. Here map a overrides map b.
  function R3_First(a: map<int, int>, b: map<int, int>, k: int): int
    ensures k in a ==> R3_First(a, b, k) == a[k]
    ensures k !in a && k in b ==> R3_First(a, b, k) == b[k]
    ensures k !in a && k !in b ==> R3_First(a, b, k) == 0
  {
    if k in a then a[k] else          // ◀ R3
    if k in b then b[k] else 0
  }

  lemma R3_order() {
    // ? assert R3_First(map[1 := 10], map[1 := 20], 1) == 10;
    // ? assert R3_First(map[1 := 10], map[1 := 20], 1) == 20;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: where is badge b? Just(room) at a desk; Nothing when Away or for an unknown
  // badge. The lookup only behind the test (R1), then one case for Desk (R2).
  function W1_Where(dir: map<int, Status>, b: int): Maybe<int>
    ensures b in dir && dir[b].Desk? ==> W1_Where(dir, b) == Just(dir[b].room)
    ensures b in dir && dir[b].Away? ==> W1_Where(dir, b) == Nothing
    ensures b !in dir ==> W1_Where(dir, b) == Nothing
  {
    if b in dir then
      match dir[b]
      case Desk(r) => Just(r)         // ◀ W1
      case _ => Nothing
    else Nothing
  }
}

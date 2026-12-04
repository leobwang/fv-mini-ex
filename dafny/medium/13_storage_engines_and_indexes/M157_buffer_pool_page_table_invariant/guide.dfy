/* Guide for M157 (Buffer pool: page table and frames stay in sync).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M157_buffer_pool_page_table_invariant/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M157` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lockers and badges, not frames).
Assumed: Dafny basics (datatypes, functions, predicates, lemmas, `requires`/`ensures`, maps and
sequences).
*/
module M157Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A gym's locker room. Locker i is Empty, or Taken(badge, bag): the member with that badge
  // number keeps a bag weighing `bag` in it. The front desk keeps a book, a map from a badge to
  // the locker it was given, so the desk never walks along the lockers to find a member.
  datatype Locker = Empty | Taken(badge: nat, bag: int)
  datatype Room = Room(lockers: seq<Locker>, book: map<nat, nat>)

  // The book points the right way: every booked badge names a locker that holds that badge.
  ghost predicate BookOk(r: Room) {
    forall b :: b in r.book ==>
      r.book[b] < |r.lockers| && r.lockers[r.book[b]].Taken? && r.lockers[r.book[b]].badge == b
  }

  // ==== Part R ===============================================================================

  // R1 · a guard `k in m &&` before a lookup `m[k]` inside a predicate changes the GOAL: the
  // predicate's body is checked once, for every value of its variables, and `m[k]` adds the goal
  // `k in m`. Inside a `forall`, the facts to the left of `==>` and of each `&&` are known while
  // the rest is checked, so the guard goes first. So does `s[i].Taken?` before `s[i].badge`. This
  // conjunct is the book read backwards: a locker that is Taken is the locker the book names for
  // its badge. The probes are the same predicate with a guard missing or in the wrong place.
  ghost predicate R1_PointsBack(r: Room) {
    forall i :: 0 <= i < |r.lockers| && r.lockers[i].Taken? ==>
      r.lockers[i].badge in r.book && r.book[r.lockers[i].badge] == i
  }
  // ? ghost predicate R1_no_key(r: Room) { forall i :: 0 <= i < |r.lockers| && r.lockers[i].Taken? ==> r.book[r.lockers[i].badge] == i }
  // ? ghost predicate R1_key_last(r: Room) { forall i :: 0 <= i < |r.lockers| && r.lockers[i].Taken? ==> r.book[r.lockers[i].badge] == i && r.lockers[i].badge in r.book }
  // ? ghost predicate R1_no_taken(r: Room) { forall i :: 0 <= i < |r.lockers| ==> r.lockers[i].badge in r.book && r.book[r.lockers[i].badge] == i }

  // R2 · an invariant lemma with an empty body, `requires Ok(c) ensures Ok(Step(c))`, changes the
  // GOAL LIST: the verifier unfolds Ok and Step by itself, and when the lemma fails its error has
  // two related locations, the `ensures` and "this proposition could not be proved" at the
  // conjunct of Ok that the step breaks. Here the first conjunct says every Taken locker belongs
  // to a member. Quit frees locker i and strikes its badge from the members. If a SECOND locker
  // holds the same badge, it now belongs to a non-member, and the first conjunct breaks: Ok is
  // true but not inductive. The fix is a supporting conjunct that rules that state out (no badge
  // is in two lockers). Ok is written one conjunct per line, so a line can be commented out.
  datatype Club = Club(lockers: seq<Locker>, members: set<nat>)

  ghost predicate NoTwice(s: seq<Locker>) {
    forall i, j :: 0 <= i < j < |s| && s[i].Taken? && s[j].Taken? ==> s[i].badge != s[j].badge
  }

  ghost predicate R2_Ok(c: Club) {
    && (forall i :: 0 <= i < |c.lockers| && c.lockers[i].Taken? ==> c.lockers[i].badge in c.members)
    && NoTwice(c.lockers)                                  // ◀ R2
  }

  function Quit(c: Club, i: nat): Club
    requires i < |c.lockers| && c.lockers[i].Taken?
  {
    Club(c.lockers[i := Empty], c.members - {c.lockers[i].badge})
  }

  lemma R2_quit_keeps(c: Club, i: nat)
    requires R2_Ok(c) && i < |c.lockers| && c.lockers[i].Taken?
    ensures R2_Ok(Quit(c, i))
  {}

  // R3 · a view through a map, `map k | k in d :: if k in m then m[k] else d[k]`, changes the
  // CONTEXT: d is the backing store, m holds copies that win over it. Two such maps are compared
  // key by key with no step, so a lemma "the view is unchanged" needs no body when each key's
  // value agrees. Dropping the copy of key k leaves the view unchanged only when that copy
  // equals d[k]; writing it back first (d[k := m[k]]) always does. Updating the view at a key
  // keeps its keys only when that key was already one of them.
  method R3_view(d: map<nat, int>, m: map<nat, int>, k: nat, v: int)
  {
    var w := map x | x in d :: if x in m then m[x] else d[x];
    var d2 := d[k := if k in m then m[k] else 0];
    // ? assert w.Keys == d.Keys;
    // ? assert k in m && k in d && m[k] == d[k] ==> w == (map x | x in d :: if x in m - {k} then m[x] else d[x]);
    // ? assert k in m && k in d ==> w == (map x | x in d :: if x in m - {k} then m[x] else d[x]);
    // ? assert k in m && k in d ==> w == (map x | x in d2 :: if x in m - {k} then m[x] else d2[x]);
    // ? assert k in d ==> w[k := v].Keys == d.Keys;
    // ? assert w[k := v].Keys == d.Keys;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the member in locker i moves to the empty locker j, and the desk updates
  // the book. The view Bags, which bag each booked badge has, read through the book, is
  // unchanged. Move rewrites the book at the badge found IN LOCKER i, so the proof needs the book
  // read both ways: forward (BookOk: the locker the book names holds that badge) and backward
  // (W1_Back, R1's shape: a Taken locker is the one the book names). Without the backward
  // conjunct a second locker can hold the same badge with another bag, and be the one the view
  // showed. Without the forward one a booked badge can name the empty locker j. Either way the
  // view ensures fails, and the related locations stop at the ensures: a view is not a conjunct.
  ghost function Bags(r: Room): map<nat, int> {
    map b | b in r.book ::
      if r.book[b] < |r.lockers| && r.lockers[r.book[b]].Taken? then r.lockers[r.book[b]].bag else 0
  }

  ghost predicate W1_Back(r: Room) {
    forall i :: 0 <= i < |r.lockers| && r.lockers[i].Taken? ==>
      r.lockers[i].badge in r.book && r.book[r.lockers[i].badge] == i
  }

  ghost predicate W1_Ok(r: Room) {
    && BookOk(r)                                           // ◀ W1
    && W1_Back(r)                                          // ◀ W1
  }

  function Move(r: Room, i: nat, j: nat): Room
    requires i < |r.lockers| && j < |r.lockers| && r.lockers[i].Taken? && r.lockers[j].Empty?
  {
    Room(r.lockers[i := Empty][j := r.lockers[i]], r.book[r.lockers[i].badge := j])
  }

  lemma W1_move(r: Room, i: nat, j: nat)
    requires W1_Ok(r)
    requires i < |r.lockers| && j < |r.lockers| && r.lockers[i].Taken? && r.lockers[j].Empty?
    ensures W1_Ok(Move(r, i, j))
    ensures Bags(Move(r, i, j)) == Bags(r)
  {}
}

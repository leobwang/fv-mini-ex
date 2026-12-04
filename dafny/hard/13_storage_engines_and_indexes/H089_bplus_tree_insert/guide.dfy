/* Guide for H089 (B+-tree insert with splits (fan-out 3)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/13_storage_engines_and_indexes/H089_bplus_tree_insert/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H089` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (library shelves, not leaves
and inner nodes).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, maps `m[k]`, `k in m`,
`m[k := v]`, `a + b`) and M154's entries (a `match` function on a recursive datatype, a lemma
call on a child at its own range, a lemma that rules a key out of a child).
*/
module H089Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A library's shelf index. Book(call, copies): one call number and how many copies the library
  // holds. Bay(lower, cut, upper): call numbers below cut are on the lower side, from cut on the
  // upper side. Within(t, lo, hi): every call number in t lies in [lo, hi), and each cut lies
  // strictly inside its own range.
  datatype Shelf = Book(call: int, copies: int) | Bay(lower: Shelf, cut: int, upper: Shelf)

  ghost predicate Within(t: Shelf, lo: int, hi: int) {
    match t
    case Book(c, _) => lo <= c < hi
    case Bay(l, cut, u) => lo < cut < hi && Within(l, lo, cut) && Within(u, cut, hi)
  }

  // Holdings(t): what the shelf holds, as a map from call number to copies.
  ghost function Holdings(t: Shelf): map<int, int> {
    match t
    case Book(c, n) => map[c := n]
    case Bay(l, _, u) => Holdings(l) + Holdings(u)
  }

  // Depth(t): the number of bays above the books, along the lower side. Level(t): every bay's
  // two sides have the same Depth.
  ghost function Depth(t: Shelf): nat {
    match t
    case Book(_, _) => 0
    case Bay(l, _, _) => Depth(l) + 1
  }

  ghost predicate Level(t: Shelf) {
    match t
    case Book(_, _) => true
    case Bay(l, _, u) => Level(l) && Level(u) && Depth(u) == Depth(l)
  }

  lemma CallsWithin(t: Shelf, lo: int, hi: int)
    requires Within(t, lo, hi)
    ensures forall c :: c in Holdings(t) ==> lo <= c < hi
  {
  }

  // Placed: what shelving a book returns. Stays(s): it fit, s is the new shelf.
  // Overflows(front, mark, back): two shelves, and the call number that divides them.
  // Held(p): the map a result stands for.
  datatype Placed = Stays(s: Shelf) | Overflows(front: Shelf, mark: int, back: Shelf)

  ghost function Held(p: Placed): map<int, int> {
    match p
    case Stays(s) => Holdings(s)
    case Overflows(f, _, b) => Holdings(f) + Holdings(b)
  }

  // Into(p, cut, u): the result for a bay whose LOWER side was shelved into, with upper side u.
  // Attach(x, cut, p): the same for a bay whose UPPER side was shelved into, with lower side x.
  // An overflow is not absorbed: it travels up, with the bay attached to the piece next to it.
  function Into(p: Placed, cut: int, u: Shelf): Placed {
    match p
    case Stays(s) => Stays(Bay(s, cut, u))
    case Overflows(f, m, b) => Overflows(f, m, Bay(b, cut, u))
  }

  function Attach(x: Shelf, cut: int, p: Placed): Placed {
    match p
    case Stays(s) => Stays(Bay(x, cut, s))
    case Overflows(f, m, b) => Overflows(Bay(x, cut, f), m, b)
  }

  // Shelve(t, k, n): put n copies of call number k on t. A Book with another call number
  // overflows into two Books; the mark is the back Book's call number. A Bay passes the book to
  // one side and wraps what comes back.
  function Shelve(t: Shelf, k: int, n: int): Placed {
    match t
    case Book(c, m) =>
      if k == c then Stays(Book(c, n))
      else if k < c then Overflows(Book(k, n), c, Book(c, m))
      else Overflows(Book(c, m), k, Book(k, n))
    case Bay(l, cut, u) =>
      if k < cut then Into(Shelve(l, k, n), cut, u) else Attach(l, cut, Shelve(u, k, n))
  }

  // ==== Part R ===============================================================================

  // R1 · an update of a union, `(a + b)[k := v]`, changes the GOAL: written as an update of one
  // side. On the right side it is always `a + b[k := v]` (the right map wins anyway). On the
  // left side it is `a[k := v] + b` only when `k !in b`: otherwise b's old value at k would
  // still win. Both are lemmas with empty bodies; the work is calling them at the right maps.
  lemma R1_lower(a: map<int, int>, b: map<int, int>, k: int, v: int)
    requires k !in b                                    // ◀ R1
    ensures (a + b)[k := v] == a[k := v] + b
  {
    // ? assert (a + b)[k := v] == a + b[k := v];
  }

  lemma R1_upper(a: map<int, int>, b: map<int, int>, k: int, v: int)
    ensures (a + b)[k := v] == a + b[k := v]
  {
  }

  // R2 · a regrouping lemma called at chosen maps changes the CONTEXT: its equation at exactly
  // those maps. After a split, a result is grouped differently from the map you compare it
  // with: `(a + l) + r` against `a + b[k := v]`, where l + r is b updated. The verifier does
  // not regroup by itself, but proves the regrouped equation when asked.
  lemma R2_regroup(a: map<int, int>, b: map<int, int>, c: map<int, int>)
    ensures (a + b) + c == a + (b + c)
  {
  }

  lemma R2_use(a: map<int, int>, b: map<int, int>, l: map<int, int>, r: map<int, int>, k: int, v: int)
    requires l + r == b[k := v]
    ensures (a + l) + r == (a + b)[k := v]
  {
    // ? assert (a + l) + r == a + (l + r);
    R2_regroup(a, l, r);                                // ◀ R2
  }

  // R3 · `match F(x) { case A(..) => … case B(f, m, b) => … }` in a lemma changes the GOAL LIST:
  // one goal per constructor of the result. In the B case the verifier knows F(x) == B(f, m, b),
  // so functions that `match` on that result unfold, and the fields are names you can pass to a
  // lemma: here the R2 regrouping, which only the Overflows case needs. Before the `match` the
  // verifier does not know which constructor F(x) is.
  lemma R3_into(t: Shelf, cut: int, u: Shelf, k: int, n: int)
    requires k !in Holdings(u)
    requires Held(Shelve(t, k, n)) == Holdings(t)[k := n]
    ensures Held(Into(Shelve(t, k, n), cut, u)) == (Holdings(t) + Holdings(u))[k := n]
  {
    // ? assert Shelve(t, k, n).Overflows?;
    match Shelve(t, k, n)
    case Stays(_) =>
    case Overflows(f, m, b) =>
      // ? assert Shelve(t, k, n) == Overflows(f, m, b);
      R2_regroup(Holdings(f), Holdings(b), Holdings(u));  // ◀ R3
  }

  // R4 · a result predicate with a height parameter changes the CONTEXT of everything that
  // builds on a result: PlacedOk(p, h) says each piece of p is level and has Depth h. A parent
  // that puts two pieces side by side needs BOTH depths; leave one out and the parent is not
  // known to be level.
  ghost predicate PlacedOk(p: Placed, h: nat) {
    match p
    case Stays(s) => Level(s) && Depth(s) == h
    case Overflows(f, _, b) =>
      Level(f) && Level(b) && Depth(f) == h
      && Depth(b) == h                                  // ◀ R4
  }

  function Whole(p: Placed): Shelf {
    match p
    case Stays(s) => s
    case Overflows(f, m, b) => Bay(f, m, b)
  }

  lemma R4_whole(p: Placed, h: nat)
    requires PlacedOk(p, h)
    ensures Level(Whole(p)) && Depth(Whole(p)) <= h + 1
  {
    // ? assert Depth(Whole(p)) == h + 1;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Shelve updates the holdings at k. `{:induction false}` turns off
  // automatic induction, so every step shows; the induction hypothesis is a call on the side
  // shelved into, at that side's range (M154's R3). A Book needs no step. A bay shelved on its
  // LOWER side: k must be ruled out of the upper side (CallsWithin, as in M154), because the
  // update crosses `+ Holdings(u)` from the left (R1). A bay shelved on its UPPER side needs no
  // such fact: the update is on the right of the union. On both sides an overflow that comes
  // back is grouped differently from the bay's map: R3 names its pieces, R2 regroups them.
  lemma {:induction false} W1_shelve(t: Shelf, k: int, n: int, lo: int, hi: int)
    requires Within(t, lo, hi) && lo <= k < hi
    ensures Held(Shelve(t, k, n)) == Holdings(t)[k := n]
  {
    match t
    case Book(_, _) =>
    case Bay(l, cut, u) =>
      if k < cut {
        W1_shelve(l, k, n, lo, cut);                      // ◀ W1
        CallsWithin(u, cut, hi);                          // ◀ W1
        match Shelve(l, k, n)
        case Stays(_) =>
        case Overflows(f, _, b) =>
          R2_regroup(Holdings(f), Holdings(b), Holdings(u));  // ◀ W1
      } else {
        W1_shelve(u, k, n, cut, hi);                      // ◀ W1
        match Shelve(u, k, n)
        case Stays(_) =>
        case Overflows(f, _, b) =>
          R2_regroup(Holdings(l), Holdings(f), Holdings(b));  // ◀ W1
      }
  }
}

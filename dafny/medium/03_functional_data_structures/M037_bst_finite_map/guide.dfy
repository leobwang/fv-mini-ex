/* Guide for M037 (BST as a finite map).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M037_bst_finite_map/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M037` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no trees, no search order, no
Option).
Assumed: Dafny basics (datatypes, `match`, recursive functions, lemmas, `requires`/`ensures`,
sets, and a lemma call adding the lemma's `ensures` at its arguments).
*/
module M037Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A score list: Entry(name, score, rest) gives `name` the score `score`, in front of the
  // entries of `rest`. A name may occur twice; the FRONT entry counts.
  datatype Assoc = Nil | Entry(name: int, score: int, rest: Assoc)

  // The answer of a search: no entry, or the score found.
  datatype Res = Miss | Hit(score: int)

  // Names(a) = the set of names in a. A set-valued abstraction.
  ghost function Names(a: Assoc): set<int>
  {
    match a
    case Nil => {}
    case Entry(n, _, r) => {n} + Names(r)
  }

  // Table(a) = the scores as a map from name to score. A map-valued abstraction: the front entry
  // is applied last (`[n := s]`), so it wins over an entry for the same name further back.
  ghost function Table(a: Assoc): map<int, int>
  {
    match a
    case Nil => map[]
    case Entry(n, s, r) => Table(r)[n := s]
  }

  // Below(a, b): every name in a is smaller than b. An invariant stated with Names, not Table.
  ghost predicate Below(a: Assoc, b: int)
  {
    forall x :: x in Names(a) ==> x < b
  }

  // Find(a, n): the score of n, searching from the front. Its ensures is the map view.
  function Find(a: Assoc, n: int): Res
    ensures Find(a, n) == if n in Table(a) then Hit(Table(a)[n]) else Miss
  {
    match a
    case Nil => Miss
    case Entry(m, s, r) => if m == n then Hit(s) else Find(r, n)
  }

  // Set(a, n, s): give n the score s, in place if n occurs, else at the end.
  function Set(a: Assoc, n: int, s: int): Assoc
    ensures Table(Set(a, n, s)) == Table(a)[n := s]
  {
    match a
    case Nil => Entry(n, s, Nil)
    case Entry(m, t, r) => if m == n then Entry(n, s, r) else Entry(m, t, Set(r, n, s))
  }

  // ==== Part R ===============================================================================

  // R1 · map union `a + b` and update `m[k := v]` change the CONTEXT. `k in a + b` exactly when k
  // is a key of a or of b; on a key of BOTH, `a + b` takes b's value: the RIGHT map wins. So
  // reading a's value through `a + b` needs `k !in b`. `m[k := v]` has every key of m plus k,
  // with value v at k and m's value elsewhere.
  lemma R1_union(a: map<int, int>, b: map<int, int>, k: int)
    requires k in a
    requires k !in b              // ◀ R1
    ensures (a + b)[k] == a[k]
  {
    // ? assert (map[1 := 10] + map[1 := 20])[1] == 20;
    // ? assert k in a + b;
    // ? assert (a + b).Keys == a.Keys + b.Keys;
    // ? assert a[k := 0].Keys == a.Keys + {k};
  }

  // R2 · a lemma call inside a function body, `L(x); e`, changes the CONTEXT: L's ensures at x is
  // known while e and the function's own ensures are checked. The lemma here links the two
  // abstractions: the keys of Table(a) are Names(a). Its body is empty because Dafny proves it by
  // an induction of its own (automatic induction); the probe below is the same lemma with that
  // turned off. Without the call, the function knows Table(a).Keys and Names(a) only as two
  // unrelated sets.
  lemma TableKeys(a: Assoc)
    ensures Table(a).Keys == Names(a)
  {
  }

  // ? lemma {:induction false} R2_manual(a: Assoc) ensures Table(a).Keys == Names(a) { }

  function R2_push(a: Assoc, n: int, s: int): Assoc
    ensures Table(R2_push(a, n, s)).Keys == Names(a) + {n}
  {
    TableKeys(a);                 // ◀ R2
    Entry(n, s, a)
  }

  // R3 · an equation between two maps is a GOAL the verifier proves key by key (same keys, same
  // value at each key), with no step of yours, whenever it is true. When it fails, look for the
  // key where the two sides differ. Updating the right map of a union is always the same as
  // updating the union (first probe). Updating the LEFT map is the same only when the right map
  // does not have the key: otherwise the right map's value would win in `a[k := v] + b`.
  lemma R3_update_left(a: map<int, int>, b: map<int, int>, k: int, v: int)
    requires k !in b              // ◀ R3
    ensures (a + b)[k := v] == a[k := v] + b
  {
    // ? assert (a + b)[k := v] == a + b[k := v];
    // ? assert a[k := v][k := 0] == a[k := 0];
    // ? assert a[k := v][0 := 1] == a[0 := 1][k := v];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: search two lists whose names are disjoint, seen as ONE map Table(a) + Table(b).
  // A hit in b is the answer by itself (the right map wins). A hit in a is the answer only when n
  // is not a key of Table(b): the names are disjoint, and the link lemma at a and at b moves that
  // from Names to Table.
  function W1_find_both(a: Assoc, b: Assoc, n: int): Res
    requires Names(a) !! Names(b)
    ensures W1_find_both(a, b, n) == if n in Table(a) + Table(b) then Hit((Table(a) + Table(b))[n]) else Miss
  {
    // ? assert n in Table(a) ==> n !in Table(b);
    TableKeys(a);                 // ◀ W1
    TableKeys(b);                 // ◀ W1
    match Find(a, n)
    case Hit(s) => Hit(s)
    case Miss => Find(b, n)
  }

  // W2 · R2 twice: carry an invariant stated with Names across an operation whose ensures speaks
  // only about Table. Set's ensures gives Table(a') from Table(a); the link lemma at a' and at a
  // turns that into Names(a') from Names(a). Naming the new value with `var` lets the lemma call
  // and the result share one term.
  function W2_set_below(a: Assoc, n: int, s: int, b: int): Assoc
    requires Below(a, b) && n < b
    ensures Below(W2_set_below(a, n, s, b), b)
    ensures Table(W2_set_below(a, n, s, b)) == Table(a)[n := s]
  {
    var a' := Set(a, n, s);
    TableKeys(a');                // ◀ W2
    TableKeys(a);                 // ◀ W2
    a'
  }
}

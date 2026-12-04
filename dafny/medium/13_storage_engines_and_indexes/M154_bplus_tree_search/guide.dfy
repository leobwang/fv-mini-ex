/* Guide for M154 (B+-tree search (fan-out 3) refines a sorted map).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M154_bplus_tree_search/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M154` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a warehouse rack, not a tree
of leaves and inner nodes).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes with discriminators,
maps `m[k]` and `k in m`).
*/
module M154Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A warehouse index with two-way aisles. Bin(tag, qty) is one storage bin: qty items under the
  // label tag. Aisle(left, cut, right) is a fork: labels below cut are down the left side, labels
  // from cut on down the right side. Lookup is the result of asking for one label.
  datatype Rack = Bin(tag: int, qty: int) | Aisle(left: Rack, cut: int, right: Rack)
  datatype Lookup = Found(qty: int) | Missing

  // Within(t, lo, hi): every label in t lies in [lo, hi), and every fork's cut lies strictly
  // inside its own range, with the left side below the cut and the right side from it on.
  ghost predicate Within(t: Rack, lo: int, hi: int) {
    match t
    case Bin(tag, _) => lo <= tag < hi
    case Aisle(l, cut, r) => lo < cut < hi && Within(l, lo, cut) && Within(r, cut, hi)
  }

  // Stock(t): what the rack holds, as a map from label to quantity.
  ghost function Stock(t: Rack): map<int, int> {
    match t
    case Bin(tag, qty) => map[tag := qty]
    case Aisle(l, _, r) => Stock(l) + Stock(r)
  }

  // Find(t, k): walk down the forks, one side at each, and read the bin you reach.
  function Find(t: Rack, k: int): Lookup {
    match t
    case Bin(tag, qty) => if k == tag then Found(qty) else Missing
    case Aisle(l, cut, r) => if k < cut then Find(l, k) else Find(r, k)
  }

  // First(t): the label of the leftmost bin, reached by always taking the left side.
  function First(t: Rack): int {
    match t
    case Bin(tag, _) => tag
    case Aisle(l, _, _) => First(l)
  }

  // ==== Part R ===============================================================================

  // R1 · a `match` function on a recursive datatype changes the CONTEXT: wherever the constructor
  // of t is known, Find(t, k) unfolds one level to that case's branch, with the fields named, and
  // the `if` then picks a side only when the comparison is known. On literal values it computes
  // all the way down. The recursive call on a field (l, r) needs no `decreases`: a field is
  // smaller than the value it came from.
  lemma R1_descend(t: Rack, k: int)
    requires t.Aisle?
    requires k < t.cut                                  // ◀ R1
    ensures Find(t, k) == Find(t.left, k)
  {
    // ? assert Find(Aisle(Bin(2, 7), 5, Bin(8, 1)), 8) == Found(1);
    // ? assert Find(t, k) == Find(t.right, k);
  }

  // R2 · map union `a + b` and the map display `map[x := v]` change the CONTEXT, with no step:
  // a + b holds the keys of both, and on a key in b it has b's value (the right map wins). A key
  // that is not in b has a's value, but only once `k !in b` is known.
  lemma R2_union(a: map<int, int>, b: map<int, int>, k: int, v: int)
    requires k !in b                                    // ◀ R2
    ensures k in a ==> (a + b)[k] == a[k]
  {
    // ? assert k in a + b <==> k in a || k in b;
    // ? assert map[k := v][k] == v && k + 1 !in map[k := v];
  }

  // R3 · `{:induction false}` and a recursive lemma call change the CONTEXT. The attribute turns
  // off Dafny's automatic induction, so the lemma is known at a smaller rack only where you call
  // it: `R3_labels(l, lo, cut);` is the induction hypothesis for the left side. The call must
  // prove the lemma's `requires` at ITS arguments, so it takes the side's own range: [lo, cut)
  // on the left, [cut, hi) on the right. (Without the attribute this lemma verifies with an
  // empty body: Dafny makes those two calls by itself, as for R3_auto below.)
  lemma {:induction false} R3_labels(t: Rack, lo: int, hi: int)
    requires Within(t, lo, hi)
    ensures forall k :: k in Stock(t) ==> lo <= k < hi
  {
    match t
    case Bin(_, _) =>
    case Aisle(l, cut, r) =>
      R3_labels(l, lo, cut);                            // ◀ R3
      R3_labels(r, cut, hi);                            // ◀ R3
      // ? R3_labels(l, lo, hi);
  }

  lemma R3_auto(t: Rack, lo: int, hi: int)
    requires Within(t, lo, hi)
    ensures forall k :: k in Stock(t) ==> lo <= k < hi
  {
  }

  // R4 · a lemma call about the OTHER side changes the CONTEXT: it rules a key out. A search that
  // goes left never looks right, so to show the key is not on the right, call the R3 lemma for
  // the right side: every label there is >= cut, and k < cut. Then R2 gives the left's value.
  lemma R4_other(t: Rack, k: int, lo: int, hi: int)
    requires Within(t, lo, hi) && t.Aisle? && k < t.cut
    ensures k in Stock(t) <==> k in Stock(t.left)
    ensures k in Stock(t) ==> Stock(t)[k] == Stock(t.left)[k]
  {
    // ? assert k !in Stock(t.right);
    R3_labels(t.right, t.cut, hi);                      // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: the first label is the smallest one in stock. One case per
  // constructor; the Bin case needs no step (R1, R2). On a fork First goes down the left side
  // only. The induction hypothesis for the left side, at its own range (R3), puts First(l) in
  // Stock(l) and below every left label. R3_labels on the left side puts First(l) below cut, and
  // R3_labels on the side First skips (R4) puts every right label at cut or above.
  lemma {:induction false} W1_first(t: Rack, lo: int, hi: int)
    requires Within(t, lo, hi)
    ensures First(t) in Stock(t)
    ensures forall k :: k in Stock(t) ==> First(t) <= k
  {
    match t
    case Bin(_, _) =>
    case Aisle(l, cut, r) =>
      W1_first(l, lo, cut);                             // ◀ W1
      R3_labels(l, lo, cut);                            // ◀ W1
      R3_labels(r, cut, hi);                            // ◀ W1
  }
}

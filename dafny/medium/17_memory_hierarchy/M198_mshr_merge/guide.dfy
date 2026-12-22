/* Guide for M198 (Non-blocking cache MSHRs).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate: commenting it out
    removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M198_mshr_merge/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M198` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a pickup desk with tickets).
Assumed: Dafny basics (methods, functions, lemmas, `requires`/`ensures`, datatypes with update
syntax `d.(f := v)` (E031), maps, sets and sequences, multisets (E053), ghost predicates (E046),
map comprehensions (E041), ghost constructor fields (E061)).
*/
module M198Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Shelf is a subset type: an int in 0..5. Stocked(st) says the map st has every shelf as a key,
  // so st[k] is safe for every k: Shelf.
  type Shelf = k: int | 0 <= k < 6

  ghost predicate Stocked(st: map<Shelf, int>)
  {
    forall k: Shelf :: k in st
  }

  // A pickup desk: wait maps each ticket to the shelf it waits on; given maps each served ticket
  // to the item handed out; the ghost field asked records the shelf each ticket asked for.
  // DeskOk is the desk's safety line: every item given out is st at the shelf its ticket ASKED for.
  datatype Desk = Desk(wait: map<int, Shelf>, given: map<int, int>, ghost asked: map<int, Shelf>)

  ghost predicate DeskOk(st: map<Shelf, int>, d: Desk)
    requires Stocked(st)
  {
    forall t :: t in d.given ==> t in d.asked && d.given[t] == st[d.asked[t]]
  }

  // ==== Part R ===============================================================================

  // R1 · a line that ties a ghost record to the compiled data changes the CONTEXT of every step.
  // Serving ticket t hands out st at the shelf t WAITS on (compiled data), while DeskOk compares
  // with st at the shelf t ASKED for (the ghost record). DeskOk alone says nothing about waiting
  // tickets, so the invariant must also say that, for a waiting ticket, the two shelves are the
  // same. No safety line mentions it; the step lemma (empty body) needs it.
  ghost predicate R1_Inv(st: map<Shelf, int>, d: Desk)
    requires Stocked(st)
  {
    && DeskOk(st, d)
    && (forall t :: t in d.wait ==> t in d.asked && d.asked[t] == d.wait[t])   // ◀ R1
  }

  lemma R1_serve(st: map<Shelf, int>, d: Desk, t: int)
    requires Stocked(st) && R1_Inv(st, d) && t in d.wait
    ensures R1_Inv(st, Desk(d.wait - {t}, d.given[t := st[d.wait[t]]], d.asked))
  {
  }

  // R2 · a ghost constructor field changes the GOAL LIST of compiled code: the field exists only
  // for the verifier. A compiled method may build it and update it, `t.(log := …)`, and specs may
  // read it; compiled code may not read it (a resolution error, before verification). An update
  // that leaves the ghost field out keeps its old value, so an ensures about it fails.
  datatype Tally = Tally(n: int, ghost log: seq<int>)

  method R2_add(t: Tally, x: int) returns (t': Tally)
    ensures t'.n == t.n + x
    ensures t'.log == t.log + [x]
  {
    t' := t.(n := t.n + x);
    t' := t'.(log := t.log + [x]);       // ◀ R2
    // ? t' := t'.(n := |t.log|);
  }

  // R3 · key removal `m - {k}` and update `m[k := v]` change the CONTEXT with no step, keys and
  // size included. A multiset q kept equal to multiset(m.Keys) (one copy per key) stays equal if
  // it gets the same change, one copy: q - multiset{k} for a removal, q + multiset{k} for a NEW
  // key. A NEW key adds one to |m|, and updating an existing key keeps |m|. A multiset counts
  // copies: adding k again when k is already a key gives k two copies, while for a set adding
  // an existing key changes nothing, so a set cannot show a second request.
  lemma R3_keys(m: map<Shelf, seq<int>>, q: multiset<Shelf>, k: Shelf, v: seq<int>)
    requires q == multiset(m.Keys)
  {
    // ? assert multiset((m - {k}).Keys) == q - multiset{k};
    // ? assert k !in m ==> multiset(m[k := v].Keys) == q + multiset{k};
    // ? assert k in m ==> (q + multiset{k})[k] == 2;
    // ? assert k in m ==> m.Keys + {k} == m.Keys;
    // ? assert k !in m ==> |m[k := v]| == |m| + 1;
    // ? assert k in m ==> |m[k := v]| == |m|;
    // ? assert |m - {k}| <= |m|;
    // ? assert |m - {k}| < |m|;
  }

  // R4 · a negated exists predicate in a requires changes the CONTEXT: !Queued(m, x) is known as
  // "for every key j of m, x is not in m[j]", so it gives x !in m[k] for any key k you name.
  ghost predicate Queued(m: map<Shelf, seq<int>>, x: int)
  {
    exists j :: j in m && x in m[j]
  }

  lemma R4_fresh(m: map<Shelf, seq<int>>, k: Shelf, x: int)
    requires k in m
    requires !Queued(m, x)               // ◀ R4
    ensures x !in m[k]
  {
    // ? assert forall j :: j in m ==> x !in m[j];
  }

  // R5 · a map comprehension over a sequence, `map k | k in xs :: e`, and the union `m + m2`
  // change the CONTEXT with no step: every element of xs is a key with value e; in m + m2 the keys
  // of both are keys, and on a key in both the RIGHT map's value wins.
  lemma R5_comp(m: map<int, int>, xs: seq<int>, v: int, j: int)
    requires j in m && j !in xs
  {
    var r := m + map k | k in xs :: v;
    // ? assert forall k :: k in xs ==> k in r && r[k] == v;
    // ? assert j in r && r[j] == m[j];
    // ? assert forall k :: k in r ==> k in m || k in xs;
    // ? assert forall k :: k in m ==> r[k] == m[k];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2, with a freshness requires: a compiled method takes a new ticket t for shelf k.
  // It updates the compiled map and the ghost record. Both steps are needed: without the ghost
  // update the R1 line fails for t; without the freshness requires, t may already be served, and
  // recording a new shelf for it breaks DeskOk.
  method W1_order(st: map<Shelf, int>, d: Desk, t: int, k: Shelf) returns (d': Desk)
    requires Stocked(st) && R1_Inv(st, d)
    requires t !in d.given                                     // ◀ W1
    ensures R1_Inv(st, d')
    ensures t in d'.wait && d'.wait[t] == k
  {
    d' := d.(wait := d.wait[t := k]);
    d' := d'.(asked := d.asked[t := k]);                       // ◀ W1
  }

  // W2 · R3 + R5: serve every ticket waiting on shelf k at once. The served tickets get st[k] by a
  // map comprehension, added to given with `+`, served on the RIGHT so that its values win; the
  // rest keep waiting (a filtered comprehension: the keys of wait whose shelf is not k). The
  // second probe redoes given in the other order, so a ticket already in given keeps its old
  // item. It still verifies: DeskOk and the R1 line force that old item to be st[k] anyway.
  method W2_serve_all(st: map<Shelf, int>, d: Desk, k: Shelf) returns (d': Desk)
    requires Stocked(st) && R1_Inv(st, d)
    ensures R1_Inv(st, d')
    ensures forall t :: t in d.wait && d.wait[t] == k ==> t in d'.given && d'.given[t] == st[k]
  {
    var served := map t | t in d.wait && d.wait[t] == k :: st[k];
    // ? assert forall t :: t in served ==> d.asked[t] == k;
    d' := Desk(map t | t in d.wait && d.wait[t] != k :: d.wait[t], d.given + served, d.asked);
    // ? d' := d'.(given := served + d.given);
  }
}

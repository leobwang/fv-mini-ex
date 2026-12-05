/* Guide for M190 (Order protection across three venues).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M190_reg_nms_three_venue_router/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M190` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (shelves in a stockroom).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if` statements, datatypes and field access
`s.dist`, sequences `s[i]`, `multiset{…}` and set literals `{…}`); the simultaneous assignment
(E014) and the three-compare sorting network (E079), recalled in R1 and R2.
*/
module M190Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A stockroom with shelves. A Shelf stands dist steps from the door and has space free slots.
  // A worker who shelves boxes walks to the NEAREST shelf first (smallest dist), and moves on to
  // a farther shelf only once the nearer one is full.
  datatype Shelf = Shelf(dist: int, space: nat)

  // ==== Part R ===============================================================================

  // R1 · the simultaneous assignment `x, y := y, x` changes the CONTEXT: both right-hand sides
  // are read before either variable changes, so it swaps. (`x := y; y := x;` does not: both end
  // up as the old y.) Inside `if hi < lo { … }` the guard is known, so after the swap lo < hi.
  // After the `if`, only what holds on BOTH paths is known: lo <= hi, but no longer which input
  // lo came from.
  method R1_swap(x: int, y: int) returns (lo: int, hi: int)
    ensures lo <= hi
    ensures multiset{lo, hi} == multiset{x, y}
  {
    lo, hi := x, y;
    if hi < lo {
      lo, hi := hi, lo;          // ◀ R1
      // ? assert lo < hi;
    }
    // ? assert lo == x;
  }

  // R2 · three compare-swaps sort three values (a sorting network) and change the CONTEXT one
  // pair at a time. Compare (a, b), then (b, c): the largest value is now in c. One more compare
  // of (a, b) orders the two smaller ones. Each `if` splits the paths, so the verifier checks
  // every order of the three inputs by itself: no step beyond the code.
  method R2_sort3(x: int, y: int, z: int) returns (a: int, b: int, c: int)
    ensures a <= b <= c
    ensures multiset{a, b, c} == multiset{x, y, z}
  {
    a, b, c := x, y, z;
    if b < a { a, b := b, a; }
    if c < b { b, c := c, b; }
    // ? assert a <= c && b <= c;
    // ? assert a <= b;
    if b < a { a, b := b, a; }   // ◀ R2
  }

  // R3 · a sequence update `t[i := x]` changes the CONTEXT: t[i := x] has t's length, x at i,
  // and every other element unchanged. After updates at i and then j, y is at j always (the
  // later update wins), and x is at i whenever i != j. If i == j, x is overwritten by y, so it
  // survives only when x == y. Between the two updates t[i] == x is known with no requires;
  // after the second, the verifier needs i != j to keep it.
  method R3_update(i: nat, j: nat, x: nat, y: nat) returns (t: seq<nat>)
    requires i < 3 && j < 3
    requires i != j              // ◀ R3
    ensures |t| == 3
    ensures t[j] == y
    ensures t[i] == x
  {
    t := [0, 0, 0][i := x];
    // ? assert t[i] == x;
    t := t[j := y];
  }

  // R4 · a take `t := if rest < cap then rest else cap;` followed by `rest := rest - t;` changes
  // the CONTEXT: t is the smaller of the two, so rest - t is still a nat, and after the
  // subtraction rest is what is still to place. A second take from what is left is then nonzero
  // only if the first one took its whole capacity. Without the subtraction the second take sees
  // the full amount again.
  method R4_pour(k: nat, cap1: nat, cap2: nat) returns (t1: nat, t2: nat, rest: nat)
    ensures t1 + t2 + rest == k
    ensures t1 <= cap1 && t2 <= cap2
    ensures t2 > 0 ==> t1 == cap1
  {
    rest := k;
    t1 := if rest < cap1 then rest else cap1;
    // ? assert t1 == cap1;
    rest := rest - t1;           // ◀ R4
    t2 := if rest < cap2 then rest else cap2;
    rest := rest - t2;
    // ? assert rest > 0 ==> t1 == cap1 && t2 == cap2;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on INDEX variables: rank three shelves from nearest to farthest. p, q, r start
  // as 0, 1, 2 and each compare-swap exchanges two of them, keyed by s[_].dist. A swap only
  // exchanges two names, so p, q, r stay 0, 1, 2 in some order: distinct, and valid indices.
  method W1_rank(s: seq<Shelf>) returns (p: nat, q: nat, r: nat)
    requires |s| == 3
    ensures {p, q, r} == {0, 1, 2}
    ensures p < 3 && q < 3 && r < 3
    ensures s[p].dist <= s[q].dist <= s[r].dist
  {
    p, q, r := 0, 1, 2;
    if s[q].dist < s[p].dist { p, q := q, p; }
    if s[r].dist < s[q].dist { q, r := r, q; }
    if s[q].dist < s[p].dist { p, q := q, p; }   // ◀ W1
    // ? assert p != q && q != r && p != r;
  }

  // W2 · R3 + R4: shelve k boxes on two shelves, shelf i first. Each shelf's boxes are written
  // at that shelf's own index (R3), and the second take sees only what the first left (R4). So
  // shelf j gets boxes only once shelf i is full. A forall over the two indices needs no step.
  method W2_shelve(s: seq<Shelf>, i: nat, j: nat, k: nat) returns (b: seq<nat>, rest: nat)
    requires |s| == 2 && i < 2 && j < 2
    requires i != j              // ◀ W2
    ensures |b| == 2
    ensures b[i] + b[j] + rest == k
    ensures b[j] > 0 ==> b[i] == s[i].space
  {
    rest := k;
    var ti := if rest < s[i].space then rest else s[i].space;
    rest := rest - ti;
    var tj := if rest < s[j].space then rest else s[j].space;
    rest := rest - tj;
    b := [0, 0][i := ti][j := tj];
    // ? assert forall n :: 0 <= n < 2 ==> b[n] <= s[n].space;
  }
}

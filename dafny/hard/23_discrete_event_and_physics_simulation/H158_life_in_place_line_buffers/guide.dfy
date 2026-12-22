/* Guide for H158 (In-place Life with two line buffers equals the double-buffered step).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/23_discrete_event_and_physics_simulation/H158_life_in_place_line_buffers/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H158` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lists and tables of numbers; no
cells that live or die, no counting of neighbours).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays, `old`,
ghost functions) and two-dimensional arrays with nested loops (M278).
*/
module H158Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Val(t, k) = the number at index k of t, and 0 at every index outside t. It is total: it may be
  // asked about any k. It is ghost, so only specs, invariants and asserts may use it.
  ghost function Val(t: array<int>, k: int): int
    reads t
  {
    if 0 <= k < t.Length then t[k] else 0
  }

  // Price(x, y, z): any formula that is long to unfold. `opaque` hides it: outside a
  // `reveal Price();` the verifier knows the name and the arguments, not the formula.
  ghost opaque function Price(x: int, y: int, z: int): int
  {
    3 * x + 5 * y + 7 * z
  }

  // ==== Part R ===============================================================================

  // R1 · `modifies b` on a LOOP changes the CONTEXT. A loop that writes an array may, as far as the
  // verifier knows, write every array the method may write, so at the loop head it forgets them
  // all. The clause says which one the loop writes; everything else keeps its contents.
  method R1_frame(a: array<int>, b: array<int>)
    requires a != b && a.Length > 0
    modifies a, b
    ensures a[0] == old(a[0])
  {
    for k := 0 to b.Length
      modifies b                                              // ◀ R1
    {
      b[k] := 0;
    }
    // ? assert forall k :: 0 <= k < b.Length ==> b[k] == 0;
  }

  // R2 · updating an array in place changes the GOAL LIST: in the middle of the pass the array
  // holds two versions, new numbers before j and old ones from j on, and the loop needs an
  // invariant for each part. `old(a[k])` is the number that a held at k when the METHOD started.
  method R2_two_versions(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * old(a[k])
  {
    for j := 0 to a.Length
      invariant forall k :: 0 <= k < j ==> a[k] == 2 * old(a[k])         // ◀ R2
      invariant forall k :: j <= k < a.Length ==> a[k] == old(a[k])      // ◀ R2
    {
      a[j] := 2 * a[j];
      // ? assert a[j] == old(a[j]);
    }
  }

  // R3 · a scratch variable for what the pass overwrites changes the CONTEXT. The new number at j
  // needs the OLD number at j - 1, which the pass has just overwritten. So save each number before
  // the write, and say in an invariant which old number the variable holds.
  method R3_save(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + old(Val(a, k - 1))
  {
    var left := 0;
    for j := 0 to a.Length
      invariant left == old(Val(a, j - 1))                               // ◀ R3
      invariant forall k :: 0 <= k < j ==> a[k] == old(a[k]) + old(Val(a, k - 1))
      invariant forall k :: j <= k < a.Length ==> a[k] == old(a[k])
    {
      // ? assert Val(a, j - 1) == old(Val(a, j - 1));
      var x := a[j];
      a[j] := x + left;
      left := x;                                                         // ◀ R3
    }
  }

  // R4 · a guarded read at a border changes the CONTEXT of the read. Code may read t[j - 1] only
  // where 0 < j is known. Where the guard is false, nothing is added, and that is right: the total
  // ghost function Val is 0 there, which the verifier sees by unfolding it.
  method R4_border(t: array<int>, j: int) returns (n: int)
    requires 0 <= j < t.Length
    ensures n == Val(t, j - 1) + Val(t, j + 1)
  {
    n := 0;
    if 0 < j { n := n + t[j - 1]; }                                      // ◀ R4
    if j + 1 < t.Length { n := n + t[j + 1]; }                           // ◀ R4
    // ? n := t[j - 1];
  }

  // R5 · `reveal Price();` changes the CONTEXT: from here on the formula of the opaque function is
  // known. The method that computes the formula needs it.
  method R5_reveal(x: int, y: int, z: int) returns (p: int)
    ensures p == Price(x, y, z)
  {
    p := 3 * x + 5 * y + 7 * z;
    // ? assert p == Price(x, y, z);
    reveal Price();                                                      // ◀ R5
  }

  // A method that only passes the value on does not: equal arguments give equal values. Keeping
  // the formula closed there saves the verifier the work of unfolding it.
  method R5_closed(x: int, y: int) returns (p: int, q: int)
    ensures p == Price(x, y, x) && q == p
  {
    p := R5_reveal(x, y, x);
    q := R5_reveal(x, y, x);
  }

  // R6 · a `ghost` parameter changes the CONTEXT of a helper method. Inside a helper, old(e) means
  // e when the HELPER was called. The value from the start of the caller has to be passed in. A
  // ghost parameter costs nothing at run time: compiled code may not read it.
  method R6_helper(c: array<int>, k: int, ghost start: int)
    requires c.Length > 0
    requires c[0] == start + k                                           // ◀ R6
    modifies c
    ensures c[0] == start + k + 1
  {
    // ? assert old(c[0]) == start;
    c[0] := c[0] + 1;
  }

  method R6_caller(c: array<int>, n: nat)
    requires c.Length > 0
    modifies c
    ensures c[0] == old(c[0]) + n
  {
    ghost var start := c[0];
    for k := 0 to n
      invariant c[0] == start + k
    {
      R6_helper(c, k, start);                                            // ◀ R6
    }
  }

  // R7 · a named predicate as an invariant changes the GOAL LIST once per use. It says "how far the
  // pass has got" in one place, and the loop invariant and the contracts of helper methods share it.
  // It reads the array, so it needs `reads`. If its body says too little, the goals that need the
  // missing part fail wherever the predicate is used.
  ghost predicate Zeroed(a: array<int>, j: int)
    reads a
  {
    && 0 <= j <= a.Length
    && (forall k :: 0 <= k < j ==> a[k] == 0)                            // ◀ R7
  }

  method R7_zero_next(a: array<int>, j: int)
    requires Zeroed(a, j) && j < a.Length
    modifies a
    ensures Zeroed(a, j + 1)
  {
    a[j] := 0;
  }

  method R7_zero_all(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == 0
  {
    for j := 0 to a.Length
      invariant Zeroed(a, j)                                             // ◀ R7
    {
      R7_zero_next(a, j);
    }
  }

  // R8 · `x, y := y, x;` on array variables changes the CONTEXT. An array variable holds a
  // reference: it says which array, not what is in it. Both right-hand sides are read first, so the
  // two names trade places and no number moves. The invariant {x, y} == {p, q} says "x and y are p
  // and q, in one order or the other"; with p != q it also gives x != y.
  method R8_trade(p: array<int>, q: array<int>, n: nat) returns (x: array<int>)
    requires p != q
    ensures x in {p, q}
  {
    x := p;
    var y := q;
    for k := 0 to n
      invariant {x, y} == {p, q}                                         // ◀ R8
    {
      // ? assert x == p;
      // ? assert x != y;
      x, y := y, x;
    }
  }

  // R9 · an if-expression as a CONDITION changes the GOAL: it says "or" by cases. "Earlier on the
  // clock" means: an earlier hour, or the same hour and an earlier minute. As a condition: if the
  // hours are equal, compare the minutes, else compare the hours. It stands where any bool stands:
  // in code, in an invariant, in a predicate, and as the condition of another if.
  method R9_earlier(h1: int, m1: int, h2: int, m2: int) returns (first: int)
    requires 0 <= m1 < 60 && 0 <= m2 < 60
    ensures first == if 60 * h1 + m1 < 60 * h2 + m2 then 1 else 2
  {
    first := 2;
    first := if (if h1 == h2 then m1 < m2 else h1 < h2) then 1 else 2;   // ◀ R9
    // ? first := if h1 < h2 then 1 else 2;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: add to every number of a table the OLD number above it, in place, with one
  // line buffer. The pass goes row by row, left to right. `top` is a row of scratch that itself
  // holds two versions: at column j it has the old row i before j, and the old row i - 1 from j on.
  // NumAt(t, r, c) is the number at (r, c), and 0 outside t. The outer invariants are the shape of
  // R2 for whole rows; the inner ones restate them and add the two versions of row i and of top.
  ghost function NumAt(t: array2<int>, r: int, c: int): int
    reads t
  {
    if 0 <= r < t.Length0 && 0 <= c < t.Length1 then t[r, c] else 0
  }

  method W1_add_above(t: array2<int>, top: array<int>)
    requires top.Length == t.Length1
    modifies t, top
    ensures forall r, c :: 0 <= r < t.Length0 && 0 <= c < t.Length1 ==>
      t[r, c] == old(t[r, c]) + old(NumAt(t, r - 1, c))
  {
    for c := 0 to top.Length
      modifies top                                                       // ◀ W1
      invariant forall k :: 0 <= k < c ==> top[k] == 0
    {
      top[c] := 0;
    }
    for i := 0 to t.Length0
      invariant forall c :: 0 <= c < top.Length ==> top[c] == old(NumAt(t, i - 1, c))
      invariant forall r, c :: 0 <= r < i && 0 <= c < t.Length1 ==> t[r, c] == old(t[r, c]) + old(NumAt(t, r - 1, c))
      invariant forall r, c :: i <= r < t.Length0 && 0 <= c < t.Length1 ==> t[r, c] == old(t[r, c])
    {
      for j := 0 to t.Length1
        invariant forall c :: 0 <= c < j ==> top[c] == old(t[i, c])                              // ◀ W1
        invariant forall c :: j <= c < top.Length ==> top[c] == old(NumAt(t, i - 1, c))          // ◀ W1
        invariant forall r, c :: 0 <= r < i && 0 <= c < t.Length1 ==> t[r, c] == old(t[r, c]) + old(NumAt(t, r - 1, c))
        invariant forall c :: 0 <= c < j ==> t[i, c] == old(t[i, c]) + old(NumAt(t, i - 1, c))
        invariant forall c :: j <= c < t.Length1 ==> t[i, c] == old(t[i, c])
        invariant forall r, c :: i < r < t.Length0 && 0 <= c < t.Length1 ==> t[r, c] == old(t[r, c])
      {
        var x := t[i, j];
        t[i, j] := x + top[j];
        top[j] := x;                                                     // ◀ W1
      }
    }
  }

  // W2 · R7 + R8: a table read once, row by row, as from a stream. Is every number at least as
  // big as the one above it? `prev` holds the row before, `row` receives the next one; then the
  // names trade places. (R8's set equation is needed here too: without it the verifier does not know
  // that ReadRow writes only p or q, and that it does not write prev.)
  ghost predicate IsRow(b: array<int>, t: array2<int>, i: int)
    reads b, t
  {
    b.Length == t.Length1 && 0 <= i < t.Length0 && forall c :: 0 <= c < b.Length ==> b[c] == t[i, c]
  }

  method ReadRow(t: array2<int>, i: int, b: array<int>)
    requires 0 <= i < t.Length0 && b.Length == t.Length1
    modifies b
    ensures IsRow(b, t, i)
  {
    for c := 0 to b.Length
      invariant forall k :: 0 <= k < c ==> b[k] == t[i, k]
    {
      b[c] := t[i, c];
    }
  }

  method AllLe(x: array<int>, y: array<int>) returns (ok: bool)
    requires x.Length == y.Length
    ensures ok <==> forall c :: 0 <= c < x.Length ==> x[c] <= y[c]
  {
    for c := 0 to x.Length
      invariant forall k :: 0 <= k < c ==> x[k] <= y[k]
    {
      if x[c] > y[c] { return false; }
    }
    return true;
  }

  method W2_grows(t: array2<int>, p: array<int>, q: array<int>) returns (ok: bool)
    requires p != q && p.Length == q.Length == t.Length1 && t.Length0 > 0
    modifies p, q
    ensures ok <==> forall r, c :: 1 <= r < t.Length0 && 0 <= c < t.Length1 ==> t[r - 1, c] <= t[r, c]
  {
    var prev, row := p, q;
    ReadRow(t, 0, prev);
    ok := true;
    for i := 1 to t.Length0
      invariant {prev, row} == {p, q}
      invariant IsRow(prev, t, i - 1)                                    // ◀ W2
      invariant ok <==> forall r, c :: 1 <= r < i && 0 <= c < t.Length1 ==> t[r - 1, c] <= t[r, c]
    {
      ReadRow(t, i, row);
      // ? assert IsRow(prev, t, i - 1);
      var le := AllLe(prev, row);
      ok := ok && le;
      prev, row := row, prev;                                            // ◀ W2
    }
  }
}

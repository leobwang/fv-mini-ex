/* Guide for M278 (Double-buffered Life on a torus with ping-pong buffers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M278_double_buffered_life_ping_pong/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M278` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (tables and lists of ints, no
cells that live or die, no torus).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays, sequences
and slices, ghost functions), two-dimensional arrays (E057) and nested loops over one (M022).
*/
module M278Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Rows(t) = the ghost snapshot of the table t: its contents now, as a sequence of rows.
  // `reads t` says that the value depends on the contents of t and on no other array.
  ghost function Rows(t: array2<int>): seq<seq<int>>
    reads t
    ensures |Rows(t)| == t.Length0
    ensures forall i :: 0 <= i < t.Length0 ==> |Rows(t)[i]| == t.Length1
  {
    seq(t.Length0, i requires 0 <= i < t.Length0 reads t =>
      seq(t.Length1, j requires 0 <= j < t.Length1 reads t => t[i, j]))
  }

  // Num(g, i, j) = the number in row i, column j of g, and 0 at a place outside g.
  ghost function Num(g: seq<seq<int>>, i: int, j: int): int
  {
    if 0 <= i < |g| && 0 <= j < |g[i]| then g[i][j] else 0
  }

  // Doubled(g) = g with every number doubled.
  ghost function Doubled(g: seq<seq<int>>): seq<seq<int>>
  {
    seq(|g|, i requires 0 <= i < |g| => seq(|g[i]|, j requires 0 <= j < |g[i]| => 2 * g[i][j]))
  }

  // Given: a table that agrees with g number by number has the snapshot g. Used in R4.
  lemma RowsAre(t: array2<int>, g: seq<seq<int>>)
    requires |g| == t.Length0 && forall i :: 0 <= i < |g| ==> |g[i]| == t.Length1
    requires forall i, j :: 0 <= i < t.Length0 && 0 <= j < t.Length1 ==> t[i, j] == g[i][j]
    ensures Rows(t) == g
  {
    forall i | 0 <= i < t.Length0 ensures Rows(t)[i] == g[i] { }
  }

  // Twice(x, n) = x doubled n times.
  ghost function Twice(x: int, n: nat): int
  {
    if n == 0 then x else 2 * Twice(x, n - 1)
  }

  // Mix(g, i, j) = the number at (i, j) plus the one above it and the one to its left (W1).
  ghost function Mix(g: seq<seq<int>>, i: int, j: int): int
  {
    Num(g, i, j) + Num(g, i - 1, j) + Num(g, i, j - 1)
  }

  // Pass(s): every number plus its left neighbour, all at once: [1, 2, 1] becomes [1, 3, 3].
  // Passes(s, n): n passes (W2).
  ghost function Pass(s: seq<int>): seq<int>
    ensures |Pass(s)| == |s|
  {
    seq(|s|, k requires 0 <= k < |s| => s[k] + (if k == 0 then 0 else s[k - 1]))
  }

  ghost function Passes(s: seq<int>, n: nat): seq<int>
    ensures |Passes(s, n)| == |s|
    decreases n
  {
    if n == 0 then s else Pass(Passes(s, n - 1))
  }

  // ==== Part R ===============================================================================

  // R1 · an `ensures` that ties a compiled function to its ghost twin changes the CONTEXT. Num
  // works on a ghost snapshot, so code may not call it. Peek computes the same number from the
  // table itself. Its ensures is proved once, at Peek; afterwards every use of Peek(t, i, j) also
  // means Num(Rows(t), i, j). (`opaque` hides Peek's body from its callers, so here the ensures
  // is all they know. Without `opaque` the verifier also unfolds the body at every use, which
  // works for a few uses and can exhaust its resources for many.)
  opaque function Peek(t: array2<int>, i: int, j: int): int
    reads t
    ensures Peek(t, i, j) == Num(Rows(t), i, j)        // ◀ R1
  {
    if 0 <= i < t.Length0 && 0 <= j < t.Length1 then t[i, j] else 0
  }

  method R1_right(t: array2<int>, i: int, j: int) returns (n: int)
    ensures n == Num(Rows(t), i, j + 1)
  {
    n := Peek(t, i, j + 1);
    // ? n := Num(Rows(t), i, j + 1);
  }

  // R2 · `requires t != u` changes the CONTEXT: a write to u leaves t alone, so everything that
  // `reads t` only, the whole snapshot Rows(t) included, keeps its value. Without it t and u may be
  // the same table, and the write may have changed t.
  method R2_other(t: array2<int>, u: array2<int>)
    requires u.Length0 > 0 && u.Length1 > 0
    requires t != u                                    // ◀ R2
    modifies u
    ensures Rows(t) == old(Rows(t))
  {
    u[0, 0] := 7;
    // ? assert u[0, 0] == 7;
    // ? assert Rows(u) == old(Rows(u));
  }

  // R3 · nested loops that fill a table change the GOAL LIST twice. The inner loop writes u, so at
  // its head the verifier forgets every number in u except what the inner invariants say. So the
  // inner loop carries two: the outer invariant again (the finished rows), and the finished part of
  // row i. When the inner loop ends, that part is the whole row, and the outer invariant holds
  // for i + 1.
  method R3_table(u: array2<int>)
    modifies u
    ensures forall p, q :: 0 <= p < u.Length0 && 0 <= q < u.Length1 ==> u[p, q] == p + q
  {
    for i := 0 to u.Length0
      invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == p + q
    {
      for j := 0 to u.Length1
        invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == p + q   // ◀ R3
        invariant forall q :: 0 <= q < j ==> u[i, q] == i + q                             // ◀ R3
      {
        u[i, j] := i + j;
      }
      // ? assert forall q :: 0 <= q < u.Length1 ==> u[i, q] == i + q;
    }
  }

  // R4 · a call of an extensionality lemma changes the CONTEXT. "Every number of u is right" is a
  // fact about u[i, j]; `Rows(u) == …` is an equation between sequences of sequences. The verifier
  // does not get from the first to the second by itself, because it would have to compare the rows,
  // and inside each row the numbers. RowsAre does that once: call it with the grid value you want.
  lemma R4_whole(t: array2<int>, u: array2<int>)
    requires t.Length0 == u.Length0 && t.Length1 == u.Length1
    requires forall i, j :: 0 <= i < u.Length0 && 0 <= j < u.Length1 ==> u[i, j] == 2 * t[i, j]
    ensures Rows(u) == Doubled(Rows(t))
  {
    // ? assert forall i, j :: 0 <= i < u.Length0 && 0 <= j < u.Length1 ==> u[i, j] == Doubled(Rows(t))[i][j];
    // ? assert Rows(u) == Doubled(Rows(t));
    RowsAre(u, Doubled(Rows(t)));                      // ◀ R4
  }

  // R5 · `x, y := y, x;` on array variables changes the CONTEXT. An array variable holds a
  // reference: it says which array, not what is in it. Both right-hand sides are read first, so
  // the two names trade places and no number moves. In a loop that does this, x is not always the
  // same array; the set equation {x, y} == {a, b} says "x and y are a and b, in one order or the
  // other". With a != b it also gives x != y.
  method R5_trade(a: array<int>, b: array<int>, n: nat) returns (x: array<int>)
    requires a != b
    ensures x == a || x == b
  {
    x := a;
    var y := b;
    for t := 0 to n
      invariant {x, y} == {a, b}                       // ◀ R5
    {
      // ? assert x == a;
      // ? assert x != y;
      x, y := y, x;
    }
  }

  // Two assignments, one after the other, are not a trade: the second reads the new x.
  method R5_two_lines(a: array<int>, b: array<int>)
    requires a != b
  {
    var x, y := a, b;
    x := y;
    y := x;
    // ? assert {x, y} == {a, b};
  }

  // R6 · an invariant "after t rounds the state is F(start, t)" changes the GOAL LIST. Twice is a
  // ghost function, so only the invariant and the ensures mention it; the code does one round at a
  // time. One pass must turn round t into round t + 1, and Twice(x, t + 1) unfolds to
  // 2 * Twice(x, t) by itself. The start value is overwritten by the loop, so the invariant names it
  // with `old`.
  method R6_rounds(c: array<int>, n: nat)
    requires c.Length > 0
    modifies c
    ensures c[0] == Twice(old(c[0]), n)
  {
    for t := 0 to n
      invariant c[0] == Twice(old(c[0]), t)            // ◀ R6
    {
      // ? assert Twice(old(c[0]), t + 1) == 2 * c[0];
      // ? assert c[0] == old(c[0]);
      c[0] := 2 * c[0];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: fill u with the Mix of every place of t.
  //   the code reads neighbours with Peek; its ensures turns the sum into Mix(Rows(t), i, j) (R1);
  //   only u is written and t != u, so Rows(t) means the same table in every pass (R2);
  //   invariants: the finished rows, restated inside, plus the finished part of row i (R3).
  method W1_mix(t: array2<int>, u: array2<int>)
    requires t != u                                    // ◀ W1
    requires t.Length0 == u.Length0 && t.Length1 == u.Length1
    modifies u
    ensures forall p, q :: 0 <= p < u.Length0 && 0 <= q < u.Length1 ==> u[p, q] == Mix(old(Rows(t)), p, q)
  {
    for i := 0 to u.Length0
      invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == Mix(Rows(t), p, q)
    {
      for j := 0 to u.Length1
        invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == Mix(Rows(t), p, q)   // ◀ W1
        invariant forall q :: 0 <= q < j ==> u[i, q] == Mix(Rows(t), i, q)                             // ◀ W1
      {
        u[i, j] := Peek(t, i, j) + Peek(t, i - 1, j) + Peek(t, i, j - 1);
        // ? assert Rows(t) == old(Rows(t));
      }
    }
  }

  // One pass from src into dst; its ensures speaks about single numbers.
  method OnePass(src: array<int>, dst: array<int>)
    requires src != dst && src.Length == dst.Length
    modifies dst
    ensures forall k :: 0 <= k < dst.Length ==> dst[k] == Pass(old(src[..]))[k]
  {
    for i := 0 to dst.Length
      invariant forall k :: 0 <= k < i ==> dst[k] == Pass(src[..])[k]
    {
      dst[i] := src[i] + (if i == 0 then 0 else src[i - 1]);
    }
  }

  // W2 · R4 + R5 + R6: n passes over a list with two arrays that trade roles.
  //   x is the array with the current list, y the free one, in one order or the other (R5);
  //   after t rounds x holds Passes(start, t), with the start named by old (R6);
  //   OnePass says "every number of y is right"; the invariant needs "the list in y is right". For
  //   a plain list the verifier makes that move by itself (the second probe). For rows inside a
  //   list it does not: there the lemma call of R4 stands at this place;
  //   then the names trade places (R5).
  method W2_passes(a: array<int>, b: array<int>, n: nat) returns (x: array<int>)
    requires a != b && a.Length == b.Length
    modifies a, b
    ensures x == a || x == b
    ensures x[..] == Passes(old(a[..]), n)
  {
    x := a;
    var y := b;
    for t := 0 to n
      invariant {x, y} == {a, b}
      invariant x[..] == Passes(old(a[..]), t)         // ◀ W2
    {
      OnePass(x, y);
      // ? assert x[..] == Passes(old(a[..]), t);
      // ? assert y[..] == Pass(x[..]);
      x, y := y, x;                                    // ◀ W2
    }
  }
}

/* Guide for E010 (Array sum).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E010_array_sum/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E010` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: none; the exercise uses R1 and then R2.
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, arrays,
recursive functions with `decreases`).
*/
module E010Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Evens(a, n) = how many of the first n elements a[0], ..., a[n - 1] are even. It reads the
  // elements of the array a, so it declares `reads a` (R1). It peels off the LAST element:
  // Evens(a, n) is defined from Evens(a, n - 1).
  function Evens(a: array<int>, n: int): nat
    requires 0 <= n <= a.Length
    reads a
    decreases n
  {
    if n == 0 then 0 else Evens(a, n - 1) + (if a[n - 1] % 2 == 0 then 1 else 0)
  }

  function Head(a: array<int>): int
    requires a.Length > 0
    reads a
  {
    a[0]
  }

  // ==== Part R ===============================================================================

  // R1 · `reads a` on a function changes the GOAL LIST. A function may depend only on the heap
  // objects its `reads` clause lists (an array is a heap object; its elements live in the heap).
  // Without the clause the function reads nothing, and the body's `a[0]` is an error. In return,
  // the verifier knows the function's value can change only when a listed object is written: here
  // writing b leaves Head(a) unchanged, provided the verifier knows a != b. Below, `modifies b`
  // lets the method write b's elements, and `old(e)` is the value of e when the method was
  // entered. By default (without --reads-clauses-on-methods) a method takes no `reads` clause:
  // it may read anything, and declares only what it writes (`modifies`).
  // ? function NoReads(a: array<int>): int requires a.Length > 0 { a[0] }
  method R1_reads(a: array<int>, b: array<int>)
    requires a.Length > 0 && b.Length > 0
    requires a != b             // ◀ R1
    modifies b
    ensures Head(a) == old(Head(a))
  {
    b[0] := 7;
  }

  // R2 · a `while` loop whose invariant ties a running result to a recursive function of the
  // index changes the GOAL LIST. `invariant c == Evens(a, i)` says "c is the function's value on
  // the part already scanned"; it holds at i = 0 (Evens(a, 0) == 0) and one pass keeps it, because
  // the verifier unfolds Evens(a, i + 1) one level by itself. The bound invariant
  // `0 <= i <= a.Length` is needed too: it is Evens's `requires` at i, and with the negated guard
  // it gives i == a.Length after the loop.
  method R2_loop(a: array<int>) returns (c: nat)
    ensures c == Evens(a, a.Length)
  {
    c := 0;
    var i := 0;
    while i < a.Length
      invariant 0 <= i <= a.Length      // ◀ R2
      invariant c == Evens(a, i)        // ◀ R2
    {
      // ? assert 0 <= i < a.Length;
      // ? assert Evens(a, i + 1) == Evens(a, i) + (if a[i] % 2 == 0 then 1 else 0);
      if a[i] % 2 == 0 { c := c + 1; }
      i := i + 1;
    }
    // ? assert i == a.Length;
  }
}

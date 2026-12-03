/* Guide for E035 (Integer range).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E035_integer_range/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E035` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: functions with `ensures` (a body that is one expression); `seq<int>`, sequence literals
`[1, 2]`, length `|s|` and indexing `s[i]`.
*/
module E035Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the functions each entry declares: the odd numbers 1, 3, 5, … and the gaps
  // between neighbours of a sequence.

  // ==== Part R ===============================================================================

  // R1 · the seq comprehension `seq(n, f)` changes the CONTEXT: afterwards the verifier knows its
  // length is n and, for every k with 0 <= k < n, its element k is f(k). Here f is a lambda (an
  // anonymous function) `i => e`: i is the index, e the element at that index. `(i: int) => e`
  // states the parameter's type; a lambda is a value and can be applied like a function.
  // To probe inside a function body, put `assert F;` in front of the expression.
  function R1_Odds(n: nat): seq<int>
    ensures |R1_Odds(n)| == n
    ensures forall k :: 0 <= k < n ==> R1_Odds(n)[k] == 2 * k + 1
  {
    // ? assert |seq(n, i => 2 * i + 1)| == n;
    // ? assert forall k :: 0 <= k < n ==> seq(n, i => 2 * i + 1)[k] == 2 * k + 1;
    // ? assert seq(3, i => 2 * i + 1) == [1, 3, 5];
    // ? assert ((x: int) => 2 * x + 1)(4) == 9;
    seq(n, i => 2 * i
      + 1                           // ◀ R1
    )
  }

  // R2 · a lambda with a precondition `i requires P => e` changes the CONTEXT inside e: there P is
  // known. Every index in e must be provably in bounds; without the `requires`, i is any int and
  // `s[i + 1]` may be out of range. With `seq(n, …)` the precondition is usually `0 <= i < n`,
  // which seq checks for every index it uses.
  function R2_Gaps(s: seq<int>): seq<int>
    requires |s| >= 1
    ensures |R2_Gaps(s)| == |s| - 1
    ensures forall k :: 0 <= k < |s| - 1 ==> R2_Gaps(s)[k] == s[k + 1] - s[k]
  {
    // ? assert |seq(|s| - 1, i requires 0 <= i => s[i + 1] - s[i])| == |s| - 1;
    seq(|s| - 1, i
      requires 0 <= i < |s| - 1     // ◀ R2
      => s[i + 1] - s[i])
  }
}

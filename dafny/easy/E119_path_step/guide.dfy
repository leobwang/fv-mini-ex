/* Guide for E119 (One path resolution step).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E119_path_step/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E119` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a ticket queue).
Assumed: Dafny basics (functions with `requires`/`ensures`, `if-then-else` expressions,
datatypes, sequences, `s + t` and `|s|`).
*/
module E119Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A ticket queue: q: seq<int> lists the waiting tickets, front first. A Cmd is one event at the
  // counter: Wait (nothing happens), Serve (the front ticket leaves) or Join(id) (ticket id
  // queues at the back).
  datatype Cmd = Wait | Serve | Join(id: int)

  // ==== Part R ===============================================================================

  // R1 · `match c { case Join(x) => … case _ => … }` (a match expression) changes the GOAL LIST:
  // the body splits into one branch per case, and every ensures is a goal on every branch. In the
  // branch `case Join(x)`, c == Join(x) is known and x names c's field (x == c.id). `case _`
  // catches every constructor not listed above it. A match must cover every constructor
  // that the value may have there: a missing one is the error "missing case in match expression".
  // R1_Code(c) = the ticket number c carries, or 0.
  function R1_Code(c: Cmd): int
    ensures c.Join? ==> R1_Code(c) == c.id
    ensures !c.Join? ==> R1_Code(c) == 0
  {
    match c
    case Join(x) => x                     // ◀ R1
    case _ => 0
  }

  lemma R1_cases(c: Cmd) {
    match c
    case Join(x) =>
      // ? assert x == c.id;
      // ? assert c == Join(x);
    case _ =>
      // ? assert !c.Join?;
      // ? assert c.Wait?;
  }

  // R2 · `s[..k]` (a slice: the first k elements) changes the GOAL: it adds 0 <= k <= |s|, at
  // every place the slice is written. So `s[..|s| - 1]` (all but the last element) is legal only
  // where |s| > 0 is known: in the else branch of `if |s| == 0 then … else …`, where |s| != 0 is
  // known. Likewise `s[1..]` (all but the first) needs 1 <= |s|. After the slice, its length and
  // elements are known with no step, so appending one element and then dropping the last gives
  // s back.
  lemma R2_slice(s: seq<int>) {
    // ? var t := s[..|s| - 1];
    // ? var t := if |s| == 0 then [] else s[..|s| - 1];
    // ? var t := s[1..];
    // ? assert |s| > 0 ==> |s[..|s| - 1]| == |s| - 1;
    // ? assert |s| > 0 ==> s[..|s| - 1] + [s[|s| - 1]] == s;
    // ? assert (s + [7])[..|s|] == s;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: one queue event. Wait leaves q unchanged; Serve drops the FRONT ticket, and on
  // an empty queue leaves it empty; Join(id) appends id at the back. One case per constructor
  // that changes q (R1), the slice only behind the emptiness test (R2), and `case _` for Wait.
  function W1_Apply(q: seq<int>, c: Cmd): seq<int>
    ensures c.Wait? ==> W1_Apply(q, c) == q
    ensures c.Serve? && |q| == 0 ==> W1_Apply(q, c) == []
    ensures c.Serve? && |q| > 0 ==> W1_Apply(q, c) == q[1..]
    ensures c.Join? ==> W1_Apply(q, c) == q + [c.id]
  {
    match c
    case Serve => if |q| == 0 then [] else q[1..]   // ◀ W1
    case Join(x) => q + [x]                          // ◀ W1
    case _ => q
  }
}

/* Guide for E028 (Find with Option).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E028_option_find/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E028` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a maximum, not an index).
Assumed: Dafny basics (functions with `ensures`, `if … then … else`, recursion, sequences and
slices `s[1..]`, lemmas).
*/
module E028Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Opt<T>: a value of type T, or nothing. T is a type parameter: Opt<int>, Opt<nat>, Opt<bool>
  // are all instances of the one declaration. The field of Some is named `val`.
  datatype Opt<T> = None | Some(val: T)

  // Count(s, x) = how many times x occurs in s. It peels off the FIRST element.
  function Count(s: seq<int>, x: int): nat {
    if |s| == 0 then 0 else (if s[0] == x then 1 else 0) + Count(s[1..], x)
  }

  // ==== Part R ===============================================================================

  // R1 · `Some(e)` / `None`, `o.Some?`, `o.val` change the CONTEXT. After `r := Some(e)` the
  // verifier knows r.Some? (the test for that constructor) and r.val == e (the field). After
  // `r := None` it knows r.None?. Reading r.val is allowed only where r.Some? is known.
  method R1_half(n: int) returns (r: Opt<int>)
    ensures r.Some? ==> 2 * r.val == n
    ensures n % 2 == 0 ==> r.Some?
  {
    r := None;
    if n % 2 == 0 {
      r := Some(n / 2);       // ◀ R1
      // ? assert r.Some? && r.val == n / 2;
    }
    // ? assert r.None? ==> n % 2 != 0;
    // ? assert r.val == n / 2;
  }

  // R2 · `match o case Some(v) => e1 case _ => e2` changes the CONTEXT of each case. In the case
  // `Some(v)`, the verifier knows o == Some(v), and v names the field (v == o.val). In a later
  // case it knows that no case above fits. Cases are tried from the top.
  function R2_or<T>(o: Opt<T>, d: T): T
    ensures o.Some? ==> R2_or(o, d) == o.val
    ensures o.None? ==> R2_or(o, d) == d
  {
    match o
    case Some(v) => v            // ◀ R2
    case _ =>
      // ? assert o == None;
      d
  }

  // R3 · `x !in s` for a sequence changes the GOAL: no index i of s has s[i] == x. The verifier
  // proves it from the head and the tail: s[0] != x and x !in s[1..]. It does not know the tail
  // fact by itself; here the recursive call supplies it (a recursive call on a smaller argument is
  // an induction step; `{:induction false}` stops Dafny from doing it for you).
  lemma {:induction false} R3_absent(s: seq<int>, x: int)
    requires Count(s, x) == 0
    ensures x !in s
  {
    if |s| > 0 {
      // ? assert x !in s;
      R3_absent(s[1..], x);     // ◀ R3
      // ? assert x !in s[1..];
      // ? assert s[0] != x;
      // ? assert forall i :: 0 <= i < |s| - 1 ==> s[1..][i] == s[i + 1];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on a recursive function: the largest element of s, or None when s is empty.
  // Every call of W1_max, its own recursive call included, knows the `ensures` of W1_max and
  // little else: the verifier unfolds the body only one level. So in each case of a match on a
  // call's answer, the `ensures` are what is known about it.
  function W1_max(s: seq<int>): Opt<int>
    ensures W1_max(s).None? ==> |s| == 0
    ensures W1_max(s).Some? ==> W1_max(s).val in s
    ensures W1_max(s).Some? ==> forall k :: 0 <= k < |s| ==> s[k] <= W1_max(s).val   // ◀ W1
  {
    if |s| == 0 then None
    else match W1_max(s[1..])
      case None => Some(s[0])
      case Some(m) =>
        // ? assert m in s[1..];
        if m < s[0] then Some(s[0]) else Some(m)
  }

  // A caller of W1_max: the largest element, or d for the empty sequence.
  function W1_maxOr(s: seq<int>, d: int): int
    ensures forall k :: 0 <= k < |s| ==> s[k] <= W1_maxOr(s, d)
  {
    match W1_max(s)
    case Some(m) =>
      // ? assert W1_max(s) == Some(m);
      // ? assert m in s;
      m
    case None =>
      // ? assert |s| == 0;
      d
  }
}

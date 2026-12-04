/* Guide for E104 (A first infinite stream).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole declaration shows an alternative on purpose, broken or not.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E104_stream_corecursion_first/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E104` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no toggling register, no gate).
Assumed: Dafny basics (recursive functions, generic types `<T>`, function types `T -> U`, lemmas,
`{:induction false}`), and a first `codatatype` with a corecursive function (E073).
*/
module E104Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // IStream<T>: an infinite sequence of T values. A `codatatype` value never ends: SCons(hd, tl),
  // where tl is again an IStream<T>. Up(n) is n, n + 1, n + 2, …, and Shift(k, s) adds k to every
  // element of s. Both are corecursive: each call produces one element, then calls itself directly
  // inside SCons.
  codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)

  function Up(n: int): IStream<int> { SCons(n, Up(n + 1)) }

  function Shift(k: int, s: IStream<int>): IStream<int> { SCons(s.hd + k, Shift(k, s.tl)) }

  // ==== Part R ===============================================================================

  // R1 · a corecursive function that keeps its STATE in its arguments changes the CONTEXT.
  // Rot(a, b, c) is a, b, c, a, b, c, …: the element of this step is a, and the rest of the stream
  // is Rot again, called on the NEXT state (b, c, a). The call sits directly inside SCons, so it is
  // guarded and may go on forever. Wherever Rot(a, b, c) appears, the verifier knows it equals
  // SCons(a, Rot(b, c, a)), so it knows `Rot(a, b, c).tl == Rot(b, c, a)`: an equality of two
  // infinite streams, known because unfolding makes both sides the same call. It unfolds about two
  // levels by itself, not three, and never "forever": two different functions that give the same
  // stream (Shift(0, Up(a)) and Up(a)) are not known to be equal; that takes R2.
  function Rot<T>(a: T, b: T, c: T): IStream<T> { SCons(a, Rot(b, c, a)) }
  // ? function R1_Bad<T>(a: T, b: T, c: T): IStream<T> { R1_Bad(b, c, a) }

  lemma R1_rot(a: int, b: int, c: int)
  {
    // ? assert Rot(a, b, c).hd == a;
    // ? assert Rot(a, b, c).tl == Rot(b, c, a);
    // ? assert Rot(a, b, c) == SCons(a, SCons(b, Rot(c, a, b)));
    // ? assert Rot(a, b, c).tl.tl.tl == Rot(a, b, c);
    // ? assert Shift(0, Up(a)) == Up(a);
  }

  // R2 · `greatest lemma L(x) ensures s == t` (s, t streams) changes the GOAL LIST: equality of
  // codatatype values is coinductive, so a greatest lemma proves it. Dafny proves the equality up
  // to a hidden depth _k for every _k at once: the heads are equal, and the TAILS are equal up to
  // depth _k - 1. A recursive call L(y) gives exactly that for the streams at y, so call it on the
  // arguments the two tails start at: the tail of Shift(k, Up(n)) is Shift(k, Up(n + 1)), and the
  // tail of Up(n + k) is Up(n + 1 + k). No `decreases` is needed: the call is one level down.
  // `{:induction false}` stops Dafny from trying the coinduction by itself (it succeeds on some
  // lemmas, the second probe below), so the call is needed.
  greatest lemma {:induction false} R2_shift_up(k: int, n: int)
    ensures Shift(k, Up(n)) == Up(n + k)
  {
    // ? assert Shift(k, Up(n)).tl == Shift(k, Up(n + 1));
    R2_shift_up(k, n + 1);                        // ◀ R2
  }
  // ? greatest lemma {:induction false} R2_same(k: int, n: int) ensures Shift(k, Up(n)) == Up(n + k) { R2_same(k, n); }
  // ? greatest lemma R2_auto(n: int) ensures Shift(0, Up(n)) == Up(n) { }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: shifting the rotating stream shifts each of its three values. The tail of
  // Shift(k, Rot(a, b, c)) is Shift(k, Rot(b, c, a)) (R1 inside Shift), and the tail of
  // Rot(a + k, b + k, c + k) is Rot(b + k, c + k, a + k): both are the statement at the NEXT state
  // (b, c, a), so the recursive call passes the next state (R2). A call at the same state (a, b, c)
  // fails (the probe): Rot comes back to (a, b, c) only after three steps, and the verifier
  // unfolds about two levels by itself (R1).
  greatest lemma {:induction false} W1_shift_rot(k: int, a: int, b: int, c: int)
    ensures Shift(k, Rot(a, b, c)) == Rot(a + k, b + k, c + k)
  {
    W1_shift_rot(k, b, c, a);                     // ◀ W1
  }
  // ? greatest lemma {:induction false} W1_same(k: int, a: int, b: int, c: int) ensures Shift(k, Rot(a, b, c)) == Rot(a + k, b + k, c + k) { W1_same(k, a, b, c); }
}

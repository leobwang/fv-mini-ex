/* Guide for E064 (A DFA as a record of functions).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E064_dfa_function_fields/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E064` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entry used with a recursive run, on objects that are not the exercise's (no DFA, no
strings).
Assumed: Dafny basics (`datatype`, functions, lemmas with `ensures`), function types `A -> B` and
lambdas `x => e`.
*/
module E064Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Timer<S> = a kitchen timer whose state has type S: `start` is the state when it is set,
  // `wait(s, k)` the state after k more minutes from state s, `rings(s)` whether it rings in
  // state s. Two of its fields are FUNCTIONS. S appears left of an arrow there ((S, nat) -> S and
  // S -> bool), so the type parameter must be written `!S` (non-variant). With a plain `S` the
  // file does not even resolve: "formal type parameter 'S' is not used according to its variance
  // specification (it is used left of an arrow)".
  datatype Timer<!S> = Timer(start: S, wait: (S, nat) -> S, rings: S -> bool)

  // Later(t, s, ks) = the state after waiting ks[0] minutes, then ks[1], …, starting in state s.
  function Later<S>(t: Timer<S>, s: S, ks: seq<nat>): S
    decreases |ks|
  {
    if ks == [] then s else Later(t, t.wait(s, ks[0]), ks[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a datatype value whose fields are lambdas, held in a `const`. `Timer(0, (s, k) => …,
  // s => …)` calls the constructor with two lambdas (a lambda with two parameters needs the
  // parentheses). `const C: T := e` changes the CONTEXT everywhere: the verifier knows C == e, and
  // applying a stored field, `Egg.wait(3, 4)`, runs that lambda's body. A const with no `:= e` is
  // legal, but then C is an arbitrary value of type T and nothing about it is known.
  // Egg: an egg timer that counts minutes up to 5 and stays at 5; it rings at 5.
  const Egg: Timer<int>
    := Timer(0, (s, k) => if s + k >= 5 then 5 else s + k, s => s == 5)   // ◀ R1

  lemma R1_const()
    ensures Egg.rings(Egg.wait(Egg.wait(Egg.start, 3), 4))
    ensures !Egg.rings(Egg.wait(Egg.start, 3))
  {
    // ? assert Egg.start == 0;
    // ? assert Egg.wait(3, 4) == 5;
    // ? assert Egg.rings(5);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + a recursive run. On a LITERAL list of waits the verifier unfolds Later step by step
  // by itself, applying Egg's stored lambdas as it goes: no proof is needed. On an arbitrary list
  // ks it cannot unfold Later, so even a true fact about Later(Egg, …, ks) is unknown (it would need
  // a lemma by induction).
  lemma W1_run(ks: seq<nat>)
    ensures Egg.rings(Later(Egg, Egg.start, [2, 2, 2]))
    ensures !Egg.rings(Later(Egg, Egg.start, [2, 2]))
  {
    // ? assert Later(Egg, Egg.start, [2, 2]) == 4;
    // ? assert Later(Egg, 5, ks) == 5;
  }
}

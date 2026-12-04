/* Guide for M108 (Association list refines a map spec).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). Some probes are a
    piece of a wrong body instead: uncommented, they join the line below and break it on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M108_assoc_list_refines_map/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M108` runs every experiment and prints what it says.
    To try your own variant, copy the file outside the repository and run
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>` on the copy.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lists of ints and their element
sets, no maps).
Assumed: E102 (abstract module, refines, bodiless functions, the abstraction function) and Dafny
basics (functions, lemmas, `requires`/`ensures`, sequences and slices, sets).
*/
module M108Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // ParitySpec: the interface of a parity bit, as in E102, now with a ghost invariant Inv that
  // every operation requires and keeps. Even(p) (ghost) is the abstraction function; the compiled
  // query Agrees(p, e) says whether p's parity is e (true: even). Two implementations:
  //   FlagParity : P = (nat, bool), a tick count and a cached flag; Inv ties the flag to the count.
  //   LogParity  : P = seq<bool>, a log of events; the parity is that of the number of trues.
  // For Part W: Elems(s) is the set of elements of a list, and NoDup(s) says no element repeats,
  // written front to back: the first element is not in the rest, and the rest has no repeats.
  abstract module ParitySpec {
    type P

    ghost function Even(p: P): bool

    ghost predicate Inv(p: P)

    function Start(): P
      ensures Inv(Start()) && Even(Start())

    function Tick(p: P): P
      requires Inv(p)
      ensures Inv(Tick(p)) && Even(Tick(p)) == !Even(p)

    function Agrees(p: P, e: bool): bool
      requires Inv(p)                                   // ◀ R1
      ensures Agrees(p, e) == (Even(p) == e)

    lemma TwoTicks()
      ensures Agrees(Tick(Tick(Start())), true)
    {}
  }

  ghost function Elems(s: seq<int>): set<int>
  {
    if |s| == 0 then {} else Elems(s[1..]) + {s[0]}
  }

  ghost predicate NoDup(s: seq<int>)
  {
    |s| == 0 || (s[0] !in Elems(s[1..]) && NoDup(s[1..]))
  }

  // ==== Part R ===============================================================================

  // R1 · a ghost `Inv` that every operation of the interface requires and ensures changes the
  // GOAL LIST of each body in a refinement: the body may assume Inv of its argument and must give
  // Inv of its result. The refinement writes Inv's body, and that is a design choice: Inv must be
  // strong enough for the bodies (Agrees reads only the cached flag) and true of Start(), so
  // Inv := false fails at Start. The step is ParitySpec's `requires Inv(p)` on Agrees: without
  // it, Agrees's body may not assume the flag is right.
  module FlagParity refines ParitySpec {
    type P = (nat, bool)

    ghost function Even(p: P): bool { p.0 % 2 == 0 }

    ghost predicate Inv(p: P)
    {
      // ? true ||
      // ? false &&
      p.1 == (p.0 % 2 == 0)
    }

    function Start(): P { (0, true) }

    function Tick(p: P): P { (p.0 + 1, !p.1) }

    function Agrees(p: P, e: bool): bool { p.1 == e }
  }

  // R2 · recursion in a refining module changes the GOAL LIST: a recursive call adds a termination
  // goal. Agrees's parameter p has type P, which is abstract in ParitySpec, so Dafny leaves p out
  // of the default measure: the measure is the other parameter e alone, and Agrees(p[1..], e)
  // does not shrink it. A refining function may not add a `decreases` either. So recursion goes in
  // a helper over the concrete type seq<bool> (Ones, Flips), where the default measure is s and
  // s[1..] is a part of s. (The probe is the direct recursion.)
  //
  // R3 · an `ensures` on a recursive helper function changes the GOAL LIST of the helper and the
  // CONTEXT of every caller: Dafny proves the ensures by induction, assuming it at the helper's own
  // recursive call, and then every use Flips(t) knows it at t. Without it, Agrees's body knows
  // only Flips's body one or two levels deep, never Ones(p) for a whole p.
  module LogParity refines ParitySpec {
    type P = seq<bool>

    ghost function Ones(s: seq<bool>): nat
    {
      if |s| == 0 then 0 else Ones(s[1..]) + (if s[0] then 1 else 0)
    }

    ghost function Even(p: P): bool { Ones(p) % 2 == 0 }

    ghost predicate Inv(p: P) { true }

    function Start(): P { [] }

    function Tick(p: P): P { [true] + p }

    function Flips(s: seq<bool>): bool
      ensures Flips(s) == (Ones(s) % 2 == 1)            // ◀ R3
    {
      if |s| == 0 then false else if s[0] then !Flips(s[1..]) else Flips(s[1..])
    }

    function Agrees(p: P, e: bool): bool
    {
      // ? if |p| > 0 && !p[0] then Agrees(p[1..], e) else
      e == !Flips(p)
    }
  }

  // R4 · a lemma whose step is a call on s[1..] changes the CONTEXT: the lemma's ensures at s[1..]
  // (the induction hypothesis) becomes known. `{:induction false}` turns off Dafny's own induction,
  // so the call is the step. Sizes of sets: |A + {x}| == |A| + 1 is known when x !in A, so each
  // level adds one. The probes on maps show the same for a map's key set.
  lemma {:induction false} R4_size(s: seq<int>)
    requires NoDup(s)
    ensures |Elems(s)| == |s|
  {
    if |s| > 0 {
      // ? assert |Elems(s)| == |Elems(s[1..])| + 1;
      R4_size(s[1..]);                                  // ◀ R4
    }
  }

  lemma R4_keys(m: map<int, int>, k: int, v: int)
    requires k !in m
  {
    // ? assert m[k := v].Keys == m.Keys + {k};
    // ? assert |m[k := v].Keys| == |m.Keys| + 1;
    // ? assert |(m - {k})[k := v].Keys| == |m.Keys| + 1;
  }

  // R5 · a lemma call inside a function body, `L(x); e`, changes the CONTEXT while the function's
  // ensures is checked: L's requires at x become a goal and its ensures at x are known. A
  // function cannot run a loop or a proof, but it can call a lemma this way; the call costs
  // nothing at run time.
  function R5_count(s: seq<int>): nat
    requires NoDup(s)
    ensures R5_count(s) == |Elems(s)|
  {
    R4_size(s);                                         // ◀ R5
    |s|
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: remove x from a list without repeats. The helper both needs NoDup (requires)
  // and keeps it (ensures). Each ensures is used at the recursive call: the Elems clause says
  // s[0] is not in what remains of the rest, which the NoDup clause needs. The client lemma uses
  // the NoDup clause to call R4_size on the result.
  function W1_without(s: seq<int>, x: int): seq<int>
    requires NoDup(s)
    ensures NoDup(W1_without(s, x))                     // ◀ W1
    ensures Elems(W1_without(s, x)) == Elems(s) - {x}   // ◀ W1
  {
    if |s| == 0 then [] else if s[0] == x then W1_without(s[1..], x) else [s[0]] + W1_without(s[1..], x)
  }

  lemma W1_client(s: seq<int>)
    requires NoDup(s)
    ensures |Elems(W1_without(s, 7))| == |W1_without(s, 7)|
  {
    R4_size(W1_without(s, 7));
  }

  // W2 · W1 + R1: insert x so that the list still has no repeats. Prepending x alone repeats it
  // when x is already there (the probe); remove it first, then prepend. W1's ensures say
  // everything the body needs: NoDup of the rest, and that x is not in it.
  function W2_insert(s: seq<int>, x: int): seq<int>
    requires NoDup(s)
    ensures NoDup(W2_insert(s, x)) && Elems(W2_insert(s, x)) == Elems(s) + {x}
  {
    // ? if x in s then [x] + s else
    [x] + W1_without(s, x)
  }
}

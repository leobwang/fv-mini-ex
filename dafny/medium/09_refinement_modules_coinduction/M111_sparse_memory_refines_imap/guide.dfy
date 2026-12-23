/* Guide for M111 (Sparse memory refines total memory).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M111_sparse_memory_refines_imap/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M111` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a flag table, no memory).
Assumed: E101 (abstract module, refines, bodiless functions with ensures), E102 (iset, imap,
comprehensions, imap update) and Dafny basics (maps, `k in m`, `m[k := v]`, lemmas).
*/
module M111Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // ParitySpec / NatParity: E101's parity bit, now with an invariant Inv and a bodiless lemma
  // Same, which says that a value satisfying Inv is fixed by its meaning Even. R1 is ParitySpec,
  // R2 is NatParity.
  // A flag table f: map<nat, bool> holds some flags; a flag with no key is off. Up(f) is the iset
  // of flags that are on. FInv(f) says the table stores no flag that is off.
  ghost function Up(f: map<nat, bool>): iset<nat> { iset a: nat | a in f && f[a] }

  ghost predicate FInv(f: map<nat, bool>) { forall a :: a in f ==> f[a] }

  // ==== Part R ===============================================================================

  // R1 · a bodiless lemma in an abstract module changes the CONTEXT of its callers there (after
  // `Same(x, y);` its ensures at x, y is known) and the GOAL LIST of every refinement: the
  // refining module redeclares the lemma with the same signature and a body that proves the
  // inherited requires/ensures. A lemma such as TickTwice is proved once, in the abstract module,
  // from the contracts: here an equality of two stored values from an equality of meanings.
  abstract module ParitySpec {
    type P

    ghost predicate Inv(p: P)

    function Even(p: P): bool

    function Start(): P
      ensures Inv(Start()) && Even(Start())

    function Tick(p: P): P
      requires Inv(p)
      ensures Inv(Tick(p)) && Even(Tick(p)) == !Even(p)

    lemma Same(p1: P, p2: P)
      requires Inv(p1) && Inv(p2) && Even(p1) == Even(p2)
      ensures p1 == p2

    lemma TickTwice(p: P)
      requires Inv(p)
      ensures Tick(Tick(p)) == p
    {
      // ? assert Even(Tick(Tick(p))) == Even(p);
      // ? assert Tick(Tick(p)) == p;
      Same(Tick(Tick(p)), p);                    // ◀ R1
    }
  }

  // R2 · a canonical-form invariant changes the GOAL LIST from both sides. Many stored values can
  // mean the same thing (every even nat has Even true); Inv keeps exactly one per meaning, which
  // is what Same asks for. Too weak an Inv and Same fails; too strong and Start cannot meet it;
  // and every operation must return the canonical value, not just one with the right meaning.
  module NatParity refines ParitySpec {
    type P = nat

    ghost predicate Inv(p: P)
    {
      0 <= p
      && p < 2                                   // ◀ R2
      // ? && p == 7
    }

    function Even(p: P): bool { p % 2 == 0 }

    function Start(): P { 0 }

    function Tick(p: P): P
    {
      // ? 2 +
      (p + 1) % 2
    }

    lemma Same(p1: P, p2: P) {}
  }

  // R3 · `f - {k}` (a map minus a set of keys) changes the CONTEXT: k is not a key of the result,
  // and every other key of f is still a key, with the same value. It removes keys and changes
  // no value.
  lemma R3_Minus(f: map<nat, bool>, k: nat, j: nat)
    requires j in f
    requires j != k                              // ◀ R3
    ensures k !in f - {k}
    ensures j in f - {k} && (f - {k})[j] == f[j]
  {
    // ? assert (f - {k}).Keys == f.Keys - {k};
    // ? assert |f - {k}| < |f|;
  }

  // R4 · the filtered map comprehension `map k | k in f && P(k) :: f[k]` changes the CONTEXT: its
  // keys are exactly the keys of f that satisfy P, each with f's value. `k in f` must come first:
  // it makes the map finite (a `map`, unlike an imap, must be) and the lookup f[k] safe.
  function R4_Thirds(f: map<nat, bool>): map<nat, bool>
    ensures forall k :: k in R4_Thirds(f) <==> k in f && k % 3 == 0
  {
    map k | k in f
      && k % 3 == 0                              // ◀ R4
      :: f[k]
  }

  // R5 · map extensionality changes the GOAL: to prove f1 == f2 for two maps, the verifier needs
  // the same keys AND the same value at every key, both as facts it knows. Given those two
  // foralls, `==` follows by itself.
  lemma R5_MapExt(f1: map<nat, bool>, f2: map<nat, bool>)
    requires forall k :: k in f1 <==> k in f2
    requires forall k :: k in f1 ==> f1[k] == f2[k]   // ◀ R5
    ensures f1 == f2
  {}

  // R6 · a forall statement `forall a: nat ensures Q(a) { … }` changes the CONTEXT: after it,
  // `forall a: nat :: Q(a)` is known. Inside, a is one arbitrary value, and asserts there speak
  // about that a. An equation between two isets or imaps (Up(f1) == Up(f2)) is used one point at
  // a time, only at a term that appears: the assert mentions `a in Up(f1)`, so the verifier
  // unfolds Up at a.
  lemma R6_Pointwise(f1: map<nat, bool>, f2: map<nat, bool>)
    requires Up(f1) == Up(f2)
    ensures forall a: nat :: a in f1 && f1[a] ==> a in f2 && f2[a]
  {
    forall a: nat
      ensures a in f1 && f1[a] ==> a in f2 && f2[a]
    {
      assert a in Up(f1) <==> a in Up(f2);       // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R5 + R6: the flag table is canonical. FInv stores no flag that is off (R2), so two
  // tables with the same Up are equal. The forall statement (R6) gives the same keys; FInv makes
  // every stored value true, which gives the same values, and R5 closes f1 == f2.
  lemma W1_FlagsCanon(f1: map<nat, bool>, f2: map<nat, bool>)
    requires FInv(f1) && FInv(f2) && Up(f1) == Up(f2)
    ensures f1 == f2
  {
    forall a: nat
      ensures a in f1 <==> a in f2
    {
      assert a in Up(f1) <==> a in Up(f2);       // ◀ W1
    }
  }
}

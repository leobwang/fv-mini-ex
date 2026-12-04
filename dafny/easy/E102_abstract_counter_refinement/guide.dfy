/* Guide for E102 (Refine an abstract counter).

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
  - From a terminal: `tools/check-file dafny/easy/E102_abstract_counter_refinement/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E102` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a parity bit, no counter).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`).
*/
module E102Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A light switch. SwitchSpec is its interface: a switch state of some type S, whether it is on,
  // the state Off() and Flip(s). BoolSwitch stores the state as a bool. The entries are these two
  // modules: R1 is SwitchSpec, R2 is BoolSwitch.

  // ==== Part R ===============================================================================

  // R1 · a bodiless function with `ensures`, in an abstract module, changes the CONTEXT: wherever
  // Flip(t) appears, its ensures at t is known, and nothing else, since there is no body to
  // unfold. `type S` with no `= …` is a type whose values are not described at all. A lemma in the
  // abstract module is proved from the contracts alone, once, and holds in every refinement.
  abstract module SwitchSpec {
    type S

    function On(s: S): bool

    function Off(): S
      ensures !On(Off())

    function Flip(s: S): S
      ensures On(Flip(s)) == !On(s)              // ◀ R1

    lemma FlipTwice(s: S)
      ensures On(Flip(Flip(s))) == On(s)
    {
      // ? assert On(Flip(s)) == !On(s);
      // ? assert On(s);
    }
  }

  // R2 · `module M refines Spec` with a function redeclared WITH a body changes the GOAL LIST:
  // every ensures the function has in Spec becomes a goal for that body, checked in M. The
  // redeclaration repeats only the signature, with Spec's parameter names; the ensures are
  // inherited, not rewritten. `type S = bool` fixes the representation. Inside M the bodies are
  // known too, so M can prove facts Spec could not.
  module BoolSwitch refines SwitchSpec {
    type S = bool

    function On(s: S): bool { s }

    function Off(): S { false }

    function Flip(s: S): S
    {
      // ? if s then true else
      !s
    }

    lemma R2_bodies(s: S)
      ensures On(Flip(s)) == !s
    {
      // ? assert Flip(s) == !s;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a parity bit. ParitySpec proves, from the contracts alone, that two ticks from
  // the start land on an even value (R1). NatParity stores the number of ticks as a nat, and its
  // abstraction function Even computes the abstract value from it (p % 2 == 0): the stored value
  // and the value it stands for need not be the same thing. Each body is checked against the
  // inherited ensures (R2).
  abstract module ParitySpec {
    type P

    function Even(p: P): bool

    function Start(): P
      ensures Even(Start())                      // ◀ W1

    function Tick(p: P): P
      ensures Even(Tick(p)) == !Even(p)          // ◀ W1

    lemma TwoTicksFromStart()
      ensures Even(Tick(Tick(Start())))
    {}
  }

  module NatParity refines ParitySpec {
    type P = nat

    function Even(p: P): bool { p % 2 == 0 }

    function Start(): P { 0 }

    function Tick(p: P): P
    {
      // ? 1 +
      p + 1
    }
  }
}

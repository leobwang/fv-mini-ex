// M115 | Railroad crossing: safe forever | 10-15 min | greatest predicate, coinduction principle, inductive invariant, counterexample to induction
// GOAL
//   A level-crossing controller, one clock cycle at a time. Its state S(d, gate): d is the number
//   of cycles until the train reaches the road (d = 0: the train is on the crossing), and gate is
//   the barrier's phase: Open, Flashing (warning lights on), Lowering, or Closed. Next(s) is the
//   state one cycle later: d counts down, and while 1 <= d <= 3 the gate advances one phase
//   (Advance: Open, Flashing, Lowering, Closed, and Closed stays Closed). Once the train has
//   passed (d = 0) the next train is Far = 10 cycles away and the gate is Open. Safe(s): the gate
//   is Closed whenever the train is on the crossing. The greatest predicate Always(s): Safe holds
//   at s and at every state the run s, Next(s), Next(Next(s)), … reaches. Prove CrossingSafe:
//   whatever phase the gate is in when the controller is switched on, if the train is at least 3
//   cycles away the crossing is safe forever. The method: write an invariant Inv, which three
//   frozen lemmas with empty bodies test (it holds at every such start, Next keeps it, it implies
//   Safe); prove the greatest lemma InvAlways (Inv implies Always); then use it. InvAlways carries
//   {:induction false}, which stops Dafny from trying the coinduction by itself, so the recursive
//   call is yours. RULE: every greatest lemma you add carries {:induction false} too; ./check
//   cannot see a missing attribute, and without it Dafny proves a helper copy of InvAlways with an
//   empty body. ORDINAL (the type of a greatest lemma's hidden prefix depth k, as in Always#[k],
//   E074) is banned: a plain lemma about Always#[k] gets the same automatic induction.
// BANNED: ORDINAL
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Gate = Open | Flashing | Lowering | Closed

datatype S = S(d: nat, gate: Gate)

const Far: nat := 10

function Advance(g: Gate): Gate
{
  match g
  case Open => Flashing
  case Flashing => Lowering
  case Lowering => Closed
  case Closed => Closed
}

function Next(s: S): S
{
  if s.d == 0 then S(Far, Open)
  else if s.d <= 3 then S(s.d - 1, Advance(s.gate))
  else S(s.d - 1, s.gate)
}

predicate Safe(s: S)
{
  s.d == 0 ==> s.gate == Closed
}

greatest predicate Always(s: S)
{
  Safe(s) && Always(Next(s))
}
// END SPEC

/* SKELETON · Inv
  1. Inv is the set of states the proof starts from and never leaves. The three frozen lemmas
     after it are its tests: InvStart (every switch-on state with 3 <= d is in Inv), InvStep
     (Next never leaves Inv) and InvSafe (Inv lies inside Safe). Their bodies are empty, so
     each fact must follow from Inv's body by itself.                                           R2
  2. Write the conjuncts one per line, each with a leading &&. The first is Safe(s). Safe alone
     is not inductive: a state can be safe now and reach the crossing next cycle with the gate
     not yet Closed (a counterexample to induction).                                            R2
  3. Each round adds one conjunct about the states one cycle earlier than the last one: what
     the gate must already be at d = 1, then at d = 2. Stop when InvStep verifies. Leave d >= 3
     alone: InvStart allows every gate phase there.                                        R2, W1
  Checkpoints (with several errors, ./check prints the first ones without their related
  locations: run ./check -v dafny M115, or read the editor's Problems panel).
  The stub's true, with the other holes filled: two errors, "a postcondition could
  not be proved on this return path", in InvSafe (related location "this proposition could not
  be proved" at s.d == 0 ==> s.gate == Closed in Safe's body) and in InvAlways (at the Safe(s)
  part of Always's body). Safe(s) as the only conjunct: two errors. InvStep: the same message,
  related locations at the && Safe(s) line of Inv and inside Safe's body. InvAlways's recursive
  call: "a precondition for this call could not be proved", the same related locations. The
  d = 1 conjunct but not the d = 2 one: the same two errors, pointing at the d = 1 conjunct.
  The related location names the conjunct that fails AFTER the step, so the missing conjunct is
  about the cycle before. A d = 1 conjunct that only rules out Open: still at && Safe(s)
  (Flashing at d = 1 reaches the crossing as Lowering). Pinning the gate at d >= 3 (only the
  states the run from S(Far, Open) reaches): two errors, InvStart's postcondition and "a
  precondition for this call could not be proved" at the call in CrossingSafe, both with the
  related location at the pinning conjunct.
*/

// BEGIN SPEC
ghost predicate Inv(s: S)
// END SPEC
{
  && Safe(s)
  && (s.d == 1 ==> s.gate == Lowering || s.gate == Closed)
  && (s.d == 2 ==> s.gate != Open)
}

// BEGIN SPEC
lemma InvStart(d: nat, g: Gate)
  requires 3 <= d
  ensures Inv(S(d, g))
{}

lemma InvStep(s: S)
  requires Inv(s)
  ensures Inv(Next(s))
{}

lemma InvSafe(s: S)
  requires Inv(s)
  ensures Safe(s)
{}
// END SPEC

/* SKELETON · InvAlways
  1. Always(s) unfolds once: Safe(s), which Inv(s) gives by itself (InvSafe's fact), and
     Always(Next(s)), an infinite claim again.                                                  R1
  2. One recursive call at the NEXT state, Next(s). Its requires, Inv(Next(s)), is InvStep's
     fact, which the verifier sees by itself once InvStep verifies. No decreases clause.        R3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", related location "this proposition could not be proved" at Always(Next(s)) in
  Always's body. A call at the same state s: the same error.
*/

// BEGIN SPEC
greatest lemma {:induction false} InvAlways(s: S)
  requires Inv(s)
  ensures Always(s)
// END SPEC
{
  // WHY: the call is at the next state; its requires Inv(Next(s)) is exactly InvStep's fact.
  InvAlways(Next(s));
}

/* SKELETON · CrossingSafe
  1. The switch-on state S(d, g) is in Inv (InvStart's fact, seen by itself), so one call of
     InvAlways at that state gives Always there.                                                R3
  Checkpoint. Empty body: one error, "a postcondition could not be proved on this return path",
  related location "this proposition could not be proved" at Always(Next(s)) in Always's body.
*/

// BEGIN SPEC
lemma CrossingSafe(d: nat, g: Gate)
  requires 3 <= d
  ensures Always(S(d, g))
// END SPEC
{
  InvAlways(S(d, g));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inv := Safe(s) fails InvStep: S(1, Open) is safe, but its successor S(0, Flashing) is not.
    Strengthen Inv backwards from the crossing, one cycle per round, as W1 does stage by stage
    (R2). InvAlways and CrossingSafe are R3: one call each.
H2. Inv has three conjuncts: Safe(s), one about d == 1 and one about d == 2. For each distance ask
    which gate phases can still reach Closed in the cycles that are left. InvAlways calls itself
    at the next state, as R3_forever does; CrossingSafe calls InvAlways at the switch-on state, as
    R3_from_start does.
H3. The d == 1 conjunct: && (s.d == 1 ==> s.gate == Lowering || s.gate == Closed)
    With it InvStep still fails, now at this line: which gate phase at d == 2 breaks it?
*/

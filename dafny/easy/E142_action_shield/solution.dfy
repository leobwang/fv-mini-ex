// E142 | A safe-RL shield | 1-2 min | function, requires, ensures, if-then-else expression, minimal interference, shield, runtime assurance, safe RL
// GOAL
//   A shield sits between a learning agent and the robot (shielded RL, Alshiekh et al. 2018).
//   One decision step in discrete time: the agent proposes an action a. Actions are the indices
//   0 .. |safe| - 1, and safe[i] says whether action i is safe in the current state (the safe
//   set is computed elsewhere, e.g. by a safety game). fallback is an action known to be safe.
//   Write the function Shield(safe, a, fallback), the action the robot actually executes: it is
//   a valid, safe action, and the shield interferes minimally (when a is safe, it returns a).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Shield
  1. The requires is known in the body: a < |safe|, so the body may read safe[a].        R1
  2. The body is one if-then-else expression. Test whether the proposed action is safe;
     pass it through if so, and substitute the fallback otherwise. In each branch the
     verifier knows the test's outcome, and that is what each ensures needs.             R2, W1
  Checkpoints. A body that is the fallback alone (a shield that always overrides): "a
  postcondition could not be proved on this return path" at the minimal-interference ensures,
  safe[a] ==> …. A body that is a alone (no shield at all): the same error at the first
  ensures, the line with safe[Shield(safe, a, fallback)].
*/

// BEGIN SPEC
function Shield(safe: seq<bool>, a: nat, fallback: nat): nat
  requires a < |safe| && fallback < |safe| && safe[fallback]
  ensures Shield(safe, a, fallback) < |safe| && safe[Shield(safe, a, fallback)]
  ensures safe[a] ==> Shield(safe, a, fallback) == a
// END SPEC
{
  if safe[a] then a else fallback
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two cases: the proposed action is safe, or it is not. A function body splits on a test with
    an if-then-else expression (R2); the requires lets the test read safe[a] (R1).
H2. Safe: return the proposal unchanged (the second ensures). Unsafe: return the one action you
    know is safe. W1 is the same shape on a speed limit.
H3. if safe[a] then a else …
*/

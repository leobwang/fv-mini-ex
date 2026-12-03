/* Guide for M007 (Ackermann grows).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M007_ackermann_grows/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M007` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ack).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, a lemma call),
and a recursive proof fn on one argument (`decreases n`) as the induction step.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// clock(i, j): a countdown with i laps left and j ticks left in the current lap. Each step counts
// one tick down; when the ticks run out, one lap is spent and the ticks are reset to 5. With no
// laps left it shows j. Every step adds 1. A call keeps i and lowers j, or lowers i and RAISES j
// to 5: the pair (i, j) decreases lexicographically.
pub open spec fn clock(i: nat, j: nat) -> nat
    decreases i, j,
{
    if i == 0 { j } else if j == 0 { 1 + clock((i - 1) as nat, 5) } else { 1 + clock(i, (j - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `decreases i, j,` on a recursive proof fn changes the GOAL LIST: every recursive call adds a
// termination goal, "the arguments (i2, j2) are smaller than (i, j) LEXICOGRAPHICALLY": i2 < i, or
// i2 == i and j2 < j. With `decreases i` alone, the call that keeps i and lowers j fails.
proof fn r1_lex(i: nat, j: nat)
    ensures
        clock(i, j) >= i,
    decreases i,
        j,  // ◀ R1
{
    if i > 0 {
        // ? r1_lex(i, j);
        // ? r1_lex((i - 1) as nat, j + 100);
        if j == 0 {
            r1_lex((i - 1) as nat, 5);
        } else {
            r1_lex(i, (j - 1) as nat);
        }
    }
}

// R2 · a recursive call is the INDUCTION HYPOTHESIS: it changes the CONTEXT by adding the lemma's
// own ensures at the smaller pair. A lexicographic induction may call itself with the first
// argument smaller and the second one anything (here 5, larger than j == 0).
proof fn r2_ih(i: nat, j: nat)
    ensures
        clock(i, j) >= i + j,
    decreases i, j,
{
    if i > 0 {
        if j == 0 {
            // ? assert(clock((i - 1) as nat, 5) >= i + 4);
            r2_ih((i - 1) as nat, 5);  // ◀ R2
        } else {
            r2_ih(i, (j - 1) as nat);  // ◀ R2
        }
    }
}

// R3 · a lemma call's argument may be any spec expression, even a value of a spec fn: the call
// changes the CONTEXT with the ensures at that value. r2_ih(i, clock(i, j)) gives
// clock(i, clock(i, j)) >= i + clock(i, j).
proof fn r3_spec_arg(i: nat, j: nat)
    ensures
        clock(i, clock(i, j)) >= clock(i, j),
{
    // ? assert(clock(i, clock(i, j)) >= clock(i, j));
    r2_ih(i, clock(i, j));  // ◀ R3
}

// R4 · `assert(f(a) == v);` changes the CONTEXT: the verifier unfolds a recursive spec fn ONE level
// per use (fuel 1). clock(1, 0) unfolds to 1 + clock(0, 5), and the new term clock(0, 5) is not
// unfolded again. Mentioning it in an assert unfolds it once more. The argument may be any
// expression, not only a literal.
proof fn r4_unfold()
    ensures
        clock(1, 0) == 6,
{
    // ? assert(clock(1, 0) == 1 + clock(0, 5));
    assert(clock(0, 5) == 5);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: two calls chained. The inner call bounds clock(i, j); the outer call, at the
// value clock(i, j), bounds clock(i, clock(i, j)) in terms of it. Together: transitivity.
proof fn w1_chain(i: nat, j: nat)
    ensures
        clock(i, clock(i, j)) >= 2 * i + j,
{
    r2_ih(i, j);  // ◀ W1
    r2_ih(i, clock(i, j));  // ◀ W1
}

// W2 · R4 + induction on one argument: a closed form for clock(1, j). The base case needs the
// unfold of R4; the step case needs only the induction hypothesis.
proof fn w2_closed_form(j: nat)
    ensures
        clock(1, j) == j + 6,
    decreases j,
{
    if j == 0 {
        assert(clock(0, 5) == 5);  // ◀ W2
    } else {
        w2_closed_form((j - 1) as nat);  // ◀ W2
    }
}

} // verus!

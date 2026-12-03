/* Guide for M002 (Closed spec behind a module).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M002_closed_module/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M002` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (multiples of 3, not evenness).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert, int and nat).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Module `tri` exports a closed predicate mul3(n) ("n is a multiple of 3") and three lemmas about
// it. Inside the module the body `n % 3 == 0` is visible, so the lemmas verify with empty bodies.
// Outside the module only their signatures (requires/ensures) are known.
mod tri {
    use vstd::prelude::*;

    pub closed spec fn mul3(n: int) -> bool {
        n % 3 == 0
    }

    pub proof fn lemma_mul3_zero()
        ensures
            mul3(0),
    {
    }

    pub proof fn lemma_mul3_add3(n: int)
        requires
            mul3(n),
        ensures
            mul3(n + 3),
    {
    }

    pub proof fn lemma_mul3_sub(a: int, b: int)
        requires
            mul3(a),
            mul3(b),
        ensures
            mul3(a - b),
    {
    }
}

use tri::*;

// ==== Part R ==================================================================================

// R1 · `pub closed spec fn` inside a `mod` changes the CONTEXT outside the module: there mul3 is a
// bare name, and its body is not known, not even for 0. The only facts about mul3 are the ensures
// of the module's exported lemmas, added to the context by calling them. `reveal` does not apply:
// an opaque function (`#[verifier::opaque]`) hides its body until `reveal(f);`, while a closed
// one hides it for good outside its module.
proof fn r1_closed()
    ensures
        mul3(0),
{
    // ? assert(0int % 3 == 0);
    // ? assert(mul3(0));
    // ? reveal(mul3);
    lemma_mul3_zero();  // ◀ R1
}

// R2 · calling an exported lemma `l(x);` changes the GOAL LIST and then the CONTEXT: l's requires
// at x become goals at the call, and afterwards l's ensures at x are known. The second call needs
// mul3(n + 3), which only the first call supplies.
proof fn r2_call(n: int)
    requires
        mul3(n),
    ensures
        mul3(n + 6),
{
    // ? lemma_mul3_add3(n + 1);
    lemma_mul3_add3(n);  // ◀ R2
    lemma_mul3_add3(n + 3);  // ◀ R2
}

// R3 · `as int` changes nothing the verifier knows; it makes the call type-check. A nat expression
// such as k or k + 3 stays a nat, and an int parameter rejects it ("expected `int`, found `nat`").
// `x as int` converts. `3 * k as int` parses as `3 * (k as int)`. Subtraction is the exception:
// `k - 1` on nats is already an int, and going back to a nat parameter needs `(k - 1) as nat`.
proof fn r3_cast(k: nat)
    requires
        mul3(k as int),
    ensures
        mul3((k + 3) as int),
{
    // ? lemma_mul3_add3(k);
    lemma_mul3_add3(k as int);  // ◀ R3
}

// R4 · induction: a proof fn that calls itself on a smaller argument. The recursive call changes
// the CONTEXT: it adds the ensures for k - 1 (the induction hypothesis). `decreases k` adds a
// GOAL at each recursive call: the argument must be smaller and stay >= 0, which `k > 0` and
// `(k - 1) as nat` give. The case k == 0 needs no call here: n + 3 * 0 is n, and mul3(n) is required.
proof fn r4_shift(n: int, k: nat)
    requires
        mul3(n),
    ensures
        mul3(n + 3 * k as int),
    decreases k,
{
    if k > 0 {
        // ? r4_shift(n, k);
        // ? r4_shift(n, k - 1);
        // ? assert(mul3(n + 3 * (k - 1)));
        r4_shift(n, (k - 1) as nat);  // ◀ R4
        lemma_mul3_add3(n + 3 * (k - 1));  // ◀ R4
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: mul3(9 * k) by induction on k. The base case k == 0 needs the exported
// lemma (R1): nothing else says mul3(0). The step: the hypothesis at k - 1 (R4), then three calls
// that add 3 each (R2).
proof fn w1_nine(k: nat)
    ensures
        mul3(9 * k as int),
    decreases k,
{
    if k == 0 {
        lemma_mul3_zero();  // ◀ W1
    } else {
        w1_nine((k - 1) as nat);  // ◀ W1
        lemma_mul3_add3(9 * (k - 1));  // ◀ W1
        lemma_mul3_add3(9 * (k - 1) + 3);  // ◀ W1
        lemma_mul3_add3(9 * (k - 1) + 6);  // ◀ W1
    }
}

// W2 · R2 + R3: combine two facts with a two-premise lemma. Get mul3(9 * a) from W1 and
// mul3(3 * b) from R4 (started at 0), then subtract. A fact about mul3(x) serves a goal about
// mul3(y) when the verifier can show x == y by arithmetic: R4 gives mul3(0 + 3 * b), which is the
// mul3(3 * b) that lemma_mul3_sub requires.
proof fn w2_diff(a: nat, b: nat)
    ensures
        mul3(9 * a as int - 3 * b as int),
{
    lemma_mul3_zero();  // ◀ W2
    r4_shift(0, b);  // ◀ W2
    w1_nine(a);  // ◀ W2
    // ? assert(mul3(9 * a as int - 3 * b as int));
    lemma_mul3_sub(9 * a as int, 3 * b as int);  // ◀ W2
}

} // verus!

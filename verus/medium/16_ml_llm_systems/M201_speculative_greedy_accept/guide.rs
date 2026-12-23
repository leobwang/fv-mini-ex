/* Guide for M201 (Greedy speculative decoding round).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M201_speculative_greedy_accept/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M201` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (guests taking seats by a seating
rule pick, and a recorded seating plan; the rule stands in for the model, the plan for the
proposals it is checked against).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants, u32, Vec and v@,
push, spec fn, proof fn, if/else).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Guests arrive one at a time. A seating rule pick, a black box, looks at the seats already taken
// (in arrival order) and returns the next guest's seat. seated(pick, n) is the seats of the first
// n guests: guest i sits at pick(seats of guests 0..i).
pub open spec fn seated(pick: spec_fn(Seq<u32>) -> u32, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let s = seated(pick, (n - 1) as nat);
        s.push(pick(s))
    }
}

// ==== Part R ==================================================================================

// R1 · a `Ghost<spec_fn(Seq<u32>) -> u32>` parameter is a black box. `pick@` is the spec fn and
// `(pick@)(s)` calls it. The verifier knows its values only through `requires`, plus one rule:
// equal arguments give equal values. For two Seq arguments that means a known `s == t`; an
// equality that only holds element by element is not used inside the call until `=~=` proves it.
fn r1_black_box(pick: Ghost<spec_fn(Seq<u32>) -> u32>, taken: &Vec<u32>, seat: u32) -> (r: u32)
    requires
        seat == (pick@)(taken@),  // ◀ R1
    ensures
        r == (pick@)(taken@.subrange(0, taken.len() as int)),
{
    // ? assert(seat == (pick@)(taken@.subrange(0, taken.len() as int)));
    assert(taken@.subrange(0, taken.len() as int) =~= taken@);  // ◀ R1
    seat
}

// R2 · a recursive spec fn over a growing context unfolds ONE level where it is mentioned:
// seated(pick, 2) is known to be seated(pick, 1) plus one seat, but seated(pick, 1) stays folded
// until a line mentions it. Each level needs its own mention (or an induction, R3).
proof fn r2_unfold(pick: spec_fn(Seq<u32>) -> u32)
    ensures
        seated(pick, 2).len() == 2,
{
    // ? assert(seated(pick, 2).len() == 2);
    // ? assert(seated(pick, 2) == seated(pick, 1).push(pick(seated(pick, 1))));
    assert(seated(pick, 0).len() == 0);  // ◀ R2
    assert(seated(pick, 1).len() == 1);  // ◀ R2
}

// R3 · induction: a proof fn with `decreases n` that calls itself on n - 1 changes the CONTEXT:
// after the call its ensures at n - 1 is known, and the one-level unfolding (R2) at n does the
// rest. The base case n == 0 needs nothing when the unfolding alone proves it.
proof fn r3_len(pick: spec_fn(Seq<u32>) -> u32, n: nat)
    ensures
        seated(pick, n).len() == n,
    decreases n,
{
    if n > 0 {
        r3_len(pick, (n - 1) as nat);  // ◀ R3
    }
}

// R4 · exec code calls a lemma inside `proof { }`, passing the spec values of its Ghost
// parameters (`pick@`) and spec casts (`n as nat`). Afterwards the lemma's ensures is known for
// the rest of the function.
fn r4_call(pick: Ghost<spec_fn(Seq<u32>) -> u32>, n: u32) -> (r: u32)
    ensures
        r == seated(pick@, n as nat).len(),
{
    proof {
        r3_len(pick@, n as nat);  // ◀ R4
    }
    n
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: the first m guests sit the same way however many guests come after them:
// seated(pick, m) is the first m seats of seated(pick, n). Induction on n (R3), with the base case
// n == m. Taking the first m seats of seated(pick, n) needs its length (r3_len, called once at n).
proof fn w1_prefix(pick: spec_fn(Seq<u32>) -> u32, m: nat, n: nat)
    requires
        m <= n,
    ensures
        seated(pick, m) == seated(pick, n).subrange(0, m as int),
    decreases n,
{
    r3_len(pick, n);  // ◀ W1
    if n > m {
        w1_prefix(pick, m, (n - 1) as nat);  // ◀ W1
    }
}

// W2 · R1 + R4 + a Seq-equality invariant: copy the first m seats of a recorded plan, then seat
// one more guest by the rule. The loop keeps r@ as ONE Seq equality with the copied part; after
// the loop a lemma call (R4) says that part is seated(pick, m), and the ensures unfolds
// seated(pick, m + 1) one level (R2): the new seat is pick applied to equal arguments (R1).
fn w2_one_more(pick: Ghost<spec_fn(Seq<u32>) -> u32>, plan: &Vec<u32>, m: usize, seat: u32) -> (r: Vec<u32>)
    requires
        plan@ == seated(pick@, plan.len() as nat),
        m <= plan.len(),
        seat == (pick@)(plan@.subrange(0, m as int)),
    ensures
        r@ == seated(pick@, m as nat + 1),
{
    let mut r: Vec<u32> = Vec::new();
    for i in 0..m
        invariant
            m <= plan.len(),
            r@ == plan@.subrange(0, i as int),  // ◀ W2
    {
        r.push(plan[i]);
    }
    proof {
        w1_prefix(pick@, m as nat, plan.len() as nat);  // ◀ W2
    }
    r.push(seat);
    r
}

} // verus!

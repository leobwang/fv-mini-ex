/* Guide for H104 (Seccomp classic-BPF filter verifier).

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
  - From a terminal: `tools/check-file verus/hard/15_security_sandboxing_crypto_arithmetic/H104_seccomp_bpf_filter_verifier/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H104` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a jump-offset table, and a
fuel-independence proof instead of a halting proof).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/u32/u64/usize, Vec
and v@, spec fn, proof fn, enums and `is`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A hop list: a toy program whose cells are Ops. Emit(k) goes on to the next cell, Hop(k) skips
// k cells (to pc + 1 + k, always forward), End stops. mv(s, pc) is one move from cell pc: Stop,
// Bad (pc outside s), or To(the next pc). go(s, pc, fuel) makes at most fuel moves: Some(the
// cell where it stopped), or None on Bad or when the fuel runs out. good(s) is a static check:
// s is nonempty, ends in End, and every hop lands inside s.
#[derive(Clone, Copy)]
pub enum Op {
    Emit(u8),
    Hop(u8),
    End,
}

pub enum Move {
    Stop,
    Bad,
    To(int),
}

pub open spec fn small(o: Op) -> bool {
    match o {
        Op::Emit(k) => k < 10,
        Op::Hop(k) => k % 2 == 0,
        Op::End => true,
    }
}

pub open spec fn tiny(x: u8) -> bool {
    x < 10
}

pub open spec fn hop_ok(n: int, pc: int, o: Op) -> bool {
    match o {
        Op::Hop(k) => pc + 1 + k < n,
        _ => true,
    }
}

pub open spec fn good(s: Seq<Op>) -> bool {
    &&& s.len() >= 1
    &&& s.last() is End
    &&& forall|pc: int| 0 <= pc < s.len() ==> #[trigger] hop_ok(s.len() as int, pc, s[pc])
}

pub open spec fn mv(s: Seq<Op>, pc: int) -> Move {
    if 0 <= pc < s.len() {
        match s[pc] {
            Op::Emit(_) => Move::To(pc + 1),
            Op::Hop(k) => Move::To(pc + 1 + k),
            Op::End => Move::Stop,
        }
    } else {
        Move::Bad
    }
}

pub open spec fn go(s: Seq<Op>, pc: int, fuel: nat) -> Option<int>
    decreases fuel,
{
    if fuel == 0 {
        None
    } else {
        match mv(s, pc) {
            Move::Stop => Some(pc),
            Move::Bad => None,
            Move::To(q) => go(s, q, (fuel - 1) as nat),
        }
    }
}

// lands(n, j, off): a jump at index j with offset off lands inside a table of n entries.
pub open spec fn lands(n: int, j: int, off: u32) -> bool {
    j + 1 + off < n
}

// ==== Part R ==================================================================================

// R1 · an exec `match` on an enum value changes the CONTEXT: in each arm the verifier knows the
// value is that variant with those fields (o == Op::Hop(k)), so `b == small(o)` becomes that arm's
// own formula. Mirror the spec's match arm by arm; a `_ =>` arm covers the variants not listed.
fn r1_small(o: Op) -> (b: bool)
    ensures
        b == small(o),
{
    match o {
        Op::Emit(k) => k < 10,  // ◀ R1
        Op::Hop(k) => {
            // ? assert(o == Op::Hop(k));
            k % 2 == 0
        },
        _ => true,
    }
}

// R2 · an exec sum adds an OVERFLOW goal, and Verus checks a usize at 32 bits as well as at 64.
// So `pc + 1 + (k as usize)` with k: u32 can overflow. Widened to u64 every operand is far below
// 2^64 once a `requires` bounds n (and so pc); without that bound pc as u64 can be near 2^64 too.
fn r2_lands(pc: usize, n: usize, k: u32) -> (b: bool)
    requires
        pc < n,
        n <= 1000,  // ◀ R2
    ensures
        b == (pc + 1 + k < n),
{
    // ? let bad = pc + 1 + (k as usize);
    (pc as u64) + 1 + (k as u64) < (n as u64)
}

// R3 · a checker loop changes the GOAL LIST. To answer `r == forall|j| … P(j)`, the loop keeps
// "every entry checked so far passes" as an invariant: at the end, `true` follows from it at
// i == v.len(). An early `return false` must prove the forall is false: the verifier needs the
// entry where P fails, as the forall's trigger term. Assert it (here `!tiny(v@[i])`); a helper fn
// whose ensures mentions that term does the same.
fn r3_all_tiny(v: &Vec<u8>) -> (r: bool)
    ensures
        r == forall|j: int| 0 <= j < v.len() ==> #[trigger] tiny(v@[j]),
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> #[trigger] tiny(v@[j]),  // ◀ R3
    {
        if v[i] >= 10 {
            assert(!tiny(v@[i as int]));  // ◀ R3
            return false;
        }
    }
    true
}

// R4 · a `let` above a loop is forgotten inside it, like the function's `requires` (CONTEXT): the
// body sees only the invariant. `let n = v.len()` then `for i in 0..n` needs `n == v.len()`
// restated, or v[i] is not known to be in bounds.
fn r4_restate(v: &Vec<u8>) -> (r: bool)
    ensures
        r == forall|j: int| 0 <= j < v.len() ==> #[trigger] tiny(v@[j]),
{
    let n = v.len();
    for i in 0..n
        invariant
            n == v.len(),  // ◀ R4
            forall|j: int| 0 <= j < i ==> #[trigger] tiny(v@[j]),
    {
        if v[i] >= 10 {
            assert(!tiny(v@[i as int]));
            return false;
        }
    }
    true
}

// R5 · asserting a forall's trigger term changes the CONTEXT. good(s) contains
// forall|pc| … #[trigger] hop_ok(s.len(), pc, s[pc]): the solver uses it only for hop_ok terms
// that occur. The ensures below mentions s[pc]->Hop_0, never hop_ok, so the forall stays unused.
// The assert creates the term: it is proved from the forall, then hop_ok's match unfolds.
proof fn r5_inside(s: Seq<Op>, pc: int)
    requires
        good(s),
        0 <= pc < s.len(),
        s[pc] is Hop,
    ensures
        pc + 1 + s[pc]->Hop_0 < s.len(),
{
    // ? assert(pc + 1 + s[pc]->Hop_0 < s.len());
    assert(hop_ok(s.len() as int, pc, s[pc]));  // ◀ R5
}

// R6 · a recursive proof fn that follows the spec's match changes the GOAL LIST. go makes one
// move and recurses on the rest, so the proof matches on the same move, mv(s, pc), and in the
// To(q) arm calls itself at q with fuel - 1: that call is the induction hypothesis. Each call
// adds the goal that the decreases measure shrinks.
proof fn r6_forward(s: Seq<Op>, pc: int, fuel: nat)
    ensures
        go(s, pc, fuel) is Some ==> go(s, pc, fuel)->0 >= pc,
    decreases fuel,
{
    if fuel > 0 {
        match mv(s, pc) {
            Move::To(q) => {
                // ? assert(mv(s, pc) == Move::To(q));
                // ? r6_forward(s, pc, fuel);
                r6_forward(s, q, (fuel - 1) as nat);  // ◀ R6
            },
            _ => {},
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: a jump-offset table t, where t[j] is a jump from j to j + 1 + t[j]. Check
// that every jump lands inside the table: the u64 sum (R2), the checker loop (R3) with n and its
// bound restated (R4). The loop test is u64 arithmetic, not the trigger term lands(…), so the
// early return asserts the failing entry's term, as in R3.
fn w1_offsets_inside(t: &Vec<u32>) -> (r: bool)
    requires
        t.len() <= 1000,
    ensures
        r == forall|j: int| 0 <= j < t.len() ==> #[trigger] lands(t.len() as int, j, t@[j]),
{
    let n = t.len();
    for j in 0..n
        invariant
            n == t.len(),  // ◀ W1
            n <= 1000,  // ◀ W1
            forall|x: int| 0 <= x < j ==> #[trigger] lands(n as int, x, t@[x]),  // ◀ W1
    {
        if (j as u64) + 1 + (t[j] as u64) >= (n as u64) {
            assert(!lands(n as int, j as int, t@[j as int]));  // ◀ W1
            return false;
        }
    }
    true
}

// W2 · R5 + R6: on a good hop list, the fuel does not matter once it covers the cells left:
// go(s, pc, f1) == go(s, pc, f2) whenever both are >= s.len() - pc. Every move goes forward, so
// that requires survives one move (f1 - 1 >= s.len() - q); it is what the induction needs, and
// the measure can be s.len() - pc (as here) or f1. R5's assert gives hop_ok at pc, and so q > pc
// and q < s.len() for the recursive call (R6).
proof fn w2_fuel_free(s: Seq<Op>, pc: int, f1: nat, f2: nat)
    requires
        good(s),
        0 <= pc < s.len(),
        f1 >= s.len() - pc,
        f2 >= s.len() - pc,
    ensures
        go(s, pc, f1) == go(s, pc, f2),
    decreases s.len() - pc,
{
    assert(hop_ok(s.len() as int, pc, s[pc]));  // ◀ W2
    match mv(s, pc) {
        Move::To(q) => {
            w2_fuel_free(s, q, (f1 - 1) as nat, (f2 - 1) as nat);  // ◀ W2
        },
        _ => {},
    }
}

} // verus!

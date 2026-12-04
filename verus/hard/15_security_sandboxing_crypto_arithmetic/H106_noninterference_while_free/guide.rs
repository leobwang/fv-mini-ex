/* Guide for H106 (Noninterference for a while-free language).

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
  - From a terminal: `tools/check-file verus/hard/15_security_sandboxing_crypto_arithmetic/H106_noninterference_while_free/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H106` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
  - `./check verus H106` prints only the last 25 lines of Verus's output, which can cut off the
    error line and the top of the ✔/✘ tree. `./check -v verus H106` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (registers split by a number
lim, not by a label table; no pc).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, match, Box, Vec and v@), and a
recursive spec fn over an enum with `decreases`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A register file r is a spec_fn(nat) -> int: register z holds r(z). Registers below a number lim
// are the "shown" ones (the outputs someone reads); the rest are scratch.
// A Term is a small number, a register, or the larger of two terms.
enum Term {
    Num(u8),
    Reg(usize),
    Max(Box<Term>, Box<Term>),
}

// A Prog does nothing, sets one register, runs two programs in order, or picks one of two
// programs by a guard term (nonzero: the first).
enum Prog {
    Nop,
    Set(usize, Term),
    Then(Box<Prog>, Box<Prog>),
    Pick(Term, Box<Prog>, Box<Prog>),
}

spec fn val(t: Term, r: spec_fn(nat) -> int) -> int
    decreases t,
{
    match t {
        Term::Num(n) => n as int,
        Term::Reg(k) => r(k as nat),
        Term::Max(a, b) => if val(*a, r) >= val(*b, r) { val(*a, r) } else { val(*b, r) },
    }
}

// put(r, k, v): the register file r with register k set to v, every other register unchanged.
spec fn put(r: spec_fn(nat) -> int, k: nat, v: int) -> spec_fn(nat) -> int {
    |z: nat| if z == k { v } else { r(z) }
}

// exec(p, r): the register file after running p from r. No loops, so it is total.
spec fn exec(p: Prog, r: spec_fn(nat) -> int) -> spec_fn(nat) -> int
    decreases p,
{
    match p {
        Prog::Nop => r,
        Prog::Set(k, t) => put(r, k as nat, val(t, r)),
        Prog::Then(p1, p2) => exec(*p2, exec(*p1, r)),
        Prog::Pick(g, p1, p2) => if val(g, r) != 0 { exec(*p1, r) } else { exec(*p2, r) },
    }
}

// below(z, lim): register z is shown. A spec fn of its own, so that same_below's forall has a
// trigger: Verus does not pick r1(z), the call of a spec_fn value, as a trigger by itself.
spec fn below(z: nat, lim: nat) -> bool {
    z < lim
}

// same_below(lim, r1, r2): the two register files agree on every shown register.
spec fn same_below(lim: nat, r1: spec_fn(nat) -> int, r2: spec_fn(nat) -> int) -> bool {
    forall|z: nat| below(z, lim) ==> r1(z) == r2(z)
}

// reads_below(t, lim): t reads only shown registers.
spec fn reads_below(t: Term, lim: nat) -> bool
    decreases t,
{
    match t {
        Term::Num(_) => true,
        Term::Reg(k) => k < lim,
        Term::Max(a, b) => reads_below(*a, lim) && reads_below(*b, lim),
    }
}

// writes_from(p, lim): p sets only scratch registers.
spec fn writes_from(p: Prog, lim: nat) -> bool
    decreases p,
{
    match p {
        Prog::Nop => true,
        Prog::Set(k, _) => k >= lim,
        Prog::Then(p1, p2) => writes_from(*p1, lim) && writes_from(*p2, lim),
        Prog::Pick(_, p1, p2) => writes_from(*p1, lim) && writes_from(*p2, lim),
    }
}

// tidy(p, lim, inside): every Set that sits inside some Pick writes a scratch register. The
// flag `inside` says whether p itself sits inside a Pick; it becomes true at each Pick.
spec fn tidy(p: Prog, lim: nat, inside: bool) -> bool
    decreases p,
{
    match p {
        Prog::Nop => true,
        Prog::Set(k, _) => !inside || k >= lim,
        Prog::Then(p1, p2) => tidy(*p1, lim, inside) && tidy(*p2, lim, inside),
        Prog::Pick(_, p1, p2) => tidy(*p1, lim, true) && tidy(*p2, lim, true),
    }
}

// safe(p, lim): every guard reads only shown registers, and every Set of a shown register
// computes its value from shown registers.
spec fn safe(p: Prog, lim: nat) -> bool
    decreases p,
{
    match p {
        Prog::Nop => true,
        Prog::Set(k, t) => k >= lim || reads_below(t, lim),
        Prog::Then(p1, p2) => safe(*p1, lim) && safe(*p2, lim),
        Prog::Pick(g, p1, p2) => reads_below(g, lim) && safe(*p1, lim) && safe(*p2, lim),
    }
}

// ==== Part R ==================================================================================

// R1 · a proof by STRUCTURAL INDUCTION changes the GOAL LIST: `decreases t` and a match on t. In
// the Max arm the recursive calls on *a and *b are the induction hypotheses: each adds its ensures
// for that child to the CONTEXT. A call on t itself is not smaller, so it is rejected. The other
// arms need no call: val unfolds one level by itself on a known constructor.
proof fn r1_val_same(t: Term, r1: spec_fn(nat) -> int, r2: spec_fn(nat) -> int, lim: nat)
    requires
        reads_below(t, lim),
        same_below(lim, r1, r2),
    ensures
        val(t, r1) == val(t, r2),
    decreases t,
{
    match t {
        Term::Max(a, b) => {
            // ? r1_val_same(t, r1, r2, lim);
            // ? assert(val(*a, r1) == val(*a, r2));
            r1_val_same(*a, r1, r2, lim);  // ◀ R1
            r1_val_same(*b, r1, r2, lim);  // ◀ R1
        },
        Term::Reg(k) => {
            // ? assert(r1(k as nat) == r2(k as nat));
            assert(below(k as nat, lim));  // ◀ R2
        },
        _ => {},
    }
}

// R2 · a forall FACT in the CONTEXT (here same_below's, once it is unfolded) is used only at a
// term that matches its trigger, below(z, lim). In the Reg arm the context knows k < lim, but
// no term below(k, lim): the forall stays unused and r1(k) == r2(k) is unknown. Asserting
// below(k, lim) puts the term there, and the forall fires at k. (The step is in R1's Reg arm.)

// R3 · a spec_fn value r is a function: r(z) reads it, and a closure |z: nat| … builds one. put
// unfolds by itself, so reading put(r, k, v) at k, or at any other register, needs no step. A
// forall GOAL such as same_below(lim, r, put(r, k, v)) is proved for an arbitrary z with
// below(z, lim), and z < lim <= k gives z != k.
proof fn r3_put(r: spec_fn(nat) -> int, k: nat, v: int, lim: nat)
    requires
        lim <= k,
    ensures
        same_below(lim, r, put(r, k, v)),
{
    // ? assert(put(r, k, v)(k) == v);
    // ? assert(same_below(lim + 1, r, put(r, k, v)));
}

// R4 · an induction hypothesis AT ANOTHER REGISTER FILE changes the CONTEXT: r is a parameter, so
// each recursive call picks its own. For Then(p1, p2), p2 runs from exec(*p1, r), so the call on
// *p2 is made there; the facts about r and exec(*p1, r) chain by themselves. Pick does not know
// which branch runs, so it calls the lemma on both.
proof fn r4_frame(p: Prog, r: spec_fn(nat) -> int, lim: nat)
    requires
        writes_from(p, lim),
    ensures
        same_below(lim, r, exec(p, r)),
    decreases p,
{
    match p {
        Prog::Then(p1, p2) => {
            r4_frame(*p1, r, lim);  // ◀ R4
            r4_frame(*p2, exec(*p1, r), lim);  // ◀ R4
        },
        Prog::Pick(_, q1, q2) => {
            r4_frame(*q1, r, lim);  // ◀ R4
            r4_frame(*q2, r, lim);  // ◀ R4
        },
        _ => {},
    }
}

// R5 · a lemma call inside `if c { … }` changes the CONTEXT only in that branch, and its requires
// is a GOAL only there. Here r1_val_same needs reads_below(u, lim), which the requires gives only
// when k is shown. A scratch k needs no lemma: put at k >= lim leaves every shown register as it
// was in both files.
proof fn r5_set(k: usize, u: Term, r1: spec_fn(nat) -> int, r2: spec_fn(nat) -> int, lim: nat)
    requires
        k >= lim || reads_below(u, lim),
        same_below(lim, r1, r2),
    ensures
        same_below(lim, exec(Prog::Set(k, u), r1), exec(Prog::Set(k, u), r2)),
{
    // ? r1_val_same(u, r1, r2, lim);
    if k < lim {
        r1_val_same(u, r1, r2, lim);  // ◀ R5
    }
}

// R6 · a TWO-RUN fact from a ONE-RUN lemma: call it once per run. Each call adds "this run left
// the shown registers as they were" to the CONTEXT; with same_below(lim, r1, r2) the three
// foralls chain by themselves (all three are triggered by below(z, lim)). No induction here, so
// the two runs may take different branches of a Pick.
proof fn r6_both(p: Prog, r1: spec_fn(nat) -> int, r2: spec_fn(nat) -> int, lim: nat)
    requires
        writes_from(p, lim),
        same_below(lim, r1, r2),
    ensures
        same_below(lim, exec(p, r1), exec(p, r2)),
{
    // ? assert(same_below(lim, r1, exec(p, r1)));
    r4_frame(p, r1, lim);  // ◀ R6
    r4_frame(p, r2, lim);  // ◀ R6
}

// R7 · an exec fn that recurses over a Box enum BY REFERENCE: with t: &Term, the children in a
// match are &Box<Term>, and a recursive call takes them as they are. `decreases t` adds a
// termination goal at each recursive call (GOAL LIST); a call on t itself is rejected. Each
// call's ensures is known afterwards, so `&&` of the two calls needs no proof.
fn r7_reads_below_e(t: &Term, lim: usize) -> (b: bool)
    ensures
        b == reads_below(*t, lim as nat),
    decreases t,
{
    match t {
        Term::Num(_) => true,
        Term::Reg(k) => *k < lim,
        Term::Max(a, b) => {
            // ? let again = r7_reads_below_e(t, lim);
            r7_reads_below_e(a, lim) && r7_reads_below_e(b, lim)
        },
    }
}

// R8 · `A && B` (and `A || B`) in exec code evaluates B knowing A (knowing !A for ||). So the
// range test goes FIRST: in `x < f.len() && f[x]` the read's GOAL x < f.len() is known. A
// flag table read alone has that goal open.
fn r8_flag(f: &Vec<bool>, x: usize) -> (b: bool)
    ensures
        b == (x < f.len() && f[x as int]),
{
    // ? let bad = f[x];
    x < f.len() && f[x]
}

// R9 · a spec fn with an extra parameter (tidy's flag `inside`) is computed by an exec fn with the
// same parameter, which each arm passes on or changes as the spec does. The entry point fixes
// the starting value: its ensures says which one, and any other value is a different spec.
fn r9_tidy_e(p: &Prog, lim: usize, inside: bool) -> (b: bool)
    ensures
        b == tidy(*p, lim as nat, inside),
    decreases p,
{
    match p {
        Prog::Nop => true,
        Prog::Set(k, _) => !inside || *k >= lim,
        Prog::Then(p1, p2) => r9_tidy_e(p1, lim, inside) && r9_tidy_e(p2, lim, inside),
        Prog::Pick(_, p1, p2) => r9_tidy_e(p1, lim, true) && r9_tidy_e(p2, lim, true),
    }
}

fn r9_tidy(p: &Prog, lim: usize) -> (b: bool)
    ensures
        b == tidy(*p, lim as nat, false),
{
    // ? return r9_tidy_e(p, lim, true);
    r9_tidy_e(p, lim, false)
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + R5: a TWO-RUN induction. Two register files that agree on the shown registers,
// run through the same safe program, still agree on them. Set: R5. Then: the call on *p1 relates
// the two middle files, and the call on *p2 is made at those two middle files (R4) and needs
// what the first call gave. Pick: the guard reads only shown registers, so R1 makes it equal in
// both runs; then both runs take the same branch, and the calls on the branches relate them.
proof fn w1_safe(p: Prog, r1: spec_fn(nat) -> int, r2: spec_fn(nat) -> int, lim: nat)
    requires
        safe(p, lim),
        same_below(lim, r1, r2),
    ensures
        same_below(lim, exec(p, r1), exec(p, r2)),
    decreases p,
{
    match p {
        Prog::Nop => {},
        Prog::Set(k, t) => {
            r5_set(k, t, r1, r2, lim);  // ◀ W1
        },
        Prog::Then(p1, p2) => {
            w1_safe(*p1, r1, r2, lim);  // ◀ W1
            w1_safe(*p2, exec(*p1, r1), exec(*p1, r2), lim);  // ◀ W1
        },
        Prog::Pick(g, q1, q2) => {
            r1_val_same(g, r1, r2, lim);  // ◀ W1
            w1_safe(*q1, r1, r2, lim);  // ◀ W1
            w1_safe(*q2, r1, r2, lim);  // ◀ W1
        },
    }
}

} // verus!

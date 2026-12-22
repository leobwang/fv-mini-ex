/* Guide for H162 (Expression compiler to a stack machine).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors) shows
    which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/06_heap_data_structures/H162_expression_compiler/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H162` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your finished problem.rs to any path, delete the step
    there, and run `tools/check-file <copy>` (same as `./check -v --scratch <copy>`).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a robot on a line, no stack).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, enums and
`match`, recursive spec fns, proof fns by induction with `decreases`, `&mut` with old/final,
`=~=`), Box data (M076), and a forall fact firing only at its trigger.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A robot stands at an integer position. Go(k) moves it k forward, Ride(b) takes bus b, which
// moves it line(b), and Flip sends it from position p to -p.
enum Cmd {
    Go(u32),
    Ride(u8),
    Flip,
}

spec fn act(c: Cmd, at: int, line: spec_fn(u8) -> int) -> int {
    match c {
        Cmd::Go(k) => at + k,
        Cmd::Ride(b) => at + line(b),
        Cmd::Flip => -at,
    }
}

// walk(cs, at, line) = where the robot ends when it starts at `at` and obeys cs from the FRONT:
// the first command changes the start, then the rest is walked.
spec fn walk(cs: Seq<Cmd>, at: int, line: spec_fn(u8) -> int) -> int
    decreases cs.len(),
{
    if cs.len() == 0 { at } else { walk(cs.drop_first(), act(cs[0], at, line), line) }
}

// A pile of stones: one stone with a weight, or two piles side by side.
enum Pile {
    Stone(u32),
    Join(Box<Pile>, Box<Pile>),
}

// The weights from left to right.
spec fn weights(p: Pile) -> Seq<u32>
    decreases p,
{
    match p {
        Pile::Stone(w) => seq![w],
        Pile::Join(l, r) => weights(*l) + weights(*r),
    }
}

// ==== Part R ==================================================================================

// R1 · an exec fn that recurses over `&Pile` and writes into one `out: &mut Vec` changes the
// CONTEXT at each recursive call: the caller learns only what the ensures say about
// old(out) and final(out). So the ensures must say what was there BEFORE as well as what was
// added; the two calls then chain, the second starting from what the first left.
fn r1_weigh(p: &Pile, out: &mut Vec<u32>)
    ensures
        final(out)@ == old(out)@ + weights(*p),
    decreases p,
{
    match p {
        Pile::Stone(w) => {
            out.push(*w);
        },
        Pile::Join(l, r) => {
            r1_weigh(l, out);
            // ? assert(out@ == old(out)@ + weights(**l));
            // ? assert(out@ == weights(**l));
            r1_weigh(r, out);  // ◀ R1
        },
    }
}

// R2 · `reveal_with_fuel(walk, 2);` changes the CONTEXT: walk now unfolds two levels, not one.
// A one-command list needs two: one for the command, one for the empty rest.
proof fn r2_one(c: Cmd, at: int, line: spec_fn(u8) -> int)
    ensures
        walk(seq![c], at, line) == act(c, at, line),
{
    reveal_with_fuel(walk, 2);  // ◀ R2
}

// R3 · induction on a function that peels the FRONT while the change is at the BACK. The step
// needs two things: the shape of the shorter list (`=~=`), and the hypothesis at the start that
// the first command leaves, not at `at`. `at` is a parameter, so the call may change it.
proof fn r3_append(a: Seq<Cmd>, b: Seq<Cmd>, at: int, line: spec_fn(u8) -> int)
    ensures
        walk(a + b, at, line) == walk(b, walk(a, at, line), line),
    decreases a.len(),
{
    if a.len() == 0 {
        // ? assert(a + b == b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);  // ◀ R3
        // ? r3_append(a.drop_first(), b, at, line); assert(walk(a + b, at, line) == walk(b, walk(a, at, line), line));
        r3_append(a.drop_first(), b, act(a[0], at, line), line);  // ◀ R3
    }
}

// R4 · `assert forall|at, line| F by { … }` changes the CONTEXT: it proves F for an arbitrary
// start and an arbitrary bus map (a spec_fn, quantified like any value). A step that is needed
// for each start and map goes inside the block, where the block's own `at` and `line` exist.
fn r4_go_ride() -> (out: Vec<Cmd>)
    ensures
        forall|at: int, line: spec_fn(u8) -> int| #[trigger] walk(out@, at, line) == at + 5 + line(2),
{
    let mut out: Vec<Cmd> = Vec::new();
    out.push(Cmd::Go(5));
    out.push(Cmd::Ride(2));
    proof {
        assert forall|at: int, line: spec_fn(u8) -> int| #[trigger] walk(out@, at, line) == at + 5 + line(2) by {
            reveal_with_fuel(walk, 3);  // ◀ R4
        }
    }
    out
}

// R5 · how much a claim about runs says depends on what it quantifies over. A `forall` over starts
// and maps fires at its trigger for whichever start and map the caller needs (first lemma). A
// claim about start 0 only says nothing about a robot that is already somewhere else (second).
proof fn r5_every_start(cs: Seq<Cmd>, m: spec_fn(u8) -> int)
    requires
        forall|at: int, line: spec_fn(u8) -> int| #[trigger] walk(cs, at, line) == at + 5 + line(2),
{
    // ? assert(walk(cs, 7, m) == 12 + m(2));
}

proof fn r5_zero_only(cs: Seq<Cmd>, m: spec_fn(u8) -> int)
    requires
        forall|line: spec_fn(u8) -> int| #[trigger] walk(cs, 0, line) == 5 + line(2),
{
    // ? assert(walk(cs, 0, m) == 5 + m(2));
    // ? assert(walk(cs, 9, m) == 14 + m(2));
}

// R6 · `let ghost before = out@;` names the list as it is now, for proof code. After the push,
// `out@` is the new list; the lemma is about the old one, so it needs the name.
fn r6_snapshot(out: &mut Vec<Cmd>, Ghost(at): Ghost<int>, Ghost(m): Ghost<spec_fn(u8) -> int>)
    ensures
        walk(final(out)@, at, m) == -walk(old(out)@, at, m),
{
    let ghost before = out@;
    out.push(Cmd::Flip);
    proof {
        assert(out@ =~= before + seq![Cmd::Flip]);  // ◀ R6
        r3_append(before, seq![Cmd::Flip], at, m);  // ◀ R6
        r2_one(Cmd::Flip, walk(before, at, m), m);  // ◀ R6
        // ? assert(walk(out@, at, m) == -walk(out@, at, m));
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4 + R6 in a loop: n times "Go 2". The invariant is a claim for every start
// and every map; each pass names the list, pushes, and re-proves the claim with one
// `assert forall` whose block calls the lemmas at the block's variables.
fn w1_march(n: u32) -> (out: Vec<Cmd>)
    ensures
        forall|at: int, line: spec_fn(u8) -> int| #[trigger] walk(out@, at, line) == at + 2 * n,
{
    let mut out: Vec<Cmd> = Vec::new();
    for i in 0..n
        invariant
            forall|at: int, line: spec_fn(u8) -> int| #[trigger] walk(out@, at, line) == at + 2 * i,  // ◀ W1
    {
        let ghost before = out@;
        out.push(Cmd::Go(2));
        proof {
            assert forall|at: int, line: spec_fn(u8) -> int| #[trigger] walk(out@, at, line) == at + 2 * (i + 1) by {
                assert(out@ =~= before + seq![Cmd::Go(2)]);  // ◀ W1
                r3_append(before, seq![Cmd::Go(2)], at, line);  // ◀ W1
                r2_one(Cmd::Go(2), walk(before, at, line), line);  // ◀ W1
            }
        }
    }
    out
}

} // verus!

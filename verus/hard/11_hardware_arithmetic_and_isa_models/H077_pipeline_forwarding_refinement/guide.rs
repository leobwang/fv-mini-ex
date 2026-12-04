/* Guide for H077 (Pipelined datapath with forwarding refines the ISA).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove. A spec fn built from `&&&` parts is expanded part by part.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/11_hardware_arithmetic_and_isa_models/H077_pipeline_forwarding_refinement/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H077` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an adder fed through a line
of two slots; no instructions, no registers).
Assumed: Verus basics (proof fn, requires/ensures, structs, enums and Option, spec fn, `decreases`
on a recursive proof fn), and this topic's clocked model: a frozen one-step spec fn and a run
that applies it k times, the LAST step outermost (M134, M138).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// The spec machine: Acc adds input xs[i] to total and moves on to i + 1. Past the last input it
// stays put. adds(xs, a, n) is n steps of it, built like the exercise's runs: the LAST step is
// applied to the first n - 1.
pub struct Acc {
    pub total: int,
    pub i: nat,
}

pub open spec fn add(xs: Seq<int>, a: Acc) -> Acc {
    if a.i < xs.len() { Acc { total: a.total + xs[a.i as int], i: a.i + 1 } } else { a }
}

pub open spec fn adds(xs: Seq<int>, a: Acc, n: nat) -> Acc
    decreases n,
{
    if n == 0 { a } else { add(xs, adds(xs, a, (n - 1) as nat)) }
}

// The implementation: the same adder, fed through a line of two slots. A slot holds the index
// of an input on its way to the adder, or None (an empty slot). Each tick adds the input in
// `second`, moves `first` into `second`, and reads input `next` into `first` (past the last
// input, `first` gets None). ticks(xs, l, n) is n ticks; start(t) is the empty line.
pub struct Line {
    pub total: int,
    pub next: nat,
    pub first: Option<nat>,
    pub second: Option<nat>,
}

pub open spec fn tick(xs: Seq<int>, l: Line) -> Line {
    Line {
        total: match l.second {
            Some(k) => l.total + xs[k as int],
            None => l.total,
        },
        second: l.first,
        first: if l.next < xs.len() { Some(l.next) } else { None },
        next: if l.next < xs.len() { l.next + 1 } else { l.next },
    }
}

pub open spec fn ticks(xs: Seq<int>, l: Line, n: nat) -> Line
    decreases n,
{
    if n == 0 { l } else { tick(xs, ticks(xs, l, (n - 1) as nat)) }
}

pub open spec fn start(t: int) -> Line {
    Line { total: t, next: 0, first: None, second: None }
}

// front(l): the oldest input in the line (next when the line is empty). held(l): how many
// slots are full. view(l): the line seen as the spec machine, by adding up what it still holds.
pub open spec fn front(l: Line) -> nat {
    match l.second {
        Some(k) => k,
        None => match l.first {
            Some(k) => k,
            None => l.next,
        },
    }
}

pub open spec fn held(l: Line) -> nat {
    (if l.second is Some { 1nat } else { 0nat }) + (if l.first is Some { 1nat } else { 0nat })
}

pub open spec fn view(xs: Seq<int>, l: Line) -> Acc {
    adds(xs, Acc { total: l.total, i: front(l) }, held(l))
}

// good(xs, l): next is a real position, and the slots hold consecutive inputs that end just
// before next (an empty slot is skipped). R1 builds it; the later entries use it.
pub open spec fn good(xs: Seq<int>, l: Line) -> bool {
    let after_second = match l.first {
        Some(k) => k,
        None => l.next,
    };
    &&& l.next <= xs.len()
    &&& l.first matches Some(k) ==> k + 1 == l.next
    &&& l.second matches Some(k) ==> k + 1 == after_second
}

// ==== Part R ==================================================================================

// R1 · an invariant written as `&&&` parts, one `o matches Some(x) ==> P(x)` per Option field,
// changes the GOAL of a one-tick lemma into one goal per part. tick is not recursive, so the
// solver opens it and splits its cases (each slot full or empty, input left or not) by itself:
// the lemma needs no proof text, only parts that together say enough. When they do not, the
// ✔/✘ tree marks the part of the NEW state that fails. A part that looks redundant can be what
// another part needs: here the first slot's part holds by itself; it is there because the second
// slot's part needs it.
pub open spec fn r1_chain(l: Line) -> bool {
    let after_second = match l.first {
        Some(k) => k,
        None => l.next,
    };
    &&& l.first matches Some(k) ==> k + 1 == l.next  // ◀ R1
    &&& l.second matches Some(k) ==> k + 1 == after_second
}

proof fn r1_tick_keeps(xs: Seq<int>, l: Line)
    requires
        r1_chain(l),
    ensures
        r1_chain(tick(xs, l)),
{
    // ? assert(l.first->0 + 1 == l.next);
}

// R2 · a lemma about every state reached from the start, good(ticks(start(t), n)), changes the
// CONTEXT by induction on n: the call at n - 1 gives good one tick earlier, and the one-tick
// step itself is again the solver's case split (as in R1). The base, the empty line, needs
// nothing.
proof fn r2_run_good(xs: Seq<int>, t: int, n: nat)
    ensures
        good(xs, ticks(xs, start(t), n)),
    decreases n,
{
    if n > 0 {
        r2_run_good(xs, t, (n - 1) as nat);  // ◀ R2
    }
}

// R3 · moving one step from the end of a run to its front, adds(add(a), n) == adds(a, n + 1),
// changes the CONTEXT. adds peels its LAST step, so this needs induction on n. In the base,
// adds(a, 1) unfolds to add(adds(a, 0)), and that inner call stays folded until a line
// mentions it (default fuel 1).
proof fn r3_shift(xs: Seq<int>, a: Acc, n: nat)
    ensures
        adds(xs, add(xs, a), n) == adds(xs, a, n + 1),
    decreases n,
{
    if n > 0 {
        r3_shift(xs, a, (n - 1) as nat);  // ◀ R3
    } else {
        assert(adds(xs, a, 0) == a);  // ◀ R3
    }
}

// R4 · restarting the view after the oldest input is added changes the CONTEXT: view(l) runs
// the spec machine from (total, front(l)) over held(l) inputs; R3 at that state rewrites it as
// held(l) - 1 inputs from the state one add later. good puts front(l) below xs.len(), so that
// add really adds.
proof fn r4_retire(xs: Seq<int>, l: Line)
    requires
        good(xs, l),
        l.second is Some,
    ensures
        view(xs, l) == adds(xs, Acc { total: l.total + xs[front(l) as int], i: front(l) + 1 },
            (held(l) - 1) as nat),
{
    // ? assert(front(l) < xs.len());
    r3_shift(xs, Acc { total: l.total, i: front(l) }, (held(l) - 1) as nat);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R4: one tick of a reached line, seen through view, while inputs are left: it is one
// add of the spec machine (commute). R2 gives good at the reached state; when the second slot
// is full, R4 restarts view one input later, which is where view of the next line starts. With
// the second slot empty nothing is added, and the next view runs over one more input.
proof fn w1_commute(xs: Seq<int>, t: int, n: nat)
    requires
        ticks(xs, start(t), n).next < xs.len(),
    ensures
        view(xs, ticks(xs, start(t), n + 1)) == add(xs, view(xs, ticks(xs, start(t), n))),
{
    let l = ticks(xs, start(t), n);
    r2_run_good(xs, t, n);  // ◀ W1
    if l.second is Some {
        r4_retire(xs, l);  // ◀ W1
    }
}

// W2 · R2 + R4 again: after the last input a tick changes nothing that view can see (stutter).
// The same two calls: the line only drains, and view restarted one input later is unchanged.
proof fn w2_stutter(xs: Seq<int>, t: int, n: nat)
    requires
        ticks(xs, start(t), n).next >= xs.len(),
    ensures
        view(xs, ticks(xs, start(t), n + 1)) == view(xs, ticks(xs, start(t), n)),
{
    let l = ticks(xs, start(t), n);
    r2_run_good(xs, t, n);  // ◀ W2
    if l.second is Some {
        r4_retire(xs, l);  // ◀ W2
    }
}

// W3 · W1 + W2 + R2's induction: after n ticks, view is the spec machine run from the start for
// as many steps as inputs were read (next). The call at n - 1, then the tick at n - 1 is a
// commute or a stutter: each lemma has its own `requires`, so the case split comes first.
proof fn w3_refines(xs: Seq<int>, t: int, n: nat)
    ensures
        view(xs, ticks(xs, start(t), n)) == adds(xs, Acc { total: t, i: 0 }, ticks(xs, start(t), n).next),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        w3_refines(xs, t, m);  // ◀ W3
        if ticks(xs, start(t), m).next < xs.len() {
            w1_commute(xs, t, m);  // ◀ W3
        } else {
            w2_stutter(xs, t, m);  // ◀ W3
        }
    }
}

} // verus!

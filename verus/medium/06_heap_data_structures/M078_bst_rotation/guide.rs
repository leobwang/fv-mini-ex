/* Guide for M078 (BST rotation preserves order).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M078_bst_rotation/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M078` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards. On problem.rs, check-file runs `./check -v verus M078`,
    which prints all of Verus's output; the plain `./check verus M078` prints only its last 25
    lines, so with several errors the first ones are cut off.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a shelf unit, no rotation).
Assumed: Verus basics (fn, proof fn, spec fn, requires/ensures, assert, Seq and Set, recursive
spec fns with decreases), Rust enums, Box and `match`, `#[trigger]` on a forall (E027).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A shelf unit: Bare is an empty spot; Rack { low, label, high } is a rack with a label number,
// a sub-unit `low` on its lower side and a sub-unit `high` on its upper side.
// labels(s) is the set of its label numbers, row(s) the labels read from the lowest rack to the
// highest, and tidy(s) says every rack is labelled in order: all labels below it are smaller and
// all labels above it larger. In spec code a Box is invisible: `s->low->label` reads through it.
enum Shelf {
    Bare,
    Rack { low: Box<Shelf>, label: u32, high: Box<Shelf> },
}

spec fn labels(s: Shelf) -> Set<u32>
    decreases s,
{
    match s {
        Shelf::Bare => Set::empty(),
        Shelf::Rack { low, label, high } => labels(*low).union(labels(*high)).insert(label),
    }
}

spec fn row(s: Shelf) -> Seq<u32>
    decreases s,
{
    match s {
        Shelf::Bare => seq![],
        Shelf::Rack { low, label, high } => row(*low) + seq![label] + row(*high),
    }
}

spec fn tidy(s: Shelf) -> bool
    decreases s,
{
    match s {
        Shelf::Bare => true,
        Shelf::Rack { low, label, high } => {
            &&& tidy(*low)
            &&& tidy(*high)
            &&& forall|k: u32| #[trigger] labels(*low).contains(k) ==> k < label
            &&& forall|k: u32| #[trigger] labels(*high).contains(k) ==> k > label
        },
    }
}

// ==== Part R ==================================================================================

// R1 · `match s { Shelf::Rack { low, label, high } => match *low { … } }` on a value taken BY
// VALUE moves its fields out: `low` is a Box<Shelf>, and `*low` moves the sub-unit out of the
// Box so the inner match can take it apart. Each arm changes the CONTEXT: the verifier knows s is
// that Rack and *low is the inner one, so `s->low->label` is m. Spec code may still mention s
// after it was moved. `unreached()` adds the GOAL `false`: it verifies only in an arm that the
// `requires` rule out. In a `requires`, write `(*s->low) is Rack` with the parentheses.
fn r1_low_label(s: Shelf) -> (n: u32)
    requires
        s is Rack,
        (*s->low) is Rack,  // ◀ R1
    ensures
        n == s->low->label,
{
    match s {
        Shelf::Rack { low, label, high } => {
            match *low {
                Shelf::Rack { low: a, label: m, high: b } => {
                    // ? assert(s->low->label == m);
                    m
                },
                Shelf::Bare => unreached(),
            }
        },
        Shelf::Bare => unreached(),
    }
}

// R2 · `assert(tidy(*s->low));` changes the CONTEXT. A recursive spec fn is unfolded one level
// where a line mentions it: tidy(s) in `requires` gives tidy(*s->low) and the two foralls about
// s's sub-units, but tidy(*s->low) stays folded, so nothing about the sub-unit's own parts is
// known. Mentioning it in an assert unfolds it one more level. The same holds for a GOAL: to prove
// tidy of a rack you built, whose part is another rack you built, assert tidy of the inner rack
// first (W1).
proof fn r2_unfold(s: Shelf)
    requires
        tidy(s),
        s is Rack,
        (*s->low) is Rack,
    ensures
        tidy(*s->low->high),
{
    // ? assert(tidy(*s->low->high));
    assert(tidy(*s->low));  // ◀ R2
}

// R3 · `assert(labels(*s->low).contains(s->low->label));` changes the CONTEXT. tidy(s) holds a
// forall over labels(*s->low).contains(k), used only at terms that match that trigger. The lower
// rack's own label is in that set, but no line says so; the assert does (the verifier proves it by
// unfolding labels), the forall fires at that label, and `s->low->label < s->label` follows.
proof fn r3_point(s: Shelf)
    requires
        tidy(s),
        s is Rack,
        (*s->low) is Rack,
    ensures
        s->low->label < s->label,
{
    // ? assert(s->low->label < s->label);
    assert(labels(*s->low).contains(s->low->label));  // ◀ R3
}

// R4 · `assert forall|k: u32| #[trigger] P(k) implies Q(k) by { … }` changes the CONTEXT: it
// proves Q(k) for an arbitrary k with P(k), and afterwards the forall is known. Here P is
// membership in a smaller set (a grandchild's labels) and the bound Q is known only for a larger
// set (the sub-unit's labels). Inside the block, one assert that k is also in the larger set
// fires the bound there.
proof fn r4_transfer(s: Shelf)
    requires
        tidy(s),
        s is Rack,
        (*s->low) is Rack,
    ensures
        forall|k: u32| labels(*s->low->low).contains(k) ==> k < s->label,
{
    assert forall|k: u32| #[trigger] labels(*s->low->low).contains(k) implies k < s->label by {
        // ? assert(k < s->label);
        assert(labels(*s->low).contains(k));  // ◀ R4
    }
}

// R5 · a case split inside `assert forall … by { }` changes the CONTEXT. For a rack t you just
// built, labels(t).contains(k) means k is in labels(p), in labels(q), or is the label n, and each
// case has its own bound. The verifier does not split the membership by itself. One assert of the
// three-way `||` mentions each part's membership term, so every part's forall fires.
proof fn r5_split(p: Shelf, n: u32, q: Shelf, m: u32)
    requires
        m < n,
        forall|k: u32| #[trigger] labels(p).contains(k) ==> k > m,
        forall|k: u32| #[trigger] labels(q).contains(k) ==> k > n,
    ensures
        forall|k: u32|
            labels(Shelf::Rack { low: Box::new(p), label: n, high: Box::new(q) }).contains(k) ==> k > m,
{
    let t = Shelf::Rack { low: Box::new(p), label: n, high: Box::new(q) };
    assert forall|k: u32| #[trigger] labels(t).contains(k) implies k > m by {
        // ? assert(labels(q).contains(k) ==> k > m);
        assert(labels(p).contains(k) || labels(q).contains(k) || k == n);  // ◀ R5
    }
}

// R6 · `assert(row(*s->high) == row(*s->high->low) + seq![s->high->label] + row(*s->high->high));`
// changes the CONTEXT: like R2, it unfolds row one more level, on the upper sub-unit. After that,
// an `==` between two concatenations written in an `assert` or `ensures` is proved element by
// element, so how the `+` are grouped does not matter: no associativity lemma is needed.
proof fn r6_row(s: Shelf)
    requires
        s is Rack,
        (*s->high) is Rack,
    ensures
        row(s) == row(*s->low) + seq![s->label] + row(*s->high->low) + seq![s->high->label]
            + row(*s->high->high),
{
    // ? assert(row(s) == row(*s->low) + seq![s->label] + row(*s->high));
    assert(row(*s->high) == row(*s->high->low) + seq![s->high->label] + row(*s->high->high));  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R5 + R2 (on a goal) + R6: join three tidy units p < n1 < q < n2 < u into one two-level
// unit, the rack t = (p, n1, q) below the label n2. t's labels are all below n2 only by a case
// split (R5): p's through n1, q's directly. Then tidy(t) is asserted before the goal tidy(r) needs
// it (R2 on a goal), and row(t) is unfolded for the row postcondition (R6).
fn w1_join(p: Shelf, n1: u32, q: Shelf, n2: u32, u: Shelf) -> (r: Shelf)
    requires
        tidy(p),
        tidy(q),
        tidy(u),
        n1 < n2,
        forall|k: u32| #[trigger] labels(p).contains(k) ==> k < n1,
        forall|k: u32| #[trigger] labels(q).contains(k) ==> n1 < k < n2,
        forall|k: u32| #[trigger] labels(u).contains(k) ==> k > n2,
    ensures
        tidy(r),
        row(r) == row(p) + seq![n1] + row(q) + seq![n2] + row(u),
{
    let t = Shelf::Rack { low: Box::new(p), label: n1, high: Box::new(q) };
    assert forall|k: u32| #[trigger] labels(t).contains(k) implies k < n2 by {
        assert(labels(p).contains(k) || labels(q).contains(k) || k == n1);  // ◀ W1
    }
    assert(tidy(t));  // ◀ W1
    assert(row(t) == row(p) + seq![n1] + row(q));  // ◀ W1
    Shelf::Rack { low: Box::new(t), label: n2, high: Box::new(u) }
}

} // verus!

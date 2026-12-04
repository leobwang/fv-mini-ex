/* Guide for M077 (In-order traversal of a BST is sorted).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M077_bst_inorder_sorted/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M077` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards. On problem.rs, check-file runs `./check -v verus M077`,
    which prints all of Verus's output; the plain `./check verus M077` prints only its last 25
    lines, so with several errors the first ones are cut off.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a bush, no search order).
Assumed: Verus basics (fn, proof fn, spec fn, requires/ensures, assert, Seq and Set, recursive
spec fns with decreases), Rust enums, Box and `match`, M076's `&mut` parameters with old/final.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A bush: Bare is no growth; Fork { lo, tag, hi } is a fork carrying a tag number, with a
// sub-bush `lo` on its lower branch and a sub-bush `hi` on its upper branch.
// tags() is the set of its tag numbers; row() the tags read from the lowest branch to the
// highest (lo's row, then tag, then hi's row); forks() the number of forks; pre() the tags with
// each fork's tag before its branches; below(cap) says every tag is < cap; peaked() says every
// fork's tag is larger than all the tags on its two branches. In spec code a Box is invisible:
// `lo.row()` works on a `Box<Bush>`, and `*lo` is the sub-bush itself.
enum Bush {
    Bare,
    Fork { lo: Box<Bush>, tag: u32, hi: Box<Bush> },
}

impl Bush {
    spec fn tags(self) -> Set<u32>
        decreases self,
    {
        match self {
            Bush::Bare => Set::empty(),
            Bush::Fork { lo, tag, hi } => lo.tags().union(hi.tags()).insert(tag),
        }
    }

    spec fn row(self) -> Seq<u32>
        decreases self,
    {
        match self {
            Bush::Bare => seq![],
            Bush::Fork { lo, tag, hi } => lo.row() + seq![tag] + hi.row(),
        }
    }

    spec fn forks(self) -> nat
        decreases self,
    {
        match self {
            Bush::Bare => 0,
            Bush::Fork { lo, tag, hi } => lo.forks() + 1 + hi.forks(),
        }
    }

    spec fn pre(self) -> Seq<u32>
        decreases self,
    {
        match self {
            Bush::Bare => seq![],
            Bush::Fork { lo, tag, hi } => seq![tag] + lo.pre() + hi.pre(),
        }
    }

    spec fn below(self, cap: u32) -> bool
        decreases self,
    {
        match self {
            Bush::Bare => true,
            Bush::Fork { lo, tag, hi } => lo.below(cap) && tag < cap && hi.below(cap),
        }
    }

    spec fn peaked(self) -> bool
        decreases self,
    {
        match self {
            Bush::Bare => true,
            Bush::Fork { lo, tag, hi } => lo.peaked() && hi.peaked() && lo.below(tag) && hi.below(tag),
        }
    }

}

// ==== Part R ==================================================================================

// R1 · induction on a Box tree: a proof fn that calls itself on `*lo` and `*hi`, with
// `decreases b`, changes the CONTEXT. Each call's `ensures` is the induction hypothesis for that
// branch; the verifier then unfolds b's spec fns one level and finishes. `decreases b` on a
// datatype value counts a Boxed field (`*lo`) as smaller. The goal needs both branches, so both
// calls are steps.
proof fn r1_row_len(b: Bush)
    ensures
        b.row().len() == b.forks(),
    decreases b,  // ◀ R1
{
    match b {
        Bush::Fork { lo, tag, hi } => {
            // ? assert(lo.row().len() == lo.forks());
            r1_row_len(*lo);  // ◀ R1
            r1_row_len(*hi);  // ◀ R1
        },
        Bush::Bare => {},
    }
}

// R2 · `assert(b.row() == lo.row() + seq![tag] + hi.row());` (the three-part split) changes the
// CONTEXT: the equation is known, and with it b.row().len() == lo.row().len() + 1 +
// hi.row().len(). A goal that is a forall over the indices i < b.row().len() needs that length.
// The verifier proves the equation when asked, and knows single entries such as b.row()[0]
// (the probe), yet without the line the forall fails. With it, each b.row()[i] is lo.row()[i],
// tag or hi.row()[i - lo.row().len() - 1], and the branches' foralls fire there.
proof fn r2_below_row(b: Bush, cap: u32)
    requires
        b.below(cap),
    ensures
        forall|i: int| 0 <= i < b.row().len() ==> #[trigger] b.row()[i] < cap,
    decreases b,
{
    match b {
        Bush::Fork { lo, tag, hi } => {
            r2_below_row(*lo, cap);
            r2_below_row(*hi, cap);
            // ? assert(lo.row().len() > 0 ==> b.row()[0] < cap);
            assert(b.row() == lo.row() + seq![tag] + hi.row());  // ◀ R2
        },
        Bush::Bare => {},
    }
}

// R3 · a forall over Set membership, `forall|k| #[trigger] s.contains(k) ==> P(k)`, changes the
// CONTEXT only at terms `s.contains(x)`: P(x) is not known for an x that no line puts into
// such a term. `assert(b.tags().contains(b->tag));` creates the term (membership of a
// union/insert is proved by itself), and the forall fires at b->tag. R4 creates such terms for
// every entry of a Seq at once.
proof fn r3_tag_in_tags(b: Bush, cap: u32)
    requires
        b is Fork,
        forall|k: u32| #[trigger] b.tags().contains(k) ==> k < cap,
    ensures
        b->tag < cap,
{
    // ? assert(b->tag < cap);
    assert(b.tags().contains(b->tag));  // ◀ R3
}

// R4 · a lemma whose `ensures` is `forall|i| … s.contains(#[trigger] q[i])` changes the CONTEXT
// after its call: each term q[i] that a later line mentions gets the fact s.contains(q[i]), and
// with that term a forall over s.contains(k) (R3) fires at q[i]. The place of the #[trigger]
// decides this. The twin r4_in_set_wide states the same fact with the trigger on the whole
// contains(…) term; no line ever creates that term, so it never fires (the probe). Here q is a
// plain Seq and s is q.to_set(), the Set of q's entries (vstd); the verifier proves both lemmas
// from to_set's definition, with empty bodies.
proof fn r4_in_set(q: Seq<u32>)
    ensures
        forall|i: int| 0 <= i < q.len() ==> q.to_set().contains(#[trigger] q[i]),
{
}

proof fn r4_in_set_wide(q: Seq<u32>)
    ensures
        forall|i: int| 0 <= i < q.len() ==> #[trigger] q.to_set().contains(q[i]),
{
}

proof fn r4_all_under(q: Seq<u32>, cap: u32)
    requires
        q.len() > 0,
        forall|k: u32| #[trigger] q.to_set().contains(k) ==> k < cap,
    ensures
        forall|i: int| 0 <= i < q.len() ==> #[trigger] q[i] < cap,
{
    r4_in_set_wide(q);
    // ? assert(q[0] < cap);
    r4_in_set(q);  // ◀ R4
}

impl Bush {
    // R5 · an exec method that recurses into both branches with one `&mut Vec` accumulator
    // changes the CONTEXT at each call: the callee's `ensures` says what it appended, and the
    // `old(out)` it speaks of is `out` as it stands at that call, not at the start. After
    // `out.push(x)`, `out@` is the previous `out@` with x added at the end (`out@.push(x)` in
    // spec terms). The verifier regroups the pieces (`+` is associative) to match the `ensures`
    // by itself. A recursive method needs `decreases self` (the bush itself, as for a spec fn);
    // a call on a branch is on a smaller bush, a call on `self` is not.
    fn r5_push_pre(&self, out: &mut Vec<u32>)
        ensures
            final(out)@ == old(out)@ + self.pre(),
        decreases self,  // ◀ R5
    {
        match self {
            Bush::Fork { lo, tag, hi } => {
                out.push(*tag);
                lo.r5_push_pre(out);  // ◀ R5
                // ? assert(out@ == old(out)@ + seq![*tag] + lo.pre());
                hi.r5_push_pre(out);  // ◀ R5
            },
            Bush::Bare => {
                // ? self.r5_push_pre(out);
            },
        }
    }
}

// ==== Part W ==================================================================================

// W1 · a second lemma, called on each branch, + R2. peaked() speaks about the branches through
// below(tag), a property of the branch as a whole, and says nothing about the indices of its
// row. A lemma about the branch (here R2's r2_below_row, at cap = tag) turns that into a forall
// over the branch's row entries; the split (R2) then places every index of b.row(). There is no
// induction here: the facts come from another lemma, not from this one's hypothesis.
proof fn w1_peak_is_max(b: Bush)
    requires
        b.peaked(),
        b is Fork,
    ensures
        forall|i: int| 0 <= i < b.row().len() ==> #[trigger] b.row()[i] <= b->tag,
{
    match b {
        Bush::Fork { lo, tag, hi } => {
            // ? assert(lo.row().len() > 0 ==> lo.row()[0] < tag);
            r2_below_row(*lo, tag);  // ◀ W1
            r2_below_row(*hi, tag);  // ◀ W1
            assert(b.row() == lo.row() + seq![tag] + hi.row());  // ◀ W1
        },
        Bush::Bare => {},
    }
}

} // verus!

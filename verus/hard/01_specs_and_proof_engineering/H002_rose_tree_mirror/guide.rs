/* Guide for H002 (Mirror a rose tree).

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
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/01_specs_and_proof_engineering/H002_rose_tree_mirror/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H002` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no trees, forests or mirrors).
Assumed: enums and match in spec code (E023), recursive spec fns at fuel 1 (E009), induction
with a proof fn that calls itself (M005), mutually recursive spec fns over nat (M006).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Term is a number or a call with a list of argument terms; Args is that list (End, or a first
// argument and the rest). The two enums mention each other, through Box.
pub enum Term {
    Num(int),
    Call(Box<Args>),
}

pub enum Args {
    End,
    Arg(Box<Term>, Box<Args>),
}

// nums_t(t) / nums_a(a): how many Num nodes occur in t / in a.
pub open spec fn nums_t(t: Term) -> nat
    decreases t,
{
    match t {
        Term::Num(_) => 1,
        Term::Call(args) => nums_a(*args),
    }
}

pub open spec fn nums_a(a: Args) -> nat
    decreases a,
{
    match a {
        Args::End => 0,
        Args::Arg(t, rest) => nums_t(*t) + nums_a(*rest),
    }
}

// neg_t(t) / neg_a(a): every number negated, the shape unchanged.
pub open spec fn neg_t(t: Term) -> Term
    decreases t,
{
    match t {
        Term::Num(x) => Term::Num(-x),
        Term::Call(args) => Term::Call(Box::new(neg_a(*args))),
    }
}

pub open spec fn neg_a(a: Args) -> Args
    decreases a,
{
    match a {
        Args::End => Args::End,
        Args::Arg(t, rest) => Args::Arg(Box::new(neg_t(*t)), Box::new(neg_a(*rest))),
    }
}

// snoc(a, t): the list a with t added at the end. rev_a(a): the list in reverse order (the
// argument terms themselves are not changed).
pub open spec fn snoc(a: Args, t: Term) -> Args
    decreases a,
{
    match a {
        Args::End => Args::Arg(Box::new(t), Box::new(Args::End)),
        Args::Arg(s, rest) => Args::Arg(s, Box::new(snoc(*rest, t))),
    }
}

pub open spec fn rev_a(a: Args) -> Args
    decreases a,
{
    match a {
        Args::End => Args::End,
        Args::Arg(t, rest) => snoc(rev_a(*rest), *t),
    }
}

// ==== Part R ==================================================================================

// R1 · structural induction changes the GOAL LIST: `decreases a` (a datatype) lets the lemma call
// itself on any value stored inside a, such as *rest in the Arg case; every such call adds its
// ensures for that value (the induction hypothesis). Without the decreases line the file does not
// verify at all; a call on a itself is rejected as non-terminating. In a match arm the verifier
// knows a == Args::Arg(s, rest), so nums_a(a) and snoc(a, t) unfold one level.
proof fn r1_nums_snoc(a: Args, t: Term)
    ensures
        nums_a(snoc(a, t)) == nums_a(a) + nums_t(t),
    decreases a,  // ◀ R1
{
    match a {
        Args::End => {},
        Args::Arg(s, rest) => {
            // ? assert(nums_a(a) == nums_t(*s) + nums_a(*rest));
            // ? r1_nums_snoc(a, t);
            r1_nums_snoc(*rest, t);  // ◀ R1
        },
    }
}

// R2 · mutually recursive lemmas change the GOAL LIST of each other: a fact about a Term needs
// the same fact about its Args, and the Args fact needs it about the first Term and the rest.
// Write one lemma per type, each with `decreases` on its own argument; each calls the other on
// the values inside its argument. Verus checks the pair's termination together.
proof fn r2_neg_nums_t(t: Term)
    ensures
        nums_t(neg_t(t)) == nums_t(t),
    decreases t,
{
    match t {
        Term::Num(_) => {},
        Term::Call(args) => {
            // ? assert(nums_t(neg_t(t)) == nums_a(neg_a(*args)));
            r2_neg_nums_a(*args);  // ◀ R2
        },
    }
}

proof fn r2_neg_nums_a(a: Args)
    ensures
        nums_a(neg_a(a)) == nums_a(a),
    decreases a,
{
    match a {
        Args::End => {},
        Args::Arg(t, rest) => {
            r2_neg_nums_t(*t);  // ◀ R2
            r2_neg_nums_a(*rest);  // ◀ R2
        },
    }
}

// R3 · an assert on a constructor term changes the CONTEXT: a recursive spec fn unfolds ONE level
// on a term that appears in the proof. The terms that unfolding produces, such as nums_a(End)
// below, are not unfolded again. Asserting their value puts them in the proof, so they unfold.
proof fn r3_nums_one(t: Term)
    ensures
        nums_a(Args::Arg(Box::new(t), Box::new(Args::End))) == nums_t(t),
{
    // ? assert(nums_a(Args::Arg(Box::new(t), Box::new(Args::End))) == nums_t(t) + nums_a(Args::End));
    assert(nums_a(Args::End) == 0);  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R1 + a lemma at computed arguments: rev_a keeps the count. rev_a(Arg(t, rest)) is
// snoc(rev_a(*rest), *t), so r1 is called at that list and that term, next to the induction
// hypothesis on *rest.
proof fn w1_rev_nums(a: Args)
    ensures
        nums_a(rev_a(a)) == nums_a(a),
    decreases a,
{
    match a {
        Args::End => {},
        Args::Arg(t, rest) => {
            // ? assert(nums_a(rev_a(a)) == nums_a(snoc(rev_a(*rest), *t)));
            w1_rev_nums(*rest);  // ◀ W1
            r1_nums_snoc(rev_a(*rest), *t);  // ◀ W1
        },
    }
}

// W2 · R1 + R2 on an equality of datatypes: negating twice gives back the term. Two values of an
// enum are equal when they have the same constructor and equal fields, and Box::new(x) equals
// Box::new(y) when x equals y; the pair's calls supply the equal fields.
proof fn w2_neg_neg_t(t: Term)
    ensures
        neg_t(neg_t(t)) == t,
    decreases t,
{
    match t {
        Term::Num(_) => {},
        Term::Call(args) => {
            // ? assert(neg_t(neg_t(t)) == Term::Call(Box::new(neg_a(neg_a(*args)))));
            w2_neg_neg_a(*args);  // ◀ W2
        },
    }
}

proof fn w2_neg_neg_a(a: Args)
    ensures
        neg_a(neg_a(a)) == a,
    decreases a,
{
    match a {
        Args::End => {},
        Args::Arg(t, rest) => {
            w2_neg_neg_t(*t);  // ◀ W2
            w2_neg_neg_a(*rest);  // ◀ W2
        },
    }
}

} // verus!

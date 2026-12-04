/* Guide for M060 (Two-stack queue over a verified stack).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M060_two_stack_queue_layered/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M060` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no stacks, no queue).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, match on Option, &mut with old/final), Rust modules (`mod m { pub ... }`, private fields),
and `impl View` with a closed view (E088, M049).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Deck is a pile of u32 cards in a private Vec of `mod deck`. Its view d@ lists the cards from
// the bottom up, so the top card is d@.last(). `deal` takes the top card off, `add` puts one on
// top. Outside `mod deck` only these contracts are known: not the Vec, not the view's body.
mod deck {
    use vstd::prelude::*;

    pub struct Deck {
        cards: Vec<u32>,
    }

    impl View for Deck {
        type V = Seq<u32>;

        closed spec fn view(&self) -> Seq<u32> {
            self.cards@
        }
    }

    impl Deck {
        pub fn fresh() -> (d: Deck)
            ensures
                d@ == Seq::<u32>::empty(),
        {
            Deck { cards: Vec::new() }
        }

        pub fn add(&mut self, c: u32)
            ensures
                final(self)@ == old(self)@.push(c),
        {
            self.cards.push(c);
        }

        pub fn deal(&mut self) -> (t: Option<u32>)
            ensures
                old(self)@.len() == 0 ==> final(self)@ == old(self)@ && t is None,
                old(self)@.len() > 0 ==> final(self)@ == old(self)@.drop_last() && t == Some(old(self)@.last()),
        {
            self.cards.pop()
        }

        pub fn count(&self) -> (k: usize)
            ensures
                k == self@.len(),
        {
            self.cards.len()
        }

        pub fn is_out(&self) -> (b: bool)
            ensures
                b <==> self@.len() == 0,
        {
            self.cards.len() == 0
        }
    }
}

use deck::Deck;

// Hands holds two Decks, one in each hand. Its view reads the left deck bottom-up, then the
// right deck bottom-up. Hands is outside `mod deck`: it reasons only through Deck's contracts.
struct Hands {
    left: Deck,
    right: Deck,
}

impl View for Hands {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        self.left@ + self.right@
    }
}

// ==== Part R ==================================================================================

impl Hands {
    // R1 · a call of an inner type's method on a field, `self.right.add(c)`, changes the CONTEXT:
    // afterwards Verus knows self.right@ == old(self).right@.push(c) from add's ensures, and the
    // other field is unchanged. Nothing about the Vec inside a Deck is known here: the field is
    // private and the view's body is closed in another module. So Hands' view, built from the
    // inner views, is proved from the inner contracts alone.
    fn r1_add_right(&mut self, c: u32)
        ensures
            final(self)@ == old(self)@.push(c),
    {
        // ? assert(self.right@.len() <= usize::MAX);
        // ? let k = self.right.cards.len();
        self.right.add(c);  // ◀ R1
        // ? assert(self.right@ == old(self).right@.push(c));
        // ? assert(self.left@ == old(self).left@);
    }
}

// R2 · `s.reverse()` is s backwards. It changes nothing by itself, but Verus knows these facts
// about it without a lemma: its length, its first element, how it meets push (the pushed element
// comes FIRST in the reverse) and drop_last. seq![x] is the one-element sequence [x].
// Each probe is one question.
proof fn r2_reverse(s: Seq<u32>, x: u32)
    requires
        s.len() > 0,
{
    // ? assert(s.reverse().len() == s.len());
    // ? assert(s.reverse()[0] == s.last());
    // ? assert(s.push(x).reverse() == seq![x] + s.reverse());
    // ? assert(s.drop_last().reverse() == s.reverse().drop_first());
    // ? assert(s.push(x).reverse() == s.reverse().push(x));
}

// R3 · a loop driven by an inner type's methods: the condition `!d.is_out()` and the measure
// `d@.len()` go through the contracts, and so does the invariant, which states what the moves do
// not change. Here: the cards read as `out@` followed by the deck from the top down. Each pass
// takes the top card off d and appends it to out, which keeps that reading the same.
fn r3_deal_into(d: &mut Deck, out: &mut Vec<u32>)
    ensures
        final(out)@ == old(out)@ + old(d)@.reverse(),
{
    while !d.is_out()
        invariant
            out@ + d@.reverse() == old(out)@ + old(d)@.reverse(),  // ◀ R3
            // ? d@.reverse() + out@ == old(d)@.reverse() + old(out)@,
        decreases d@.len(),
    {
        // ? assert(d@.len() > 0);
        match d.deal() {
            Some(c) => out.push(c),
            None => {},
        }
    }
    // ? assert(d@.len() == 0);
}

impl Hands {
    // R4 · `requires` on the view changes the CONTEXT and makes an exec sum of the inner lengths
    // safe. Each count() is a usize, but their sum need not be one: only a bound on the whole
    // view (any bound up to usize::MAX) rules out the overflow. Seeing the Vecs would not help.
    fn r4_size(&self) -> (k: usize)
        requires
            self@.len() <= 1_000_000,  // ◀ R4
        ensures
            k == self@.len(),
    {
        self.left.count() + self.right.count()
    }
}

// ==== Part W ==================================================================================

impl Hands {
    // W1 · R1 + R3: deal every card of the right deck into a new Vec, in a `&mut self` method.
    // The loop calls methods on a field, so its invariant and measure speak about self.right@ and
    // old(self).right@ (the deck when the method started). The left deck is never touched, so
    // facts about it survive the loop without an invariant.
    fn w1_unload_right(&mut self) -> (v: Vec<u32>)
        ensures
            v@ == old(self).right@.reverse(),
            final(self)@ == old(self).left@,
    {
        let mut v: Vec<u32> = Vec::new();
        while !self.right.is_out()
            invariant
                v@ + self.right@.reverse() == old(self).right@.reverse(),  // ◀ W1
            decreases self.right@.len(),
        {
            match self.right.deal() {
                Some(c) => v.push(c),
                None => {},
            }
        }
        // ? assert(self@ == old(self).left@);
        v
    }
}

} // verus!

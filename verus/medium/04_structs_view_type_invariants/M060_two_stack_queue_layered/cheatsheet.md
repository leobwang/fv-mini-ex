# M060 · Two-stack queue over a verified stack: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **W1**
is **w1_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and `v@`, `match` on an `Option`, `&mut` parameters with `old`/`final`; Rust
modules (`mod m { pub … }`, private fields); `impl View` with a closed view and `self@` (E088,
M049). **New here:** a struct built from other verified structs (layered abstraction), proving its
contracts from the inner type's contracts alone, `Seq::reverse`, and a loop over an inner type's
methods whose invariant is a rearranged reading of the abstract value.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M060` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the call that supplies the fact (R1), or a loop invariant that carries it out of the loop (R3) |
| invariant not satisfied at end of loop body | invariant + loop condition, then one pass of the body, do not give the invariant again | an invariant the pass really keeps: read the two piles in the order a move preserves (R3) |
| invariant not satisfied before loop | the invariant is false when the loop starts | guard the loop with an `if` so that it starts only where the invariant holds |
| loop must have a decreases clause | a `while` without `decreases`; Verus stops before verifying | `decreases` on the inner view's length (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound on the view in `requires` (R4) |
| field `…` of struct `…` is private | code outside the inner type's module read its field | use the inner type's pub fns (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the value of `self` at the start of a `&mut self` method as
`mut_ref_current(old(self))` and at the end as `mut_ref_future(old(self))`, `s@` as `s.view()`, an
argument computed before the check as `tmp%`, and an `==` between two sequences as `s =~= t`
(extensional equality: same length and equal at every index, which is what `==` means for a `Seq`).
A `✘` on `s =~= t` says the two sequences were not shown equal; it is not a different goal.

---

## Part 1 · `push_back`

Statement: `Queue` holds two `Stack`s, `front` and `back`, in private fields of `mod queue`. A
`Stack`'s view `s@` is a `Seq<u64>` listed from the bottom up, so its top is `s@.last()`. The
queue's view is `front@.reverse() + back@`: `front` read from the top down, then `back` from the
bottom up. `Stack`'s `pop` contract uses `s@.drop_last()`, the sequence without its last element
(the top). `push_back(x)` must give `final(self)@ == old(self)@.push(x)`, the old queue with `x` at
the end. `Stack`'s module, bodies included, is frozen: you may only call its pub fns.

### A method of the outer type is calls of the inner type's methods

**R1 · a call `self.right.add(c)` on a field** changes the **context**: afterwards Verus knows the
field's new view from the callee's `ensures` (here `self.right@ == old(self).right@.push(c)`), and
that the other field did not change. It knows
nothing about the inner representation: the field `cards` is private to `mod deck`, and the inner
view's body is `closed` there, so outside that module `self.right@` is only a name. The outer view,
built from the inner views, is proved from the inner contracts alone. Placeholders: `Deck` (a pile of
`u32` cards in `mod deck`, view bottom-up, `add` puts a card on top, `deal` takes the top card),
`Hands { left: Deck, right: Deck }` with view `left@ + right@`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.right@.len() <= usize::MAX);` | ✗ unknown |
| probe `let k = self.right.cards.len();` | ✗ unknown: field `cards` of struct `deck::Deck` is private (Verus stops before verifying) |
| off R1 `self.right.add(c);` | ✗ postcondition `final(self)@ == old(self)@.push(c),` |
| probe `assert(self.right@ == old(self).right@.push(c));` | ✓ known |
| probe `assert(self.left@ == old(self).left@);` | ✓ known |

The first probe fails: no `Deck` contract bounds the length of `right@`, so Verus knows nothing about
it (not even inside `mod deck` is `cards@.len() <= usize::MAX` known without a call). The last two
probes sit after the call: `add`'s `ensures` gives the new `right@`, and a call on `self.right`
leaves `self.left` as it was.

## Part 2 · `pop_front`

Statement: `pop_front()` returns `None` and changes nothing when the queue is empty. Otherwise it
returns `Some(old(self)@[0])`, the head, and leaves `old(self)@.drop_first()`, the queue without its
head. The head is `front`'s top; when `front` is empty, the elements of `back` must first be moved
onto `front`.

### Facts about `reverse`

**R2 · `s.reverse()`** is `s` backwards: its first element is `s`'s last. It changes nothing by
itself, but Verus knows these facts without a lemma, so they are probes, not steps. They are what
the queue's view needs: the head of `front@.reverse()` is `front`'s top, pushing onto a pile puts the
new element at the **front** of its reverse, and popping a pile drops the first element of its
reverse. `seq![x]` is the one-element sequence [x]. Placeholders: `s: Seq<u32>` with
`s.len() > 0`, `x: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.reverse().len() == s.len());` | ✓ known |
| probe `assert(s.reverse()[0] == s.last());` | ✓ known |
| probe `assert(s.push(x).reverse() == seq![x] + s.reverse());` | ✓ known |
| probe `assert(s.drop_last().reverse() == s.reverse().drop_first());` | ✓ known |
| probe `assert(s.push(x).reverse() == s.reverse().push(x));` | ✗ unknown |

The last probe is the wrong way round: the pushed element comes first in the reverse, not last.

### Moving elements between two piles

**R3 · a loop over an inner type's methods**, `while !d.is_out() … decreases d@.len()`, changes the
**goal list** as every loop does: the invariant on entry, kept by a pass, and the code after the
loop from the invariant and the negated condition. The condition, the measure and the invariant all
go through the inner contracts: `is_out`'s `ensures` gives `d@.len() > 0` in the body (so `deal`
returns `Some`) and `d@.len() == 0` after the loop. The invariant states what the moves do **not**
change: the cards read in a fixed order across both places. Here a pass takes the top card off `d`
and appends it to `out`, so "`out@`, then `d` from the top down" stays the same. Placeholders: `d:
&mut Deck`, `out: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R3 `out@ + d@.reverse() == old(out)@ + old(d)@.reverse(),` | ✗ postcondition `final(out)@ == old(out)@ + old(d)@.reverse(),` |
| probe `d@.reverse() + out@ == old(d)@.reverse() + old(out)@,` | ✗ invariant maintained `d@.reverse() + out@ == old(d)@.reverse() + old(out)@,` |
| probe `assert(d@.len() > 0);` | ✓ known |
| probe `assert(d@.len() == 0);` | ✓ known |

The second row adds a second invariant with the two parts read in the other order. It holds on entry
(it is the same equation at the start) but a pass breaks it: the card moves from the front of one
reading to the end of the other. Only one order is conserved; in the exercise, find it with R2.

### Worked combination

**W1 · R1 + R3:** in a `&mut self` method of `Hands`, deal every card of the right deck into a new
`Vec`. The loop calls methods on a field, so its condition, measure and invariant mention
`self.right@`, and `old(self).right@` is the deck when the method started (not when the loop
started). The left deck is never touched in the loop, and Verus keeps that fact without an
invariant.

| Experiment | Verifier |
|---|---|
| off W1 `v@ + self.right@.reverse() == old(self).right@.reverse(),` | ✗ postcondition `v@ == old(self).right@.reverse(),` · ✘ `v.view() =~= (mut_ref_current(old(self))).right.view().reverse()` |
| probe `assert(self@ == old(self).left@);` | ✓ known |

The exercise does the same move between two stacks, inside an `if` on `front` being empty: the
invariant compares the two stacks with `old(self)@`, the queue at the start, and at entry `front` is
empty. Mid-move the pair is not a queue arrangement, so `self@ == old(self)@` is false there.

## Part 3 · `len`

Statement: `len()` returns `self@.len()` as a `usize`, for a queue whose length fits in `usize`
(`requires self@.len() <= usize::MAX`).

### Adding the inner lengths

**R4 · a `requires` that bounds the view** changes the **context**: each `count()` returns a
`usize`, so each length fits, but their sum need not; only a bound on the whole view rules out the
overflow. Seeing the `Vec`s would not help: the overflow is in adding two `usize`s. In the exercise,
`front@.reverse()` has `front@`'s length (R2), so the queue's length is the sum of the stacks'
lengths. Any bound up to `usize::MAX` will do.
Placeholders: `Hands`, a bound of 1 000 000 cards.

| Experiment | Verifier |
|---|---|
| off R4 `self@.len() <= 1_000_000,` | ✗ overflow `self.left.count() + self.right.count()` · ✘ `tmp% + tmp% < 4294967296` · ✘ `tmp% + tmp% < 18446744073709551616` |

The two `✘` lines are Verus checking both possible sizes of `usize` (32 and 64 bits).

## Traps

- **The lower layer is a black box** (R1). Queue's code cannot read `items`, and its proofs cannot
  see that a `Stack` is a `Vec`: every fact comes from the `ensures` of `new`, `push`, `pop`, `len`
  and `is_empty`.
- **Mid-move the stacks are not the queue** (R3, W1). The invariant `self@ == old(self)@` fails with
  "invariant not satisfied at end of loop body": moving one element puts it at the front of
  `front@.reverse()` while it was at the end of `back@`. State the order that a move keeps.
- **Move only when `front` is empty.** Without the `if`, the invariant fails on entry: with
  elements already on `front`, the moved ones would land above them, ahead of older elements.
- **`push` puts the element first in the reverse** (R2): `s.push(x).reverse() == seq![x] +
  s.reverse()`, not `s.reverse().push(x)`.
- **`old(self)` in a loop invariant** is `self` at the start of the method, not of the loop.
- **The sum of two `usize` lengths can overflow** (R4). Only `len`'s `requires` rules it out; do not
  look for a bound in `Stack`.
- **Every `while` needs `decreases`**; without it Verus stops before verifying. `self.back@.len()`
  shrinks by one each pass.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change an inner field through its type's API | `self.right.add(c);` (afterwards: its `ensures` only) | R1 |
| facts about `reverse` | `s.reverse()[0] == s.last()`, `s.push(x).reverse() == seq![x] + s.reverse()`, `s.drop_last().reverse() == s.reverse().drop_first()` (all automatic) | R2 |
| loop until an inner pile is empty | `while !d.is_out() invariant … decreases d@.len() { match d.deal() { Some(c) => …, None => {} } }` | R3 |
| the invariant of a move between two places | the elements read in the order a move keeps, `== old(…)` of the same reading | R3, W1 |
| the value at the start of a `&mut self` method, inside a loop | `old(self).right@`, `old(self)@` | W1 |
| add two inner lengths without overflow | a `requires` bounding the view, then `a.count() + b.count()` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# M096 · Fractional read shares of a config: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut self` with `old`/`final`,
structs, `u64`, `spec fn`, `proof fn`, `proof { }` blocks in exec code. From M086: tracked values,
`let tracked`, `Tracked<T>` in parameters, results and patterns. From M087: `.borrow_mut()` on a
`Tracked` field behind `&mut`, and a `wf()` that must hold again at the return. From M092: a vstd
ghost resource kept in an exec struct, its id (a `Loc`), and `.borrow()` for a call that only
reads. **New here:** fractional ghost resources (`vstd::resource::frac::FracGhost`): making one
(`new`), cutting parts off it (`split_to`), learning that two parts hold the same value
(`agree`), putting parts back together (`combine`), and changing the value, which needs the whole
(`update`); exact spec fractions (`real`); and writing a `wf()` that records how much of the
resource a struct holds.

**The model.** One configuration value lives in a ghost resource that can be cut into parts. Each
part says what the value is, so many readers can hold one at the same time and rely on it; the
fractions of all parts with one id add up to at most 1, so as long as any reader holds a part, no
one holds the whole, and no one can change the value. The store keeps one part and a run-time copy
of the value (`val`), and hands out the rest.

| Spec | Meaning |
|---|---|
| `g@` | the value part `g` holds (`self.share@@` for the part inside the store's `Tracked` field: `self.share@` is the part, a second `@` its value) |
| `g.id()` | which resource `g` is a part of, a `Loc`; `self.id()` (given) is the store's |
| `g.frac()` | how much of the resource `g` is: a spec `real`, always with `0 < g.frac() <= 1`, but the verifier knows that bound only after `g.bounded();` (R2) |
| `1real / 4real` | the exact real number one quarter (`0.25` is accepted too); not a float, and the verifier does exact arithmetic on it |

`@`, `id()` and `frac()` are `closed` in vstd: everything known about them comes from the
`ensures` of `new`, `split_to`, `agree`, `combine` and `update`, and of `bounded`, which adds
`0 < g.frac() <= 1`. `wf()` is yours to write. It is
safe to leave to you because `new` must satisfy it and every `ensures` a caller sees (`val`, the
ids, the readers' fractions and values) is frozen.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M096` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `out == r@` | nothing links the reader's part to `val`: the agree is missing, or `wf()` lacks the value link | `agree` through `.borrow()` (R2, W1); `wf()` says `val` is the store's value |
| precondition not satisfied at `….update(v)`, pointing into vstd `resource/combinators/frac.rs` | the part being updated is not known to be the whole (`frac() == 1`): a reader's part was not combined back, or `wf()` does not say how much the store keeps, or says only `>= 1real / 2real` (then `frac() <= 1` is missing). Tree: `(mut_ref_current(tmp%)).frac() == int_to_real(1)` | combine every part first (R3); put the store's fraction in `wf()` (with `>=`, call `self.share.borrow().bounded();` before the update, R2) |
| precondition not satisfied at `….split_to(..)` | `0 < f < g.frac()` is not known: the fraction left is unknown or too small | as above; a cut must leave something behind (R1) |
| postcondition not satisfied on `r.0.wf()`, tree `r.0.share.frac() == 1.0 / 2.0 ✘` | what `new` leaves in the store is not the fraction your `wf()` names | cut off exactly two quarters (R1) |
| postcondition not satisfied on `final(self).id() == old(self).id()` | the store's part was replaced by a fresh `FracGhost::new`, which has a new id | update the existing part (R4) |
| ``cannot call function `…::agree` with mode proof`` (or `combine`, `update`, `new`) | a proof fn called in a plain exec statement, or `let g = FracGhost::new(v);` without `tracked` | put it in `proof { }`, or write `let tracked` |
| ``cannot call function `…::view` with mode spec`` | `r@` returned from exec code: a ghost value cannot become a run-time one | return `self.val`, and prove it equal (R2) |
| `expression has mode spec, expected mode proof` | `self.share@.agree(r)`: `@` gives a spec copy of the part, and agree needs the tracked part | `self.share.borrow().agree(r)` |
| `cannot take mutable borrow of ghost-mode place` | `self.share@.combine(a)`: the same, for a call that changes the part. A mode error: there is no `verification results` line | `self.share.borrow_mut().combine(a)` |
| E0507 `cannot move out of self.share which is behind a mutable reference` | `let Tracked(s) = self.share;` in reconfigure: that would leave the store without its part | change the part in place through `.borrow_mut()` |
| E0507 `cannot move out of a shared reference` | `let Tracked(s) = &self.share;`: rustc's "consider borrowing here" help for the error above. The pattern `Tracked(s)` still moves the part out; the next help line (`clone`, if `FracGhost<u64>: Copy`) does not apply, since a tracked value is never copied | `.borrow_mut()`, not a pattern |
| E0382 `use of moved value` | a part used again after it was combined (moved) into another, such as returning `Tracked(a)` after `combine(a)` | use each part once; hand out new parts (R1) |

In the trees, for `&mut self` `mut_ref_current(old(self))` is `old(self)` and
`mut_ref_future(old(self))` is `final(self)`; a by-value parameter `v` prints as `old(v)`; `tmp%`
is the part lent by `.borrow_mut()`; `1real / 4real` prints as `1.0 / 4.0` and `1 as real` as
`int_to_real(1)`.

---

## Part 1 · `wf`

Statement: write the body of `wf()`. It is in the `requires` of `read` and `reconfigure` and in
the `ensures` of `new` and `reconfigure`, and it is all they know about `val` and `share`.
Read Parts 2–4 first, then come back: each fact `wf()` must hold is what one of them needs.

| Function | Needs from `wf()` | Why |
|---|---|---|
| `read` | `val` is the value the store's part holds | after agree (R2), `r@` equals the store's part's value; only `wf()` takes it on to `val` |
| `reconfigure` | the fraction the store's part has | update needs the whole (R4); the readers bring back a half, so the store must be known to hold the other half |
| `new` | (it must make both true) | what is left after the two cuts (R1) |

W2's `requires` carries the second fact for a pie, because the guide's `ok()` does not record it.
The exercise's `reconfigure` has no such `requires`: the fact must come from `wf()`. The fraction
written `>= 1real / 2real` fails at the `update` unless `reconfigure` also calls
`self.share.borrow().bounded();` (R2), since `frac() <= 1` is not known without it; `==` needs no
such call.

## Part 2 · `new`

Statement: return a store with `val == v`, `wf()`, and two reader parts of the store's id, each with
fraction `1real / 4real` and value `v`.

### Making a resource and cutting parts off it

**R1 · `let tracked mut g = FracGhost::new(v);` then `let tracked s = g.split_to(f);`** changes the
**context**. `new` makes a whole: `g.frac() == 1real`, `g@ == v`, and an id of its own (two calls
give ids the verifier knows nothing about). `split_to` cuts a part of fraction `f` off `g`:
`s.frac() == f`, `g.frac()` drops by `f`, and both keep `g`'s id and value. Its `requires`,
`0 < f < g.frac()`, is a **goal**: a cut must leave something behind. (`g.split()` cuts `g` in
halves.) Fractions are spec `real`s, exact, and the verifier does their arithmetic. In an exec fn
a bare `let tracked` may stand without a `proof { }` block. Placeholders: `v: u32`, `g s:
FracGhost<u32>` (tracked).

| Experiment | Verifier |
|---|---|
| probe `assert(g.frac() == 1real);` | ✓ known |
| probe `assert(1real / 3real + 1real / 3real + 1real / 3real == 1real);` | ✓ known |
| probe `let tracked t = g.split_to(2real / 3real);` | ✗ precondition `let tracked t = g.split_to(2real / 3real);` · ✗ postcondition `r.0.frac() == 2real / 3real` |

The third probe asks for all that is left: `g` holds 2/3 after the first cut, and `f < g.frac()`
fails for `f` = 2/3. After the failed call the verifier goes on as if it had happened, so `g` is
now smaller and the `ensures` about it fails too. There is no step to toggle:
without the `split_to` line, `s` does not exist.

The exercise is R1 with two cuts, then a `Store` literal with `share: Tracked(g)` and the parts
wrapped as `Tracked(..)`.

## Part 3 · `read`

Statement: `self` is `wf()` and `r` is a reader's part of this store (`r.id() == self.id()`, a
shared borrow). Return the value `r` says: `out == r@`. `r@` is spec, so exec code cannot return it;
it can return `self.val`, and must prove the two equal.

### Two parts hold the same value

**R2 · `a.agree(b);`** changes the **context**: it adds `a@ == b@`. Two parts with one id always
hold the same value, but the verifier knows it only after this call. Its `requires` (the ids are
equal) is a **goal**. `agree` only reads, so both parts may be shared borrows (`&FracGhost`), and
it is proof code. Placeholders: `a b: &FracGhost<u32>` (tracked).

Another fact every part has is also known only after a call: `a.bounded();` (proof code, it only
reads) adds `0 < a.frac() <= 1`. The second and third probes show it.

| Experiment | Verifier |
|---|---|
| probe `assert(a@ == b@);` | ✗ assertion `assert(a@ == b@);` |
| probe `assert(a.frac() <= 1real);` | ✗ unknown |
| probe `a.bounded(); assert(0real < a.frac() <= 1real);` | ✓ known |
| off R2 `a.agree(b);` | ✗ postcondition `a@ == b@,` |

### Worked combination

**W1 · R2 through a `Tracked` field:** whoever holds a slice `s` of a pie learns, at run time, what
it says, from the pie's exec field. `ok()` is about the pie's own part; `agree`, through
`p.kept.borrow()` inside `proof { }`, links that part to `s`. Placeholders: `Pie { filling: u32,
kept: Tracked<FracGhost<u32>> }` with `ok()` meaning `filling == kept@@`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { p.kept.borrow().agree(s); }` | ✗ postcondition `b == (s@ == 1),` · ✘ `old(s).view() == 1` |

The exercise is W1 with `self.share` and `r`, returning `self.val`.

## Part 4 · `reconfigure`

Statement: `self` is `wf()` and behind `&mut`. Both reader parts `a` and `b` come back (owned, the
store's id, together a half). Make the value `v`: afterwards `wf()`, the same id, `val == v`, and
two new reader parts of a quarter each with value `v`.

### Putting parts back together

**R3 · `g.combine(s);`** changes the **context**: `s` is moved into `g`, `g.frac()` grows by
`s.frac()`, and `g` keeps its id and its value, which is also `s@` (so `combine`, like `agree`,
says the two held the same value). Its `requires` (the ids are equal) is a **goal**. This is the
only way a fraction comes back: Verus lets a part be dropped without an error, and then it is gone
for good. Placeholders: `g: &mut FracGhost<u32>`, `s: FracGhost<u32>` (tracked).

| Experiment | Verifier |
|---|---|
| off R3 `g.combine(s);` | ✗ postcondition `final(g).frac() == 1real,` · ✘ `(mut_ref_future(old(g))).frac() == 1.0` |
| probe `assert(old(g)@ == s@);` | ✓ known |

### Changing the value needs the whole

**R4 · `g.update(v);`** changes the **context**: afterwards `g@ == v`, with the same id and
fraction. Its `requires`, `g.frac() == 1real`, is a **goal**: only the whole may change the value,
since a part held by someone else would otherwise still say the old one. So the parts come back
first (R3). Placeholders: `g: &mut FracGhost<u32>`, `s: FracGhost<u32>` (tracked), with
`g.frac() + s.frac() == 1real`.

| Experiment | Verifier |
|---|---|
| probe `g.update(v);` | ✗ precondition `g.update(v);` |
| off R4 `g.update(v);` | ✗ postcondition `final(g)@ == v,` · ✘ `(mut_ref_future(old(g))).view() == old(v)` |

The probe is the update before the combine: `g` alone is not the whole.

### Worked combination

**W2 · R3 + R4 through a `Tracked` field behind `&mut`:** the last slice comes back, the pie is
whole again and gets a new filling. `combine` and `update` go through `p.kept.borrow_mut()` in one
`proof { }` block, and the exec field follows: `ok()` is checked at the return, not in between.
How much the pie keeps is in the `requires`, because `ok()` does not record it; the first row shows
what happens without it.

| Experiment | Verifier |
|---|---|
| off W2 `old(p).kept@.frac() + s.frac() == 1real,` | ✗ precondition `p.kept.borrow_mut().update(f);` · ✗ postcondition `final(p).kept@.frac() == 1real,` |
| off W2 `p.kept.borrow_mut().combine(s);` | ✗ precondition `p.kept.borrow_mut().update(f);` · ✗ postcondition `final(p).kept@.frac() == 1real,` · ✘ `(mut_ref_future(old(p))).kept.frac() == 1.0` |
| off W2 `p.filling = f;` | ✗ postcondition `final(p).ok(),` · ✗ postcondition `final(p).filling == f,` · ✘ `(mut_ref_future(old(p))).ok()` |

The exercise is W2 with two parts to combine instead of one (both through `self.share.borrow_mut()`
in the same `proof { }` block), the fraction coming from `wf()` instead of a `requires`, and then
R1 twice on `self.share` to hand out the two new quarters, before `val` is written.

## Traps

- **Update needs the whole.** Every part handed out must be combined back before `update` (R3,
  R4). A part combined in is moved: it cannot be returned to the reader afterwards. Hand out new
  ones (R1).
- **`wf()` must record the store's fraction.** Without it, `reconfigure` cannot know that the
  store's half plus the readers' half is the whole, and `update` fails its precondition.
- **A fresh `FracGhost::new(v)` is a different resource.** Its id is unrelated to the old one, so
  `final(self).id() == old(self).id()` fails, and the readers' old parts would not belong to it.
- **`@` is a copy for specs, not the tracked part.** `self.share@.agree(r)` and
  `self.share@.combine(a)` are mode errors. Lend the part with `.borrow()` (agree) or
  `.borrow_mut()` (combine, update, split_to).
- **Behind `&mut self`, the part cannot be moved out.** `let Tracked(s) = self.share;` is E0507,
  and rustc's suggested `&self.share` is E0507 again ("cannot move out of a shared reference"); its
  `clone` suggestion does not apply. Use `.borrow_mut()`.
- **Parts can be dropped silently.** Verus does not complain when a part is never used; the error
  shows up later, at the `update` that needed it.
- **Fractions are exact reals.** Write `1real / 4real` (or `0.25`); the trees print `1.0 / 4.0`.
  `split()` cuts in halves, `split_to(f)` cuts off exactly `f`. That every fraction lies in
  `(0, 1]` is known only after `g.bounded();` (R2).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| make a whole with value `v` | `let tracked mut g = FracGhost::new(v);` (frac 1, a fresh id) | R1 |
| cut a part of fraction `f` off `g` | `let tracked s = g.split_to(1real / 4real);` (`0 < f < g.frac()`) | R1 |
| know two parts hold the same value | `a.agree(b);` (ids equal), in proof code | R2 |
| know `0 < g.frac() <= 1` | `g.bounded();` in proof code (`self.share.borrow().bounded();` for the field) | R2 |
| agree with a part in a `Tracked` field | `proof { self.share.borrow().agree(r); }` | W1 |
| put a part back | `g.combine(s);` (ids equal; fractions add, `s` is moved) | R3 |
| change the value | `g.update(v);` (needs `g.frac() == 1real`) | R4 |
| change a part in a field of `&mut self` | `proof { self.share.borrow_mut().combine(a); }`, `let tracked x = self.share.borrow_mut().split_to(f);` | W2 |
| keep the exec copy in step | `self.val = v;` before the return | W2 |
| record what a struct holds | `wf()`: the value link and the fraction it keeps | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

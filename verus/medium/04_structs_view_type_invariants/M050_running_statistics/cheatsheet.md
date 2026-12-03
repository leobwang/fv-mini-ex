# M050 · Running statistics: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs and `impl` blocks, `&mut`
parameters with `old(..)` and `final(..)`, `u64`, `Seq`, `spec fn`, `proof fn`; `Ghost<T>` from E040.
**New here:** a `Ghost<T>` field and how exec code updates it, a struct invariant `well_formed`
kept by a `&mut self` method, unfolding a recursive spec fn on `s.push(x)` with `=~=`, keeping a
`forall` bound and an `exists` (with its witness) across a push.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M050` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `final(self).well_formed()`) | at the return, some conjunct of the invariant does not hold for the new field values | the ✘ tree names the conjunct; add the update or `assert` that re-establishes it (R2) |
| postcondition not satisfied on an `exists` | no witness was found among the terms the verifier has seen | `assert` a fact about the witness term (R5) |
| postcondition not satisfied on a `sum(..)` / `evens(..)` equation | the recursive spec fn did not unfold on the pushed sequence | `assert(s.push(x).drop_last() =~= s);` (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` on a field may leave its type's range | a `requires` on `old(self)` or a conjunct of the invariant that bounds it (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `Verus failed to prove an assertion even though all of its sub-assertions succeeded` | the expanded tree found a proof (often a witness) that the real check did not | treat the top `✘` as real: add the missing step anyway |
| `datatype is opaque here` under a ✘ line | a note on a `Ghost<..>` value in the tree, not a separate error | nothing; fix the ✘ line above it |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`/`exists`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))` and `old(self)` as
`mut_ref_current(old(self))`; a `Ghost` field `self.g@` appears as `self.g`.

---

## Part 1 · `add`

Statement: `Stats` keeps `count`, `total` and `max` of the values added so far, and the ghost field
`seen` records the values themselves. `well_formed` ties them together: `count` is the length of
`seen@`, `total` is `sum(seen@)` (the sum, peeling the last element), `max` is at least every
element, `max == 0` when `seen@` is empty, and otherwise `max` is one of the elements. `add(x)`
must keep `well_formed` and push `x` onto `seen@`; its `requires` rule out overflow of `count + 1`
and `total + x`.

### The ghost field

**R1 · a `Ghost<T>` field** changes the **context**: it is spec-only state carried in the struct
and erased when the code runs. `self.history@` is the value inside, usable in spec code (`ensures`,
`assert`). Exec code cannot compute with it, but it can replace it:
`self.history = Ghost(<spec expression>);` sets the new ghost value. Placeholders: the struct
`Inbox { unread: u64, history: Ghost<Seq<u64>> }`, the message id `m: u64`.

| Experiment | Verifier |
|---|---|
| off R1 `self.history = Ghost(self.history@.push(m));` | ✗ postcondition `final(self).history@ == old(self).history@.push(m)` · ✘ `(mut_ref_future(old(self))).history == (mut_ref_current(old(self))).history.push(old(m))` |
| probe `assert(self.history@.last() == m);` | ✓ known |

### The struct invariant

**R2 · a struct invariant `wf` with `&mut self`** changes the **goal list**:
`requires old(self).wf()` puts every conjunct in the context at entry, and
`ensures final(self).wf()` makes every conjunct a goal at the return, for the new field values. In
between, `wf` may be broken: only the value at the return counts. The entry facts also bound exec
arithmetic on the fields. Placeholders: `Budget { spent, left, cap: u64 }` with
`wf: spent + left == cap`, the amount `k <= left`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.spent + k <= u64::MAX);` | ✓ known |
| probe `assert(self.wf());` | ✗ unknown |
| off R2 `self.left = self.left - k;` | ✗ postcondition `final(self).wf()` · ✘ `(mut_ref_future(old(self))).wf()` |

The second probe sits between the two field updates: there `spent` has grown and `left` has not
shrunk yet, so `wf` is false. That is allowed; the last line restores it before the return.

### Unfolding the spec function on a push

**R3 · `assert(s.push(x).drop_last() =~= s);`** changes the **context**. A recursive spec fn on
sequences (`evens` in the guide, `sum` in the exercise) peels off the last element. So unfolding
`evens(s.push(x))` needs "the pushed sequence without its last element is `s`". The verifier does
not see that by itself. `=~=` makes it compare the two sequences element by element
(extensionality), and afterwards the unfolding works. Placeholders: `s: Seq<u64>`, `x: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x).last() == x);` | ✓ known |
| off R3 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `evens(s.push(x)) == evens(s) + if x % 2 == 0 { 1nat } else { 0nat }` |

The last element is known without help (the probe); what is missing is that the rest is `s`.

### The bound conjunct

**R4 · a `forall` conjunct over a ghost `Seq`** changes the **goal list** of every method that
pushes: the bound must hold for the old elements (from the entry `wf`) **and** for the new one. The
verifier handles `log@.push(x)[i]` for an old index `i` by itself; the new element is the code's
job. Placeholders: `Floor { lo: u64, log: Ghost<Seq<u64>> }` with
`wf: forall|i| 0 <= i < log@.len() ==> lo <= log@[i]`, the reading `x: u64`.

| Experiment | Verifier |
|---|---|
| off R4 `if x < self.lo { self.lo = x; }` | ✗ postcondition `final(self).wf()` |
| probe `assert(self.lo <= x);` | ✓ known |

### The attained conjunct

**R5 · an `exists` in a goal** changes the **goal**: the verifier must find a witness `i`, and it
tries only the terms it has seen that match the body. Asserting a fact about the witness term,
`s.push(x)[s.len() as int]`, puts that term in the context, so the `exists` is found.
Placeholders: `s: Seq<u64>`, `x: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x).len() == s.len() + 1);` | ✓ known |
| off R5 `assert(s.push(x)[s.len() as int] == x);` | ✗ postcondition `exists\|i: int\| 0 <= i < s.push(x).len() && s.push(x)[i] == x` |

The length fact alone does not help: it does not mention `s.push(x)[..]` at any index.

### Worked combinations

**W1 · R1 + R2 + R3:** `EvenTally { n_even: u64, ids: Ghost<Seq<u64>> }` with
`wf: n_even == evens(ids@)`. `w1_record(x)` unfolds `evens` on the pushed log (R3), bumps the
exec counter when `x` is even, then updates the ghost field (R1), so `wf` holds at the return (R2).

| Experiment | Verifier |
|---|---|
| off W1 `assert(self.ids@.push(x).drop_last() =~= self.ids@);` | ✗ postcondition `final(self).wf()` |
| off W1 `if x % 2 == 0 { self.n_even = self.n_even + 1; }` | ✗ postcondition `final(self).wf()` |
| off W1 `self.ids = Ghost(self.ids@.push(x));` | ✗ postcondition `final(self).wf()` · ✗ postcondition `final(self).ids@ == old(self).ids@.push(x)` · ✘ `(mut_ref_future(old(self))).ids == (mut_ref_current(old(self))).ids.push(old(x))` |

**W2 · R3 + R4 + R5:** `Lowest { low: u64, bids: Ghost<Seq<u64>> }` with `wf`: `bids@` is
non-empty, `low` is at most every bid, and `low` is one of the bids. `w2_bid(x)` lowers `low` when
`x` is below it (R4). The attained conjunct needs a witness at the return. When `low` is kept, the
old witness index still works, but only once the verifier compares the old and new bids index by
index: R3's `=~=` does that. When `low` is the new bid, the witness is the new last index (R5).

| Experiment | Verifier |
|---|---|
| off W2 `assert(self.bids@.push(x).drop_last() =~= self.bids@);` | ✗ postcondition `exists\|i: int\| 0 <= i < self.bids@.len() && self.bids@[i] == self.low` · ✘ `bids.index(i) == (mut_ref_future(old(self))).low` |
| off W2 `if x < self.low { self.low = x; }` | ✗ postcondition `forall\|i: int\| 0 <= i < self.bids@.len() ==> self.low <= self.bids@[i]` · ✘ `(mut_ref_future(old(self))).low <= (mut_ref_future(old(self))).bids.index(i)` |
| off W2 `assert(self.bids@[self.bids@.len() - 1] == x);` | ✗ postcondition `exists\|i: int\| 0 <= i < self.bids@.len() && self.bids@[i] == self.low` |

The exercise combines the two: W1's shape for `count`, `total` and `seen` (with `sum` in place of
`evens`), and W2's shape for `max` (an upper bound instead of a lower one, and an empty case).

## Traps

- **`total + x` may overflow `u64`.** The precondition `old(self).total + x <= u64::MAX` rules
  that out, and `old(self).count < u64::MAX` does the same for `count + 1`. `max` is a separate
  field with its own update: nothing about the sum keeps it right.
- **`well_formed` is checked only at the return** (R2). Between field updates it may be false;
  every conjunct must hold again for the final values.
- **`seen@` is spec-only.** Exec code cannot branch on it; decide with the exec fields
  (`self.count == 0`, `x > self.max`), and set the ghost field with `Ghost(..)` (R1).
- **`sum` does not unfold by itself** on `seen@.push(x)` (R3). Without the step the `total`
  conjunct fails, even though it is true.
- **The `exists` conjunct needs a witness** (R5). When `max` is kept, the old witness carries over
  only after R3's `=~=` (W2). When `max` becomes `x`, assert what the new last element of `seen@`
  is; that assert talks about the new `seen@`, so it comes after the ghost update.
- **In the ✘ tree `final(self)` is `mut_ref_future(old(self))`.** Read the conjunct after it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a ghost field in spec code | `self.seen@` | R1 |
| update a ghost field from exec code | `self.seen = Ghost(self.seen@.push(x));` | R1 |
| keep a struct invariant through `&mut self` | `requires old(self).wf()` … `ensures final(self).wf()`; re-establish every conjunct before the return | R2 |
| a field update cannot overflow | a `requires` on `old(self)` (or an invariant conjunct) that bounds it | R2 |
| unfold a last-element spec fn on a push | `assert(s.push(x).drop_last() =~= s);` | R3 |
| keep a `forall` bound across a push | update the bound for the new element: `if x < self.lo { self.lo = x; }` | R4 |
| prove an `exists` | `assert` a fact about the witness term, e.g. `assert(s.push(x)[s.len() as int] == x);` | R5 |
| keep an old `exists` witness across a push | the R3 `=~=` step, which compares old and new elements | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

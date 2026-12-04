# H028 · Generic sorted container: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there; **W1** is
**w1_first_behind**, and **W2** is **Line::add_last**. Toggle a step, save, and watch the same
errors appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `proof { }` blocks,
`assert forall … implies … by { }`, `Option`; topic 04's `View` and `wf()` predicates; and M063: a
trait whose `proof fn` members are laws, called as `T::law(..)`. **New here:** a generic struct
over a law-carrying trait; a law call guarded by `if` to prove a negation; a binary search over an
abstract order; lemmas called on the old sequence before a `Vec` changes; the bag of a sequence
(`to_multiset`) after `insert` and `remove`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H028` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed, on an `assert forall … implies … by { }` | the block does not prove the body for an arbitrary index | the law call at that index inside the block (R1, R3), guarded by `if` when the body is a negation (R2) |
| precondition not satisfied, at a law call, pointing at a `requires` in the trait | the law's `requires` is not known at those arguments; for a generic `T`, often a fact such as `v[k].le(v[k])` or one that the loop forgot | call it where the `requires` holds (inside the `if`, R2), restate `sorted(v@)` in the invariant (W1), or leave the index where it fails out of the range (R1) |
| precondition not satisfied, at a call of a milestone lemma | its `requires` are not known at those arguments; after a `Vec` change, `self@` is the new sequence | call the lemma before the change (W2) |
| postcondition not satisfied, on a bag (`to_multiset`) ensures | nothing about `to_multiset` is known | the library group (R4), or a lemma whose body has it |
| postcondition not satisfied, on `final(self).wf()` | the new sequence is not known to be sorted | the sortedness lemma, called before the change (W2) |
| postcondition not satisfied, on a forall over every element | one index is missing, typically the element compared with itself | the reflexive law at that element (R5) |
| a ✔/✘ tree with `tmp%` | a value Verus named itself (here an element `v@[k]` passed to a law) | read `tmp%` as the argument at that position |

In the trees Verus writes `v[k]` as `v.view().index(k)`, `old(x)` for a parameter's value, and
`mut_ref_current(old(self))` / `mut_ref_future(old(self))` for `old(self)` / `final(self)`.

## The guide's objects

`guide.rs` works on its own trait, so that no entry is the exercise's code. Its names, and the
exercise's names they stand for:

| Guide | Meaning | Exercise |
|---|---|---|
| `trait Ahead: Sized + Copy` | a law-carrying order trait | `TotalOrder` |
| `a.ahead(b)` | spec fn with no body: "`a` is ahead of `b`, or level with it" | `a.le(b)` |
| `T::ahead_self(a)` | law: `a.ahead(a)` | `T::le_refl` |
| `T::ahead_chain(a, b, c)` | law: requires `a.ahead(b)`, `b.ahead(c)`; ensures `a.ahead(c)` | `T::le_trans` |
| `T::ahead_either(a, b)` | law: `a.ahead(b) \|\| b.ahead(a)` | `T::le_total` |
| `a.ahead_exec(&b)` | exec test, returns `a.ahead(b)` | `a.leq(&b)` |
| `lined_up(s)` | `s[i].ahead(s[j])` for every pair `i < j` | `sorted(s)` |
| `Line { items: Vec<T> }`, `ok()` | a struct whose `wf` predicate is `lined_up(items@)` (W2 only) | `SortedVec`, `wf()` |
| `Line::add_last(x)` | push `x` when the last item is ahead of it (W2 only) | `insert` |

Every entry is generic over `T: Ahead`, so the laws are the only facts about `ahead`.

---

## Part 1 · `insert`, with the milestones `lower_bound`, `lemma_insert_sorted`, `lemma_insert_multiset`

Statement: `insert(x)` keeps the container sorted, and its bag gains exactly `x`. The milestones
split it: `lower_bound(v, x)` finds the first position whose element is at or above `x` (everything
before it is strictly below `x`); `lemma_insert_sorted` says that inserting `x` there keeps the
sequence sorted; `lemma_insert_multiset` says what the bag becomes.

### A law once per index

**R1 · `T::ahead_chain(x, s[0], s[k]);` inside an `assert forall`** changes the **context**: `x`
is ahead of `s[0]`, and `lined_up` puts `s[0]` ahead of every later `s[k]`, so `x` is ahead of
every `s[k]`. The law's `requires` are goals at each `k`. At `k == 0` the second one is
`s[0].ahead(s[0])`, which nothing gives without a law: leave `k == 0` out of the range, where the
`requires` already says it. Placeholders: `s: Seq<T>`, `x: T`, generic `T: Ahead`.

| Experiment | Verifier |
|---|---|
| off R1 `T::ahead_chain(x, s[0], s[k]);` | ✗ assertion `implies x.ahead(s[k])` |
| probe `T::ahead_chain(x, s[0], s[0]);` | ✗ precondition `T::ahead_chain(x, s[0], s[0]);` · ✘ `tmp%.ahead(tmp%)` |

In `lemma_insert_sorted` this is the one pair Verus cannot do by itself: `x` against an element
after position `i`, through `s[i]`. Every other pair of `s.insert(i, x)` comes straight from
`sorted(s)` or from the `requires`.

### Proving a negation with a law

**R2 · `if x.ahead(s[k]) { T::ahead_chain(x, s[k], s[m]); }`** changes the **context**: it proves
`!x.ahead(s[k])`. Suppose the opposite: inside the `if`, the law's `requires` hold, and its
`ensures` (`x` ahead of `s[m]`) contradicts the known `!x.ahead(s[m])`. So the branch is
impossible, and the negation follows. Called without the guard, the law's first `requires` is a
goal that nothing meets. Placeholders: `s`, `x`, and a position `m` with `!x.ahead(s[m])`.

| Experiment | Verifier |
|---|---|
| off R2 `T::ahead_chain(x, s[k], s[m]);` | ✗ assertion `implies !x.ahead(s[k])` |
| probe `T::ahead_chain(x, s[0], s[m]);` | ✗ precondition `T::ahead_chain(x, s[0], s[m]);` · ✘ `x.ahead(tmp%)` |

`lower_bound` needs this when `leq` says `x` is not at or above `v[mid]`: every `k < mid` must
then be "not `x` le `v[k]`" too.

### The other direction

**R3 · `T::ahead_either(x, s[k]);` per index** changes the **context**: it gives
`x.ahead(s[k]) || s[k].ahead(x)`. Where `!x.ahead(s[k])` is known, that is `s[k].ahead(x)`.
Placeholders: `s`, `x` with `!x.ahead(s[k])` for every `k`.

| Experiment | Verifier |
|---|---|
| off R3 `T::ahead_either(x, s[k]);` | ✗ assertion `implies s[k].ahead(x)` |

`lower_bound` gives "not `x` le `self@[k]`" before its result, and `lemma_insert_sorted` asks for
"`self@[k]` le `x`": `le_total` per `k` turns one into the other.

### The bag of a sequence

**R4 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**:
without it nothing about `to_multiset` (the bag of a sequence's elements, counting repeats) is
known. With it, the bag after `push`, `insert(i, a)` and `remove(i)` is known: `.insert(a)` of the
old bag for the first two, `.remove(s[i])` for the last. It holds from its line to the end of the
block. Placeholders: `s: Seq<u64>`, `a: u64`.

| Experiment | Verifier |
|---|---|
| off R4 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.push(a).to_multiset() == s.to_multiset().insert(a)` |
| probe `assert(s.insert(0, a).to_multiset() == s.to_multiset().insert(a));` | ✓ known |
| probe `assert(s.len() > 0 ==> s.remove(0).to_multiset() == s.to_multiset().remove(s[0]));` | ✓ known |

### Worked combinations

**W1 · binary search + R1:** the first position `p` whose element is **not** ahead of `x`.
Invariants: the bounds; `lined_up(v@)`, restated because a `while` loop forgets the `requires`;
everything before `lo` is ahead of `x`; the element at `hi`, if there is one, is not. Body: when
`v[mid]` is ahead of `x`, every `k < mid` is too, through `v[mid]` (one chain per `k`), and
`lo = mid + 1`; otherwise `hi = mid`, and the test is the new fact about `hi`.

| Experiment | Verifier |
|---|---|
| off W1 `lined_up(v@),` | ✗ precondition `T::ahead_chain(v@[k], v@[mid as int], *x);` · ✘ `tmp%.ahead(tmp%)` |
| off W1 `forall\|k: int\| 0 <= k < lo ==> v@[k].ahead(*x),` | ✗ postcondition `forall\|k: int\| 0 <= k < p ==> v@[k].ahead(*x),` · ✘ `old(v).view().index(k).ahead(old(x))` |
| off W1 `hi < v.len() ==> !v@[hi as int].ahead(*x),` | ✗ postcondition `p < v.len() ==> !v@[p as int].ahead(*x),` · ✘ `!(old(v).view().index(p).ahead(old(x)))` |
| off W1 `T::ahead_chain(v@[k], v@[mid as int], *x);` | ✗ assertion `implies v@[k].ahead(*x)` |

`lower_bound` is W1 turned around: "before `lo`" becomes "not `x` le `v[k]`", which is a
negation, so the branch that moves `lo` needs R2's guarded call instead of a plain chain. The
invariant about `hi` names only the element at `hi`, not every element after it.

**W2 · R1 + R4 on a struct with a `wf` predicate:** `Line` keeps its items lined up (`ok()`), and
`add_last(x)` pushes `x` when the last item is ahead of it. Before the push, in a proof block on
the **current** items: every item is ahead of `x` (R1 through the last item), and the bag group
(R4). The push adds nothing to prove: afterwards `items@` is the old `items@` with `x` at the end,
and both `ensures` follow.

| Experiment | Verifier |
|---|---|
| off W2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `final(self).items@.to_multiset() == old(self).items@.to_multiset().insert(x),` · ✘ `(mut_ref_future(old(self))).items.view().to_multiset() =~= (mut_ref_current(old(self))).items.view().to_multiset().insert(old(x))` |
| off W2 `T::ahead_chain(self.items@[k], self.items@.last(), x);` | ✗ assertion `implies self.items@[k].ahead(x)` |

`insert` has the same shape: `lower_bound`, R3, then `lemma_insert_sorted` and
`lemma_insert_multiset` on `self@` while it is still the old sequence, then `self.v.insert(i, x)`.

## Part 2 · `contains`

Statement: `contains(&x)` is true exactly when some element is le-equivalent to `x` (le both
ways). Take `lo = lower_bound(&self.v, x)`. If `lo` is the length, no element is at or above `x`.
Otherwise one `leq` decides: when `self@[lo]` le `x`, `lo` is the witness of the `exists`, and
Verus finds it by itself. When not, show that no element `self@[i]` le `x` is at or above `x`:
before `lo` by `lower_bound`, at `lo` because the premise `self@[lo]` le `x` contradicts the test,
and after `lo` because there is no such element at all: `self@[lo]` le `self@[i]` (by `sorted`)
and `self@[i]` le `x` (the premise) give `self@[lo]` le `x` by `le_trans`, which contradicts the
test. No new entry: it is R1's shape, one law call per index, with the range cut to `lo < i` by
an `if` because the law's first `requires` holds only there. Without the `if`, the call is
"precondition not satisfied", pointing at `x.le(y)` in the trait.

## Part 3 · `pop_min`, with the milestone `lemma_sorted_head_min`

Statement: `pop_min()` returns `None` exactly on an empty container, and then leaves it unchanged.
Otherwise it returns `Some(m)` with `m` le every old element, and the old bag is the new bag plus
`m`. `self.v.remove(0)` returns the old `self@[0]` and leaves `self@` as the old
`self@.remove(0)`, which stays sorted by itself.

### The element compared with itself

**R5 · `T::ahead_self(s.last());`** changes the **context**: `lined_up` covers only pairs
`i < j`, so "every element is ahead of the last one" misses the last element itself. One call at
that element closes the `forall`. Placeholders: `s` lined up and nonempty.

| Experiment | Verifier |
|---|---|
| probe `assert(s.last().ahead(s.last()));` | ✗ unknown |
| off R5 `T::ahead_self(s.last());` | ✗ postcondition `forall\|k: int\| 0 <= k < s.len() ==> s[k].ahead(s.last()),` |

`lemma_sorted_head_min` is the same at the other end: `s[0]` against itself. In `pop_min`, call
it on `self@` before the `remove`. For the bag `ensures`, a proof block after the `remove` that
holds only the bag group (R4) is enough: it gives the bag of `s.remove(0)` as the old bag minus
`s[0]`, and the `ensures` (adding `m` back) follows with no other multiset lemma and no `=~=`.

## Traps

- **For a generic `T`, `le` has no body.** Not even `v[k].le(v[k])` is known without `le_refl`
  (R5), and `sorted` covers only pairs `i < j`.
- **A negation needs the guarded form** (R2). `T::le_trans(..)` with unmet `requires` is
  "precondition not satisfied"; put the call inside `if <first requires> { … }`.
- **`lower_bound` says "not `x` le `v[k]`", not "`v[k]` le `x`".** `insert` turns it round with
  `le_total` (R3) before `lemma_insert_sorted`.
- **A `while` loop forgets the `requires`.** Restate `sorted(v@)` in `lower_bound`'s invariant, or
  the `le_trans` call fails its second `requires` (W1).
- **Call the lemmas before `self.v.insert` / `self.v.remove`.** Afterwards `self@` is the new
  sequence, and `lemma_insert_sorted(self@, …)` fails its `requires`. (Or write `old(self)@`
  after the change.)
- **`to_multiset` is unknown without the library group** (R4). One `broadcast use` line covers
  `insert`, `remove` and `push`.
- **`insert` and indexes take `int` in spec code:** write `self@[lo as int]`,
  `lemma_insert_sorted(self@, i as int, x)`.
- **The closed view is open to you.** Everything is one module, so inside the impl `self@` is
  `self.v@`; a client outside the module would see only the contracts.
- **Only `leq` compares in exec code.** `T` is `TotalOrder`, not `Ord`: it has no `<=` or `cmp`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a law at every index | `assert forall\|k: int\| P(k) implies Q(k) by { T::le_trans(a, b, s[k]); }` | R1 |
| a law whose `requires` would fail at one index | shrink the range (`0 < k`) and get that index from elsewhere | R1 |
| prove `!x.le(s[k])` | `by { if x.le(s[k]) { T::le_trans(x, s[k], s[m]); } }` with `!x.le(s[m])` known | R2 |
| "not `x` le `y`" to "`y` le `x`" | `T::le_total(x, y);` | R3 |
| the bag after `insert`, `remove`, `push` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R4 |
| an element against itself | `T::le_refl(s[0]);` | R5 |
| binary search for a boundary | invariants: bounds, `sorted(v@)`, a fact for all `k < lo`, a fact for the element at `hi` | W1 |
| a lemma about the sequence a `Vec` change creates | call it on `self@` before the change | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

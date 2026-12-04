# M073 · Drive a std iterator by hand: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **W1** is
**w1_max**. Toggle a step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, loop isolation
(a loop forgets the `requires`), `Vec` and its view `v@`, `&mut` parameters with `old`/`final`;
and E093: `for x in it: v.iter()`, with `*x` for the item behind the reference `x: &u64`.
**New here:** a std iterator driven by hand with `next()`; vstd's ghost view of it:
- `src.remaining()`, the `Seq` of items `src` will still return. It is **prophetic**: a spec value
  that talks about the future, allowed in specs and invariants, rejected in a `decreases`;
- `src.obeys_prophetic_iter_laws()`, "next() returns what remaining() predicts";
- `src.decrease()`, an `Option<nat>` measure: when it is `Some(d)`, each `Some` from `next()`
  makes `d` smaller. `src.decrease()->Some_0` is that `d`.

All three come from the trait `IteratorSpec`, so the file needs
`use vstd::std_specs::iter::IteratorSpec;`. Also new: `(*final(src))` in an `ensures`, and the
bridge from a fresh `v.iter()` to `v`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M073` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on a clause about `old(src).remaining()` or `(*final(src))` | the loop forgot the laws or what is left, so `next()` told it nothing usable | the invariants `src.obeys_prophetic_iter_laws()` (R2) and "what is left" (R3) |
| decreases not satisfied at end of loop (at the `loop`) | the measure `src.decrease()->Some_0` is not known to shrink: the loop forgot that it is `Some` | the invariant `src.decrease() is Some` (R2) |
| prophetic value not allowed for 'decreases' clause | `remaining()` (or something built from it) is in a `decreases` | `decreases src.decrease()->Some_0` (R2) |
| possible arithmetic underflow/overflow at `c = c + 1` | the counter is not known to stay below the old length, which is below `usize::MAX` | restate the length bound; keep "what is left" (R3) |
| precondition not satisfied at a call on `v.iter()`, pointing at `old(src).remaining().len() <= usize::MAX` | the call's `old(src)` was not linked to `v`'s items (seen in R4's `w1_max` call; `take_below`'s call in the exercise does not show it) | the bridge assert before the call (R4) |
| The result of `final` must be dereferenced | `final(src).remaining()` in an `ensures` | write `(*final(src)).remaining()` |
| no method named `remaining` found for mutable reference `&mut I` | the trait `IteratorSpec` is not imported | `use vstd::std_specs::iter::IteratorSpec;` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `(*final(src))` as `(mut_ref_future(old(src)))`, `s[j]` as `s.index(j)`,
and `v.len()` as `spec_vec_len(v)`.

---

## Part 1 · `take_below`

Statement: `it` is any std iterator over `&u64` items that obeys the laws, whose measure is `Some`,
and with at most `usize::MAX` items left. Call `next()` until an item is `>= k` or `it` runs out, and
return `n`, the number of items below `k` before the stop. Afterwards `it` has consumed exactly those
`n` items and the stopper.

### One call of next()

**R1 · `src.next()`** changes the **context**, but only when `src` obeys the laws. If
`remaining()` was not empty, `next()` returned `Some(remaining()[0])`, and `remaining()` is now the
old one without its first item (`drop_first`). If it was empty, `next()` returned `None` and
`remaining()` is unchanged. Without the laws it says nothing about either. Placeholders:
`src: &mut I` with `I: Iterator<Item = &'a u32>`, at least one item left.

| Experiment | Verifier |
|---|---|
| off R1 `old(src).obeys_prophetic_iter_laws(),` | ✗ postcondition `r == *old(src).remaining()[0],` · ✗ postcondition `(*final(src)).remaining() == old(src).remaining().drop_first(),` · ✘ `r == old(src).remaining().index(0)` · ✘ `(mut_ref_future(old(src))).remaining() =~= old(src).remaining().drop_first()` |
| probe `assert(src.remaining() == old(src).remaining().subrange(1, old(src).remaining().len() as int));` | ✓ known |
| probe `assert(false);` | ✓ known |

The second probe sits in the `None` arm: with one item left, that arm cannot happen. The first shows
that `drop_first` and a `subrange` from 1 are the same to the verifier, with no `=~=`.

### The loop's measure

**R2 · a `loop` that calls `src.next()`** changes the **goal list**: it needs a `decreases`, and the
measure is `src.decrease()->Some_0`. `remaining()` is prophetic, so `remaining().len()` is rejected
there. `next()` makes the measure smaller only while the laws hold and the measure is `Some`, and
`src` changes in the loop, so the invariant must keep both. Placeholders: `src` as in R1; the loop
takes every item.

| Experiment | Verifier |
|---|---|
| off R2 `src.obeys_prophetic_iter_laws(),` | ✗ postcondition `(*final(src)).remaining().len() == 0,` · ✗ invariant maintained `src.decrease() is Some,` |
| off R2 `src.decrease() is Some,` | ✗ termination `loop` |
| probe `src.remaining().len(),` | ✗ termination `src.remaining().len(),` |

The probe adds `src.remaining().len()` as a second (lexicographic) part of the measure. The error is
"prophetic value not allowed for 'decreases' clause", reported before verification.

### What is left

**R3 · the invariant "what is left"**, `src.remaining() == old(src).remaining().subrange(c as int,
old(src).remaining().len() as int)`, changes the **goal list**: after `c` items, `src` still holds
the old items from `c` on. With it, the item `next()` returns is `old(src).remaining()[c]`, and one
pass keeps the invariant at `c + 1` with no assert. `old(src)` in an invariant is `src` at the start
of the function. Placeholders: `src` as in R1, a counter `c: usize`.

| Experiment | Verifier |
|---|---|
| off R3 `src.remaining() == old(src).remaining().subrange(c as int, old(src).remaining().len() as int),` | ✗ postcondition `c == old(src).remaining().len(),` · ✗ overflow `c = c + 1;` |
| probe `assert(src.remaining().len() == old(src).remaining().len() - c);` | ✓ known |

Without it the counter is not tied to the items, so neither the count nor the bound for `c + 1`
survives a pass.

### Worked combination

**W1 · R1 + R2 + R3:** `w1_max(src)` returns the largest item, or 0 when there is none, as a running
maximum `m`. The invariant keeps the laws and the measure (R2), what is left at the counter `c`
(R3), "every item taken so far is `<= m`", and `c == 0 ==> m == 0` for the empty case. It returns
at the `None` from `next()` (R1).

| Experiment | Verifier |
|---|---|
| off W1 `src.obeys_prophetic_iter_laws(),` | ✗ postcondition `forall\|j: int\| 0 <= j < old(src).remaining().len() ==> *old(src).remaining()[j] <= m,` · ✗ overflow `c = c + 1;` · ✘ `old(src).remaining().index(j) <= m` |
| off W1 `src.remaining() == old(src).remaining().subrange(c as int, old(src).remaining().len() as int),` | ✗ postcondition `forall\|j: int\| 0 <= j < old(src).remaining().len() ==> *old(src).remaining()[j] <= m,` · ✗ overflow `c = c + 1;` · ✘ `old(src).remaining().index(j) <= m` |
| off W1 `forall\|j: int\| 0 <= j < c ==> *old(src).remaining()[j] <= m,` | ✗ postcondition `forall\|j: int\| 0 <= j < old(src).remaining().len() ==> *old(src).remaining()[j] <= m,` · ✘ `old(src).remaining().index(j) <= m` |
| off W1 `c == 0 ==> m == 0,` | ✗ postcondition `old(src).remaining().len() == 0 ==> m == 0,` · ✘ `m == 0` |

The exercise has the same loop with a counter and no maximum. It stops early, with a `return`
inside the `Some` arm, and it needs its own "scanned so far" invariant, the one about `k`.

## Part 2 · `stop_and_next`

Statement: run `take_below` on `v.iter()`, then call `next()` once more. Return `n` with the item
after the stopper, or `None` when there is none.

### From v.iter() to v

**R4 · `assert(forall|j: int| 0 <= j < v.len() ==> v[j] == *src.remaining()[j]);`** on a fresh
`v.iter()` changes the **context**. `v.iter()` says that `remaining()` is `v`'s items as references
(`&v[j]`), that the measure is `Some`, and for a slice iterator the laws hold by definition. So each
single item is known (first two probes). But a callee's `forall` about `old(src).remaining()[j]` is
used only at a term `remaining()[j]`, and an `ensures` about `v[j]` contains none. The assert
mentions both for every `j`. Placeholders: `v: &Vec<u32>`; the callee is W1's `w1_max`.

| Experiment | Verifier |
|---|---|
| probe `assert(src.remaining().len() == v.len());` | ✓ known |
| probe `assert(v.len() > 0 ==> *src.remaining()[0] == v[0]);` | ✓ known |
| off R4 `assert(forall\|j: int\| 0 <= j < v.len() ==> v[j] == *src.remaining()[j]);` | ✗ postcondition `forall\|j: int\| 0 <= j < v.len() ==> v[j] <= m,` · ✗ precondition `old(src).remaining().len() <= usize::MAX,` |

Without the assert even the length bound in `w1_max`'s `requires` is not found: nothing links the
call's `old(src)` to `v`. In the exercise this precondition error does not appear: without the
bridge, `take_below`'s `requires` are still proved at the call, and only the `ensures`
`forall|j: int| 0 <= j < r.0 ==> v[j] < k` fails. The second `next()` after `take_below` needs no
assert: the consumption clause says what it returns.

## Traps

- **Import `IteratorSpec`.** Without `use vstd::std_specs::iter::IteratorSpec;` every use of
  `remaining`, `decrease` and `obeys_prophetic_iter_laws` is "no method named … found".
- **`remaining()` is prophetic.** `decreases it.remaining().len()` and
  `decreases old(it).remaining().len() - n` are both rejected ("prophetic value not allowed for
  'decreases' clause"). Use `decreases it.decrease()->Some_0` with the invariant
  `it.decrease() is Some` (R2).
- **The loop forgets the laws** (R2). The `requires` say `old(it)` obeys them; the invariant must
  say the current `it` does, or `next()` gives nothing.
- **Restate the length bound** for `n = n + 1`: inside the loop the `requires` are not known.
- **`final(it).remaining()` is rejected** ("The result of `final` must be dereferenced"). The spec
  writes `(*final(it)).remaining()`; in a tree it is `(mut_ref_future(old(it))).remaining()`.
- **The stopper is consumed.** When `*x >= k`, `next()` has already taken it, so return `n` at once:
  the consumption ensures expects `subrange(n + 1, …)`, and "what is left" plus `next()`'s ensures
  give exactly that.
- **A callee's facts reach the caller only through a term the caller has.** Use the bridge (R4)
  on `v.iter()`. Also, a `forall` about `old(src).remaining()[j]` in a callee's `ensures` was not
  used at the call unless the same `ensures` also mentioned `old(src).remaining()` outside the
  `forall`. `w1_max`'s empty-case clause and `take_below`'s `n <= old(it).remaining().len()` do
  that. Without the empty-case clause, R4 fails even with the bridge.
- **Guard an index probe.** `assert(*src.remaining()[0] == v[0]);` fails: `v` may be empty. Write
  `v.len() > 0 ==> …`.
- **`subrange` takes `int`**: `subrange(n as int, old(it).remaining().len() as int)`.
- **A ghost snapshot is allowed but not needed.** `let ghost r0 = it.remaining();` verifies, but
  `old(it).remaining()` in the invariant already means the value at entry.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the iterator's ghost view | `use vstd::std_specs::iter::IteratorSpec;` then `it.remaining()` | |
| one item, by hand | `match it.next() { Some(x) => … *x …, None => … }` | R1 |
| what `next()` did | laws: `Some(old.remaining()[0])` and `drop_first`, or `None` on empty | R1 |
| a hand loop's measure | `decreases it.decrease()->Some_0` | R2 |
| keep the measure and the laws | `invariant it.obeys_prophetic_iter_laws(), it.decrease() is Some` | R2 |
| what is left after `n` items | `it.remaining() == old(it).remaining().subrange(n as int, old(it).remaining().len() as int)` | R3 |
| the iterator at the return, in `ensures` | `(*final(it)).remaining()` | |
| link a fresh `v.iter()` to `v` | `assert(forall\|j: int\| 0 <= j < v.len() ==> v[j] == *it.remaining()[j]);` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

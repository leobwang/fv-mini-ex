# E060 · Distinct entries are few: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, `Seq` and `Set`,
`forall` with `#[trigger]`, calling a lemma. **New here:** `Seq::no_duplicates`,
`s.unique_seq_to_set()`, `Seq::to_set`, and the vstd set lemmas `lemma_len_subset` and
`set_int_range` (E059, *Pigeonhole bound*, uses the last two on a set; here they meet a sequence).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E060` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `ensures s.len() <= n`) | nothing in the context relates the length of `s` to a size the verifier can bound | `s.unique_seq_to_set();` (R1), then `lemma_len_subset(…)` (R3) |
| precondition not satisfied, pointing at a lemma call and at `failed precondition` in vstd's `seq_lib.rs` or `set_lib.rs` | the lemma's `requires` is not known at the call: `s.no_duplicates()` for R1, `a.subset_of(b)` for R3, `lo <= hi` for `lemma_int_range` | check the arguments (which set is the smaller one?), or establish the `requires` first |
| assertion failed | the asserted fact is not known there | the step that would supply it |

A failed postcondition here shows no ✔/✘ tree: the clause is a single comparison. `note:
diagnostics via expansion` repeats it as `old(s).len() <= old(n)`, where `old(s)` is the parameter
`s` as it was passed in.

---

## Part 1 · `distinct_bounded`

Statement: `s: Seq<int>` has no repeated value (`s.no_duplicates()`) and every entry satisfies
`0 <= s[i] < n`, with `n >= 0`. Then `s.len() <= n`.

### From a sequence to its set

**R1 · `s.unique_seq_to_set();`** changes the **context**. It is a vstd lemma about `s` (a method
call on a `Seq` in proof code). Its `requires`, `s.no_duplicates()`, becomes a goal at the call;
afterwards `s.len() == s.to_set().len()` is known. `s.no_duplicates()` is an open spec fn: any two
different positions `i != j` hold different values `s[i] != s[j]`, and the verifier sees that
definition by itself. `s.to_set()` is the set of values of `s`. Without duplicates it has exactly
`s.len()` elements; nothing about its size is known before the lemma, not even
`s.to_set().len() <= s.len()`. Placeholders: `s: Seq<char>`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.len() >= 2 ==> s[0] != s[1]);` | ✓ known |
| probe `assert(s.to_set().len() <= s.len());` | ✗ unknown |
| off R1 `s.unique_seq_to_set();` | ✗ postcondition `s.to_set().len() == s.len(),` |
| probe `seq!['a', 'a'].unique_seq_to_set();` | ✗ precondition `seq!['a', 'a'].unique_seq_to_set();` |

**R2 · `s.to_set()` and `a.subset_of(b)`** change the **context** with no step. A broadcast lemma
in vstd's default group (`to_set_ensures`) says `s.to_set().contains(x)` exactly when
`s.contains(x)`, that is, when `x == s[i]` for some index `i`. So a requires "every entry of `s`
lies in `a`" gives `s.to_set().subset_of(a)` by itself (`subset_of` means every element of the
first set is in the second). The broadcast gives membership only: no size, and not the other
direction. Placeholders: `s: Seq<char>`, `a: Set<char>` with every `s[i]` in `a`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.len() > 0 ==> s.to_set().contains(s[0]));` | ✓ known |
| probe `assert(s.to_set().subset_of(a));` | ✓ known |
| probe `assert(a.subset_of(s.to_set()));` | ✗ unknown |
| probe `assert(s.to_set().len() <= a.len());` | ✗ unknown |

### Sizes of sets

**R3 · `lemma_len_subset(a, b);`** changes the **context**: its `requires`, `a.subset_of(b)`,
becomes a goal at the call, and afterwards `a.len() <= b.len()` is known. The smaller set comes
first. Every vstd `Set` is finite at this pin, so nothing else is needed. Import it by name:
`use vstd::set_lib::lemma_len_subset;`. Placeholders: `a b: Set<int>` with `a.subset_of(b)`.

| Experiment | Verifier |
|---|---|
| off R3 `lemma_len_subset(a, b);` | ✗ postcondition `a.len() <= b.len(),` |
| probe `lemma_len_subset(b, a);` | ✗ precondition `lemma_len_subset(b, a);` |

**R4 · `set_int_range(lo, hi)`** is the `Set<int>` of the integers `x` with `lo <= x < hi`. Its
membership is known by itself, and so is its size `hi - lo`, but only where `lo <= hi` is known:
for `lo > hi` the set is empty while `hi - lo` is negative. In the exercise `n >= 0` in the
`requires` supplies it. `lemma_int_range(lo, hi)` (E059) states the same two facts, needs
`lo <= hi` itself, and adds nothing here. Placeholders: `lo hi: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(set_int_range(3, 8).contains(5));` | ✓ known |
| probe `assert(set_int_range(3, 8).len() == 5);` | ✓ known |
| probe `assert(set_int_range(lo, hi).len() == hi - lo);` | ✗ unknown |
| probe `assert(lo <= hi ==> set_int_range(lo, hi).len() == hi - lo);` | ✓ known |
| probe `lemma_int_range(lo, hi);` | ✗ precondition `lemma_int_range(lo, hi);` |

### Worked combinations

**W1 · R1 + R2 + R3:** a sequence of distinct characters, each from an alphabet set `a`, is no
longer than `a`. R1 turns `s.len()` into `s.to_set().len()`; R2 makes `s.to_set()` a subset of `a`
by itself; R3 bounds the size of that subset. Both steps are needed.

| Experiment | Verifier |
|---|---|
| off W1 `s.unique_seq_to_set();` | ✗ postcondition `s.len() <= a.len(),` |
| off W1 `lemma_len_subset(s.to_set(), a);` | ✗ postcondition `s.len() <= a.len(),` |

The exercise is W1 with the integer range of R4 in place of the alphabet.

## Traps

- **No size fact about `s.to_set()` comes for free.** Membership does (R2), but even
  `s.to_set().len() <= s.len()` is unknown until a lemma says so. `unique_seq_to_set` (R1) gives
  equality, and it needs `s.no_duplicates()`.
- **`lemma_len_subset` takes the smaller set first** (R3). Swapped arguments give "precondition
  not satisfied" at the call, not a wrong result.
- **`set_int_range(lo, hi)` has size `hi - lo` only where `lo <= hi` is known** (R4). Here
  `n >= 0` comes from the `requires`; in a proof without it the size is unknown.
- **`lemma_int_range(0, n)` from E059 also verifies but is not needed:** the default broadcast
  lemmas already give the range's size. The checker cannot force you to leave it out, and it costs
  nothing.
- **Import set lemmas by name** (`use vstd::set_lib::{lemma_len_subset, set_int_range};`). They are
  not in `vstd::prelude`, and a glob import is avoided in this repo.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "no value appears twice" | `s.no_duplicates()` (open: `i != j ==> s[i] != s[j]`) | R1 |
| length of a duplicate-free sequence as a set size | `s.unique_seq_to_set();` gives `s.len() == s.to_set().len()` | R1 |
| the set of values of a sequence | `s.to_set()`; `s.to_set().contains(x) <==> s.contains(x)` is automatic | R2 |
| every entry in `a` ⟹ subset | automatic: `s.to_set().subset_of(a)` | R2 |
| a subset is no larger | `lemma_len_subset(small, big);` | R3 |
| the integers `lo <= x < hi` as a set | `set_int_range(lo, hi)`, size `hi - lo` when `lo <= hi` is known | R4 |
| distinct entries drawn from a set are at most its size | `s.unique_seq_to_set(); lemma_len_subset(s.to_set(), a);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

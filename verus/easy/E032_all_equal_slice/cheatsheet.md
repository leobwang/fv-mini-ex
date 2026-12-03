# E032 · All equal slice: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u64`,
`forall` over an `int` index, `Seq`, `proof fn`. **New here:** slices `&[u64]` and their view
`s@`, a `for` loop that starts at 1, `#[trigger]`, `<==>` on a `bool` result, and a two-variable
`forall`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E032` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return (`at the end of the function body`, or a `return` the error points to) the verifier's knowledge does not imply the clause | an invariant that carries the missing fact out of the loop, or an early `return` on the bad case (R4) |
| invariant not satisfied before loop | the invariant is false at the start, or a `for lo..hi` range may be empty (`lo > hi` possible), so the verifier does not know `i == lo` at entry (R2) | fix the start values, or return early on the empty case, which gives `hi >= lo` and `i == lo` (R2) |
| invariant not satisfied at end of loop body | invariant + range at the start of the pass, then the body, do not give the invariant for `i + 1` | leave the loop early on the bad case (R4), or strengthen the invariant |
| precondition not satisfied | for `s[i]`: the verifier does not know `i < s.len()` (R1) | a `requires`, an `if`, or the loop range that bounds `i` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range; `s.len() - 1` underflows on an empty slice (R1) | know `s.len() > 0` first |
| Could not automatically infer triggers for this quantifier | Verus stops before verifying: no term in the `forall` can serve as its trigger by itself | `#[trigger]` on the term to match, here `s@[j]` (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing, or a `#[trigger]` of your own (R3) |

In the trees Verus writes `s@` as `s.view()`, `s@[k]` as `s.view().index(k)` and `s.len()` as
`length(s)`; `old(s)` is `s` at the start of the function, and `tmp%` stands for a subexpression.

---

## Part 1 · `all_equal`

Statement: given a slice `s: &[u64]`, return `true` exactly when every two elements of `s` are
equal. The postcondition is `r <==> (forall|i: int, j: int| …)`, so it rules out both wrong
answers: `true` when two elements differ, and `false` when none do. The empty slice, and a slice
of one element, are all equal.

### Reading a slice

**R1 · a slice `s: &[u64]`** is read like a `Vec`: `s.len()` and `s[i]` in exec code. `s[i]` adds
the **precondition** `i < s.len()` to the **goal list**. Spec code talks about the slice's view
`s@`, a `Seq<u64>`: `s@.len()` and `s@[i]` are the same values as `s.len()` and `s[i]`.
Placeholders: `s: &[u64]` with `requires s.len() > 0`, reading the last element.

| Experiment | Verifier |
|---|---|
| off R1 `s.len() > 0,` | ✗ overflow `s[s.len() - 1]` · ✘ `0 <= tmp% - 1` |
| probe `assert(s@.len() == s.len());` | ✓ known |
| probe `let bad = s[s.len()];` | ✗ precondition `let bad = s[s.len()];` · ✘ `tmp% < (length(s))` |

Without the `requires`, `s.len() - 1` may underflow (the `usize` subtraction on an empty slice).
The second probe reads one past the end: the precondition of `s[i]` fails.

### A loop that starts at 1

**R2 · `for i in lo..hi`** puts every invariant at loop entry on the **goal list**. When `lo <= hi`
is known there, the verifier knows `i == lo`. When `lo > hi` is possible (`1..n` with `n` possibly
`0`) it does not, so an invariant that holds because `i` starts at `lo` (here `c < i`, true at
`i = 1`) fails with "invariant not satisfied before loop". An invariant that holds for every `i`,
such as `true` or `c <= i` with `c == 0`, is still proved. An early `return` on the empty case
supplies `hi >= lo`, and with it `i == lo`. Placeholders: `s: &[u64]`, a count `c: usize` of the
places where an element is larger than the one before it.

| Experiment | Verifier |
|---|---|
| off R2 `return 0;` | ✗ invariant on entry `c < i,` · ✗ postcondition `c <= s.len(),` |
| probe `assert(s.len() >= 1);` | ✓ known |

Without the `return`, the empty `if` falls through to the loop with `s.len()` possibly `0`, so the
verifier does not know `i == 1` at entry; the invariant `c < i` is reported, even though it holds
at `i = 1`. The postcondition `c <= s.len()` is reported as well.

### Choosing the trigger

**R3 · `#[trigger]`** marks the term that makes the verifier use a `forall`, and so changes what
the **context** yields. With `#[trigger] s[k]`, the fact `forall|k| … ==> s[k] == tenfold(k)` is
applied at every `j` for which some `s[j]` occurs in the proof. Without it Verus picks a trigger
itself, here `tenfold(k)`, and a goal about `s[j]` alone never brings in `tenfold(j)`. A `forall`
that reads the **same** sequence at `k` and at a fixed index (`s[k]` and `s[0]`) gets no trigger
from Verus at all: it stops with "Could not automatically infer triggers", and you write
`#[trigger] s[k]` on the term with the bound variable. On its own line, `#[trigger]` is a
toggleable step. Placeholders: `s: Seq<int>`, an index `j`, the guide's `tenfold(k) = 10 * k`.

| Experiment | Verifier |
|---|---|
| off R3 `#[trigger]` | ✗ postcondition `s[j] == 10 * j,` |
| probe `forall\|k: int\| 0 <= k < s.len() ==> s[k] <= s[0],` | ✗ unknown (Verus stops before verifying: "Could not automatically infer triggers for this quantifier") |
| probe `assert(s[j] == tenfold(j));` | ✓ known |

The first probe adds a second `requires` whose two terms `s[k]` and `s[0]` read the same sequence;
the exercise's invariant has exactly that form and needs `#[trigger]` on `s@[j]`.

### A `bool` that is a `forall`

**R4 · `ensures b <==> P`** on a `bool` result is two **goals** at every return: `b ==> P` and
`P ==> b` (for `bool`s, `b <==> P` is `b == P`). `return false;` must show `P` false: for
`P = forall|k| …`, an index where it fails. The verifier finds one by itself when that element
appears in the code, here the `if` that reads `s[0]`. `return e;` with `e` a test must show that
`e` is exactly `P` on that path. Placeholders: `s: &[u64]` with `s.len() == 2`, `P` is "every
element is below 10".

| Experiment | Verifier |
|---|---|
| off R4 `return false;` | ✗ postcondition `b <==> (forall\|k: int\| 0 <= k < s@.len() ==> s@[k] < 10),` · ✘ `old(s).view().index(k) < 10` |
| probe `assert(s@[0] < 10);` | ✓ known |

Without the `return`, a slice with `s[0] >= 10` and `s[1] < 10` returns `true`: the `b ==> P`
direction fails, `✘` on the element that is not below 10. The probe sits after the `if`, where
`s[0] < 10` is known.

### Every pair from one anchor

**R5 · a two-variable `forall|i: int, j: int| …`** as a **goal**: the verifier takes arbitrary `i`
and `j` and proves the body for them. A one-variable fact that ties **every** element to one anchor
value gives every pair at once, with no loop and no induction. Placeholders: `t: Seq<int>`, an
anchor `c` with every `t[k]` in `[c, c + 3]`, so any two elements differ by at most 3.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < t.len() ==> c <= t[k] && t[k] <= c + 3,` | ✗ postcondition `forall\|i: int, j: int\| 0 <= i < t.len() && 0 <= j < t.len() ==> t[i] - t[j] <= 3,` |
| probe `assert(t.len() >= 2 ==> t[1] - t[0] <= 3);` | ✓ known |
| probe `assert(forall\|i: int, j: int\| 0 <= i < t.len() && 0 <= j < t.len() ==> t[i] - t[j] <= 2);` | ✗ assertion `assert(forall\|i: int, j: int\| 0 <= i < t.len() && 0 <= j < t.len() ==> t[i] - t[j] <= 2);` |

The first probe is one instance of the pair fact; the second is a stronger claim the anchor fact
does not give (elements `c` and `c + 3` differ by 3).

### Worked combinations

**W1 · R2 + R1 + R3 + R4:** whether no element of `s: &[u64]` is above the first one,
`b <==> (forall|k| … ==> s@[k] <= s@[0])`. The empty case first (R2); a scan from 1 that reads
`s[i]` and `s[0]` (R1); the invariant "every element scanned so far is at most `s@[0]`" with
`#[trigger]` on `s@[j]` (R3); `return false` at the first element above it (R4). The postcondition
reads `s@` twice as well, so it carries a `#[trigger]` too. It has one bound variable, so no pair
step is needed.

| Experiment | Verifier |
|---|---|
| off W1 `return true;` | ✗ invariant on entry `forall\|j: int\| 0 <= j < i ==> #[trigger] s@[j] <= s@[0],` |
| off W1 `forall\|j: int\| 0 <= j < i ==> #[trigger] s@[j] <= s@[0],` | ✗ postcondition `b <==> (forall\|k: int\| 0 <= k < s@.len() ==> #[trigger] s@[k] <= s@[0]),` · ✘ `old(s).view().index(k) <= old(s).view().index(0)` |
| off W1 `return false;` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> #[trigger] s@[j] <= s@[0],` |
| probe `assert(forall\|k: int\| 0 <= k < s@.len() ==> #[trigger] s@[k] <= s@[0]);` | ✓ known |

The probe sits after the loop: the invariant at `i = s.len()` is the whole `forall`.

The exercise uses all five: R2's empty case before a loop from 1, R1's reads `s[i]` and `s[0]`,
an invariant like W1's with `==` in place of `<=` and R3's `#[trigger]`, R4's `return false` at the
first element that differs, and R5's step from "everything equals `s@[0]`" to "every pair is
equal", which the verifier makes by itself after the loop.

## Traps

- **`forall|j: int| 0 <= j < i ==> s@[j] == s@[0]` is rejected outright** without a `#[trigger]`:
  "Could not automatically infer triggers for this quantifier". Both sides read `s@`, and Verus will
  not choose `s@[j]` by itself. Mark `#[trigger] s@[j]`, the term with the bound variable; `s@[0]`
  cannot be a trigger, since it does not mention `j` (R3).
- **`1..s.len()` when `s` may be empty** gives "invariant not satisfied before loop" (R2), even
  though the invariant is true at `i = 1`: with an empty range possible, the verifier does not
  know `i == 1` at entry. Return `true` on the empty case first.
- **`return false` needs no extra step.** The negated postcondition asks for a pair that differs;
  the `if` compares `s[i]` with `s[0]`, so the verifier uses `(i, 0)` as that pair by itself (R4).
- **No pairwise invariant is needed.** "Everything scanned equals `s@[0]`" is enough: after the
  loop the verifier gets `s@[i] == s@[0] == s@[j]` for every pair itself (R5).
- **Exec and spec indexing differ.** In the body write `s[i]` (a `usize` index, bounds-checked);
  in the invariant and `ensures` write `s@[j]` with `j: int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| length and elements of a slice in exec code | `s.len()`, `s[i]` (needs `i < s.len()`) | R1 |
| the slice in spec code | `s@.len()`, `s@[j]` with `j: int` | R1 |
| a loop over `1 .. n - 1` when `n` may be 0 | `if n == 0 { return …; }` then `for i in 1..n invariant … { … }` | R2 |
| a `forall` Verus finds no trigger for | `forall\|j: int\| 0 <= j < i ==> #[trigger] s@[j] == …` | R3 |
| a `bool` result that is exactly a property | `ensures r <==> P`; `return false;` where `P` fails | R4 |
| "every pair" from "every element equals one anchor" | nothing: the verifier does it after the loop | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

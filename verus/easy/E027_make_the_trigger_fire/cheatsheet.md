# E027 · Make the trigger fire: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`, `Seq` and
indexing `s[i]`, a `forall` in a `requires`; an exec `fn` with a named return `(r: u32)`, indexing
a `&Vec<u32>` as `v[k]`, and the overflow check on `u32` arithmetic. E013 (*All below a bound*):
`forall` over an `int` index. **New here:** triggers: `#[trigger]` on a `forall`, and writing a term that matches it so
the verifier uses the `forall` at that term. Here the trigger is given; in E032 (*All equal slice*)
you write a `#[trigger]` yourself.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E027` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the context does not give the clause; with a quantified `requires`, often because no term matched its trigger, so the `forall` was never used | `assert` a term of the trigger's shape at each index the goal needs (R1) |
| assertion failed | the asserted fact is not known there: no instance gives it (an **instance** is the `forall`'s body with `i` replaced by one index `k`), or the instance's **guard** (the left side of its `==>`, here `0 <= k < t.len()`) is not known | the step that would supply it; check the index is in range |
| possible arithmetic underflow/overflow | an exec `+` or `*` may leave its type's range; the bound sits in a `forall` that was not used | `assert` the trigger term for each operand that needs the bound (W1) |
| note: automatically chose triggers for this expression … | information about a `forall` without `#[trigger]`: Verus picked the trigger itself. Not an error; only the `verification results:: N verified, M errors` line counts | nothing; `.toolchain/verus/verus --crate-type=lib --triggers <file>.rs` (from the repo root) prints the chosen triggers, after two notes about vstd's own `seq.rs` (lines 1584 and 1646) that you can skip; `#[trigger]` sets one by hand |

A postcondition that fails here shows no ✔/✘ tree: the clause is one comparison. `note: diagnostics
via expansion` repeats it as the verifier sees it, e.g. `old(s).index(0) + old(s).index(1) > 0`:
`s.index(0)` is `s[0]`, and `old(s)` is the parameter `s` as it was passed in.
An overflow check does show a tree, one line per half of the range check: in W1,
`0 <= tmp% * 3 ✔` / `tmp% * 3 < 4294967296 ✘`, where `tmp%` is a temporary Verus names for the
operand `v[k]`, and `4294967296` is `2^32`, one past the largest `u32`; the `✘` half is the one to
supply a bound for.

---

## Part 1 · `sum_two`

Statement: for a sequence `s` of at least two integers whose every element is positive (written
`forall|i| 0 <= i < s.len() ==> #[trigger] is_pos(s[i])`, where `is_pos(x)` is `x > 0`), prove
`s[0] + s[1] > 0`.

### Firing a trigger

**R1 · a term that matches the trigger** changes the **context**. A `forall` in the context is
not used everywhere: the solver uses it only at terms of the shape its trigger names.
`forall|i: int| 0 <= i < t.len() ==> #[trigger] even(t[i])` means "use me for a term `even(t[k])`";
when such a term appears, the verifier learns the **instance** at `k`, which is the `forall`'s body
with `i` replaced by `k`: `0 <= k < t.len() ==> even(t[k])`. The left side of that `==>` is the
instance's **guard**: the instance says something only where the guard is known.
The goal `t[3] % 2 == 0` contains `t[3]`, but not `even(t[3])`, so the `forall` is never used.
`assert(even(t[3]));` writes the term: the instance at `k = 3` fires and proves the assert, and
`even(t[3])` then unfolds to `t[3] % 2 == 0` (a spec fn without recursion always unfolds). One term
fires one instance, the instance's guard must be known, and the term need not be written as
`t[k]` literally: a term the verifier knows equals `t[k]` (`t.last()`, here `t[4]`) matches too.
Placeholders: `t: Seq<int>` with `t.len() == 5`, `even(x)` is `x % 2 == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(t[3] % 2 == 0);` | ✗ unknown |
| off R1 `assert(even(t[3]));` | ✗ postcondition `t[3] % 2 == 0,` |
| probe `assert(t[4] % 2 == 0);` | ✗ unknown |
| probe `assert(even(t[7]));` | ✗ unknown |
| probe `assert(even(t.last()));` | ✓ known |

The first probe sits above the step: there the goal's own fact is not known yet. After the step,
`t[4]` is still unknown (no term `even(t[4])`), and `even(t[7])` fails because the guard
`7 < t.len()` is false.

### Worked combinations

**W1 · R1 in exec code, at an index the caller picks:** the overflow check of `v[k] * 3` on
`u32` needs `v[k] < 1000`, and only the quantified `requires` (`small(x)` is `x < 1000`) says so.
The term `small(v[k as int])` fires the instance at `k`; its guard `0 <= k < v.len()` is the
`requires` `k < v.len()` (a `usize` is never negative).

| Experiment | Verifier |
|---|---|
| probe `assert(v[k as int] < 1000);` | ✗ unknown |
| off W1 `assert(small(v[k as int]));` | ✗ overflow `v[k] * 3` · ✘ `tmp% * 3 < 4294967296` |

The exercise is R1 twice: one trigger term per index the goal mentions.

## Traps

- **The goal's own terms do not fire the trigger.** `s[0]` appears in the goal, but the trigger is
  `is_pos(s[i])`: only a term `is_pos(s[k])` makes the `forall` usable at `k` (R1).
- **One term, one instance.** Asserting the term at index 0 says nothing about index 1 (R1).
- **The guard comes with the instance.** The instance at `k` is `0 <= k < s.len() ==> is_pos(s[k])`;
  it is useful only where `k` is known to be in range (`s.len() >= 2` covers 0 and 1).
- **The spec cannot be changed** to a trigger that would fire by itself (`#[trigger] s[i]`): the
  `requires` is frozen. Working with a given trigger is the skill here.
- **`.toolchain/verus/verus --crate-type=lib --triggers <file>.rs`** (from the repo root; there is
  no `verus` on the PATH) prints the trigger Verus chose for each `forall`; use it when a `forall`
  has no `#[trigger]` and seems never to be used. Its first notes are about vstd's own `seq.rs`
  (lines 1584 and 1646); yours come after them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use `forall\|i\| … ==> #[trigger] f(s[i])` at index `k` | `assert(f(s[k]));` | R1 |
| the fact at several indices | one `assert(f(s[k]));` per index | R1 |
| a bound from a `forall` for an exec `+` or `*` | `assert(f(v[k as int]));` for each operand that needs it, before the operation | W1 |
| see which trigger Verus chose | `.toolchain/verus/verus --crate-type=lib --triggers <file>.rs` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

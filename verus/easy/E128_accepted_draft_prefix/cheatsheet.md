# E128 · Accepted draft prefix: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases` (E011), `u32`/`usize`, `Vec` and indexing `v[i]`, `forall` over an `int` index (E013).
**New here:** a `while` guard of two conjuncts `A && B`, with the bounds test `A` guarding the
index in `B`; the negated guard plus a bound invariant as the "stopped for a reason" (maximality)
postcondition; the guard itself extending a "so far" invariant; loop isolation for a fact that
relates two `Vec`s.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E128` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows after the loop (the invariants and the negated guard) does not imply that clause | the invariant that carries the missing fact: the bound `k <= n` (R1) or the "so far" `forall` (R2) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | an index `v[i]` that is not known to be `< v.len()` | test the bound first in the `&&` (R1), or restate the `requires` that gives it (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the top of the body, then the body, do not give the invariant again | a guard conjunct that says the new index is fine (R2) |
| note: recommendation not met | a spec index `v[i]` not known to be in range, printed beside a real error; not an error itself | fix the real error |

In the ✔/✘ tree `old(v)` is the parameter `v` as it was passed in, `v.len()` is `spec_vec_len(v)`
and `v[j]` is `v.view().index(j)`.

---

## Part 1 · `accepted_len`

Statement: speculative decoding, greedy case. A draft model proposes `draft[0..n)` with
`n = draft.len()`, and the target model's own greedy token at position `i` is `target[i]`
(`target.len() >= n`; in practice `n + 1`, the last one a bonus token). Return `k`, the number of
draft tokens accepted: every `draft[i]` with `i < k` equals `target[i]`, and `k == n` or
`draft[k] != target[k]`. The last clause rules out a lazy `k = 0`.

### The guard

**R1 · `while A && B`** changes the **context** twice. In the body both `A` and `B` are known.
After the loop only `!(A && B)` is known, that is `!A || !B`: the loop stopped because the index ran
off the end, or because the token there is the one it looks for. `!A` is `i >= v.len()`, not
`i == v.len()`, so the invariant `i <= v.len()` is what turns it into `i == v.len()`. And `&&`
evaluates `B` only when `A` holds: with the bounds test first, `B`'s index `v[i]` is checked knowing
`i < v.len()`. Placeholders: `v: &Vec<u32>`, a stop token `stop: u32`, the index `i: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `i <= v.len(),` | ✗ postcondition `i == v.len() \|\| v[i as int] == stop` |
| probe `assert(v[i as int] != stop);` | ✓ known |
| probe `assert(i >= v.len() \|\| v[i as int] == stop);` | ✓ known |
| probe `let bad: bool = v[i] != stop && i < v.len();` | ✗ precondition `let bad: bool = v[i] != stop && i < v.len();` |

The first probe is `B` in the body; the second is the negated guard after the loop. The third
reads `v[i]` before testing the bound: after the loop `i` may equal `v.len()`, so the read is out
of bounds.

### The "so far" invariant

**R2 · `invariant forall|j: int| 0 <= j < i ==> P(v[j])`** changes the **goal list**: it holds at
`i = 0` (an empty range), and one pass must extend it from `i` to `i + 1`. The body needs no `if`:
the guard's second conjunct says `P(v[i])`, and it is known at the top of the body (R1), which is
exactly the index the pass adds. Placeholders: `v: &Vec<u32>`, a vocabulary size `cap: u32` (a
token id `t` is valid when `t < cap`), the index `i: usize`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < i ==> v[j] < cap,` | ✗ postcondition `forall\|j: int\| 0 <= j < i ==> v[j] < cap` |
| probe `assert(forall\|j: int\| 0 <= j < i + 1 ==> v[j] < cap);` | ✓ known |

The probe, at the top of the body, is the invariant for `i + 1` before `i` moves.

### Loop isolation with two Vecs

**R3 · loop isolation** changes the **context** inside a loop: the function's `requires` are not
known there, and that includes the guard. A guard that reads a second `Vec`, `w[i]`, needs
`i < w.len()`. The first conjunct gives `i < v.len()`, and `v.len() <= w.len()` is known only if
the invariant restates it. Placeholders: `v w: &Vec<u32>` with `requires v.len() <= w.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `v.len() <= w.len(),` | ✗ precondition `while i < v.len() && v[i] <= w[i]` |

The failure is the index `w[i]` in the guard (the error also points into `std_specs/vec.rs`).

### Worked combinations

**W1 · R1 + R2:** the position of the first stop token, with both halves of its meaning: every
token before `i` is not `stop` (R2's invariant), and the scan stopped for a reason, `i` is the end
or `v[i] == stop` (R1's negated guard with the bound). Placeholders as in R1.

| Experiment | Verifier |
|---|---|
| off W1 `i <= v.len(),` | ✗ postcondition `i <= v.len()` · ✗ postcondition `i == v.len() \|\| v[i as int] == stop` · ✘ `i <= spec_vec_len(old(v))` |
| off W1 `forall\|j: int\| 0 <= j < i ==> v[j] != stop,` | ✗ postcondition `forall\|j: int\| 0 <= j < i ==> v[j] != stop` · ✘ `!(old(v).view().index(j) == old(stop))` |

The exercise is W1 on two sequences: the second conjunct compares `draft[k]` with `target[k]`, and
reading `target[k]` adds R3's restated length fact.

## Traps

- **Order inside `&&`** (R1). `draft[k] == target[k] && k < draft.len()` reads before it tests:
  "precondition not satisfied" on both reads. Put the bounds test first.
- **The negated guard says `k >= n`, not `k == n`** (R1). Keep `k <= draft.len()` in the invariant,
  or both the first and the last `ensures` fail.
- **`requires` are forgotten inside loops, the guard included** (R3). `target[k]` in the guard needs
  `draft.len() <= target.len()` restated in the invariant.
- **Both conjuncts belong in the guard.** With `k < draft.len()` alone, the body steps past a
  disagreement, and the "agrees so far" invariant is "not satisfied at end of loop body".
- **Spec indices take `int`.** In `ensures` and `invariant`, write `draft[k as int]`; `draft[i]`
  with `i: int` is already fine.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| loop while in bounds and a test holds | `while i < v.len() && P(v[i]) invariant … decreases v.len() - i, { i = i + 1; }` | R1 |
| "stopped at the end or at a failing element" | `invariant i <= v.len()`; after the loop: `i == v.len() \|\| !P(v[i])` | R1 |
| "every element passed so far is fine" | `invariant forall\|j: int\| 0 <= j < i ==> P(v[j])` | R2 |
| index a second Vec in the guard | restate `requires v.len() <= w.len()` in the invariant | R3 |
| first position where a test fails, with both halves | W1's invariants | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

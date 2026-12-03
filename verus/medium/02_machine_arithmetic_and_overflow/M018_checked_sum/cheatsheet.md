# M018 · Checked sum of a Vec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; `Option` with a `match` in the `ensures` (E020).
**New here:** an overflow test that cannot overflow, proof blocks in exec code, induction over
`s.drop_last()`, and three sequence-extensionality (`=~=`) facts about prefixes.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M018` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | an invariant, an `assert`, or a lemma call that supplies the missing fact |
| postcondition not satisfied, pointing at `return None` inside the loop | at that early return the ensures' `None` arm is not known | a lemma call in a `proof { }` block before the return (R4) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R1), or a stronger invariant |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range; this includes a `+` inside an `if` test | test with a subtraction that cannot underflow (R2) |
| could not prove termination (at a recursive call) | the call's argument is not shown to be smaller under `decreases` | recurse on `s.drop_last()`, not on `s` (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function, and `u64::MAX` is `18446744073709551615`.

---

## Part 1 · `checked_sum`

Statement: return `Some(t)` with `t` the mathematical sum of `v` (the spec fn `sum`, an `int`), or
`None`, and `None` only when that whole sum is above `u64::MAX` (`2^64 - 1`). Returning `None` as
soon as some running total would overflow is right, but the proof must show that the whole sum
overflows then too.

### The loop

**R1 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
A recursive spec fn on sequences (`count` in the guide, `sum` in the exercise) peels off the last
element. So unfolding `count(s.subrange(0, k + 1))` needs "the longer prefix without its last
element is the shorter prefix". The verifier does not see that by itself. `=~=` makes it compare the
two sequences element by element (extensionality), and afterwards the unfolding works.
Placeholders: `s: Seq<u32>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `count(s.subrange(0, k + 1)) == count(s.subrange(0, k))` |

### Overflow test

**R2 · the test `a > u64::MAX - b`** changes the **goal list**. Exec `a + b` on `u64` carries an
overflow goal, `a + b <= u64::MAX`. Testing `a + b > u64::MAX` in exec code computes `a + b` first,
so the test itself overflows. `u64::MAX - b` cannot underflow, since `b <= u64::MAX`. On the branch
where the test is false the verifier knows `a + b <= u64::MAX`, and on the branch where it is true,
`a + b > u64::MAX` (as `int`s). Placeholders: `a b: u64`, the result capped at `u64::MAX`.

| Experiment | Verifier |
|---|---|
| probe `if a + b > u64::MAX { return u64::MAX; }` | ✗ overflow `if a + b > u64::MAX { return u64::MAX; }` · ✘ `a + b < 18446744073709551616` |
| off R2 `if a > u64::MAX - b { return u64::MAX; }` | ✗ overflow `a + b` · ✘ `a + b < 18446744073709551616` |
| probe `assert(a + b <= u64::MAX);` | ✓ known |

vstd's `a.checked_add(b)` (see E047) is an alternative with the same facts: `None` exactly when
`a + b > u64::MAX`. The exercise's solution verifies with either.

### The honest None

**R3 · induction over `s.drop_last()`** changes the **context**: a `proof fn` that calls itself on
`s.drop_last()` gets its own `ensures` for the shorter sequence (the induction hypothesis).
`decreases s.len()` adds the goal that the argument got shorter, so a call on `s` itself fails. The
verifier unfolds `count(s)` one level by itself, but nothing about `count(s.drop_last())` comes
without the call. Placeholders: `s: Seq<u32>`, the fact `count(s) <= s.len()`.

| Experiment | Verifier |
|---|---|
| probe `r3_count_le_len(s);` | ✗ termination `r3_count_le_len(s);` |
| off R3 `r3_count_le_len(s.drop_last());` | ✗ postcondition `count(s) <= s.len()` |

**R4 · `proof { l(x); }` in an exec fn** changes the **context**: exec code cannot call a `proof fn`
directly, so the call goes in a proof block. `l`'s `requires` at `x` become a goal there; its
`ensures` at `x` are known for the rest of the function, including at a `return` right after it.
Placeholders: `v: &Vec<u32>`, the lemma R3.

| Experiment | Verifier |
|---|---|
| probe `assert(count(v@) <= v.len());` | ✗ unknown |
| off R4 `proof { r3_count_le_len(v@); }` | ✗ postcondition `count(v@) <= n` |

**R5 · `assert(s.subrange(0, k) =~= s.drop_last().subrange(0, k));`** changes the **context**: for
`k < s.len()`, the first `k` elements of `s` are also the first `k` elements of the shorter
sequence `s.drop_last()`. With it, a fact about a prefix of `s.drop_last()` (an induction
hypothesis from R3) becomes a fact about the same prefix of `s`. Placeholders: `s: Seq<u32>`,
`k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(count(s.subrange(0, k)) == count(s.drop_last().subrange(0, k)));` | ✗ unknown |
| off R5 `assert(s.subrange(0, k) =~= s.drop_last().subrange(0, k));` | ✗ postcondition `count(s.subrange(0, k)) == count(s.drop_last().subrange(0, k))` |

### After the loop

**R6 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**: the prefix of
full length is `s` itself. After a `for i in 0..v.len()` loop the invariant about
`v@.subrange(0, i)` holds at `i = v.len()`; this step turns it into a fact about `v@`. It is also
the base case `k == s.len()` of a prefix lemma. Placeholders: `s: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `count(s.subrange(0, s.len() as int)) == count(s)` |

### Worked combinations

**W1 · R1 + R6, with an early return:** the index of the first even element, or `None` when there
is none. `return Some(i)` inside the loop ends the function there: the `ensures` is a goal at that
return, with the invariant, `i < v.len()` and the `if` test as context. Invariant: no even element
in the scanned part, `count(v@.subrange(0, i as int)) == 0`. Body: unfold `count` one element (R1).
After the loop: the scanned part is `v@` (R6).

| Experiment | Verifier |
|---|---|
| off W1 `count(v@.subrange(0, i as int)) == 0,` | ✗ postcondition `None => count(v@) == 0` · ✘ `count(old(v).view()) == 0` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `count(v@.subrange(0, i as int)) == 0` |
| probe `assert(count(v@) == 0);` | ✗ unknown |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `None => count(v@) == 0` · ✘ `count(old(v).view()) == 0` |

**W2 · R3 + R5 + R6:** `count` is additive over a split point `k`, by induction on `s.len()`.
Case `k == s.len()`: the prefix is `s` (R6) and the suffix is empty. Case `k < s.len()`: the
prefix is a prefix of `s.drop_last()` (R5), the suffix without its last element is the suffix of
`s.drop_last()`, and the induction hypothesis at `s.drop_last()` (R3) finishes. Every step is
needed: each one's absence leaves the same `ensures` unproved.

| Experiment | Verifier |
|---|---|
| off W2 `assert(s.subrange(0, k) =~= s);` | ✗ postcondition `count(s.subrange(0, k)) + count(s.subrange(k, s.len() as int)) == count(s)` |
| off W2 `assert(s.subrange(0, k) =~= s.drop_last().subrange(0, k));` | ✗ postcondition `count(s.subrange(0, k)) + count(s.subrange(k, s.len() as int)) == count(s)` |
| off W2 `assert(s.subrange(k, s.len() as int).drop_last() =~= s.drop_last().subrange(k, s.len() - 1));` | ✗ postcondition `count(s.subrange(0, k)) + count(s.subrange(k, s.len() as int)) == count(s)` |
| off W2 `w2_split(s.drop_last(), k);` | ✗ postcondition `count(s.subrange(0, k)) + count(s.subrange(k, s.len() as int)) == count(s)` |

The exercise combines them: W1's loop over a prefix (with a running total instead of a search),
R2's test before the addition, and in the overflow branch a call (R4) of your own prefix lemma,
proved with W2's two cases.

## Traps

- **A prefix's sum is at most the whole sum** because the elements are `u64`, never negative. The
  verifier does not know this about `sum` by itself: prove it as a lemma by induction (R3), and
  call it before `return None` (R4). Without it the `None` arm of the `ensures` fails, even though
  `return None` is correct.
- **The overflow test must not overflow.** `if acc + v[i] > u64::MAX` computes `acc + v[i]` in
  `u64` first and fails the overflow check itself; write `if acc > u64::MAX - v[i]` (R2), or use
  `checked_add`.
- **No bound invariant is needed.** Unlike a total that provably fits (M037), here the overflow
  test runs before every addition, so the invariant only says what `acc` is.
- **`sum` does not unfold by itself** on `v@.subrange(0, i + 1)` (R1). Without the step the
  invariant is "not satisfied at end of loop body", and the overflow branch also loses the fact
  that the prefix of length `i + 1` overflows.
- **Recurse on the shorter sequence.** `decreases s.len()` accepts a call on `s.drop_last()`; a call
  on `s` fails it (R3).
- **`subrange` takes `int`.** In spec code `i + 1` on a `usize` is already an `int`, but a bare `i`
  is a `usize`: write `v@.subrange(0, i as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element spec fn one step on a prefix | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R1 |
| test whether `a + b` overflows, without overflowing | `if a > u64::MAX - b { … }` | R2 |
| a fact that needs induction over a sequence | `proof fn l(s: Seq<…>) … decreases s.len() { if s.len() > 0 { l(s.drop_last()); } }` | R3 |
| use a lemma inside an exec fn | `proof { l(x); }` | R4 |
| a prefix of `s` as a prefix of `s.drop_last()` | `assert(s.subrange(0, k) =~= s.drop_last().subrange(0, k));` | R5 |
| the full-length prefix is the sequence | `assert(s.subrange(0, s.len() as int) =~= s);` | R6 |
| a loop over a prefix with an early return | `for i in 0..v.len() invariant P(v@.subrange(0, i as int)) { if … { return …; } … }` | W1 |
| a lemma about a prefix, by induction | `if k == s.len() { R6 } else { R5; l(s.drop_last(), k); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

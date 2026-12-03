# M015 · Powers-of-two table: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u8`/`u32`/`u64`, `Vec` and its view `v@`, `spec fn`, `proof fn`. **New here:**
`Vec::push` with the "entries so far" invariant, loop isolation, conditional invariants, calling a
lemma from exec code in a `proof { }` block, and `by (compute)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M015` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call (R4) or an `assert` that supplies the missing fact |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant (R1), or a weaker one that the last pass also keeps (R3) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound restated in the invariant (R2), or a bound from a lemma and a computed constant (R4, R5) |
| precondition not satisfied (`failed precondition` under the lemma's `requires`) | at the call, the verifier does not know the lemma's `requires` for these arguments | supply the fact first: a guard, or an invariant (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| expression simplifies to `… == …`, which evaluates to false | a `by (compute)` assert computed its term, and the value is not the one you wrote | correct the constant |
| note: recommendation not met (pointing at `std_specs/vec.rs`, outside the repo) | an index `t[i]` whose bound `0 <= i < t.len()` is not known there; it is not an error by itself (the stub prints it; so does a loop without `t.len() == i`) | prove the length fact (the R1 length invariant); only the `error:` lines count |
| loop must have a decreases clause | a `while` loop without `decreases` | add `decreases n - i` (whatever shrinks every pass) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(n)` is `n` at the start of the function.

---

## Part 1 · `pow2_table`

Statement: for `n <= 64`, return a `Vec<u64>` `t` with `n` entries where `t[i] == pow2(i)`, that is
`2^i`. `pow2` and the lemma `lemma_pow2_mono` (`a <= b ==> pow2(a) <= pow2(b)`) are given. Build
the table by doubling a running power `p`; Verus checks that no doubling overflows `u64`.

### Building the table

**R1 · `w.push(x)` with `w.len() == i` and `forall|k: int| 0 <= k < i ==> w[k] == F(k)`** change
the **goal list**: the loop must keep both invariants. After `push`, `w@` is the old `w@` with `x`
appended, so `w.len()` grew by one, `w[old length] == x`, and every earlier entry is unchanged. The
length says where the next push lands; the `forall` says every entry pushed so far is right. At
the end of the loop, with `i == n`, they are the postconditions. Placeholders: `w: Vec<u64>`, the
rule `F(k) = 7 * k`.

| Experiment | Verifier |
|---|---|
| off R1 `w.len() == i,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == 7 * k` · ✗ postcondition `w.len() == n` · ✘ `spec_vec_len(w) == old(n)` |
| off R1 `forall\|k: int\| 0 <= k < i ==> w[k] == 7 * k,` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> w[k] == 7 * k` · ✘ `w.view().index(k) == 7 * k` |
| probe `assert(w[i as int] == 7 * i);` | ✓ known |

Without the length the verifier does not know which index the push wrote, so the entries invariant
breaks too.

### The loop

**R2 · loop isolation** changes the **context** inside a `while` loop: the function's `requires` are
**not** known there. The body and the invariant see only the invariant and the guard. A bound the
body needs is restated in the invariant, where it holds trivially at the start, and nothing in the
loop changes it. Placeholders: `n: u32` with `requires n <= 1000`, the counter `c: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `n <= 1000,` | ✗ overflow `c = c + 1000` · ✘ `c + 1000 < 4294967296` |

In the exercise the restated `n <= 64` does a second job: with the guard `i + 1 < n` it gives
`i <= 62`, which the lemma call (R4) needs.

**R3 · a conditional invariant `i < n ==> x == F(i)`** changes the **goal list**: the loop keeps
"`x` is the next value" only while a next value is still needed. On the last pass the body skips
the update (it would overflow), so after that pass `x == F(i)` is false, but so is `i < n`, and the
implication still holds. Placeholders: `n: u8` with `1 <= n <= 6`, the next value `x: u8` (0, 50,
100, …) and the value emitted last, `last: u8`.

| Experiment | Verifier |
|---|---|
| off R3 `i < n ==> x == 50 * i,` | ✗ overflow `x = x + 50` · ✗ invariant maintained `0 < i ==> last == 50 * (i - 1)` · ✘ `x + 50 < 256` |
| probe `x == 50 * i,` | ✗ invariant maintained `x == 50 * i` |

The probe adds the unconditional invariant: the last pass does not update `x`, so it is not kept.
Updating `x` on that pass instead would compute 300, which does not fit a `u8`.

### Showing that `p * 2` fits

**R4 · a lemma call `proof { l(x); }`** changes the **context**. A `proof fn` cannot be called
directly from exec code, but inside a `proof { … }` block it can. Its `requires` at `x` become a goal
at the call, and its `ensures` at `x` are known for the rest of the function. A lemma proved by
induction (as `lemma_pow3_le` in the guide, `lemma_pow2_mono` in the exercise) gives facts the
verifier cannot find by itself. Placeholders: `k: u64` with `k <= 20`, the guide's
`lemma_pow3_le(a, b)`: `a <= b ==> pow3(a) <= pow3(b)`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(k as nat) <= pow3(20));` | ✗ unknown |
| off R4 `lemma_pow3_le(k as nat, 20);` | ✗ postcondition `pow3(k as nat) <= pow3(20)` |
| probe `proof { lemma_pow3_le(20, k as nat); }` | ✗ precondition `lemma_pow3_le(20, k as nat)` |

The first probe sits before the call, where the fact is not known yet. The last probe calls the
lemma the wrong way round: its `requires a <= b` becomes `20 <= k`, which is not known.

**R5 · `assert(e == v) by (compute);`** changes the **goal**: Verus evaluates the closed term `e` (no
variables), unfolding the recursive spec fn as often as needed, and checks that the result is `v`.
Without it the verifier unfolds `pow3(20)` only one level and cannot see its value. A wrong `v`
gives "expression simplifies to `243 == 244`, which evaluates to false". Placeholders: the guide's
`pow3`; `3^20 = 3486784401`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(20) == 3486784401);` | ✗ unknown |
| off R5 `assert(pow3(20) == 3486784401) by (compute);` | ✗ postcondition `pow3(20) == 3486784401` |
| probe `assert(pow3(5) == 244) by (compute);` | ✗ unknown |

### Worked combinations

**W1 · R4 + R5:** an exec addition `x + y` with `x == pow3(a)`, `y == pow3(b)`, `a, b <= 30`. Its
overflow goal `x + y < 2^64` needs a concrete bound: each lemma call bounds one power by
`pow3(30)` (R4), and `by (compute)` says that `pow3(30) == 205891132094649` (R5). The three facts
together give `x + y <= 2 * 205891132094649`, far below `2^64`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = x + y;` | ✗ overflow `let bad: u64 = x + y;` · ✘ `x + y < 18446744073709551616` |
| off W1 `lemma_pow3_le(a as nat, 30);` | ✗ overflow `x + y` · ✘ `x + y < 18446744073709551616` |
| off W1 `lemma_pow3_le(b as nat, 30);` | ✗ overflow `x + y` · ✘ `x + y < 18446744073709551616` |
| off W1 `assert(pow3(30) == 205891132094649) by (compute);` | ✗ overflow `x + y` · ✘ `x + y < 18446744073709551616` |

The probe does the addition before the proof block: none of the three facts is known yet.

The exercise combines them: a table built by `push` (R1) in a loop that restates `n <= 64` (R2) and
keeps the next power `p` only while it is needed (R3); before each doubling a proof block gives
`p <= pow2(62)` (R4) and the value `pow2(62) == 2^62` (R5), as W1 does for its addition.

## Traps

- **The last doubling overflows.** `pow2(i)` for `i <= 62` fits with room to double, but
  `pow2(63) * 2` does not. Double only when another entry is still needed (`i + 1 < n`), and make
  the invariant on `p` conditional, `i < n ==> …` (R3).
- **`requires` are forgotten inside loops** (R2). Restate `n <= 64` in the invariant, or the lemma
  call's `requires` (`i <= 62`) cannot be shown.
- **A lemma's `ensures` alone do not give a number.** `lemma_pow2_mono` relates two powers, but
  the overflow check needs a bound in digits: add the value of the larger power with
  `by (compute)` (R5).
- **`by (compute)` works on closed terms only.** `pow2(62)` has no variables; `pow2(i)` cannot be
  computed.
- **A `proof fn` is called inside `proof { … }`** in exec code (R4), and its arguments are spec
  values: write `i as nat`.
- **A `while` loop needs `decreases`.** Without it Verus stops with "loop must have a decreases
  clause"; `decreases n - i` works here.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append to a Vec | `t.push(p);` | R1 |
| "every entry pushed so far is right" | `invariant t.len() == i, forall\|j: int\| 0 <= j < i ==> t[j] == …` | R1 |
| a `requires` fact inside the loop | restate it in the invariant | R2 |
| a value kept only while it is still needed | `invariant i < n ==> p == …` | R3 |
| skip the update on the last pass | `if i + 1 < n { p = p * 2; }` | R3 |
| use a lemma in exec code | `proof { lemma_pow3_le(k as nat, 20); }` | R4 |
| the value of a closed spec term | `assert(pow3(20) == 3486784401) by (compute);` | R5 |
| an exec `*` or `+` that cannot overflow | lemma bound + computed constant, in a `proof { }` block | W1 |
| terminate a while loop | `decreases n - i` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# E028 · Choose a witness: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `forall`/`exists`,
`Seq<int>` and `s[i]`. **New here:** the `choose` expression, and what it does and does not promise
about its pick.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E028` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | for a `choose`: the clause needs a conjunct the condition lacks (R2), or the `exists` is not known (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| Could not automatically infer triggers for this quantifier | the `choose` condition has no term Verus can use as a trigger (only arithmetic and comparisons) | mention a function application or index in it, such as `s[i]` or `sq(r)` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met | information, not an error: an index such as `s[zero_index(s)]` is not known to be in range at that point | nothing by itself; only the `verification results:: N verified, M errors` line counts |

In the trees Verus writes the parameter `s` as `old(s)`, and splits a chain `0 <= a < b` into two
comparisons over `tmp%%` names.

---

## Part 1 · `zero_index`

Statement: `zero_index(s)` is some index of `s` that holds `0`, when there is one. The lemma
`zero_index_ok` (Part 2) says what "some index holding 0" must mean: in range, and `s` there is `0`.

### The choose expression

**R1 · `choose|x: T| P(x)`** changes the **context**. It is spec code only: some `x` with `P(x)` if
one exists, and an arbitrary `T` otherwise. Once `exists|x: T| P(x)` is known, `P(choose|x: T| P(x))`
is known; before that, nothing about the pick is. In the guide the `exists` is a `requires`, so the
lemma's body is empty. Placeholders: `sq(x) = x * x`, `some_root(n) = choose|r: int| sq(r) == n`.

| Experiment | Verifier |
|---|---|
| off R1 `exists\|r: int\| sq(r) == n,` | ✗ postcondition `sq(some_root(n)) == n` |
| probe `assert(some_root(n) >= 0);` | ✗ unknown |

The probe fails because a negative `r` with `sq(r) == n` is just as good a pick: `choose` promises
its condition and nothing else. R2 is the fix.

### What goes in the condition

**R2 · the conjuncts of the condition** change the **context** after the pick: for the result `c`
of `choose|x: T| A(x) && B(x)`, both `A(c)` and `B(c)` are known (once the `exists` is), and no other
fact about `c` is. So every fact you will need about the chosen value, a sign or a range, is a
conjunct of the condition. Placeholders: `nonneg_root(n) = choose|r: int| 0 <= r && sq(r) == n`.

| Experiment | Verifier |
|---|---|
| off R2 `0 <= r &&` | ✗ postcondition `nonneg_root(n) >= 0` · ✘ `nonneg_root(old(n)) >= 0` |
| probe `assert(nonneg_root(n) == some_root(n));` | ✗ unknown |

Two `choose`s with different conditions make unrelated picks: even with a nonnegative root known,
`some_root(n)` may be the negative one.

## Part 2 · `zero_index_ok`

Statement: if some index of `s` holds `0`, then `zero_index(s)` is in range and holds `0`.

No new entry. The `requires` is the `exists` of the condition `zero_index` chooses by (R1), so with
the right body for `zero_index` the empty proof verifies, as `r1_choose` and `r2_condition` do in
the guide.

## Traps

- **`choose` needs a trigger term**, like `forall`/`exists`. A condition made only of comparisons
  (`0 <= i < s.len()` alone) gives "Could not automatically infer triggers for this quantifier".
  `s[i]` in the condition is a trigger.
- **`choose` promises only its condition** (R2). Choosing by `s[i] == 0` alone gives an index whose
  entry is `0` but which may be out of range (out of range, `s[i]` is some unspecified int, so it
  may be `0`): "postcondition not satisfied" on `0 <= zero_index(s) < s.len()`.
- **Join the parts with `&&`, as under `exists`, not `==>`.** `0 <= i < s.len() ==> s[i] == 0` holds
  for every out-of-range `i`, so the pick may be one of those.
- **Without the `exists`, the pick is arbitrary** (R1). On a sequence with no `0`, `zero_index(s)` is
  some int about which nothing is known; the lemma's `requires` is what rules that case out.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| some value with property `P`, in spec code | `choose\|x: int\| P(x)` | R1 |
| make `P(choose\|x: int\| P(x))` known | have `exists\|x: int\| P(x)` known (a `requires`, or a witness) | R1 |
| facts `A` and `B` about the pick | `choose\|x: int\| A(x) && B(x)` | R2 |
| a trigger for the condition | mention `s[i]` or a spec fn call `f(x)` in it | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

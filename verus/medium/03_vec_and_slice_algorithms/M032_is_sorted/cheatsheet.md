# M032 · Is sorted: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `Vec` and
its view `v@`, `spec fn`, `proof fn`; `for i in lo..hi` loops (E015, E066) and `Vec::new`/`push`
(E034). **New here:**
`<==>` postconditions and early `return` from a loop, a `for` range that starts at 1, pairwise
invariants kept through transitivity, and counterexample terms for a negated `forall`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M032` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, and `at the end of the function body` or a `return` marked below it) | what the verifier knows at that return does not imply that clause | an invariant or `assert` that supplies the missing fact |
| a ✔/✘ tree under a `b <==> P` clause | the two directions `b ==> P` and `P ==> b`, each marked | look at the `✘` direction. The tree can also mark ✘ a direction that holds trivially: on the stub (`false`) both directions are ✘, though `b ==> P` is true when `b` is false |
| invariant not satisfied before loop | the invariant is false at the start, or it mentions `i` of a `for i in lo..hi` loop where `lo <= hi` is not known, so nothing is known about `i` (R2) | fix the start values, or return early on the empty case so that `lo <= hi` is known |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body, or a stronger invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| Could not automatically infer triggers for this quantifier | Verus found no term to instantiate a `forall`/`exists` by; nothing was verified | write it so that each variable sits in one obvious term: two variables `a < b`, or a `spec fn` as in W1 |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function, and `let tmp%% = …` lines are the bounds of a
quantifier.

---

## Part 1 · `is_sorted`

Statement: return `true` exactly when `v` is sorted, in the pairwise sense: every earlier element is
`<=` every later one. The code may check only adjacent pairs; the proof bridges to all pairs.

### Two directions at every return

**R1 · `ensures b <==> P`** changes the **goal list**: at every return Verus proves both directions,
`b ==> P` and `P ==> b`. A `return true` must show `P`; a `return false` must show `!P`. A `return`
inside a loop is a return like any other: the postcondition is checked there with what is known at
that point (the invariant at `i`, the `if` condition), and the invariant itself is not checked.
Placeholders: `v: &Vec<u8>`, `P` = "some element is 0".

| Experiment | Verifier |
|---|---|
| off R1 `forall\|k: int\| 0 <= k < i ==> v[k] != 0,` | ✗ postcondition `b <==> exists\|k: int\| 0 <= k < v.len() && v[k] == 0` · ✘ `old(v).view().index(k) == 0` |
| probe `assert(!(exists\|k: int\| 0 <= k < v.len() && v[k] == 0));` | ✓ known |

Without the invariant the final `return false` cannot show that no element is 0. The `return true`
inside the loop needs nothing: `v[i] == 0` is the witness.

### A loop that starts at 1

**R2 · `for i in lo..hi` starts with `i == lo` only when `lo <= hi` is known.** That changes the
**context** at loop entry: if `lo <= hi` is not known, Verus knows nothing about `i` there, so an
invariant that mentions `i` can fail with "invariant not satisfied before loop". A loop that may be
empty is fine in itself; the trouble is only the invariant. For `for i in 1..n` with `n` possibly 0,
handle the empty case first with an early `return`: after it `n >= 1` is known and `i` starts at 1.
Placeholders: `v: &Vec<u8>`, the counter `c: usize`.

| Experiment | Verifier |
|---|---|
| off R2 `return 0;` | ✗ invariant on entry `c < i` · ✗ postcondition `c <= v.len()` |
| probe `assert(v.len() >= 1);` | ✓ known |

With `v.len()` possibly 0, the verifier does not know `i == 1` at loop entry, so it cannot show
`c < i` there, although `c = 0`. An invariant that does not mention `i` would pass.

### Pairwise invariants

**R3 · a pairwise invariant `forall|a: int, b: int| 0 <= a < b < n ==> w[a] < w[b]`** changes the
**goal list**: it must be kept when one element joins. The body compares the new element only with
the **last** one. The verifier gets "every earlier element is smaller than the new one" by itself,
from the invariant (`w[a] < w[last]`) and transitivity. Placeholders: `v: &Vec<i64>`; `w` keeps the
"records" of `v`, each element larger than all kept before it.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b],` | ✗ postcondition `forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b]` |
| probe `assert(forall\|a: int\| 0 <= a < w.len() ==> w[a] < v[i as int]);` | ✓ known |

The probe sits inside the `if`, where `w[last] < v[i]` is known: the invariant plus transitivity
give the comparison with every kept element.

### Counterexample terms

**R4 · `assert(F);` mentioning a counterexample** changes the **context**. To prove
`!forall|x| P(x)` the verifier needs one `x` with `!P(x)`, and it only tries `x` for which a term such
as `s[x]` appears in what it knows. Asserting a fact about `s[0]` and `s[1]` puts those terms
there, and the `forall` is refuted at `a = 0, b = 1`. Placeholders: `s: Seq<u8>` with `s.len() >= 2`
and every element 7, so "all distinct" is false.

| Experiment | Verifier |
|---|---|
| probe `assert(!(forall\|a: int, b: int\| 0 <= a < b < s.len() ==> s[a] != s[b]));` | ✗ unknown |
| off R4 `assert(s[0] == s[1]);` | ✗ postcondition `!(forall\|a: int, b: int\| 0 <= a < b < s.len() ==> s[a] != s[b])` |

The probe sits before the step: there the negated `forall` is not known yet. In a loop the
counterexample terms are often already there: an `if v[i - 1] > v[i]` condition mentions both.

### Worked combination

**W1 · R2 + R1 + R4:** `true` exactly when no element of `v` repeats the one before it, written with
the guide's `same_as_prev(s, k)` (`s[k - 1] == s[k]`). Empty `Vec` first (R2); the invariant covers
positions `1..i` (R1); at `return false` the counterexample is position `i`, but the term
`same_as_prev(v@, i)` does not appear in the code, so an `assert` puts it there (R4).

| Experiment | Verifier |
|---|---|
| off W1 `return true;` | ✗ invariant on entry `forall\|k: int\| 1 <= k < i ==> !same_as_prev(v@, k)` |
| off W1 `forall\|k: int\| 1 <= k < i ==> !same_as_prev(v@, k),` | ✗ postcondition `b <==> forall\|k: int\| 1 <= k < v.len() ==> !same_as_prev(v@, k)` · ✘ `!(same_as_prev(old(v).view(), k))` |
| off W1 `assert(same_as_prev(v@, i as int));` | ✗ postcondition `b <==> forall\|k: int\| 1 <= k < v.len() ==> !same_as_prev(v@, k)` · ✘ `!(same_as_prev(old(v).view(), k))` |

The second row fails at the final `true`, the third at `return false;`. W1 checks an adjacent
property, so an adjacent invariant suffices there. The exercise's postcondition is pairwise, so its
invariant must be pairwise too (R3).

## Traps

- **An adjacent invariant is not the postcondition.** `v[k - 1] <= v[k]` for `k < i` does not say
  `v[a] <= v[b]` for all `a < b` without an induction. Keep the invariant pairwise, like the
  postcondition, and let transitivity through `v[i - 1]` extend it (R3).
- **`forall|k: int| 1 <= k < i ==> v[k - 1] <= v[k]` is rejected outright**: "Could not
  automatically infer triggers for this quantifier". Verus will not choose between `v[k - 1]` and
  `v[k]`. W1 avoids it with a `spec fn`; the exercise does not need that form at all.
- **`for i in 1..v.len()` with `v.len()` possibly 0** gives "invariant not satisfied before loop"
  on an invariant that mentions `i` (R2): nothing is known about `i` at entry, although the invariant
  would hold at `i = 1`. Return `true` for the empty `Vec` first.
- **The negated `forall` needs its counterexample terms** (R4). Comparing `v[i - 1]` and `v[i]` in
  the `if` puts them there, so `return false` needs no `assert`; W1's `spec fn` term does need one.
- **`<==>` is two goals** (R1): each `return` proves the direction that its value picks.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "b exactly when P" | `ensures b <==> P`; prove `P` at `return true`, `!P` at `return false` | R1 |
| leave a loop early | `if … { return false; }` inside the `for` | R1 |
| a loop over `1 .. n - 1` | `if n == 0 { return …; }` then `for i in 1..n` | R2 |
| a pairwise invariant | `invariant forall\|a: int, b: int\| 0 <= a < b < w.len() ==> w[a] < w[b]` | R3 |
| refute a `forall` | `assert(…)` about the witness terms, e.g. `assert(s[0] == s[1]);` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

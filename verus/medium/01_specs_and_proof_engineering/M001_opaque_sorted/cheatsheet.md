# M001 · Opaque sortedness: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `spec fn`, `proof fn`, `assert`, `Vec`
and its view `v@`, `&mut` parameters and `old(v)`. **New here:** `#[verifier::opaque]`, `reveal` in
proof code and in exec code, what a reveal opens (facts and goals) and how far it reaches, the
scoped `assert(..) by { reveal(..); }`, and `final(v)` in an `ensures`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M001` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, and under `note: diagnostics via expansion` the clause followed by `function is opaque` | the `ensures` clause is an opaque predicate the verifier cannot see into | `reveal(f);` before the end of the function (R1, R3) |
| postcondition not satisfied on a plain clause such as `s[k] < b` | the fact would follow from an opaque `requires`, whose body is hidden | `reveal(f);` (R1), in exec code inside `proof { }` (R2) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range; the bound that rules it out may sit inside an opaque predicate | a reveal **above** that line (R2) |
| assertion failed | the asserted fact is not known there; after a scoped reveal (R5) the body is hidden again | reveal for this assertion too, or reveal once for the whole block |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. For a `&mut` parameter, `final(v)` appears as
`mut_ref_future(old(v))` and the value at the current point as `mut_ref_current(old(v))`.
`tmp%` is a value Verus computed into a temporary, such as `v[v.len() - 1]`.
`a =~= b` is extensional equality of sequences: same length and equal at every index (Verus proves
an `==` between sequences this way). `s.update(i, x)` is the sequence `s` with index `i` replaced
by `x`; the exec call `v.set(i, x)` on a `&mut Vec` changes `v@` to `old(v)@.update(i, x)`.

---

## Part 1 · `min_of_sorted`

Statement: given a nonempty `v` that is sorted (`sorted(v@)`: for all `i < j`, `v[i] <= v[j]`),
return a value `r` with `r <= v[i]` for every index `i`. `sorted` is opaque.

### Opaque predicates and reveal

**R1 · `#[verifier::opaque]` and `reveal(f);`** change the **context**. An opaque spec fn is a name
without a body: from `all_below(s, b)` the verifier learns nothing about `s[k]`. `reveal(f);` in
proof code makes the body known from its line on, along every path that passes through it. It is
not limited to its block: after an inner `{ reveal(f); }` or `proof { reveal(f); }` closes, the body
is still known (R2 relies on this). But a reveal inside one branch of an `if` does not hold after
the `if`, since the other path never ran it. Only `assert(..) by { reveal(f); }` confines a reveal
to one assertion (R5). Opaque keeps a big quantified definition from flooding the solver in proofs
that never need it.
Placeholders: `all_below(s, b)` = every element of `s` is below `b`, `k` an index of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[k] < b);` | ✗ unknown |
| off R1 `reveal(all_below);` | ✗ postcondition `s[k] < b,` |

The probe sits above the reveal: there `all_below(s, b)` is known, but not what it means.

**R2 · `proof { reveal(f); }`** changes the **context** inside exec code. It is the same reveal,
written as ghost code in a proof block; Verus also accepts a bare `reveal(f);` in an exec `fn`, but
the block makes clear that nothing runs. It acts from its line on, so it goes **above** the first
line that needs the body: here the overflow check of `+ 1` needs `v[last] < 100`.
Placeholders: `v: &Vec<i64>` with `all_below(v@, 100)`, the result `n`.

| Experiment | Verifier |
|---|---|
| probe `let early = v[0] + 1;` | ✗ overflow `let early = v[0] + 1;` · ✘ `tmp% + 1 < 9223372036854775808` |
| off R2 `proof { reveal(all_below); }` | ✗ overflow `v[v.len() - 1] + 1` · ✗ postcondition `n <= 100` · ✘ `tmp% + 1 < 9223372036854775808` |

The probe is the same addition placed above the reveal: it overflows as far as the verifier knows.

## Part 2 · `lemma_sorted_subrange`

Statement: if `s` is sorted and `0 <= lo <= hi <= s.len()`, then `s.subrange(lo, hi)` (the elements
`s[lo] .. s[hi - 1]`) is sorted.

### Revealing a goal

**R3 · `reveal(f);` also opens the goal**, so it changes the **goal**: an `ensures all_below(s, c)`
is opaque too, and only after the reveal does the verifier see the `forall` it stands for. An opaque
fact with the **same arguments** as a known one needs no reveal: the verifier matches the name and
the arguments. A different argument (`c` instead of `b`, a subrange instead of `s`, a pushed
sequence instead of the old one) is a different fact.
Placeholders: `all_below(s, b)` with `b <= c`.

| Experiment | Verifier |
|---|---|
| probe `assert(all_below(s, b));` | ✓ known |
| probe `assert(all_below(s, c));` | ✗ unknown |
| off R3 `reveal(all_below);` | ✗ postcondition `all_below(s, c),` |
| probe `assert(forall\|i: int\| 0 <= i < s.len() ==> s[i] < c);` | ✓ known |

The first two probes sit above the reveal, the last one below it.

## Part 3 · `push_sorted`

Statement: given a sorted `v` and an `x` no smaller than `v`'s last element, append `x` and keep `v`
sorted.

### Changing a `&mut Vec`

**R4 · `v.push(x)` on a `&mut Vec` parameter** changes the **context**: afterwards `v@` is the old
`v@` with `x` appended. In the body `old(v)` is `v` at the start; in `ensures`, `final(v)` is `v` at
the exit. Placeholders: `v: &mut Vec<i64>`, pushed values `1` and `2`.

| Experiment | Verifier |
|---|---|
| probe `assert(v@ == old(v)@.push(1));` | ✓ known |
| off R4 `v.push(2);` | ✗ postcondition `final(v)@ == old(v)@.push(1).push(2)` |

### A reveal for one assertion

**R5 · `assert(F) by { reveal(f); }`** changes the **goal** `F` only: the body is known inside the
block and hidden again after it. Use it to keep a large definition out of the rest of a proof.
Placeholders: `all_below(s, b)` with `s.len() >= 2`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s[0] < b) by { reveal(all_below); }` | ✗ postcondition `s[0] < b,` |
| probe `assert(s[1] < b);` | ✗ unknown |

The probe sits below the scoped reveal: `s[0] < b` is known, the body of `all_below` is not.

### Worked combinations

**W1 · R4 + R2 + R3:** change a `&mut Vec` with `v.set(0, 3)`, then re-establish an opaque
predicate about it. After the change the goal `all_below(final(v)@, 10)` has a new argument, so it
is not matched by name (R3): reveal, and the verifier checks the `forall` on the new sequence.

| Experiment | Verifier |
|---|---|
| off W1 `v.set(0, 3);` | ✗ postcondition `final(v)@ == old(v)@.update(0, 3)` · ✘ `(mut_ref_future(old(v))).view() =~= (mut_ref_current(old(v))).view().update(0, 3)` |
| probe `assert(all_below(v@, 10));` | ✗ unknown |
| off W1 `proof { reveal(all_below); }` | ✗ postcondition `all_below(final(v)@, 10)` · ✘ `all_below((mut_ref_future(old(v))).view(), 10)` |

The exercise does the same with `push` instead of `set`, and `sorted` instead of `all_below`.

## Traps

- **An opaque `requires` is just a name** (R1). `sorted(v@)` in the `requires` tells the verifier
  nothing about `v[0]` until you reveal `sorted`. Opaque exists to keep big quantified definitions
  from flooding the solver in unrelated proofs.
- **`reveal` is ghost code** (R2). In an exec `fn` write `proof { reveal(sorted); }`. A bare
  `reveal(sorted);` is accepted there too, but the proof block says that nothing runs.
- **A reveal acts from its line on** (R1, R2). Put it above the first line that needs the body: an
  overflow check or `assert` above the reveal still fails. It survives the end of a `{ }` or
  `proof { }` block, but not of an `if` branch: reveal before the `if`, not inside one branch.
- **The goal is opaque too** (R3). `ensures sorted(s.subrange(lo, hi))` needs the reveal even though
  `sorted(s)` is already known: different arguments, different fact.
- **A scoped reveal stays in its block** (R5). After `assert(F) by { reveal(f); }`, only `F` is
  known, not the body of `f`.
- **`final(v)` and `old(v)`** (R4). In `push_sorted`'s `ensures`, `final(v)` is `v` at the exit and
  `old(v)` at the start; in the body, plain `v` is the current value.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hide a spec fn's body by default | `#[verifier::opaque]` on the `spec fn` | R1 |
| use an opaque fact in a proof fn | `reveal(f);` above the line that needs it | R1 |
| use an opaque fact in exec code | `proof { reveal(f); }` above the line that needs it | R2 |
| prove an opaque fact on new arguments | `reveal(f);`, then the body's `forall` is the goal | R3 |
| pass an opaque fact on unchanged | nothing: same name and arguments are matched | R3 |
| append to a `&mut Vec` | `v.push(x);` gives `final(v)@ == old(v)@.push(x)` | R4 |
| reveal for one assertion only | `assert(F) by { reveal(f); }` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

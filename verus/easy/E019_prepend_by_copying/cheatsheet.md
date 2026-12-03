# E019 · Prepend by copying: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, `Vec::new` and
`push` (E015), `for` loops with invariants. **New here:** `Seq` values: the literal `seq![…]`,
concatenation `+`, `subrange`, and an invariant that describes a partial copy.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E019` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the view of the Vec you return is not the sequence the `ensures` asks for | an invariant that describes the Vec built so far (R2), or the missing `push` (R1) |
| invariant not satisfied before loop | the invariant is false at the start: the Vec before the loop is not what the invariant says at the first `i` | describe what was pushed before the loop in the invariant, or push it (R1) |
| invariant not satisfied at end of loop body | one pass of the body does not turn the invariant at `i` into the invariant at `i + 1` | the body must push exactly the next element `v[i]` |
| assertion failed | the asserted fact is not known there | the step that would supply it; probes above a step run before it |

A failed postcondition about a whole sequence shows no ✔/✘ tree. Instead, `note: diagnostics via
expansion` repeats the clause as the verifier sees it, e.g.
`r.view() =~= empty().push(old(x)).add(old(v).view())`, followed by `datatype is opaque here`. Read
`x.view()` as `x@`, `empty().push(a)` as `seq![a]`, `.add(…)` as `+`, `=~=` as "equal element by
element", and `old(v)` as the parameter `v` as it was passed in. "Opaque" only says the verifier
did not look inside the sequences; it is not a separate error.

---

## Part 1 · `prepend`

Statement: return a new `Vec<u64>` `r` holding `x` followed by the elements of `v`,
`r@ == seq![x] + v@`.

### Seq values

**R1 · `seq![a, b]`, `s + t` and `w.push(x)`** change the **context**. `seq![a, b]` is a `Seq`
value (spec code only) with the listed elements; `s + t` is `s` followed by `t`; `s.push(x)` is `s`
with `x` appended. After the exec call `w.push(x);` the verifier knows `w@ == old(w)@.push(x)`:
`w@` is the old `w@` with `x` pushed. Two `Seq`s are equal when they have the same length and the
same elements, and `==` on `Seq`s in an `ensures`, `invariant` or `assert` is checked that way
automatically. Placeholders: `w: Vec<u8>`, the literals `7u8, 1u8, 2u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(w@ == seq![7u8, 1u8]);` | ✓ known |
| probe `assert(w@ == seq![1u8] + seq![7u8]);` | ✗ unknown |
| off R1 `w.push(2);` | ✗ postcondition `w@ == seq![7u8] + seq![1u8, 2u8],` |
| probe `assert(w@ == seq![7u8].push(1u8).push(2u8));` | ✓ known |

The second probe fails because `+` keeps order: `seq![1u8] + seq![7u8]` is `seq![1u8, 7u8]`.

### A partial copy in the invariant

**R2 · `s.subrange(lo, hi)` in a loop invariant** changes the **goal list**. `s.subrange(lo, hi)`
is the part `s[lo], …, s[hi - 1]` (`hi` excluded, length `hi - lo`). Its bounds are `int`, so a
`usize` `i` is written `i as int`. A loop that copies elements one by one keeps the invariant
"`w` holds the part copied so far", `w@ == v@.subrange(start, i)`: it holds at `i = start` (an
empty part), each `push` keeps it, and after the loop `i` is the end of the range, so the part is
the whole range asked for. Placeholders: `v: &Vec<u8>`, the start index `k: usize` with
`k <= v.len()`, the copy `w: Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R2 `w@ == v@.subrange(k as int, i as int),` | ✗ postcondition `w@ == v@.subrange(k as int, v.len() as int),` |
| probe `w@ == v@.subrange(0, i as int),` | ✗ invariant on entry `w@ == v@.subrange(0, i as int),` |
| probe `assert(w.len() == i - k);` | ✓ known |

The second probe is an extra invariant that starts at the wrong place: at `i = k` the Vec is empty
but `v@.subrange(0, k)` is not empty unless `k == 0`, and the verifier must cover `k > 0`, so it
fails before the loop. An invariant must describe what the
Vec holds when the loop starts. The third probe shows that the length follows from the `Seq`
equality: no separate `w.len() == …` invariant is needed.

### Worked combinations

**W1 · R1 then R2: a fixed header, then a partial copy.** Push two header bytes, then copy the tail
`v[k..]` with a loop. At `i = k` the Vec already holds the header, so the invariant puts it in front
of the partial copy: `w@ == seq![0xAAu8, 0x55u8] + v@.subrange(k as int, i as int)`. After the loop
`i == v.len()` and the invariant is the postcondition. Placeholders: `v: &Vec<u8>`, `k: usize` with
`k <= v.len()`, the result `w: Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off W1 `w@ == seq![0xAAu8, 0x55u8] + v@.subrange(k as int, i as int),` | ✗ postcondition `w@ == seq![0xAAu8, 0x55u8] + v@.subrange(k as int, v.len() as int),` |
| probe `w@ == v@.subrange(k as int, i as int),` | ✗ invariant on entry `w@ == v@.subrange(k as int, i as int),` |
| probe `assert(w.len() == v.len() - k + 2);` | ✓ known |

The first probe is the invariant without the header: at `i = k` the Vec holds two bytes but the
`subrange` is empty, so it fails before the loop. The last probe shows that the length again
follows from the `Seq` equality.

## Traps

- **The invariant must hold before the first pass.** `r` already holds `x` when the loop starts, so
  an invariant that only talks about the copied part of `v` fails "before loop" (R2's second probe).
- **`subrange` takes `int`.** In spec code a bare `i` is a `usize`: write `v@.subrange(0, i as int)`.
- **`hi` is excluded:** `v@.subrange(0, i as int)` holds `v[0]` to `v[i - 1]`, exactly the elements
  copied before pass `i`.
- **No `=~=` is needed here.** `==` on `Seq`s in an `ensures`, `invariant` or `assert` is checked
  element by element automatically, so after the loop `v@.subrange(0, v.len() as int)` is `v@`
  without a step. This holds only directly in an `ensures`, `invariant` or `assert`. Inside a spec
  fn argument, or in the `requires` of a function you call, it does not: write `assert(s =~= t);`
  first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a Seq with given elements (spec) | `seq![a, b, c]` | R1 |
| `s` followed by `t` | `s + t` | R1 |
| what `w.push(x)` does to the view | nothing to write: afterwards `w@ == old(w)@.push(x)` is known | R1 |
| the elements `lo .. hi - 1` of a Seq | `s.subrange(lo, hi)` (bounds `int`: `i as int`) | R2 |
| "w holds the part of v copied so far" | `invariant w@ == v@.subrange(start, i as int)` | R2 |
| something pushed before the loop | put it in front: `invariant w@ == seq![…] + v@.subrange(…)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

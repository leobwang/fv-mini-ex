# M033 · Count occurrences: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants,
`usize`/`u64`, `Vec` and its view `v@`, `spec fn`, `proof fn`. **New here:** a recursive spec fn that
peels the last element (`s.drop_last()`, `s.last()`), prefixes `v@.subrange(0, i as int)`, sequence
extensionality (`=~=`) to unfold the spec fn on a prefix and to close the loop, an overflow bound on
a counter.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M033` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact (after a loop over a prefix: R2) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R1), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in the invariant (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. An overflow check on `usize` shows two `✘` lines,
one per possible size of `usize` (32 and 64 bits).

---

## Part 1 · `count_occurrences`

Statement: return how many elements of `v` equal `x`, as a `usize` equal to the frozen spec
`count(v@, x)`. `count(s, x)` is defined recursively: `0` on the empty sequence, otherwise
`count(s.drop_last(), x)` plus `1` if the last element `s.last()` is `x`. Here `s.drop_last()` is
`s` without its last element, and `v@.subrange(0, i)` is the prefix `v[0..i)` as a `Seq`.

### Unfolding the spec function on a prefix

**R1 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
A recursive spec fn on sequences (`total` in the guide, `count` in the exercise) peels off the last
element. The verifier unfolds `total(s.subrange(0, k + 1))` one level by itself, but into
`total(s.subrange(0, k + 1).drop_last())`, and it does not see that this sequence **is** the shorter
prefix `s.subrange(0, k)`. `=~=` makes it compare the two sequences element by element
(extensionality); afterwards they are equal, and so are their totals. Placeholders: `s: Seq<u8>`,
`k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(0, k + 1).last() == s[k]);` | ✓ known |
| probe `assert(total(s.subrange(0, k + 1)) == total(s.subrange(0, k + 1).drop_last()) + s[k]);` | ✓ known |
| probe `assert(total(s.subrange(0, k + 1)) == total(s.subrange(0, k)) + s[k]);` | ✗ unknown |
| probe `assert(s.subrange(0, k + 1).drop_last() == s.subrange(0, k));` | ✓ known |
| off R1 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `total(s.subrange(0, k + 1)) == total(s.subrange(0, k)) + s[k]` |

The first two probes show what the verifier does by itself: it knows the last element and unfolds
one level. The third is the gap. The fourth shows that an `assert` with `==` between two sequences
also asks for the element-by-element comparison; `=~=` says so explicitly.

### Closing the loop

**R2 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**: the prefix of full
length is the whole sequence. A loop over prefixes ends knowing a fact about
`v@.subrange(0, v.len() as int)`, while the postcondition speaks of `v@`; without this step the
verifier does not identify the two. Placeholders: `s: Seq<u8>`, `n: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(0, s.len() as int).len() == s.len());` | ✓ known |
| probe `assert(total(s) == n);` | ✗ unknown |
| off R2 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `total(s) == n` |

### A counter that cannot overflow

**R3 · a bound `c <= i` in the invariant** changes the **goal list**: it adds "the bound holds and
is kept", and in exchange the exec `c + 1` is safe. A counter that grows by at most 1 per pass
satisfies `c <= i`; with `i < v.len()` known in the body, `c + 1 <= v.len()`, which fits a `usize`.
Without the bound the loop forgets everything about `c`. Placeholders: `v: &Vec<bool>`, the
counter `c: usize`.

| Experiment | Verifier |
|---|---|
| off R3 `c <= i,` | ✗ overflow `c = c + 1;` · ✗ postcondition `c <= v.len(),` · ✘ `c + 1 < 4294967296` · ✘ `c + 1 < 18446744073709551616` |
| probe `assert(c < v.len());` | ✓ known |

### Worked combination

**W1 · R3 + R1 + R2:** the sum of a `Vec<u8>` with a running total `t: u64`. Invariants: a bound
for the `+` (R3's idea; here `t <= i * 255`, a variable times a literal, with `v.len() <= 1000`
restated because the loop does not see the `requires`), and `t` is the total of the scanned prefix.
Body: unfold `total` one element (R1). After the loop the scanned prefix is
`v@.subrange(0, v.len() as int)`, and one more `=~=` makes that `v@` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `t <= i * 255,` | ✗ overflow `t = t + v[i] as u64;` |
| off W1 `t == total(v@.subrange(0, i as int)),` | ✗ postcondition `t == total(v@)` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `t == total(v@.subrange(0, i as int))` |
| probe `assert(t == total(v@));` | ✗ assertion `assert(t == total(v@));` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `t == total(v@)` |

The exercise is the same loop with a count instead of a sum: the bound is `c <= i` (R3), and the
`+ 1` happens only when `v[i] == x`.

## Traps

- **`count` does not unfold by itself on a prefix** (R1). Without the `drop_last` step the count
  invariant is "not satisfied at end of loop body", even though it is true.
- **The loop ends on a prefix, not on `v@`** (R2). Without the last `=~=` the postcondition fails
  although the invariant at `i = v.len()` says exactly the right thing.
- **Overflow is checked on `c += 1`.** Keep `c <= i` in the invariant (R3); the loop forgets every
  fact about `c` that is not there.
- **`subrange` takes `int`.** In spec code `i + 1` on a `usize` is already an `int`, but a bare `i`
  is a `usize`: write `v@.subrange(0, i as int)` and `v@.subrange(0, v.len() as int)`.
- **`count` returns `nat`, the function a `usize`.** `r == count(v@, x)` compares them as integers;
  no cast is needed in the invariant either.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the prefix `v[0..i)` as a `Seq` | `v@.subrange(0, i as int)` | R1 |
| unfold a last-element spec fn one step on a prefix | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R1 |
| the full prefix is the sequence | `assert(s.subrange(0, s.len() as int) =~= s);` | R2 |
| a counter cannot overflow | `invariant c <= i` | R3 |
| "c counts the scanned part" | `invariant c == F(v@.subrange(0, i as int))` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

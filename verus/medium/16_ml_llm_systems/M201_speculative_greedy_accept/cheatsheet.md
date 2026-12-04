# M201 · Greedy speculative decoding round: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**, **W2** are `w1_prefix` and `w2_one_more`. Toggle its step, save, and watch the
same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` and `while` loops
with invariants and `decreases`, loop isolation, `u32`, `Vec` and its view `v@`, `push`, `spec fn`,
`if`/`else`, `Seq::subrange`. The accepted-prefix scan: a `while` loop with the guard `k < n && a[k] == b[k]`, bounds test first.
**New here:** a `Ghost<spec_fn(..) -> ..>` parameter as an abstract model, a recursive spec over a
growing context (how it unfolds), an induction over that rollout (your own lemma, the SKELETON's
route; or the loop itself, see Traps), calling a lemma from exec code in `proof { }`, and why a
fact about a model's input must be a whole-`Seq` equality.

**Domain words.** A language model generates text one *token* (a `u32` id) at a time: given the
*context* so far it picks the next token. *Greedy* decoding always picks the single most likely
one, so the model acts as a function `next(context) -> token`, and `greedy(next, ctx, n)` is the
first `n` tokens it generates after the prompt `ctx`. Running a large *target* model once per
token is slow. *Speculative decoding* (Leviathan et al.) lets a small, fast *draft* model guess
`d` tokens; then one batched forward pass of the target model scores every draft prefix at once:
`target[i] = next(ctx + draft[0..i))` for `i = 0..d`. The round keeps the draft tokens up to the
first disagreement `k`, and adds the target's own token `target[k]` (the *bonus* token; when all
`d` agree, `k = d` and it is the token after the whole draft). So each round costs one target pass
and yields between 1 and `d + 1` tokens. In the greedy case the output is exactly what plain
greedy decoding produces, and that is the theorem here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M201` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call (R4) or the recursive call (R3) that supplies the missing fact, or a missing invariant |
| precondition not satisfied, pointing at a `requires` line of your lemma | at the call, that `requires` is not known | prove it first; in the exercise it comes from a loop invariant |
| precondition not satisfied, pointing at `target[k]` | the index is not known to be `< target.len()` | restate the length `requires` in the loop invariant (loop isolation) |
| a tree line `out.view() =~= greedy(…)` followed by `datatype is opaque here` | a failed `==` between two `Seq`s, compared element by element; the tree cannot split it further | supply the fact that names the shorter rollout (R4) |
| `old(next)`, `old(ctx)` in the tree | the parameters as passed in; the tree writes `old` for every parameter | nothing |
| recursive function must have a decreases clause | your lemma calls itself and has no `decreases` | add `decreases k` |
| The Verus types 'nat' and 'int' can only be used in ghost code | a lemma call with `k as nat` written outside `proof { }` | wrap the call in `proof { … }` (R4) |
| error[E0308]: mismatched types, with ``expected `FnSpec<(Seq<u32>,), u32>`, found `Ghost<FnSpec<…>>` `` | a `Ghost<..>` parameter passed where its value is expected | pass `next@`, not `next` (R4) |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing; `#[trigger]` on one term silences it |

---

## Part 1 · `verify_round`

Statement: given the draft `draft` (`d` tokens), the target's tokens `target` (`d + 1` of them, with
`target[i] == next(ctx + draft[0..i))` for every `i <= d`), return `out`: the accepted draft
prefix `draft[0..k)` followed by `target[k]`, where `k = out.len() - 1` obeys the acceptance rule
(`k <= d`, every `draft[i] == target[i]` for `i < k`, and `k == d` or `draft[k] != target[k]`), and
`out@ == greedy(next, ctx, out.len())`: the round's output is plain greedy decoding.

### The model as a black box

**R1 · a `Ghost<spec_fn(Seq<u32>) -> u32>` parameter** changes the **context**: `pick@` is a
spec fn and `(pick@)(s)` calls it (the parentheses around `pick@` are needed). Nothing about its
values is known except what the `requires` say, plus one rule: equal arguments give equal values.
For `Seq` arguments that needs a known `s == t`. An equality that only holds element by element
is not used inside the call: `=~=` proves it first (ANNOTATION_EFFECTS: `==` written inside a
function argument is not compared element by element). Placeholders: the seats already `taken`, a
`seat` that the rule `pick` gives for them.

| Experiment | Verifier |
|---|---|
| off R1 `seat == (pick@)(taken@),` | ✗ postcondition `r == (pick@)(taken@.subrange(0, taken.len() as int)),` |
| probe `assert(seat == (pick@)(taken@.subrange(0, taken.len() as int)));` | ✗ unknown |
| off R1 `assert(taken@.subrange(0, taken.len() as int) =~= taken@);` | ✗ postcondition `r == (pick@)(taken@.subrange(0, taken.len() as int)),` |

In the exercise this is why your lemma's `ensures` must be a whole-`Seq` `==`: `greedy` feeds its
own earlier output to `next`, so replacing it by draft tokens inside `next(ctx + …)` needs a `Seq`
equality, not a length plus a `forall` over entries.

### A rollout over a growing context

**R2 · a recursive spec fn over a growing context** changes the **context** one level at a time:
where `seated(pick, 2)` is mentioned, the verifier knows it is `seated(pick, 1)` plus the seat
`pick(seated(pick, 1))`. The call `seated(pick, 1)` that this produces stays folded until a line
mentions it, so each level needs its own mention. `greedy` in the exercise has the same shape, with
`ctx + g` as the rule's input. Placeholders: the seating rule `pick`.

| Experiment | Verifier |
|---|---|
| probe `assert(seated(pick, 2).len() == 2);` | ✗ unknown |
| probe `assert(seated(pick, 2) == seated(pick, 1).push(pick(seated(pick, 1))));` | ✓ known |
| off R2 `assert(seated(pick, 0).len() == 0);` | ✗ assertion `assert(seated(pick, 1).len() == 1);` |
| off R2 `assert(seated(pick, 1).len() == 1);` | ✗ postcondition `seated(pick, 2).len() == 2,` |

For a variable number of levels, mentions do not scale: that is what induction is for (R3).

### Induction in a lemma

**R3 · a `proof fn` with `decreases n` that calls itself on `n - 1`** changes the **context**:
after the call, its `ensures` at `n - 1` is known, and the one-level unfolding at `n` (R2) carries
it to `n`. Guard the call with `if n > 0`; the base case `n == 0` needs nothing when the unfolding
alone proves it. Without `decreases` Verus stops before verifying ("recursive function must have
a decreases clause"). Placeholders: `n: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_len(pick, (n - 1) as nat);` | ✗ postcondition `seated(pick, n).len() == n,` |

**R4 · calling a lemma from exec code** changes the **context**: inside `proof { lemma(…); }` the
lemma's `requires` are goals at that point, and afterwards its `ensures` is known for the rest of
the function. Arguments are spec values: `pick@` for a `Ghost` parameter, `v@` for a `Vec`,
`n as nat` for a machine integer. Written outside `proof { }`, the call is rejected (`n as nat`
is ghost code). Placeholders: `n: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `r3_len(pick@, n as nat);` | ✗ postcondition `r == seated(pick@, n as nat).len(),` |

### Worked combinations

**W1 · R2 + R3:** the first `m` guests sit the same way however many come after them:
`seated(pick, m) == seated(pick, n).subrange(0, m)` for `m <= n`. Induction on `n` down to the base
case `n == m` (R3); `seated(pick, n)` unfolds one level (R2), and cutting its first `m` entries
needs its length, from one `r3_len` call.

| Experiment | Verifier |
|---|---|
| off W1 `r3_len(pick, n);` | ✗ postcondition `seated(pick, m) == seated(pick, n).subrange(0, m as int),` |
| off W1 `w1_prefix(pick, m, (n - 1) as nat);` | ✗ postcondition `seated(pick, m) == seated(pick, n).subrange(0, m as int),` |

Your lemma in the exercise has the same proof: one recursive call. Its statement is different:
two Seqs (draft and target) that agree below `k`, and the target's tokens given by `next`.

**W2 · R1 + R4 + a `Seq`-equality invariant:** copy the first `m` seats of a recorded plan, then
seat one more guest whose seat `pick` gives for those `m` seats. The loop keeps `r@` as one `Seq`
equality with the copied part. After the loop, the lemma call (R4) says that part is
`seated(pick, m)`, and the `ensures` unfolds `seated(pick, m + 1)` one level (R2): the new seat is
`pick` of equal arguments (R1).

| Experiment | Verifier |
|---|---|
| off W2 `r@ == plan@.subrange(0, i as int),` | ✗ postcondition `r@ == seated(pick@, m as nat + 1),` |
| off W2 `w1_prefix(pick@, m as nat, plan.len() as nat);` | ✗ postcondition `r@ == seated(pick@, m as nat + 1),` |

`verify_round` is W2 with the accepted-prefix scan as its loop: it stops at the first disagreement
instead of at a given `m`, and the pushed token is `target[k]`, which the `requires` says is
`next(ctx + draft[0..k))`. The lemma it calls is your own (SKELETON step 1), proved like W1.

## Traps

- **Your lemma's `ensures` must be one `Seq` equality** (R1). Stated as a length plus
  `forall|j| greedy(…)[j] == draft[j]`, its own induction fails with "postcondition not satisfied"
  on that `forall`: `next` sees `greedy(…, k - 1)` and the draft prefix as different arguments.
- **`greedy(next, ctx, k + 1)` unfolds only to `greedy(next, ctx, k)`** (R2). Without the lemma call
  after the loop, nothing says what that is, and the last `ensures` fails.
- **The `requires` are not known inside the loop** (loop isolation). Restate
  `target.len() == draft.len() + 1`, or `target[k]` in the guard is "precondition not satisfied".
  On the SKELETON's route the target `forall` is not needed inside the loop: the lemma is called
  after it, where the `requires` are known again.
- **A second route: the loop is the induction.** Skip the lemma and carry
  `out@ == greedy(next@, ctx@, k as nat)` as a fifth invariant, with the target `forall` restated
  as a sixth; after the loop, `out.push(target[k])` finishes it. Without the restated `forall`:
  "invariant not satisfied at end of loop body" on the `greedy` invariant (the pushed `draft[k]`
  is not known to be `next` of anything). Both routes verify; the lemma route keeps the loop
  about the scan and the induction in one reusable place.
- **`&&` guards its right side.** The bounds test `k < draft.len()` goes first, so `draft[k]` and
  `target[k]` are read only in range.
- **Pass spec values to the lemma:** `next@`, `ctx@`, `draft@`, `target@`, `k as nat`, inside
  `proof { }`. `next` itself is a `Ghost` wrapper (E0308), and `k as nat` outside `proof { }` is
  rejected.
- **`out.len() - 1` in the `ensures` is an `int`**, so `draft[out.len() - 1]` needs no cast.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an abstract model as a parameter | `next: Ghost<spec_fn(Seq<u32>) -> u32>`; call it as `(next@)(s)` | R1 |
| the model gives equal outputs for two Seqs | make `s == t` known (`assert(s =~= t);`, or a lemma whose `ensures` is `s == t`) | R1 |
| unfold a rollout one more level | mention it: `assert(f(x, 1).len() == 1);` | R2 |
| a fact for every `n` | `proof fn l(.., n: nat) ensures P(n) decreases n { if n > 0 { l(.., (n - 1) as nat); } }` | R3 |
| use a lemma in exec code | `proof { l(next@, v@, k as nat); }` | R4 |
| the first `m` entries of a rollout | `seated(pick, m) == seated(pick, n).subrange(0, m as int)` by induction on `n` | W1 |
| a Vec that holds a scanned prefix | `invariant out@ == v@.subrange(0, k as int)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

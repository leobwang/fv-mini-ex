# M198 · Top-k token selection: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and entry
**W1** is `w1_park`. Toggle its step, save, and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants and loop isolation (M037), `Vec` and its view `v@`, `vec![x; n]`, `v.set(i, x)`, `push`,
`&mut` parameters with `old`/`final`, `Seq::no_duplicates` (M191), lemma calls in `proof { }`.
From M112: nested loops, a `Vec<bool>` mark mask whose marks a sequence's `contains` mirrors,
`no_duplicates` kept across a `push`, and `broadcast use lemma_seq_contains_after_push` (M112 R3,
R4). R1 and W1 repeat these briefly on this problem's objects.
**New here:** a masked argmax with a sentinel (R2), an `exists` fact from a lemma call that rules
the sentinel out (R3), and a separation invariant kept across rounds, which also keeps the order
(Part 1).

**Domain words.** A language model emits, at each decoding step, one *logit* per *token id* of its
vocabulary: `logits[t]` is an unnormalised score, and softmax turns the row into probabilities
without changing the order, so the largest logits are the most likely next tokens. *Top-k
sampling* keeps only the `k` largest and samples among them (vLLM's sampler, Hugging Face's
`TopKLogitsWarper`, `torch.topk`). For small `k` a sampler can run `k` rounds of a *masked
argmax*: the index of the largest logit among the ids not yet taken, with a mask of taken ids.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M198` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the invariant or step that supplies the missing fact |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | a stronger invariant (another one it relies on, such as separation), or a step in the body (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it (for `assert(best < n)`: R3's `exists`, or R2's sentinel invariant) |
| precondition not satisfied, pointing at `v[i]` or at a lemma's `requires` | the index is not known to be `< len()`, or the lemma's `requires` is not known at the call | an invariant that bounds the index (R2), or restate the fact the lemma needs |
| Could not automatically infer triggers for this quantifier | Verus found no term to instantiate a `forall` with, and stops before verifying | bind the variable at the type the terms use (`u: usize`, see Traps) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `mut_ref_future(old(v))` is `final(v)` |
| note: while loop: not all errors may have been reported | Verus stopped listing failures in that loop | fix the listed ones and save again |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `top_k`

Statement: given a row `logits` of `n = logits.len()` scores and `1 <= k <= n`, return `idx`, the
ids of `k` tokens with the largest logits, best first: `k` ids, each `< n`, no id twice, in
descending order of logit (`logits[idx[i]] >= logits[idx[j]]` for `i < j`), and **separated**:
every selected logit is `>=` the logit of every id `u < n` that is not in `idx`. Ties go any way.
The given `some_free(sel, n)` says that fewer than `n` distinct ids below `n` leave some id
`u < n` out (`exists|u: usize| u < n && !sel.contains(u)`).

### Contains after a push

**R1 · `broadcast use lemma_seq_contains_after_push;`** (imported with
`use vstd::seq_lib::lemma_seq_contains_after_push;`) changes the **context**: every term
`s.push(x).contains(y)` comes with `s.push(x).contains(y) <==> x == y || s.contains(y)`.
`contains` is an `exists` over the indices, and the verifier does not look for the index by itself. So without the lemma it knows the
direction *out of* the longer sequence (a witness in `s.push(x)` is one in `s` or is `x`), but not
the direction *into* it: neither `s.push(x).contains(x)` nor "what `s` contains, `s.push(x)` still
contains". Where it reaches: from that line to the end of its block, but not into the body of
a loop later in that block (loop isolation); at file level, right after `verus! {`, it reaches
every function and loop. So in the exercise it goes at the top of the outer loop body, or at file
level, not at the top of `top_k`'s body (M112 W2 says the same). Placeholders: `s: Seq<usize>`,
`x y: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x)[s.len() as int] == x);` | ✓ known |
| off R1 `broadcast use lemma_seq_contains_after_push;` | ✗ postcondition `s.push(x).contains(x),` · ✗ postcondition `s.contains(y) ==> s.push(x).contains(y),` · ✘ `old(s).push(old(x)).contains(old(x))` · ✘ `old(s).push(old(x)).contains(old(y))` |

The probe shows the entry itself is known; what is missing is the step from "the entry at index
`s.len()` is `x`" to "`x` is contained".

### The masked argmax with a sentinel

**R2 · a masked argmin (or argmax) with a sentinel** changes the **goal list**: three invariants
describe the best-so-far `b`, with `b == n` meaning "none yet". (a) `b` is the sentinel, or a free
bay already scanned (`b < u && !occ[b]`). (b) While `b` is the sentinel, every bay scanned is
occupied. (c) Once `b` is a bay, it is the cheapest free bay scanned so far. The test
`!occ[u] && (b == n || fee[u] < fee[b])` reads `fee[b]` only when `b != n`, because `||` guards
its right side: the bounds test goes first. Placeholders: a car park of `n` bays, `occ: Vec<bool>`
(occupied), `fee: Vec<i32>`; here the cheapest free bay, where the exercise wants the largest logit.

| Experiment | Verifier |
|---|---|
| off R2 `b == n \|\| (b < u && !occ[b as int]),` | ✗ precondition `fee[b]` · ✗ invariant maintained `b < n ==> forall\|v: int\| 0 <= v < u && !occ[v] ==> fee[b as int] <= fee[v],` · ✗ postcondition `b <= fee.len(),` · ✗ postcondition `b < fee.len() ==> !occ[b as int],` |
| off R2 `b == n ==> forall\|v: int\| 0 <= v < u ==> occ[v],` | ✗ invariant maintained `b < n ==> forall\|v: int\| 0 <= v < u && !occ[v] ==> fee[b as int] <= fee[v],` · ✗ postcondition `b == fee.len() ==> forall\|v: int\| 0 <= v < fee.len() ==> occ[v],` · ✘ `old(occ).view().index(v)` |
| off R2 `b < n ==> forall\|v: int\| 0 <= v < u && !occ[v] ==> fee[b as int] <= fee[v],` | ✗ postcondition `b < fee.len() ==> forall\|v: int\| 0 <= v < fee.len() && !occ[v] ==> fee[b as int] <= fee[v],` · ✘ `old(fee).view().index(b) <= old(fee).view().index(v)` |

Without (b), (c) is not kept either: when `b` first changes from the sentinel to `u`, (c) needs
every bay before `u` to be occupied.

### Ruling the sentinel out

**R3 · an `exists` fact in the context** changes the **context**: the verifier names one witness
`w` with `!occ[w]`, and the `forall` of R2's "every bay occupied" fires at the term `occ[w]`, a
contradiction, so `b == n` is impossible. No `choose` is needed. Here the `exists` is a
`requires`. In the exercise it is the `ensures` of the given `some_free(idx@, n)`, called in a
`proof { }` block; its `requires` (`no_duplicates`, `idx.len() < n`) come from the outer
invariants and `r < k <= n`. Placeholders: as in R2.

| Experiment | Verifier |
|---|---|
| off R3 `exists\|w: usize\| w < occ.len() && !occ[w as int],` | ✗ postcondition `b < fee.len(),` · ✗ postcondition `!occ[b as int],` · ✘ `b < spec_vec_len(old(fee))` |
| probe `assert(b < fee.len());` | ✓ known |

### Worked combination

**W1 · R1 + R3: one round.** Hand out the cheapest free bay `b`, push it on `parked`, set `occ[b]`.
The mask mirrors the list: `forall|u: usize| u < n ==> (occ[u as int] <==> parked@.contains(u))`.
After the push, R1 links `final(parked)@.contains(u)` to `old(parked)@.contains(u)`, so the mirror
holds again. `b` was free, so by the mirror it was not in `parked`, and `no_duplicates` survives the
push with no step. The last `ensures` says `b` is the cheapest among the bays free before the call.

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use lemma_seq_contains_after_push;` | ✗ postcondition `forall\|u: usize\| u < fee.len() ==> (final(occ)[u as int] <==> final(parked)@.contains(u)),` · ✘ `(mut_ref_future(old(parked))).view().contains(u)` |

`top_k` is `k` rounds of W1, with the largest logit instead of the cheapest fee, inside an outer
`for r in 0..k`. The outer invariants are the `ensures` with `k` replaced by `r`, plus the mirror.
What W1 does not show is how the rounds fit together:

- **Separation** (every logit chosen so far is `>=` every logit not chosen yet) is kept because the
  round's `best` is the largest *unchosen* logit (R2's (c)), and an id that is unchosen after the
  push was unchosen before it (R1).
- **Descending** is kept because `best` was unchosen before this round, so separation, at
  `u = best`, already says every earlier logit is `>= logits[best]`. Separation is the invariant
  that keeps the order.

Each round starts with the `broadcast use` (R1) and the `some_free` call (R3), and after the scan
`assert(best < n);` marks where the sentinel is ruled out.

## Traps

- **`contains` does not survive a `push` by itself** (R1). Without the broadcast lemma both the
  mirror and separation are "not satisfied at end of loop body". Put the `broadcast use` at file
  level or inside the loop body: at the top of the fn body it does not reach the loop body, and
  the same two invariants fail.
- **Bind ids as `u: usize`.** In separation the outer `forall|u|`'s only term outside the inner
  `forall` is `idx@.contains(u)`. With `u: int` that term is `idx@.contains(u as usize)`, which
  contains a cast and cannot be a trigger: Verus stops with "Could not automatically infer
  triggers". `forall|u: usize| u < n && !idx@.contains(u) ==> …` works.
- **The sentinel needs a reason to be impossible** (R3). Without the `some_free` call, the
  `assert(best < n)` after the scan fails. Without that assert as well, the same gap shows up
  later: "invariant not satisfied at end of loop body" on every `idx[j] < n`, and "precondition
  not satisfied" on `taken.set(best, true)`. Without R2's invariant (b), the assert fails too,
  and the inner max invariant is no longer kept.
- **Separation keeps the order.** Without it, descending is "not satisfied at end of loop body":
  nothing says the new `best` is `<=` the earlier picks.
- **`||` guards its right side.** Write `best == n || logits[u] > logits[best]`, the sentinel test
  first, or `logits[best]` is an out-of-bounds read (R2).
- **Loop isolation, twice.** Both loops restate `n == logits.len()` (and `taken.len() == n`), and
  the outer loop restates `k <= n`, which `some_free`'s `idx.len() < n` needs (`r < k <= n`).
- **Without distinctness, "the argmax `k` times" would pass** the other clauses. That is why the
  mask, the mirror and `no_duplicates` are needed at all.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `contains` on a sequence after a `push` | `broadcast use lemma_seq_contains_after_push;` (in the loop body, or at file level) | R1 |
| a mask that mirrors a sequence | `forall\|u: usize\| u < n ==> (m[u as int] <==> s@.contains(u))`, kept by `s.push(b); m.set(b, true);` | R1, W1 |
| best-so-far with "none yet" | `let mut b: usize = n;` and invariants (a) `b == n \|\| (b < u && !m[b as int])`, (b) `b == n ==> forall\|v: int\| 0 <= v < u ==> m[v]`, (c) `b < n ==> forall …` | R2 |
| a guarded comparison | `!m[u] && (b == n \|\| x[u] > x[b])` | R2 |
| rule out the sentinel | an `exists` fact (a lemma call in `proof { }`), then `assert(b < n);` | R3 |
| one round: pick, push, mark | `let b = …; s.push(b); m.set(b, true);` | W1 |
| order kept across rounds | separation: chosen `>=` unchosen, as an outer invariant | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# H109 · Prefix cache: never trust the hash: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R7's step
is in `Tree::add`, just above `r7_caller`), and entries **W1**, **W2**, **W3** are `w1_check`,
`w2_frame` and `w3_book`. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `while` loops with
invariants and `decreases`, `u32`/`u64`, `Vec` and its view `v@`, `spec fn`, structs with
`&mut self` methods and `old`/`final`, a recursive spec fn with `decreases`, `Option` and `match`.
**New here:** `vstd::hash_map::HashMapWithView` (`get`, `insert`) as an untrusted index, a recursive
spec fn along a parent chain, induction along that chain, `Seq::is_prefix_of` as a frame,
early returns that each prove a "why it stopped" clause, a `#[verifier::opaque]` spec fn known
only through lemmas, `exists` goals through a named spec fn, `assert forall … by { lemma(…); }`,
and a loop invariant that holds only under a hypothesis (`P ==> forall …`).

**Domain words.** A *KV cache* holds the attention keys and values of every token a request has
seen; computing it for a long prompt is the expensive part of the first step. vLLM's *automatic
prefix caching* keeps the KV cache of earlier prompts in *blocks* of 16 tokens and lets a new
request reuse every leading block whose tokens, and all tokens before them, match. Each cached
block has a *parent*: the block before it in the prompt that created it (none, here `ROOT`, for a
first block). Following parents from a block back to a first block gives its *full prefix*. vLLM
finds cached blocks through a hash table keyed by a *block hash* that covers the block and
everything before it (here `chain_hash`, a polynomial hash mod 2^64). Different prompts can have
the same key (a *collision*): a cache that trusts the key alone hands one request another prompt's
keys and values, which is a wrong answer and a data leak between users. vLLM's
CVE-2025-25183 was such collisions, crafted on purpose. This exercise checks every hit instead.
Two blocks of the *same* prompt can collide too; then only one of them can own the key, which is
why `insert`'s index promise assumes `keys_distinct`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H109` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | an invariant, a test in exec code (R1), a lemma call (R5) or a witness (R9) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a missing test before the push (W1), or the frame step for old entries (R8, W2) |
| precondition not satisfied | a call's `requires` (or an index bound) is not known at the call | restate the fact in the loop invariant, or test the bound first (R2) |
| assertion failed, on an `assert forall … by { … }` | the block did not prove the body for an arbitrary value | the lemma call (R8) or the witness fact (R9) inside the block |
| possible arithmetic underflow/overflow | an exec `usize` sum or product may leave `usize`, checked at 32 and 64 bits | an invariant bounding it by a Vec length |
| invariant not satisfied before loop | the invariant is not known on entry, from the code before the loop | the fact that starts it, here `lemma_hash_empty` (R11) |
| Resource limit (rlimit) exceeded | the verifier searched too long and gave up, often while unfolding a recursive spec fn with arithmetic, before it could report the missing fact | keep such fns opaque (R11); look for the fact the goal needs |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `mut_ref_current(old(t))` is `old(t)` and `mut_ref_future(old(t))` is `final(t)`; `ROOT()` is the constant; `tmp%` is a value Verus named |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `lookup`

Statement: return `r`, the cached blocks of the prompt's leading full blocks, found through
`index`. Every `r[i]` is a block whose `full_prefix` is exactly the prompt's first `16(i + 1)`
tokens (second postcondition), and it is the index entry at `block_key(prompt@, i)` (third). `r`
stops only at the end of the prompt's full blocks, at a key missing from `index`, or at an index
entry that fails `accepts`: not a block, wrong parent, or wrong tokens (fourth).

### An index that promises nothing

**R1 · `match m.get(&k)` on a `HashMapWithView`** changes the **context**. In the `Some(v)` arm
`m@.contains_key(k)` and `*v == m@[k]` are known; in `None`, `!m@.contains_key(k)`. That is all: a
map with no invariant may hold any number, so a fact you need about the value (here `d < n`) is
tested in exec code before the value is used (writing to the map is R10). Import the type with
`use vstd::hash_map::HashMapWithView;`. Placeholders: `m: &HashMapWithView<u64, u32>`, a key `k`,
a bound `n: u32`, the value `d`.

| Experiment | Verifier |
|---|---|
| probe `assert(m@.contains_key(k) && m@[k] == d);` | ✓ known |
| probe `assert(d < n);` | ✗ unknown |
| off R1 `if d >= n { return None; }` | ✗ postcondition `r matches Some(d) ==> m@.contains_key(k) && m@[k] == d && d < n,` · ✘ `d < old(n)` |

**R2 · `A && B` as a guard** changes the **context** of `B`: `B` is evaluated, and its index goals
are checked, knowing `A`. So `(d as usize) < up.len() && up[d as usize] == p` is safe, and the
other order is not. Placeholders: `up: &Vec<u32>`, an id `d: u32`, a value `p`.

| Experiment | Verifier |
|---|---|
| probe `let bad = up[d as usize] == p && (d as usize) < up.len();` | ✗ precondition `let bad = up[d as usize] == p && (d as usize) < up.len();` |

### One level of the chain is free

**R3 · a recursive spec fn unfolds one level by itself** wherever a call appears (context). With
`up[d] == p` and `p < d` known, `path(up, lab, d)` is `path(up, lab, p).push(lab[d])` with no step,
so an `ensures` that relates `d` to its parent verifies with an empty body. A fact about the whole
chain (its length, or that a frame keeps it) needs induction (R5). Placeholders: a folder tree
`up` (parents), `lab` (labels), folders `d` and `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(path(up, lab, d).len() == path(up, lab, p).len() + 1);` | ✓ known |
| probe `assert(path(up, lab, d).len() <= d + 1);` | ✗ unknown |

In the exercise this is why a new hit `b` keeps the every-hit invariant with no lemma: `accepts`
gives `parent[b] == prev`. For `i > 0`, `prev` is a block id, below 2^31, so `prev != ROOT` and
`well_formed` gives `prev < b`: `full_prefix(b)` unfolds to `full_prefix(prev) + block(b)`. For
`i = 0` the parent is `ROOT`, which is not `< b`, so `full_prefix(b)` takes the other branch and is
`block(b)` alone.

### A loop that stops at the first failure

**R4 · `return e;` inside a `while` loop** changes the **goal list**: the `ensures` is a goal at
that return, proved from the invariant and the branch condition only. The normal exit proves it
from the invariant and the negated guard. A "why it stopped" clause such as
`r == v.len() || v[r] >= lim` is proved by its first case at the normal exit and by the second at
the early return. Placeholders: `v: &Vec<u32>`, a limit `lim`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < i ==> v[k] < lim,` | ✗ postcondition `forall\|k: int\| 0 <= k < r ==> v[k] < lim,` · ✘ `old(v).view().index(k) < old(lim)` |
| probe `assert(v[i as int] >= lim);` | ✓ known |

The step's row lists one clause but Verus reports it twice: once at `return i;` and once at the
final `i`.

### A function you may not unfold

**R11 · a `#[verifier::opaque]` spec fn** changes the **context**: its body is unknown, so only the
`ensures` of lemmas about it are known, after each call. Even the base case is a lemma call.
`chain_hash` is opaque in the exercise: unfolding its mod-2^64 arithmetic is what made failed
proofs end in "rlimit exceeded" instead of an error. `lemma_hash_empty` and `hash_block` are the
only facts about it, and they are all `lookup` and `insert` need. Placeholders: `odo(n)`, the
distance after `n` laps, and its given lemma `lemma_odo_start`.

| Experiment | Verifier |
|---|---|
| off R11 `lemma_odo_start();` | ✗ postcondition `d == 0,` |
| probe `assert(odo(1) == 3);` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3:** accept a folder id `d` from an untrusted map only when `d` is a folder
(bounds test first, R2), its parent is `p` and its label is `x`. Then `path(d)` unfolds one level
(R3) to `path(p)` plus `x`. `tree_ok` gives `p < d` from `up[d] == p`, because `p < up.len() < 2^31`
rules out `p == TOP`.

| Experiment | Verifier |
|---|---|
| off W1 `&& up[d as usize] == p` | ✗ postcondition `r matches Some(d) ==> d < up.len() && path(up@, lab@, d as nat) == path(up@, lab@, p as nat).push(x),` · ✘ `path(old(up).view(), old(lab).view(), d) =~= path(old(up).view(), old(lab).view(), old(p)).push(old(x))` |
| off W1 `&& lab[d as usize] == x` | ✗ postcondition `r matches Some(d) ==> d < up.len() && path(up@, lab@, d as nat) == path(up@, lab@, p as nat).push(x),` · ✘ `path(old(up).view(), old(lab).view(), d) =~= path(old(up).view(), old(lab).view(), old(p)).push(old(x))` |

`lookup` is W1 inside an R4 loop: each pass hashes the next prompt block, gets the index entry,
and keeps it only when the three tests of `accepts` pass in exec code (`block_matches` is the third
test). Each `return r;` proves the fourth postcondition by its middle case (no key) or its last
case (`accepts` fails); the normal exit proves it by `r.len() == prompt.len() / 16`. The
invariant must say what `prev` is and what `h` is, because both appear in that clause, and
`h` starts from `lemma_hash_empty` (R11). `hash_block`'s second `ensures` says `h` is
`block_key(prompt@, i)`, so R1's `Some(b)` arm gives the third postcondition for the new hit.
Write that invariant with the trigger on `block_key(prompt@, k)`, as the postcondition does: with
`#[trigger] r[k]`, or with no trigger, its `contains_key` part is not proved.

## Part 2 · `insert`

Statement: change the cache so that every full prompt block `i` is cached: some block's
`full_prefix` is the prompt's first `16(i + 1)` tokens. The old `toks` and `parent` must be
prefixes of the new ones, so no cached block ever changes. And `index` must find them: under
`keys_distinct(prompt@)` (no two block keys of the prompt are equal), every block `i` is
`serves(prompt@, i)`: its key is in `index` and maps to a block whose `full_prefix` is the
prompt's first `16(i + 1)` tokens.

### Induction along the chain

**R5 · a proof fn with `decreases d` that calls itself at the parent** changes the **context**:
the call's `ensures` at the parent (the induction hypothesis) is known, and one unfolding (R3)
carries it to `d`. The call is allowed because the parent is a smaller id, which `decreases d`
checks. Placeholders: the folder tree `up`, `lab`, a folder `d`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_depth(up, lab, up[d as int] as nat);` | ✗ postcondition `path(up, lab, d).len() <= d + 1,` |

### Prefixes as a frame

**R6 · `s1.is_prefix_of(s2)`** (vstd) means `s1.len() <= s2.len()` and
`s1 =~= s2.subrange(0, s1.len())`. In the **context** it gives back every entry and every subrange
of `s1` from `s2`, with no step, and nothing about `s2` past `s1.len()`. As a **goal** after a push
it is proved without help. Placeholders: `s1 s2: Seq<u32>`, `0 <= a < b <= s1.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s2[a] == s1[a]);` | ✓ known |
| probe `assert(s2.subrange(a, b) == s1.subrange(a, b));` | ✓ known |
| probe `assert(s1.is_prefix_of(s2.push(7)));` | ✓ known |
| probe `assert(s2.subrange(b, b + 1) == s1.subrange(b, b + 1));` | ✗ unknown |

The last probe fails because `b` may be `s1.len()`, past the end of `s1`.

### What a `&mut self` call tells the caller

**R7 · a call `t.add(..)` with `&mut self`** changes the **context**: afterwards the caller knows
about `t` only what `add`'s `ensures` say about `final(self)`. A ghost snapshot
`let ghost u0 = t.up@;` before the call names the old state, so later proof code can compare
(`u0.is_prefix_of(t.up@)`, or a lemma call with `u0` and `t.up@`). The step is an `ensures` line of
`add`: without it `add` still verifies, but its caller loses the fact. Placeholders: a struct
`Tree` with `up`, `lab: Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R7 `final(self).up@ == old(self).up@.push(p),` | ✗ postcondition `old(t).up@.is_prefix_of(final(t).up@),` · ✘ `(mut_ref_current(old(t))).up.view().len() <= (mut_ref_future(old(t))).up.view().len()` |
| probe `assert(t.up@ == u0.push(TOP));` | ✓ known |
| probe `assert(t.lab@.len() == old(t).lab@.len() + 1);` | ✓ known |
| probe `assert(t.up@ == u0);` | ✗ unknown |

### From one value to all values

**R8 · `assert forall|x| R(x) implies Q(x) by { lemma(x); }`** changes the **context**: a lemma
about one `x` becomes a fact about every `x`. Inside the `by { }` `x` is arbitrary and `R(x)` is
known. Write `implies`, not `==>` (ANNOTATION_EFFECTS). Placeholders: the folder tree, R5's lemma.

| Experiment | Verifier |
|---|---|
| off R8 `r5_depth(up, lab, d);` | ✗ assertion `assert forall\|d: nat\| d < up.len() implies #[trigger] path(up, lab, d).len() <= d + 1 by {` |

### Naming the witness

**R9 · an `exists` goal inside a named spec fn** (`labelled(lab, x)`, defined as
`exists|d| 0 <= d < lab.len() && #[trigger] lab[d] == x`) is proved only when a term matching its
trigger, at a good witness, is already in the context. The verifier does not search. Asserting
the fact at the witness (`assert(lab[w[k]] == xs[k]);`) supplies the term. Naming the `exists` as
a spec fn also gives the outer `forall` a trigger (`labelled(lab, xs[k])`), where a bare
`exists` under `forall|k|` would have none. Placeholders: labels `lab`, witnesses `w: Seq<int>`,
wanted labels `xs`.

| Experiment | Verifier |
|---|---|
| off R9 `assert(lab[w[k]] == xs[k]);` | ✗ assertion `assert forall\|k: int\| 0 <= k < xs.len() implies #[trigger] labelled(lab, xs[k]) by {` |

### Writing to the map

**R10 · `m.insert(k, v)` on a `HashMapWithView`** changes the **context**: afterwards
`m@ == old(m)@.insert(k, v)`, with no `requires`. So `m@[k] == v`, every old key is still present,
and the entry at another key `k2` keeps its value, but only where `k2 != k` is known: the verifier
never assumes two keys differ. Placeholders: `m: &mut HashMapWithView<u64, u32>`, a key `k`, a value
`v`, another key `k2`.

| Experiment | Verifier |
|---|---|
| off R10 `k2 != k,` | ✗ postcondition `final(m)@.contains_key(k2) && final(m)@[k2] == old(m)@[k2],` · ✘ `(mut_ref_future(old(m))).view().index(old(k2)) == (mut_ref_current(old(m))).view().index(old(k2))` |
| probe `assert(m@ == old(m)@.insert(k, v));` | ✓ known |
| probe `assert(m@.contains_key(k) && m@[k] == v);` | ✓ known |
| probe `assert(m@.contains_key(k2));` | ✓ known |
| probe `assert(m@[k2] == v);` | ✗ unknown |

### Worked combinations

**W2 · R5 + R6:** appending folders changes no old folder's path. Induction on `d` (R5); the old
parents and labels come back from the longer Seqs (R6). The lengths must be tied
(`l1.len() == u1.len()`), or an old folder's label may lie past the end of `l1`, where R6 says
nothing.

| Experiment | Verifier |
|---|---|
| off W2 `l1.len() == u1.len(),` | ✗ postcondition `path(u2, l2, d) == path(u1, l1, d),` |
| off W2 `w2_frame(u1, l1, u2, l2, u1[d as int] as nat);` | ✗ postcondition `path(u2, l2, d) == path(u1, l1, d),` |

**W3 · R10 in a loop:** book seat `codes[k]` for ticket `tix[k]`, one insert per pass. "Every
code so far maps to its ticket" survives a pass only when the new code differs from the old ones
(R10). The codes may repeat, so the invariant is an implication,
`codes_distinct(codes@) ==> forall|k| 0 <= k < i ==> …`: inside a pass the hypothesis
`codes_distinct` is known where needed, and on a repeated code the invariant asks nothing. A
named spec fn with the two-term trigger `codes[i]`, `codes[j]` fires at `k` and the new `i`.

| Experiment | Verifier |
|---|---|
| off W3 `codes_distinct(codes@) ==> forall\|k: int\| 0 <= k < i ==> m@.contains_key(#[trigger] codes[k]) && m@[codes[k]] == tix[k],` | ✗ postcondition `==> final(m)@.contains_key(#[trigger] codes[k]) && final(m)@[codes[k]] == tix[k],` · ✘ `(mut_ref_future(old(m))).view().index(old(codes).view().index(k)) == old(tix).view().index(k)` |
| probe `forall\|k: int\| 0 <= k < i ==> m@.contains_key(#[trigger] codes[k]) && m@[codes[k]] == tix[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> m@.contains_key(#[trigger] codes[k]) && m@[codes[k]] == tix[k],` |

The probe adds the same invariant without the hypothesis: a repeated code breaks it.

`insert` starts from `lookup`'s result (R7: only its `ensures` are known) and appends the
missing blocks one at a time through a `&mut self` helper (R7), each with the previous hit as its
parent. After each append, R8 lifts the frame lemma (W2, with blocks of 16 tokens: the tie is
`t1.len() == 16 * p1.len()`) to every old hit, ghost snapshots (R7) naming the state before the
append. The invariant keeps the two `is_prefix_of` facts (R6) against snapshots taken before the
loop. For the index, W3 with `keys_distinct(prompt@)` as the hypothesis: `hash_block`'s second
`ensures` makes `h` the key `block_key(prompt@, i)`, `keys_distinct` makes it differ from every
earlier key, and `push_block` must say in its `ensures` that it leaves `index` alone (R7). At the
end, R9 turns "`r[i]` is right" into `cached(.., i)`, and the index invariant with the every-hit
invariant gives `serves` with no step.

## Traps

- **The index proves nothing** (R1). `Some(b)` tells you `b` is what the map holds, not that it is
  a block, has the right parent, or holds the right tokens. Skip a test and the every-hit
  invariant is "not satisfied at end of loop body".
- **Bounds test first** (R2). `self.parent[b as usize] == prev && (b as usize) < …` is
  "precondition not satisfied" on the read.
- **Loops forget the `requires`.** `self` does not change in `lookup`, but `self.well_formed()` is
  still unknown inside the loop until the invariant restates it; `block_matches` then reports
  "precondition not satisfied".
- **What a loop does not forget.** A field of `self` that the loop never assigns keeps its value
  inside and after it: `push_block`'s loop pushes only onto `self.toks`, and
  `self.parent@ == old(self).parent@` and `self.index@ == old(self).index@` stay known with no
  invariant. After a loop the facts from before it about what it never assigns come back, so in
  `insert` `t0 == old(self).toks@` and `p0 == old(self).parent@` hold after the append loop with no
  invariant (inside the body they are unknown, and none of the body's steps needs them).
- **Index sums such as `16 * i + j` need no overflow step** when an invariant bounds them by a
  Vec length (`16 * i + 16 <= prompt.len()`): a Vec length fits in `usize`. Drop that invariant and
  the sum is "possible arithmetic underflow/overflow" (✘ `16 * i < 4294967296`, the 32-bit case).
- **Every early return proves the fourth postcondition**, which mentions `prev` and the key. Keep
  `h == chain_hash(prompt@, 16 * r.len())` and `prev`'s definition in the invariant.
- **`return false` needs a counterexample.** In `block_matches`, assert that the two sequences
  differ at entry `j` before returning `false`, and assert equality with `=~=` before `true`.
- **A `&mut self` call forgets everything its `ensures` do not say** (R7), including lengths and
  well-formedness. Give the helper the `ensures` its caller needs, and snapshot the state before
  the call with `let ghost`.
- **Old hits do not keep their `full_prefix` by themselves** after an append: the chain may be
  long, so the frame is an induction (W2), applied to every hit with R8.
- **`exists` is not searched** (R9): name the witness.
- **Room for new blocks.** Without `parent.len() + (n - i) < 2^31` in the append loop's invariant,
  `push_block`'s `requires` is "precondition not satisfied".
- **`chain_hash` is opaque** (R11). `h == chain_hash(prompt@, 0)` for `h = 0` is "invariant not
  satisfied before loop" until `lemma_hash_empty(prompt@)` is called.
- **Trigger the index-entry invariant on the key.** With `#[trigger] r[k]`, or none, its
  `contains_key` part fails.
- **A later write can overwrite an earlier one** (R10, W3). The index invariant holds only under
  `keys_distinct(prompt@)`; written without that hypothesis it is "not satisfied at end of loop
  body". A helper that touches `self` must say that it leaves `index` alone.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read an untrusted map | `match m.get(&k) { None => …, Some(vp) => { let v = *vp; … } }` | R1 |
| use a map value only after checking it | `if (v as usize) < xs.len() && xs[v as usize] == want && … { … }` | R1, R2 |
| update the map | `m.insert(k, v);` gives `m@ == old(m)@.insert(k, v)`; another key keeps its entry once `k2 != k` is known | R10 |
| use an opaque spec fn | call the lemma that states the fact: `lemma_hash_empty(prompt@);` | R11 |
| relate a node to its parent in a chain spec fn | nothing: one level unfolds by itself | R3 |
| stop a loop at the first failure | `if bad { return acc; }`, with the invariant that proves the ensures there | R4 |
| a fact about a whole parent chain | `proof fn l(.., d: nat) … decreases d { if up[d] < d { l(.., up[d] as nat); } }` | R5 |
| "old entries kept" | `old_s.is_prefix_of(new_s)`; entries and subranges come back by themselves | R6 |
| what a caller knows after `x.f(..)` with `&mut self` | only `f`'s `ensures` on `final(self)`; `let ghost s0 = x.v@;` before the call | R7 |
| a lemma for every element | `assert forall\|k\| 0 <= k < n implies P(k) by { lemma(k); }` | R8 |
| prove `exists` (inside a named spec fn) | assert the fact at the witness: `assert(f(w[k]) == target(k));` | R9 |
| check a hint against a tree | W1: bounds, parent, contents, then one unfolding | W1 |
| appending keeps old chains | W2: induction with the length tie in `requires` | W2 |
| "every key so far maps to its value" when keys may repeat | `distinct(keys) ==> forall\|k\| 0 <= k < i ==> …` as the invariant | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

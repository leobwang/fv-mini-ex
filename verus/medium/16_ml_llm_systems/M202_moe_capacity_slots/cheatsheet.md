# M202 · MoE expert capacity slots: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**, **W2** are `w1_flags` and `w2_second_car`. Toggle its step, save, and watch the
same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `u32`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, `if`/`else`.
M124's byte histogram: `vec![x; n]`, read then `Vec::set`, a per-bucket invariant
`forall|b| … ==> h[b] == …`, and the `drop_last` `=~=` step that unfolds a last-peeling spec fn
on a prefix. **New here:** reading a bucket before changing it to get a spec fn of the position
(R1), a pushed-entries invariant with an `if` inside (R2), `u32` buckets bounded by a restated
length (R3), a recursive `proof fn` with `decreases` (R4), and calling a lemma (W2).

**Domain words.** A *mixture-of-experts* (MoE) layer replaces one feed-forward network by `ne`
*experts*, and a *router* sends each *token* of a batch to some of them; with *top-1 routing*
(Switch Transformer) each token goes to exactly one, `e[t]`. The experts run as one batched
kernel over fixed-size buffers, so each expert takes at most `c` tokens, its *capacity*. Tokens
claim their expert's buffer *slots* in batch order: token `t` gets slot `rank(e, t)`, the number
of earlier tokens with the same expert. A token whose rank reaches `c` is *dropped*: it gets the
sentinel `DROP = u32::MAX` and passes the layer unchanged through the *residual* connection.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M202` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the invariant (R2), lemma call (W2) or recursive call (R4) that supplies the missing fact |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `t + 1` | the `drop_last` step, or the invariant the read value comes from (W1) |
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range | the per-bucket bound and the restated length (R3) |
| precondition not satisfied, pointing at `h[z]` / `h.set(z, …)` | the index is not known to be `< h.len()` | restate the bound on the values used as indices, and keep `h.len()` in the invariant (W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. A recursive spec fn appears unfolded one level (`… .last() == …`) |
| note: recommendation not met, under `slot[t]` | the stub's `slot` is not known to be long enough for that index | nothing; it disappears once `slot.len() == e.len()` is proved |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. `4294967295` is `u32::MAX` (and `0xFFFF_FFFF`).

---

## Part 1 · `assign`

Statement: given the router's choices `e` (at most 65536 tokens, each `e[t] < ne`, `ne <= 256`)
and the capacity `c >= 1` (the proof uses neither `ne <= 256` nor `c >= 1`), return `slot` with one entry per token: `rank(e@, t)` when that is
below `c`, and `u32::MAX` otherwise, where
`rank(e, t) = count(e.subrange(0, t), e[t])` counts the earlier tokens with the same expert.

### The value of a bucket before the bump

**R1 · reading a per-bucket fact at the bucket `v[i]`** changes the **context**. If every bucket
`z` holds `parked(v@.subrange(0, i), z)`, then the bucket at `z = v[i]` holds
`parked(v@.subrange(0, i), v[i])`, which is `shared(v@, i)` by that spec fn's definition: a spec fn
of the **position** `i`, on the prefix before `i`, at the value found at `i`. So the bucket read
**before** it is changed is that value. The round trip `(v[i] as usize) as u32 == v[i]` is known
without help, so the forall applies at `z as u32 == v[i]`. Placeholders: zones `0..8`, the table
`h: &Vec<bool>`, `parked(s, z)` = some car of `s` parked in zone `z`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|z: int\| 0 <= z < 8 ==> h[z] == parked(v@.subrange(0, i as int), z as u32),` | ✗ postcondition `f == shared(v@, i as int),` · ✘ `shared(old(v).view(), old(i))` |
| probe `assert(z as u32 == v[i as int]);` | ✓ known |

In the exercise `rank(e@, t)` is the same shape with `count` for `parked`, so `counts[x]` read
before `counts.set` is `rank(e@, t)`.

### Keep or mark: a pushed-entries invariant with an `if`

**R2 · `forall|k| 0 <= k < i ==> if P(k) { w[k] == f(k) } else { w[k] == SENT }`** changes the
**goal list**: the M037 invariant "every entry pushed so far is right", with the rule split by
an `if`. Each branch of the body pushes one entry and re-establishes its own half; after the
pushes the verifier knows only the `if`-form, not either half alone. Placeholders: a limit
`lim: u32`, the sentinel `0xFFFF_FFFF`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|k: int\| 0 <= k < i ==> if v[k] < lim { w[k] == v[k] } else { w[k] == 0xFFFF_FFFF },` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> if v[k] < lim { w[k] == v[k] } else { w[k] == 0xFFFF_FFFF },` · ✘ `w.view().index(k) == old(v).view().index(k)` · ✘ `w.view().index(k) == 4294967295` |
| probe `assert(w[i as int] == v[i as int]);` | ✗ unknown |
| probe `assert(if v[i as int] < lim { w[i as int] == v[i as int] } else { w[i as int] == 0xFFFF_FFFF });` | ✓ known |

The first probe fails because after the `if` the value pushed depends on the branch. In the
exercise the test is `r < c`, and `r` is `rank(e@, t)` by R1, so the branch test is the
postcondition's test.

### `u32` buckets that cannot overflow

**R3 · a per-bucket bound plus the restated length** changes the **goal list**: `r + 1` on a
`u32` needs `r < 2^32 - 1`, where `r = h[z]` is the value just read from the bucket. The bound
`h[z] <= i` (a bucket grows by at most one per pass) gives `r <= i`, and `v.len() <= 65536`,
restated because loop isolation drops the `requires`, gives `i < 65536`. With either one alone,
`r` can still be any `u32`, up to `u32::MAX`. Placeholders: 8 buckets chosen by `v[i] % 8`, the
buckets `h: Vec<u32>`, the value read `r`. In the exercise `r` is the counter `counts[x]`.

| Experiment | Verifier |
|---|---|
| off R3 `v.len() <= 65536,` | ✗ overflow `h.set(z, r + 1);` · ✘ `r + 1 < 4294967296` |
| off R3 `forall\|z: int\| 0 <= z < 8 ==> h[z] <= i,` | ✗ overflow `h.set(z, r + 1);` · ✗ postcondition `forall\|z: int\| 0 <= z < 8 ==> h[z] <= v.len(),` · ✘ `r + 1 < 4294967296` |
| probe `assert(r < 65536);` | ✓ known |

### Worked combination: per-bucket loop, read before set

**W1 · M124's loop + R1 + R2's pushed-entries invariant:** for each car, push whether an earlier
car used its zone. Invariants: the restated zone bound `v[k] < 8` and `h.len() == 8` (so
`h[z]` is a valid read), every zone holds `parked` of the scanned part, `w.len() == i`, and every
flag pushed so far is `shared(v@, k)`. Body: the `drop_last` step, then read `h[z]` (R1), push it,
then `h.set(z, true)`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < v.len() ==> v[k] < 8,` | ✗ precondition `let f = h[z];` · ✗ precondition `h.set(z, true);` |
| off W1 `forall\|z: int\| 0 <= z < 8 ==> h[z] == parked(v@.subrange(0, i as int), z as u32),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == shared(v@, k),` |
| off W1 `forall\|k: int\| 0 <= k < i ==> w[k] == shared(v@, k),` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> w[k] == shared(v@, k),` · ✘ `w.view().index(k) == shared(old(v).view(), k)` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `forall\|z: int\| 0 <= z < 8 ==> h[z] == parked(v@.subrange(0, i as int), z as u32),` |

Without the per-zone invariant the flag just read means nothing, so the error lands on the
pushed-flags invariant, one step downstream. `assign` is W1 with counters for booleans (`count`
for `parked`, `r + 1` for `true`), R3's bound on the counters, and R2's `if` at the push.

## Part 2 · `rank_strictly_increases`

Statement: if `t1 < t2` and `e[t1] == e[t2]`, then `rank(e, t1) < rank(e, t2)`. Both ranks count
the same value `x = e[t1]`, on the prefixes `e[..t1]` and `e[..t2]`; the longer one contains
`e[t1]` itself, so its count is larger. That needs an induction on the prefix length: the
SKELETON gives the helper's statement (`lemma_count_grows`), and you write its body.

### Induction on a prefix length

**R4 · a recursive `proof fn` with `decreases k`** changes the **goal list**: it proves its
`ensures` for every `k` at once. A call at `k - 1` inside the body hands back the `ensures` for
`k - 1`, the induction hypothesis, and `decreases k` makes Verus check that every recursive
call is at a smaller `k`, still `>= 0`. Without `decreases` Verus rejects the function before verifying
("recursive function must have a decreases clause"). Here `j` is fixed and `k` moves: once car
`j` has parked, its zone is parked in every prefix `s[..k]` with `k > j`. One unfold
(`drop_last` `=~=`) connects `s[..k]` to `s[..k - 1]`. At `k == j + 1` no call is needed: the last
car of `s[..j + 1]` is car `j` itself. Placeholders: `s: Seq<u32>`, `j < k <= s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(parked(s.subrange(0, k - 1), s[j]));` | ✗ assertion `assert(parked(s.subrange(0, k - 1), s[j]));` · ✘ `s.subrange(0, k - 1).last() == s.index(j)` |
| off R4 `r4_stays(s, j, k - 1);` | ✗ postcondition `parked(s.subrange(0, k), s[j]),` · ✘ `old(s).subrange(0, old(k)).last() == old(s).index(old(j))` |
| off R4 `assert(s.subrange(0, k).drop_last() =~= s.subrange(0, k - 1));` | ✗ postcondition `parked(s.subrange(0, k), s[j]),` · ✘ `old(s).subrange(0, old(k)).last() == old(s).index(old(j))` |

The probe sits before the call: there the fact for `k - 1` is not known yet (the verifier only
tried "the last car of `s[..k - 1]` is car `j`"). In the exercise the helper's `ensures` compares
two counts with `>` instead of stating a `bool`, and its base case `k == t1 + 1` needs the
`drop_last` step too: there `count(e[..t1 + 1], x)` is `count(e[..t1], x) + 1` only once
`e[..t1 + 1]` minus its last element is known to be `e[..t1]`.

### Worked combination: calling the lemma

**W2 · R4 used:** a lemma call adds the lemma's `ensures`, at the call's arguments, to the
**context**. Two cars `j < i` in one zone: `r4_stays(s, j, i)` says `s[j]`'s zone is parked in
`s[..i]`, and `s[j] == s[i]` makes that `shared(s, i)`.

| Experiment | Verifier |
|---|---|
| off W2 `r4_stays(s, j, i);` | ✗ postcondition `shared(s, i),` · ✘ `old(s).subrange(0, old(i)).last() == old(s).index(old(i))` |

## Traps

- **Read the counter before the bump.** `rank(e@, t)` counts tokens before `t`, so it is
  `counts[x]` before `counts.set(x, r + 1)`, not after (R1).
- **Restate the `requires` the loop uses** (loop isolation): `e.len() <= 65536` for the overflow
  of `r + 1` (R3), and `e[i] < ne` so that `e[t] as usize` is a valid counter index (W1).
- **`u32` counters need two facts**, the per-counter bound by `t` and the length bound (R3). The
  overflow error is the only symptom of either one missing; a failed overflow check is assumed
  afterwards, so it can hide later errors.
- **The `drop_last` step comes first in the body**, before `counts.set` changes anything. Without
  it the counter invariant is "not satisfied at end of loop body", even though it is true.
- **A kept token's slot never equals `u32::MAX`**: `rank < c` and the rank is below 65536. You do
  not need this fact; the spec's `if` already separates the two cases.
- **`rank` is a `spec fn` of a position.** It is not recursive; the recursion is in `count`. The
  lemma's induction runs on a prefix length `k` with `t1` fixed, not on `t2` with `rank`, because
  `rank(e, k)` counts a different value `e[k]` for each `k`.
- **The helper needs `decreases k`**, or Verus refuses the recursive call outright (R4).
- **The helper's base case needs the unfold too** (unlike R4's `parked`, where `||` with the last
  element suffices). Put the `drop_last` assert before the `if`, so both cases have it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one counter per expert | `let mut counts: Vec<u32> = vec![0u32; ne as usize];` | M124 |
| a counter is the count of its bucket in the scanned part | `forall\|x: int\| 0 <= x < ne ==> counts[x] == count(e@.subrange(0, t as int), x as u32)` | W1 |
| the value of a spec fn of position `t` on the prefix before it | read `counts[x]` with `x = e[t] as usize` before changing it | R1 |
| `r + 1` on a `u32` counter | `invariant e.len() <= 65536, forall\|x: int\| 0 <= x < ne ==> counts[x] <= t` | R3 |
| a value or a sentinel, every entry so far | `forall\|i: int\| 0 <= i < t ==> if P(i) { slot[i] == f(i) } else { slot[i] == u32::MAX }` | R2 |
| unfold a last-peeling spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | M124, R4 |
| induction on a prefix length `k`, index `j` fixed | `proof fn h(s, j, k) requires j < k <= s.len() ensures … decreases k { unfold; if k > j + 1 { h(s, j, k - 1); } }` | R4 |
| use a lemma | call it: `h(s, j, i);` its `ensures` at those arguments become known | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

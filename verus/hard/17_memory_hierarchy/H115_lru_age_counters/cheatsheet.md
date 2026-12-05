# H115 · Age-counter LRU refines the recency list: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, `v.set`, `spec fn`, `proof fn`, structs with a `well_formed` spec fn, `&mut self` with
`old(self)`/`final(self)`, `forall` in specs, `seq![…]` and `Seq` operations. The LRU recency list of
M206 (MRU first) is the abstract state here. **New here:** `choose` as an abstraction function,
witnesses for it inside `assert forall … implies … by`, injectivity to pin down a chosen value, a
lemma about two states called with `*old(self)` and `*self`, and the old state's chosen value as a
witness for the new state.

**Symbols.** W is the number of ways, `ages.len()`, with 2 ≤ W ≤ 16. A way is a slot of the set,
numbered 0 … W − 1. `ages[v]` is way v's age: how many ways were used more recently than v. A
**permutation of 0..W−1** is a list of W numbers below W in which each appears exactly once.
`holder(k)` is the way whose age is k. The **abstraction function** `view()` maps the hardware state
(the counters) to the abstract state (the recency list); "refines" means each operation changes
`view()` exactly as the abstract operation of M206 changes its list.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H115` checks that.
To try a step of the exercise itself, copy `problem.rs`, edit the copy, and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call, invariant or `assert` that supplies the missing fact |
| assertion failed, pointing at the `assert forall` statement (its first line, or the body line after `implies` if you wrap it) | for an arbitrary `k`, the block did not prove the body | a witness assert inside the block (R2) |
| assertion failed, pointing at an `assert(P(u));` inside the block | `u` is the wrong witness for some `k` | split the cases of the `let u = …` (R2) |
| invariant not satisfied at end of loop body | one pass of the body, from the invariant, does not give the invariant again | another invariant that the step needs (R4: "untouched") |
| precondition not satisfied, at `v[i]` or `v.set(i, x)` (note: `failed precondition` in `std_specs/vec.rs`) | the index is not known to be below `v.len()` | restate the length in the invariant (R4, R8) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a guard or bound (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `tmp%% <= tmp%%` and `tmp%% < tmp%%` in a tree | the two halves of a chained comparison such as `0 <= line_at(pri, 2) < 8` | read them as that clause |
| note: recommendation not met | a spec index `v[i]` used where `i < v.len()` is not known; reported only next to a real error | fix the real error |
| note: not all errors may have been reported | Verus stopped listing errors in that function or loop | fix the errors listed, then rerun |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. In a
`&mut` fn, `mut_ref_current(old(self))` is `old(self)` and `mut_ref_future(old(self))` is
`final(self)`.

---

## Part 1 · `access` (with the milestones `age_all` and `lemma_every_age_held`)

Statement: way `w` is used. With `p` the old age of `w`, every way younger than `w` (age `< p`)
ages by one and `w` becomes 0. Afterwards the counters are still a permutation (`well_formed`), and
the recency list is `seq![w] + s.remove(p)`, where `s` is the old list: `w` moves to the front, and
`p` is exactly `w`'s old position in it.

### A chosen value and its witness

**R1 · `choose|l| P(l)` in a spec fn** changes the **context** only once a witness is known. The
chosen value satisfies `P` when some value does, but the verifier does not search for that value: an
`assert(P(w));` at a concrete `w` puts the witness in the context, and from then on
`P(choose …)` is known. Without one, the chosen value is an arbitrary `int`, so even its range is
unknown. In the exercise `holder(k)` is the chosen value and `well_formed`'s last clause is
"`P(holder(k))` for every `k`". Placeholders: `pri: Seq<u8>` with `pri[l] == 7 - l`, `line_at` the
chosen line.

| Experiment | Verifier |
|---|---|
| probe `assert(pri[line_at(pri, 2)] == 2);` | ✗ assertion `assert(pri[line_at(pri, 2)] == 2);` |
| off R1 `assert(pri[5] == 2);` | ✗ postcondition `0 <= line_at(pri, 2) < 8` · ✗ postcondition `pri[line_at(pri, 2)] == 2` · ✘ `old(pri).index(line_at(old(pri), 2)) == 2` |

The probe sits above the step, so it fails: the witness is not known yet.

**R2 · `assert forall|k| R(k) implies Q(k) by { let u = …; assert(P(u)); }`** changes the
**context** for every `k` at once. Inside the block `k` is arbitrary and `R(k)` is known. When
`Q(k)` is a chosen-value fact, it needs a witness that depends on `k`: name it with a `let` whose
`if` splits the cases, and assert `P` at it. Use `implies`, not `==>`, so that `R(k)` is known
inside. Placeholders: `pri[l] == (l + 3) % 8`, so priority `k` is held by line `k - 3` for `k >= 3`
and by `k + 5` otherwise.

| Experiment | Verifier |
|---|---|
| probe `assert(pri[k - 3] == k);` | ✗ assertion `assert(pri[k - 3] == k);` |
| off R2 `assert(pri[u] == k);` | ✗ assertion `assert forall\|k: int\| 0 <= k < 8 implies` · ✘ `pri.index(line_at(pri, k)) == k` |

The probe is a witness without the case split: it is wrong for `k < 3`. In the exercise the witness
has three cases (`k == 0`, `1 <= k <= p`, `k > p`).

**R3 · injectivity** changes the **context**: with "no two lines share a priority" known, a line `u`
with `pri[u] == k` **is** `line_at(pri, k)`. `u` is a witness, so the chosen line holds `k` too, and
the injectivity `forall`, triggered by the two reads `pri[line_at(pri, k)]` and `pri[u]`, makes the
two lines equal. This is why the exercise's list equation needs no step: at each position `k` both
sides name a way whose new age is `k`. Placeholders: `u: int` with `pri[u] == k`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|l: int, m: int\| 0 <= l < 8 && 0 <= m < 8 && #[trigger] pri[l] == #[trigger] pri[m] ==> l == m,` | ✗ postcondition `line_at(pri, k) == u` |
| probe `assert(pri[line_at(pri, k)] == k);` | ✓ known |

The probe shows that the witness `u`, already in the `requires`, is enough for the chosen-value
fact. Only the equation needs injectivity.

### Rewriting the counters

**R4 · a `for` loop that rewrites a `&mut Vec` in place** changes the **goal list**. Its invariant
needs the length (`set` keeps it, but inside the loop only the invariant says so) and two ranges
written against `old(v)`, the Vec at the start of the function: before `i`, the new value (a spec fn
of the old one); from `i` on, the old value. At `i == n` the "done" range is everything, which is
the ensures. Placeholders: `pri: &mut Vec<u8>`, the new value `rot(old(pri)[l])`.

| Experiment | Verifier |
|---|---|
| off R4 `pri.len() == n,` | ✗ precondition `let a = pri[i];` · ✗ precondition `pri.set(i, 7);` · ✗ postcondition `final(pri).len() == old(pri).len(),` · ✗ postcondition `final(pri)[l] == rot(old(pri)[l])` |
| off R4 `forall\|l: int\| 0 <= l < i ==> #[trigger] pri[l] == rot(old(pri)[l]),` | ✗ postcondition `final(pri)[l] == rot(old(pri)[l])` · ✘ `(mut_ref_future(old(pri))).view().index(l) == rot((mut_ref_current(old(pri))).view().index(l))` |
| off R4 `forall\|l: int\| i <= l < n ==> #[trigger] pri[l] == old(pri)[l],` | ✗ invariant maintained `forall\|l: int\| 0 <= l < i ==> #[trigger] pri[l] == rot(old(pri)[l]),` |

Without "untouched", the body reads `pri[i]` knowing nothing about it, so the "done" range cannot
grow.

**R5 · a guard** changes the **goal** of an exec `+ 1`. On `u8`, `a + 1` must stay below 256. Under
`if a < c` with `c: u8`, `a < c <= 255` gives `a + 1 <= 255`, so the guarded increment needs no bound
of its own. The exercise's increment runs only for ages below `p`. Placeholders: `a c: u8`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = a + 1;` | ✗ overflow `let bad: u8 = a + 1;` · ✘ `a + 1 < 256` |

### A lemma about two states

**R6 · `proof { lemma(*old(self), *self); }`** changes the **context** of a `&mut self` method.
`*old(self)` is the whole struct at entry and `*self` the struct now, both as spec values, so one
lemma can relate the two states. Afterwards the lemma's ensures about its second argument are
known about `self`. Inside such a lemma, the **old** state's chosen value is the witness for the
**new** state: the line that held priority 0 holds 7 after a rotation, so
`assert(b.pri[line_at(a.pri@, 0)] == 7);` is R1's witness step. Placeholders: `a` the arbiter
before `r4_rotate`, `b` after it.

| Experiment | Verifier |
|---|---|
| off R6 `r6_back_of_queue(*old(self), *self);` | ✗ postcondition `0 <= line_at(final(self).pri@, 7) < 8,` · ✗ postcondition `final(self).pri[line_at(final(self).pri@, 7)] == 7,` · ✘ `(mut_ref_future(old(self))).pri.view().index(line_at((mut_ref_future(old(self))).pri.view(), 7)) == 7` |
| off R6 `assert(b.pri[line_at(a.pri@, 0)] == 7);` | ✗ postcondition `0 <= line_at(b.pri@, 7) < 8,` · ✗ postcondition `b.pri[line_at(b.pri@, 7)] == 7,` · ✘ `old(b).pri.view().index(line_at(old(b).pri.view(), 7)) == 7` |

### The list equation

**R7 · `seq![x] + s.remove(i)`** changes nothing that needs a step. `remove` is an open spec fn (two
subranges added), so its index shift is known: entries before `i` stay, entries after `i` move
down one. `s.remove(s.len() - 1)` is `s.drop_last()`, and `==` between two `Seq`s written in an
ensures or an assert is checked entry by entry. Placeholders: `s: Seq<int>` of length 6.

| Experiment | Verifier |
|---|---|
| probe `assert((seq![9int] + s.remove(2))[2] == s[1]);` | ✓ known |
| probe `assert((seq![9int] + s.remove(2))[4] == s[4]);` | ✓ known |
| probe `assert(s.remove(5) == s.drop_last());` | ✓ known |
| probe `assert(seq![9int] + s.remove(2) == seq![9int, s[0], s[1], s[3], s[4], s[5]]);` | ✓ known |

### Worked combination

**W1 · R2 + R4 + R6:** a full round of the arbiter keeps `ok()`. The loop is R4's. The two-state
lemma proves "every priority is held" with one witness per `k` (R2), each an **old** chosen line
(R6): `k` is now held by the line that held `k + 1`, and 7 by the line that held 0. The bound and
injectivity clauses of `ok()` need no step: `rot` keeps priorities below 8 and is one-to-one on
them.

| Experiment | Verifier |
|---|---|
| off W1 `w1_rotated_ok(*old(self), *self);` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).pri.view().index(line_at((mut_ref_future(old(self))).pri.view(), k)) == k` |
| off W1 `assert(b.pri[u] == k);` | ✗ assertion `assert forall\|k: int\| 0 <= k < 8 implies 0 <= #[trigger] line_at(b.pri@, k) < 8` · ✘ `b.pri.view().index(line_at(b.pri.view(), k)) == k` |

The exercise's `lemma_every_age_held` has the same shape with `bump` in place of `rot`. Its witness
has three cases instead of two, because ages above `p` do not move.

## Part 2 · `victim`

Statement: return the LRU way, the last entry `holder(W - 1)` of the list.

**R8 · a search loop over `&self`** changes the **goal list** like any loop. Inside it the requires
are not known (loop isolation), so restate `self.ok()` in the invariant, together with "no line
before `i` has the value sought". The `return` inside the loop then proves the ensures by
injectivity (R3), and the code after the loop is unreachable: `ok()` says `line_at(pri, 0)` holds 0,
and the invariant at the end says no line does. In the exercise the bound is `n = self.ages.len()`,
a local: restate `n == self.ages.len()` too, or the read `self.ages[i]` is out of range.
Placeholders: `self: &Arb`, the value sought 0.

| Experiment | Verifier |
|---|---|
| off R8 `self.ok(),` | ✗ precondition `if self.pri[i] == 0 {` · ✗ postcondition `l == line_at(self.pri@, 0),` |
| off R8 `forall\|m: int\| 0 <= m < i ==> #[trigger] self.pri[m] != 0,` | ✗ postcondition `l == line_at(self.pri@, 0),` |

Without `self.ok()` the postcondition fails at `return i;`; without the "not found" range it fails
at the unreachable `0` after the loop.

## Part 3 · `miss`

Statement: a miss in the full set. The LRU way `r = s.last()` is evicted, refilled and used:
return `r`, and the list becomes `seq![r] + s.drop_last()`.

No new entry. `victim`'s ensures says `r` is `holder(W - 1)`, so its age is `W - 1`; `access(r)`'s
ensures then gives `seq![r] + s.remove(W - 1)`, which is `seq![r] + s.drop_last()` with no step (R7).

## Traps

- **A chosen value is arbitrary until a witness is known** (R1). "Every age has a holder" for the
  new counters fails until each `k` gets an explicit witness `u` with `t.ages[u] == k`.
- **One witness for all `k` is wrong** (R2). Ages below `p` moved up one, so age `k` in
  `1 <= k <= p` is held by the way that held `k - 1` before. Age 0 is held by `w`.
- **The witnesses are the old state's holders** (R6). `s.holder(k - 1)` is a way whose old age is
  `k - 1` (old `well_formed`); its new age is `bump(k - 1, p) == k`.
- **The lemma needs both states.** Call it as `lemma_every_age_held(*old(self), *self, w)` inside
  `proof { }`, after `age_all`. Before the call, `self` is still the old state.
- **The list equation needs no step** once `well_formed` holds for the new state (R3, R7). Do not
  try to compute `holder` directly. Entry `k` of `seq![w] + s.remove(p)` is `w`, `s.holder(k - 1)`
  or `s.holder(k)`, exactly the witnesses of the lemma, so both sides name the way of new age `k`.
  If it fails in your version, the access SKELETON's step 4 lists asserts that state each fact.
- **`bump` is one-to-one** (`bump(a, p) == bump(b, p)` only when `a == b`), so the new
  distinct-ages clause follows from the old one with no step.
- **Loops forget the requires and lets** (R4, R8): restate the length in `age_all`, and
  `n == self.ages.len()` plus `self.well_formed()` in `victim`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the value with property P | `choose\|v: usize\| v < n && P(v)` in a spec fn | R1 |
| P of the chosen value | `assert(P(u));` at a witness `u` | R1 |
| P of the chosen value for every k | `assert forall\|k: int\| 0 <= k < n implies Q(k) by { let u = if … { … } else { … }; assert(P(u)); }` | R2 |
| the chosen value equals u | injectivity `forall\|v, u\| … #[trigger] a[v] == #[trigger] a[u] ==> v == u` known, plus `P(u)` | R3 |
| rewrite a Vec in place | `invariant v.len() == n, forall\|j\| 0 <= j < i ==> v[j] == f(old(v)[j]), forall\|j\| i <= j < n ==> v[j] == old(v)[j]` | R4 |
| `a + 1` on u8 without a bound | put it under `if a < c` with `c: u8` | R5 |
| relate the state at entry to the state now | `proof { lemma(*old(self), *self, …); }` | R6 |
| a witness for the new state | the old state's chosen value, `s.holder(k - 1)` | R6 |
| index a moved-to-front list | nothing: `(seq![x] + s.remove(i))[k]` unfolds by itself | R7 |
| `remove` the last entry | nothing: `s.remove(s.len() - 1) == s.drop_last()` is known | R7 |
| scan for a value that must exist | `for i in 0..n invariant n == v.len(), self.well_formed(), forall\|j\| 0 <= j < i ==> v[j] != x` with `return i;` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

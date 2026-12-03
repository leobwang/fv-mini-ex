# H003 · Subsequence is a partial order: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`, a lemma call;
a recursive `proof fn` with `decreases n` as an induction (M006, M007); `forall` with `#[trigger]`
(E027); `choose` (E028); `spec_fn` values and spec closures `|i: int| e` as arguments (E067).
**New here:** proving an `exists` over functions with a closure as the witness, `choose` of a
function-valued witness, two-term triggers and asserting an instance, induction over a fixed
witness function, `assert forall … implies … by { … }`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H003` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on an `exists` goal (`is_subseq(…)`) | no instance of the `exists`'s trigger at a concrete function is known | assert the predicate at a closure (R1) |
| assertion failed, on `assert(P(x, \|i: int\| e))` | that closure is not a witness; the ✘ part of the tree says which conjunct fails, with the closure applied, as `(\|i\| e)(i)` | fix the closure (wrong order of composition, a missing case) |
| precondition not satisfied, on a lemma call with a chosen function | the lemma's `requires` at that function is not known: a wrong predicate in `choose`, or a fact (equal lengths) not yet established | `choose` with the `exists`'s own predicate (R2); call the lemma that gives the fact first |
| postcondition not satisfied, on a `forall` ensures of a recursive lemma | the recursive call (R4) or an instance (R3) is missing for the new position | the call at `n - 1`, then assert the instance at `(n - 2, n - 1)` |
| assertion failed, on `assert(f(n - 2) < f(n - 1))` | the instance's own hypothesis `0 <= n - 2` is not known | put it under `if n >= 2 { … }` |
| recursive function must have a decreases clause | a recursive milestone has no `decreases`; nothing is verified | add `decreases n,` after the `ensures` |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

---

## Part 1 · `lemma_is_subseq_refl`

Statement: `embeds(a, b, f)` says that on the positions `0 <= i < a.len()` the map `f` is
strictly increasing (`i < j ==> f(i) < f(j)`), lands in `[0, b.len())`, and has `a[i] == b[f(i)]`.
`is_subseq(a, b)` says some `f: spec_fn(int) -> int` (a mathematical function used as a value)
does that. Prove `is_subseq(a, a)`.

### Witnesses for an `exists` over functions

**R1 · `assert(P(x, |i: int| e));`** proves the **goal** `exists|f: spec_fn(int) -> int| P(x, f)`.
Verus never invents a function for an `exists`: it needs an instance of the trigger `P(x, ·)` at a
function you write, here a closure `|i: int| e`. The assert checks `P` at that closure (Verus
applies the closure, so `f(i)` becomes `e`), and the `exists` then follows from it.
Placeholders: `below(s, t, w)`, "the index map `w` sends every position of `s` to a position of `t`
holding a value at least as large", and `dominated(s, t)`, "some such `w` exists".

| Experiment | Verifier |
|---|---|
| probe `assert(dominated(s, s + s));` | ✗ unknown |
| probe `assert(below(s, s + s, \|i: int\| i + 1));` | ✗ assertion `assert(below(s, s + s, \|i: int\| i + 1));` |
| off R1 `assert(below(s, s + s, \|i: int\| i + s.len()));` | ✗ postcondition `dominated(s, s + s)` |

The first probe: the `exists` alone is not proved. The second: a closure that is not a witness
fails as an assertion, and its ✘ tree shows `s.index(i) <= s.add(s).index((|i| i + 1)(i))`.

## Part 2 · `lemma_is_subseq_trans`

Statement: from `is_subseq(a, b)` and `is_subseq(b, c)`, prove `is_subseq(a, c)`.

### Naming a witness you are given

**R2 · `let w = choose|w: spec_fn(int) -> int| P(w);`** changes the **context**: when the `exists`
is known (here from `requires`), `P(w)` is known for the chosen `w`. Write the predicate exactly as
in the `exists`, with the type on the bound variable. Then `w` is an ordinary value: apply it,
pass it to a lemma, or use it inside a new closure witness (R1). A `choose` over a predicate
whose `exists` is not known still type-checks, but returns a function about which nothing is
known. Placeholders: `dominated(s, t)` in `requires`, the goal `dominated(s, t.push(x))`.

| Experiment | Verifier |
|---|---|
| probe `assert(below(s, t, w));` | ✓ known |
| probe `let v = choose\|v: spec_fn(int) -> int\| below(t, s, v); assert(below(s, t, v));` | ✗ unknown |
| probe `assert(dominated(s, t.push(x)));` | ✗ unknown |
| off R2 `assert(below(s, t.push(x), w));` | ✗ postcondition `dominated(s, t.push(x))` |

The first probe: `choose` with the `exists`'s own predicate gives a `w` with that predicate. The
second: `v` is chosen with the arguments swapped, `below(t, s, ·)`, whose `exists` is not in the
`requires`, so nothing about `v` is known, not even the predicate it was chosen with. The step:
the chosen `w` is a witness for the new goal too, but the `exists` still needs the instance at
`w` asserted (R1).

## Part 3 · `lemma_is_subseq_remove`

Statement: for `0 <= k < s.len()`, `s.remove(k)` (the sequence `s` with position `k` deleted) is a
subsequence of `s`.

### A witness by cases

**W1 · R2 + R1:** a closure defined by cases, `|i: int| if i < s.len() { w(i) } else { … }`,
built on a chosen witness `w`. The old positions of `s.push(x)` keep `w`'s target; the new last
position goes to the new last position of `t.push(x)`. The exercise's closure has the same shape:
positions before `k` stay, the others shift.

| Experiment | Verifier |
|---|---|
| probe `assert(below(s.push(x), t.push(x), w));` | ✗ unknown |
| off W1 `assert(below(s.push(x), t.push(x), \|i: int\| if i < s.len() { w(i) } else { t.len() as int }));` | ✗ postcondition `dominated(s.push(x), t.push(x))` |

The probe: `w` alone says nothing about the new last position.

## Part 4 · `lemma_is_subseq_len`

Statement: from `is_subseq(a, b)`, prove `a.len() <= b.len()`. The counting goes into milestones
about `incr(f, n, m)`: `f` is strictly increasing on `[0, n)` with values in `[0, m)`.

### Instances of a two-term trigger

**R3 · a `forall` whose trigger has two terms**, `#[trigger] g(i) … #[trigger] g(j)`, adds an
instance to the **context** only when both `g(a)` and `g(b)` occur. A goal that mentions `g(0)` and
`g(2)` gets the pair `(0, 2)`, never `(0, 1)` or `(1, 2)`. Assert the instance you need: its terms
bring the pair in. Placeholders: `climbs(g, n)`, "on `[0, n)` every later value of `g` is at least
2 above every earlier one"; the goal `g(0) + 4 <= g(2)` from `climbs(g, 3)`.

| Experiment | Verifier |
|---|---|
| probe `assert(g(0) + 2 <= g(2));` | ✓ known |
| off R3 `assert(g(0) + 2 <= g(1));` | ✗ postcondition `g(0) + 4 <= g(2)` |

The probe is known: the goal's own terms `g(0)` and `g(2)` fire the pair `(0, 2)`. The step needs
`g(1)`, which no goal mentions.

### Induction over a fixed witness function

**R4 · a fact for every `i < n` about one fixed function, by recursion on `n`.** The call at
`n - 1` changes the **context** with the fact for `i < n - 1`; its `requires` at `n - 1` follow from
those at `n` by themselves. The body adds the new position `i = n - 1`, here with an R3 instance
under `n >= 2` (at `n == 1` the goal is `g(0) <= g(0)`). Placeholders: `climbs(g, n)` gives
`g(0) + 2 * i <= g(i)`.

| Experiment | Verifier |
|---|---|
| off R4 `r4_climb(g, (n - 1) as nat);` | ✗ postcondition `g(0) + 2 * i <= #[trigger] g(i)` |
| probe `assert(g(0) + 2 * (n - 1) <= g(n - 1));` | ✗ unknown |
| off R4 `assert(g(n - 2) + 2 <= g(n - 1));` | ✗ postcondition `g(0) + 2 * i <= #[trigger] g(i)` |

The probe sits after the call: the hypothesis covers `i < n - 1` only, so the new position is
still unknown.

### Worked combination

**W2 · R2 + R4 + R3:** `room(n, m)` says some `g` climbs on `[0, n)` with values in `[0, m)`; then
`2 * n - 2 < m`. Choose `g` (R2), call the R4 lemma on it, and assert the instance at the last
position, which brings in the term `g(n - 1)` and with it the range fact there. The exercise's
length lemma has this shape: a lower bound at the last position against the range.

| Experiment | Verifier |
|---|---|
| off W2 `r4_climb(g, n);` | ✗ assertion `assert(g(0) + 2 * (n - 1) <= g(n - 1));` |
| probe `assert(2 * n - 2 < m);` | ✗ unknown |
| off W2 `assert(g(0) + 2 * (n - 1) <= g(n - 1));` | ✗ postcondition `2 * n - 2 < m` |

## Part 5 · `lemma_is_subseq_antisym`

Statement: from `is_subseq(a, b)` and `is_subseq(b, a)`, prove `a == b`.

### Pointwise facts whose trigger is not in the goal

**R5 · `assert forall|i: int| R(i) implies Q(i) by { … }`** changes the **context** with
`forall i. R(i) ==> Q(i)`, proved for an arbitrary `i` inside the block. Use it when `Q(i)` follows
from facts whose trigger term (`w(i)`) does not occur in `Q(i)`: mention that term inside the
block. Sequence equality is extensional, so equal lengths and the pointwise fact then give `==`
(here `s == t.reverse()`) with no `=~=` step. Placeholders: `s[i] == t[w(i)]` and
`w(i) == s.len() - 1 - i` in `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert(s =~= t.reverse());` | ✗ unknown |
| off R5 `assert(w(i) == s.len() - 1 - i);` | ✗ assertion `implies s[i] == t.reverse()[i] by {` |

The probe: `=~=` compares `s[i]` with `t.reverse()[i]`, and neither mentions `w(i)`.

## Traps

- **The order of composition.** For `a` into `b` by `f` and `b` into `c` by `g`, the witness is
  `|i: int| g(f(i))`. `|i: int| f(g(i))` gives "assertion failed" on the assert.
- **`choose` returns a witness only for a predicate whose `exists` is known.** In
  `lemma_is_subseq_len`, `choose|f| embeds(b, a, f)` when the `requires` say only
  `is_subseq(a, b)` gives an `f` with no known properties; the `lemma_incr_len` call then fails
  with "precondition not satisfied".
- **The identity is not a witness for `remove`.** `|i: int| i` gives "assertion failed": positions
  from `k` on must move one to the right.
- **Two-term triggers need both terms** (R3). In `lemma_incr_ge` the IH covers `i < n - 1`; the new
  position needs the pair `(n - 2, n - 1)` asserted, and only under `n >= 2` (outside the `if`:
  "assertion failed").
- **The upper bound with the same `m` is too weak.** In `lemma_incr_le` the call at `(n - 1, m)`
  gives `f(i) <= i + (m - n + 1)`, one more than needed ("postcondition not satisfied"). Shrink
  the bound instead: the first `n - 1` values lie below `f(n - 1)`. A downward induction from
  `n - 1` does not fit the milestone's signature, which has no index to recurse on; it needs an
  extra helper with an index parameter `i` and `decreases n - i`.
- **Antisymmetry needs one witness.** Choose `f` for `(a, b)` (the one for `(b, a)` works too,
  since both turn out to be the identity); the other witness is needed only through
  `lemma_is_subseq_len`. With `f` for `(a, b)`, `lemma_incr_id(f, a.len())` needs
  `b.len() <= a.len()`, from `lemma_is_subseq_len(b, a)` (else "precondition not satisfied");
  `lemma_is_subseq_len(a, b)` supplies the other half of `a.len() == b.len()`, without which
  only "postcondition not satisfied" on `a == b` remains.
- **A bare `assert(a =~= b)` fails** ("assertion failed"): it compares `a[i]` with `b[i]`, and
  nothing fires the facts about `f(i)` (R5).
- **Milestones are recursive lemmas:** without `decreases n,` Verus stops with "recursive function
  must have a decreases clause" and verifies nothing.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|f: spec_fn(int) -> int\| P(f)` | `assert(P(\|i: int\| e));` | R1 |
| name a witness from a known `exists` | `let f = choose\|f: spec_fn(int) -> int\| P(f);` | R2 |
| compose two witnesses | `\|i: int\| g(f(i))` (f first) | R1, R2 |
| a witness by cases | `\|i: int\| if i < k { i } else { i + 1 }` | W1 |
| a two-term trigger instance at (p, q) | `assert(f(p) < f(q));` (under the bounds it needs) | R3 |
| a fact for all `i < n` about a fixed `f` | `decreases n,` and `if n > 0 { lemma(f, (n - 1) as nat, …); … }` | R4 |
| use a chosen witness in a lemma | `let f = choose …; lemma(f, a.len(), b.len());` | W2 |
| pointwise facts behind a trigger | `assert forall\|i: int\| R(i) implies Q(i) by { assert(f(i) == …); }` | R5 |
| sequence equality | equal lengths + pointwise equality; `a =~= b` if `==` is not found | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

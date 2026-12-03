# M011 · Cover relations: witnesses for ∀∃: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`, `Seq<int>` and
`s[i]`; a `forall` with a `#[trigger]` (E027); one `choose` (E028).
**New here:** firing a known `forall` with its trigger term, proving an `exists` by writing its
trigger term at the witness, `choose` on an `exists` you just fired, `assert forall … implies … by`,
indexing a concatenation `b + c`, and why a ∀∃ spec wraps its `exists` in a named predicate.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M011` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (on `covers(…)`) | the `forall` in the `ensures` was not proved | an `assert forall … implies … by { … }` for it (R4) |
| assertion failed (on the clause after `implies` of an `assert forall`) | the block did not prove that instance, usually an `exists` without its witness term | write the trigger term at the witness (R2), after firing and choosing (R1, R3) |
| assertion failed (on `assert(has_ge(x, b))` or an `assert` about `b[j]`) | the fact is not known there: no hypothesis fired, or `j` is not known to be in range | fire the hypothesis before the `choose` (R1); put the range in the `choose` condition |
| note: recommendation not met: cannot prove that there exists values that satisfy the condition of the choose expression | a note, not an error: the `exists` of this `choose` is not known here, so the chosen value has no known property | fire the hypothesis that gives the `exists` first (R1) |
| Could not automatically infer triggers for this quantifier | a `forall` (often one whose body is an `exists`) has no term Verus can use as its trigger; nothing is verified | wrap the inner `exists` in a named `spec fn` and trigger on it (Traps) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results::` line counts | `#[trigger]` on the term you mean |

---

## Part 1 · `lemma_covers_trans`

Statement: `has_ge(x, b)` says some entry of `b` is `>= x`; `covers(a, b)` says every entry of `a`
has such an entry in `b`. Prove: `covers(a, b)` and `covers(b, c)` give `covers(a, c)`. Both
hypotheses are ∀∃ facts (for every index `i` there exists an index `j`); so is the goal.

### Using a ∀ hypothesis

**R1 · `assert(occurs(p[i], q));`** changes the **context**. A known `forall` (here `within(p, q)`,
from `requires`) is used only at terms that match its trigger, `occurs(p[n], q)`. Writing that term
at `n = i` instantiates the `forall` there, and its instance, the `exists` inside `occurs`, becomes
known. Mentioning `p[i]` or `q` alone does not fire it. Placeholders: `occurs(v, s)`, "the value `v`
appears in `s`" (an `exists` over an index `k`, triggered on `s[k]`); `within(p, q)`, "every entry of
`p` occurs in `q`" (a `forall` triggered on `occurs(p[n], q)`).

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| 0 <= k < q.len() && q[k] == p[i]);` | ✗ unknown |
| probe `assert(forall\|v: int\| #[trigger] occurs(v, p) ==> occurs(v, q));` | ✓ known |
| off R1 `assert(occurs(p[i], q));` | ✗ postcondition `exists\|k: int\| 0 <= k < q.len() && q[k] == p[i]` |

The first probe sits before the step: there the hypothesis has not fired, so even its plain
consequence is unknown. The second needs no fire: for an arbitrary `v` with `occurs(v, p)`, the
hidden witness `k` has `p[k] == v`, so the goal's own term `occurs(v, q)` matches the trigger
`occurs(p[n], q)` at `n = k`, up to that equality (see the Traps).

### Proving a ∃ goal

**R2 · `assert(t[m] == v);` at a witness index `m`** changes the **context** so that an `exists` goal
closes. Verus proves `exists|k| … t[k] …` only by matching its trigger `t[k]` against a term it
already has. When you can compute the witness, write the term at it. Verus knows the entries of a
concatenation: `(s + t)[s.len() + i]` is `t[i]`. Placeholders: `s t: Seq<int>`, `0 <= i < t.len()`;
the witness for `t[i]` inside `s + t` is `s.len() + i`.

| Experiment | Verifier |
|---|---|
| probe `assert(occurs(t[i], s + t));` | ✗ unknown |
| off R2 `assert((s + t)[s.len() + i] == t[i]);` | ✗ postcondition `occurs(t[i], s + t)` |

### Naming a witness

**R3 · `let j = choose|j: int| P(j);`** changes the **context**: when `exists|j| P(j)` is known,
`P(j)` is known for the chosen `j`. It names a witness you did not compute, so you can write a term
at it (R2). If the `exists` is not known, `choose` still returns some `int` but promises nothing
about it. Placeholders: `occurs(v, s)` from `requires`; the goal `occurs(v, s.push(y))`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= j < s.len() && s[j] == v);` | ✓ known |
| probe `let j: int = 0;` | ✗ assertion `assert(s.push(y)[j] == v);` |
| probe `let j2 = choose\|j2: int\| 0 <= j2 < s.len() && #[trigger] s[j2] == v + 1; assert(s[j2] == v + 1);` | ✗ assertion `assert(s[j2] == v + 1);` |
| off R3 `assert(s.push(y)[j] == v);` | ✗ postcondition `occurs(v, s.push(y))` |

The step is the line that uses `j`, not the `choose` itself (commenting out the `let` would only
leave `j` undefined); the probes show what `choose` gives. The second probe puts a plain `int` in
place of the chosen `j` (it shadows it): the same assert fails, because `0` has no known property.
The third chooses by a property whose `exists` is not known (`v + 1` need not occur in `s`): the
chosen `j2` exists, but its property is unknown.

### Proving a ∀ goal

**R4 · `assert forall|i: int| R(i) implies Q(i) by { … }`** changes the **goal**: the block proves
`Q(i)` for an arbitrary `i`, knowing `R(i)`; afterwards `forall i. R(i) ==> Q(i)` is known. That is
how an `ensures` such as `within(…)` or `covers(…)` is proved. If the block falls short, the error is
"assertion failed" on `Q(i)`, the clause after `implies`. Placeholders: the goal `within(t, s + t)`.

| Experiment | Verifier |
|---|---|
| probe `assert(within(t, s + t));` | ✗ unknown |
| probe `assert(0 <= i < t.len());` | ✓ known |
| off R4 `assert((s + t)[s.len() + i] == t[i]);` | ✗ assertion `occurs(t[i], s + t)` |

The first probe sits before the `assert forall`: the `forall` goal is not known there. The second
sits inside the block, where the `implies` condition is known for the block's `i`. The step is the
block's inner `assert`: without it the block falls short, and the error lands on `Q(i)`.

In the exercise the four combine in one block: R4 around it, R1 on `covers(a, b)` at `i`, R3 for its
witness `j`, R1 again on `covers(b, c)` at `j`. The last `exists` needs no named witness: the unnamed
witness `k` of `has_ge(b[j], c)` brings the term `c[k]`, which is the trigger of the goal's `exists`,
and `a[i] <= b[j] <= c[k]` is linear.

## Part 2 · `lemma_covers_append`

Statement: `covers(a, b)` gives `covers(a + c, b + c)`: appending the same `c` to both sides keeps
the relation. An entry of `a + c` either comes from `a` (and has its witness in `b`, by the
hypothesis) or from `c` (and is its own witness, inside the `c` part of `b + c`).

### Worked combinations

**W1 · R4 + R1 + R3 + R2:** a ∀∃ conclusion `within(p, q.push(y))` from a ∀∃ hypothesis
`within(p, q)`. For each `i`: fire the hypothesis at `p[i]` (R1), choose its witness `j` (R3), and
write the conclusion's trigger term at `j`, `q.push(y)[j]` (R2). `q[j]` alone is not a term of
`q.push(y)`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(occurs(p[i], q));` | ✗ assertion `q.push(y)[j] == p[i]` · ✗ assertion `occurs(p[i], q.push(y))` |
| off W1 `assert(q.push(y)[j] == p[i]);` | ✗ assertion `occurs(p[i], q.push(y))` |

Without the fire, `choose` has nothing to promise, so even `q.push(y)[j] == p[i]` fails: `j` may be
out of range, and `q[j]` need not be `p[i]`.

**W2 · R4 + R2 with a case split:** `within(p + q, q + p)`. Split on which part index `i` of `p + q`
falls in, and in each case write the conclusion's trigger term at the computed witness index (R2):
`q.len() + i` for an entry of `p`, `i - p.len()` for an entry of `q`. Verus knows `(p + q)[i]` in
each case by itself.

| Experiment | Verifier |
|---|---|
| probe `assert((p + q)[i] == p[i]);` | ✓ known |
| off W2 `assert((q + p)[q.len() + i] == p[i]);` | ✗ assertion `occurs((p + q)[i], q + p)` |
| off W2 `assert((q + p)[i - p.len()] == q[i - p.len()]);` | ✗ assertion `occurs((p + q)[i], q + p)` |

The exercise's append lemma is W2's split, with W1's three steps in the first case (the witness
comes from the hypothesis) and an R2 term at `i - a.len() + b.len()` in the second.

## Traps

- **Fire before you choose** (R1, R3). Without `assert(has_ge(a[i], b));` the `choose` that follows
  has no known `exists`. Verus prints only a note ("recommendation not met: cannot prove that there
  exists values that satisfy the condition of the choose expression"); the errors come later, as
  "assertion failed" on `has_ge(b[j], c)` and on the `assert forall`'s `has_ge(a[i], c)`.
- **Choose by the whole condition.** `choose|j: int| a[i] <= b[j]` without `0 <= j < b.len()` loses
  the range, and `assert(has_ge(b[j], c))` fails: `covers(b, c)` speaks only of indices in range.
- **`b[j]` is not a term of `b + c`** (W1). In the append lemma's case `i < a.len()`, the goal
  `has_ge((a + c)[i], b + c)` (there `(a + c)[i]` is `a[i]`) has an `exists` that triggers on
  `(b + c)[_]`; write `assert((b + c)[j] == b[j]);`, which also tells Verus the two are equal.
- **Why the `exists` is wrapped in `has_ge`.** Written raw, `forall|i| 0 <= i < a.len() ==>
  exists|j| 0 <= j < b.len() && a[i] <= b[j]` has no usable outer trigger: Verus stops with "Could
  not automatically infer triggers for this quantifier". With `#![trigger a[i]]` forced on it, the
  same fire-choose proof of transitivity fails with "postcondition not satisfied" (measured at the
  pin). The named predicate gives the `forall` a trigger term, `has_ge(a[i], b)`, that you can write.
- **Equality chains are free, `<=` chains are not.** In the guide, R1's second probe,
  `assert(forall|v: int| #[trigger] occurs(v, p) ==> occurs(v, q));`, verifies with no fire: Verus
  matches the trigger `occurs(p[n], q)` against `occurs(v, q)` once it knows `p[k] == v` for the
  hidden witness `k`. In the exercise `a[i] <= b[j]`
  relates two different values, so step 4 of the transitivity SKELETON must name `b[j]`.
- **`#[trigger]` on the `assert forall`.** Without it Verus picks `a[i]` as the trigger (and prints a
  low-confidence note); the transitivity proof still verifies (measured). Writing it on
  `has_ge(a[i], c)` says what you mean and silences the note.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a known `forall` at index `i` | `assert(T(i));` where `T(n)` is the `forall`'s trigger term | R1 |
| prove an `exists` at a computed witness `m` | `assert(t[m] == v);`, the `exists`' trigger term `t[k]` at `k = m` | R2 |
| name the witness of a known `exists` | `let j = choose\|j: int\| <the exists' body, with its #[trigger]>;` | R3 |
| prove a `forall` goal | `assert forall\|i: int\| 0 <= i < a.len() implies #[trigger] P(i) by { … }` | R4 |
| a witness from a hypothesis, in another sequence `t` | fire (R1), choose `j` (R3), then `assert(t[j] == s[j]);` | W1 |
| a `forall` over the indices of `x + y` | `if i < x.len() { … } else { … }` inside the block | W2 |
| the entries of a concatenation | `(x + y)[i]` is `x[i]` for `i < x.len()`, `y[i - x.len()]` after (known) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

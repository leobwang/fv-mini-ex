# M004 · Sum distributes over concat: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, `Seq<int>` with `len()` and indexing, `a + b` (concatenation: `a`'s elements, then
`b`'s). **New here:** induction as a `proof fn` that calls itself, the `decreases` clause on a
`proof fn`, `s.drop_last()` (`s` without its last element) and `s.last()` (its last element), and
sequence extensionality (`=~=`) for a sequence inside a function argument. The guide also uses
`s.push(x)` (`s` with `x` appended at the end), `s.map_values(|x: int| 2 * x)` (the sequence of
`2 * x` for each element `x` of `s`; `|x: int| 2 * x` is a closure, an unnamed function) and
`s.subrange(0, i)` (`s[0 .. i)`, the first `i` elements of `s`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M004` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | what the verifier knows at the end of the lemma does not imply the clause | the missing induction hypothesis (R1) or the missing sequence equality (R2) |
| recursive function must have a decreases clause | a `proof fn` calls itself and has no termination measure; Verus stops before verifying anything | `decreases s.len(),` between the `ensures` and the body (R1) |
| could not prove termination | a recursive call is not on a smaller measure (for example on `s` itself) | call on `s.drop_last()`, whose length is one less |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: diagnostics via expansion, with the clause and no `✘` part | the failed clause cannot be split further (here a single `==` between spec fn values) | look at which spec fn argument the verifier could not match |

In the trees Verus writes the lemma's parameters as `old(a)`, `old(b)`, and `a + b` as `a.add(b)`.

---

## Part 1 · `lemma_sum_concat`

Statement: `sum(s)` adds the elements of `s`, defined by peeling off the last one:
`sum(s) == sum(s.drop_last()) + s.last()`, and `sum` of the empty sequence is `0`. Prove that the sum
of a concatenation `a + b` is `sum(a) + sum(b)`. Here `s.drop_last()` is `s` without its last
element (`s[0 .. len - 1]`) and `s.last()` is `s[len - 1]`; both are meaningful only when `s` is not
empty.

### Induction on a sequence

**R1 · a `proof fn` that calls itself on `s.drop_last()`, with `decreases s.len()`** changes the
**context**: the call puts the lemma's `ensures` at `s.drop_last()`, the induction hypothesis, into
the context, and the rest of the case only has to step from `s.drop_last()` to `s`. The `decreases`
clause, written after the `ensures` and before the body, adds a goal per recursive call: the
argument's length went down. Without it Verus rejects the recursion before verifying anything. In
the base case `s.len() == 0` the spec fn unfolds once by itself. Which argument to recurse on: the
one whose last element the spec fn peels. Placeholders: `s: Seq<int>`, the guide's spec fn `evens`
(how many elements are even), which peels the last element like `sum`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases s.len(),` | ✗ termination `proof fn r1_induct(s: Seq<int>)` |
| probe `assert(evens(s.drop_last()) <= s.drop_last().len());` | ✗ unknown |
| off R1 `r1_induct(s.drop_last());` | ✗ postcondition `evens(s) <= s.len(),` |
| probe `r1_induct(s);` | ✗ termination `r1_induct(s);` |

The first probe sits before the recursive call: the hypothesis is not known yet. The second probe
recurses on `s` itself, which does not shrink, and fails the `decreases` goal.

### Equal sequences inside a function argument

**R2 · `assert(t =~= s);`** changes the **context** when `t` and `s` are two different expressions
for the same sequence. `evens(t)` and `evens(s)` are only known to be equal once `t == s` is known,
and the verifier does not look for that equality inside a function argument by itself. The assert
makes it compare `t` and `s` element by element (extensionality: same length, same entries);
afterwards `evens(t)` and `evens(s)` are the same value. Placeholders: `s: Seq<int>` with
`s.len() > 0`, and `t = s.drop_last().push(s.last())` (the last element taken off and put back).

| Experiment | Verifier |
|---|---|
| probe `assert(evens(s.drop_last().push(s.last())) == evens(s));` | ✗ unknown |
| probe `assert(s.drop_last().len() == s.len() - 1);` | ✓ known |
| off R2 `assert(s.drop_last().push(s.last()) =~= s);` | ✗ postcondition `evens(s.drop_last().push(s.last())) == evens(s)` |

The first probe sits before the step: the equality of the two `evens` values is not known yet. The
second shows that facts about `drop_last` itself (its length, its entries) are known; only the
equality of whole sequences needs the step.

### Worked combinations

**W1 · R1 + R2:** doubling every element makes all of them even, so
`evens(s.map_values(|x: int| 2 * x)) == s.len()`. Induct on `s` (R1). `evens` peels the doubled
sequence's last element, and what is left must be recognised as "`s.drop_last()` doubled", the
sequence the hypothesis is about (R2).

| Experiment | Verifier |
|---|---|
| off W1 `w1_doubled(s.drop_last());` | ✗ postcondition `evens(s.map_values(\|x: int\| 2 * x)) == s.len(),` |
| probe `assert(evens(s.map_values(\|x: int\| 2 * x)) == s.len());` | ✗ unknown |
| off W1 `assert(s.map_values(\|x: int\| 2 * x).drop_last() =~= s.drop_last().map_values(\|x: int\| 2 * x));` | ✗ postcondition `evens(s.map_values(\|x: int\| 2 * x)) == s.len(),` |

The probe sits between the two steps: the hypothesis alone does not give the goal.

**W2 · R1 + R2 with two arguments:** a longer prefix has at least as many even elements,
`evens(s.subrange(0, i)) <= evens(s.subrange(0, j))` for `i <= j`. `evens` peels the right end of
`s.subrange(0, j)`, so induct on `j`, the argument that moves that end, with `decreases j - i`, and
keep `i` fixed. One `=~=` says that the longer prefix minus its last element is the shorter one.

| Experiment | Verifier |
|---|---|
| off W2 `w2_prefix_mono(s, i, j - 1);` | ✗ postcondition `evens(s.subrange(0, i)) <= evens(s.subrange(0, j)),` |
| off W2 `assert(s.subrange(0, j).drop_last() =~= s.subrange(0, j - 1));` | ✗ postcondition `evens(s.subrange(0, i)) <= evens(s.subrange(0, j)),` |

The exercise is W2's shape with concatenation in place of a prefix: two sequence arguments, one of
which (the one `sum` peels from) carries the induction, and one `=~=` per step.

## Traps

- **The `decreases` clause is yours to write**, after `// END SPEC` and before the body `{`. The
  spec region ends at the `ensures`, so the clause goes on its own line between them. Without it
  Verus reports "recursive function must have a decreases clause" and checks nothing else.
- **Induct on `b`, not on `a`.** `sum` peels the last element, and the last element of `a + b` is
  `b`'s. Recursing on `a.drop_last()` gives a hypothesis about `a.drop_last() + b`, which is not
  `(a + b).drop_last()` when `b` is not empty: the proof fails.
- **`sum` does not see through `(a + b).drop_last()`.** It unfolds `sum(a + b)` one step by itself,
  but the result mentions `sum((a + b).drop_last())`, a different expression from the
  hypothesis's `sum(a + b.drop_last())`. One `=~=` assert between the two sequences links them (R2).
- **`=~=` versus `==`.** At this Verus version an `assert(t == s);` between two sequences is also
  proved element by element, so it works as the step too. What does not work is leaving the
  equality inside an argument, as in `sum(t) == sum(s)`, for the verifier to find. `=~=` says
  "compare element by element" explicitly; afterwards `==` is known.
- **The base case needs no step.** With `b` empty, Verus proves `sum(a + b) == sum(a) + sum(b)` by
  itself; `assert(a + b =~= a);` there is harmless.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a proof by induction on a sequence | `proof fn l(s: Seq<int>) ensures … decreases s.len(), { if s.len() > 0 { l(s.drop_last()); … } }` | R1 |
| the termination measure of a recursive lemma | `decreases s.len(),` between `ensures` and the body | R1 |
| the sequence without its last element; the last element | `s.drop_last()`, `s.last()` (when `s.len() > 0`) | R1 |
| make `f(t) == f(s)` known for two expressions of one sequence | `assert(t =~= s);` | R2 |
| induction with two sequence arguments | recurse on the one the spec fn peels from; keep the other fixed | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

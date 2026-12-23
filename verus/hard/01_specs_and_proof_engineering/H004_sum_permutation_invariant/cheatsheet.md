# H004 · Sum is permutation-invariant: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, a lemma call; `Seq` with `subrange` and `=~=`; `choose` (E028); a recursive `proof fn`
with `decreases` as an induction (M006, M007); M004 (`sum(a + b) == sum(a) + sum(b)` by induction
on `b`); a multiset (`count`, `insert`, `remove`, `len`) and the push fact of
`group_to_multiset_ensures` (E053). **New here:** `Seq::to_multiset` with the rest of that group,
writing a trigger term so a broadcast fact fires, `Seq::remove`, an induction whose measure is on
one sequence while the other argument changes freely, unfolding a recursive spec fn on a
one-element sequence, and `lemma_reverse_to_multiset`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H004` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing step: a lemma call, a trigger term (R2), an `=~=` (R4, R5), an unfolding (R6) |
| precondition not satisfied (on a lemma call) | the callee's `requires` at these arguments is not known there | establish it first: for a chosen index, keep its range in the choose condition (R3) and make the `exists` known (R2) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it; for a multiset fact, `broadcast use` the group (R1) |
| could not prove termination (on a recursive call) | the call's argument is not shown smaller than the `decreases` measure | recurse on a shorter first argument (R7) |
| recursive function must have a decreases clause | a recursive `proof fn` has no `decreases`; nothing is verified | write `decreases s.len(),` after the `ensures` |
| note: recommendation not met (with `seq.rs` or `seq_lib.rs`, or on a `choose`) | a `recommends` of `s[i]` or `s.remove(i)` is not known, or a `choose` condition is not known to have a solution; a note, not an error | nothing, once the real errors are gone |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only; `old(a)` there is the parameter `a` |
| `verification results:: 5 verified, 1 errors` then `error: aborting due to 2 previous errors` | the first line counts functions (5 proved, 1 with at least one error); the second counts error messages (here two in that one function) | fix the `error:` lines one by one |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus H004` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing | read the listed errors first, or rerun as `./check -v verus H004`, which prints the whole output |

---

## Part 1 · `lemma_sum_perm`

Statement: `sum(s)` adds the elements of `s`, peeling off the last one. `s.to_multiset()` is the
multiset of `s`: each value with its number of occurrences, the order forgotten. If `s` and `t`
have the same multiset, then `sum(s) == sum(t)`. The three milestones (`lemma_sum_concat`,
`lemma_sum_remove`, `lemma_remove_multiset`) are the facts the induction step needs.

### Facts about multisets

**R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context** for the
rest of the function. The group has six facts; these four are the ones used here, for every
sequence `a`, index `i` and value `x`:
`a.push(x).to_multiset() == a.to_multiset().insert(x)` (one more `x`);
`a.remove(i).to_multiset() == a.to_multiset().remove(a[i])` (one fewer `a[i]`, for
`0 <= i < a.len()`); `a.to_multiset().len() == a.len()`; and
`a.contains(x) <==> a.to_multiset().count(x) > 0`. Here `a.remove(i)` is the sequence `a` without
its element at index `i`; vstd defines it as `a.subrange(0, i) + a.subrange(i + 1, a.len() as int)`
(R5). The other two facts are about `a.insert(i, x)` (`x` placed at index `i`) and
`a.update(i, x)` (index `i` replaced by `x`). Without the group the verifier knows nothing about
`to_multiset`: vstd proves these facts by induction. Placeholders: `a: Seq<int>`, `i: int`.

| Experiment | Verifier |
|---|---|
| off R1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `a.remove(i).to_multiset() == a.to_multiset().remove(a[i]),` · ✗ postcondition `a.remove(i).to_multiset().len() == a.len() - 1,` · ✘ `old(a).remove(old(i)).to_multiset().len() == old(a).len() - 1` |
| probe `assert(a.push(7).to_multiset() == a.to_multiset().insert(7));` | ✓ known |

**R2 · a trigger term** changes the **context**. A broadcast fact is used only when its trigger
term occurs in the proof: the `contains` fact fires on a term `a.to_multiset().count(x)`, the
length fact on `a.to_multiset().len()`. When neither the goal nor the context mentions that term,
write it in an `assert`. Then the fact fires for `a` and, since the two multisets are equal, for
`b`. Placeholders: `a b: Seq<int>` with equal multisets, `0 <= i < a.len()`; in `r2_len`, an empty
`a`.

| Experiment | Verifier |
|---|---|
| probe `assert(b.contains(a[i]));` | ✗ unknown |
| off R2 `assert(a.to_multiset().count(a[i]) > 0);` | ✗ postcondition `b.contains(a[i])` |
| off R2 `assert(b.to_multiset().len() == 0);` | ✗ postcondition `b.len() == 0` |

The probe sits before the step: `b.contains(a[i])` is the goal, and it is not yet known.

### Naming the position of an element

**R3 · `let j = choose|j: int| 0 <= j < b.len() && b[j] == x;`** changes the **context**.
`b.contains(x)` is by definition `exists|k: int| 0 <= k < b.len() && b[k] == x`, and `choose`
names such a `k`. It promises only its condition: keep the range in it, or nothing says `j` lies
inside `b`. Placeholders: `b: Seq<int>` with `b.contains(x)`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| 0 <= k < b.len() && b[k] == x);` | ✓ known |
| off R3 `0 <= j < b.len() &&` | ✗ postcondition `0 <= j < b.len()` |

### Rewriting a sequence so a fact applies

**R4 · `assert(a =~= a.drop_last().push(a.last()));`** changes the **context**. R1's push fact
fires on a term `….push(…).to_multiset()`, and `a.to_multiset()` is not one. After the assert, `a`
is known to equal `a.drop_last().push(a.last())`, so the push fact speaks about `a`.
Placeholders: a non-empty `a: Seq<int>`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(a =~= a.drop_last().push(a.last()));` | ✗ postcondition `a.to_multiset() == a.drop_last().to_multiset().insert(a.last())` |

**R5 · `assert(b =~= b.subrange(0, j) + seq![b[j]] + b.subrange(j + 1, b.len() as int));`** changes
the **context**: `b` is split into the part before `j`, the element `b[j]`, and the part after it.
The verifier proves this equation as soon as it is stated (with `==` as well, second probe), but
never thinks of it. `b.remove(j)` is, by its definition in vstd (R1), the two outer parts
concatenated (first probe). Placeholders: `b: Seq<int>`, `0 <= j < b.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(b.remove(j) == b.subrange(0, j) + b.subrange(j + 1, b.len() as int));` | ✓ known |
| probe `assert(b == b.subrange(0, j) + seq![b[j]] + b.subrange(j + 1, b.len() as int));` | ✓ known |
| off R5 `assert(b =~= b.subrange(0, j) + seq![b[j]] + b.subrange(j + 1, b.len() as int));` | ✗ postcondition `count(b, x) == count(b.subrange(0, j) + seq![b[j]] + b.subrange(j + 1, b.len() as int), x)` |

### A one-element sequence

**R6 · `assert(count(seq![v].drop_last(), v) == 0);`** changes the **context**. Verus unfolds a
recursive spec fn one level per term: `count(seq![v], v)` becomes
`count(seq![v].drop_last(), v) + 1`, and that inner term is not unfolded again. Writing it as a
term of its own unfolds it; its argument is empty, so it is `0`. Knowing that the argument is
empty (second probe) is not enough. The exercise needs the same step for `sum(seq![t[j]])`.
Placeholders: `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(count(seq![v], v) == 1);` | ✗ unknown |
| probe `assert(seq![v].drop_last() =~= Seq::<int>::empty());` | ✓ known |
| off R6 `assert(count(seq![v].drop_last(), v) == 0);` | ✗ postcondition `count(seq![v], v) == 1` |

### Induction on one sequence

**R7 · `decreases a.len()` with a free second argument** changes the **goal list**: each
recursive call must make `a` shorter, and nothing else. The other arguments may be anything, here
`b.drop_first()` rather than `b.drop_last()`. In the exercise the call is
`lemma_sum_perm(s.drop_last(), t.remove(j))`. The call adds the lemma's `ensures` at those
arguments (the induction hypothesis) to the **context**. A call that shrinks only `b` is rejected
(probe). Placeholders: `a b: Seq<int>` with `a.len() <= b.len()`.

| Experiment | Verifier |
|---|---|
| off R7 `r7_free(a.drop_last(), b.drop_first(), x);` | ✗ postcondition `count(a, x) <= b.len()` |
| probe `r7_free(a, b.drop_first(), x);` | ✗ termination `r7_free(a, b.drop_first(), x);` · ✗ precondition `r7_free(a, b.drop_first(), x);` |

### Worked combinations

**W1 · three concat calls + R6:** take one element `v` out of the middle of `l + seq![v] + r`:
`count` changes by 1 if `v == x`, else by 0. `lemma_count_concat` (M004's lemma for `count`)
splits `(l + seq![v]) + r` at `r`, `l + seq![v]` at `seq![v]`, and `l + r` at `r`; R6 unfolds the
one-element count. With an R5 split first, this is the shape of `lemma_sum_remove`.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_count_concat(l + seq![v], r, x);` | ✗ postcondition `count(l + seq![v] + r, x) == count(l + r, x) + if v == x { 1int } else { 0int }` |
| off W1 `lemma_count_concat(l, seq![v], x);` | ✗ postcondition `count(l + seq![v] + r, x) == count(l + r, x) + if v == x { 1int } else { 0int }` |
| off W1 `lemma_count_concat(l, r, x);` | ✗ postcondition `count(l + seq![v] + r, x) == count(l + r, x) + if v == x { 1int } else { 0int }` |
| off W1 `assert(count(seq![v].drop_last(), x) == 0);` | ✗ postcondition `count(l + seq![v] + r, x) == count(l + r, x) + if v == x { 1int } else { 0int }` |

**W2 · R1 + multiset algebra:** the same element pushed on both sides cancels. R1 gives
`a.push(x).to_multiset() == a.to_multiset().insert(x)`, and removing `x` from that is
`a.to_multiset()` again; the same holds for `b`. `=~=` on multisets compares them value by value;
`==` works here too (probe). With R4 first, this is the shape of `lemma_remove_multiset`.

| Experiment | Verifier |
|---|---|
| off W2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `a.to_multiset() == b.to_multiset()` · ✗ assertion `assert(a.to_multiset() =~= a.push(x).to_multiset().remove(x));` |
| probe `assert(a.to_multiset() == a.push(x).to_multiset().remove(x));` | ✓ known |
| off W2 `assert(a.to_multiset() =~= a.push(x).to_multiset().remove(x));` | ✗ postcondition `a.to_multiset() == b.to_multiset()` |

The exercise's step: `broadcast use` (R1); an empty `s` makes `t` empty through the length fact
(R2); otherwise `x = s.last()` occurs in `t` (R2), `choose` its index `j` (R3),
`lemma_remove_multiset` (R4 + W2) gives the two shorter sequences the same multiset, the induction
hypothesis (R7) gives them the same sum, and `lemma_sum_remove` (R5 + W1) puts `x` back on both
sides.

## Part 2 · `lemma_sum_reverse`

Statement: `sum(s.reverse()) == sum(s)`. A corollary of Part 1: `s.reverse()` has the same multiset
as `s`.

**R8 · `a.lemma_reverse_to_multiset();`** (a vstd lemma, called like a method) changes the
**context**: afterwards `a.reverse().to_multiset() == a.to_multiset()` is known. Placeholders:
`a: Seq<int>`.

| Experiment | Verifier |
|---|---|
| off R8 `a.lemma_reverse_to_multiset();` | ✗ postcondition `a.reverse().to_multiset().count(x) == a.to_multiset().count(x)` |

Then call `lemma_sum_perm(s.reverse(), s)`: R8's fact is its `requires`.

## Traps

- **No multiset fact without the group** (R1). `broadcast use` it in every lemma that needs it:
  the milestone's `broadcast use` does not reach the main lemma.
- **A broadcast fact needs its trigger term** (R2). "t is empty" and "x occurs in t" are true but
  not proved until a term `t.to_multiset().len()` or `s.to_multiset().count(x)` appears.
- **choose promises only its condition** (R3). Drop `0 <= j < t.len()` and every call that needs
  the range fails with "precondition not satisfied".
- **Induct on s only.** `sum` peels from the right, so take `x = s.last()`; the copy of `x` in `t`
  can be anywhere, hence `t.remove(j)` and a measure that ignores `t` (R7).
- **`sum(seq![v]) == v` is not automatic** (R6): unfold the inner `sum` on the empty sequence.
- **Banned:** `lemma_fold_left_permutation` and `lemma_fold_right_permutation` prove the general
  fold version of this lemma in vstd; `rlimit` (the attribute that raises the solver budget).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| facts about `to_multiset` (push, remove, len, contains; also insert, update) | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R1 |
| fire the contains fact for `x` | `assert(s.to_multiset().count(x) > 0);` | R2 |
| fire the length fact | `assert(t.to_multiset().len() == 0);` | R2 |
| an index of a contained element | `let j = choose\|j: int\| 0 <= j < t.len() && t[j] == x;` | R3 |
| make the push fact speak about `s` | `assert(s =~= s.drop_last().push(s.last()));` | R4 |
| split `t` around index `j` | `assert(t =~= t.subrange(0, j) + seq![t[j]] + t.subrange(j + 1, t.len() as int));` | R5 |
| `t.remove(j)` | `t.subrange(0, j) + t.subrange(j + 1, t.len() as int)` (its definition) | R5 |
| unfold a spec fn on a one-element sequence | `assert(f(seq![v].drop_last()) == 0);` | R6 |
| induction on one sequence, the other free | `decreases s.len()`, call at `(s.drop_last(), anything)` | R7 |
| reversal keeps the multiset | `s.lemma_reverse_to_multiset();` | R8 |
| sum over a concatenation (`lemma_sum_concat`) | `decreases b.len(),`; for a non-empty `b`: call it on `(a, b.drop_last())`, then `assert((a + b).drop_last() =~= a + b.drop_last());` (the guide's `lemma_count_concat` is the same proof) | M004 |
| move one element out of a concatenation | three concat-lemma calls + R6 | W1 |
| cancel a pushed element | R1, then `=~=` with `.remove(x)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

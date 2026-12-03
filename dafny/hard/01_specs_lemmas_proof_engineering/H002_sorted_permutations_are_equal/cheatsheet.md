# H002 · A sort spec pins down its output: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, lemma calls, sequences and slices
(`s[1..]`, `s[..k]`, `s[i..]`), `multiset(s)`, sequence extensionality (`assert s == t;`), and
induction by a recursive lemma call on one argument (M001, M006). **New here:** a uniqueness
lemma (a spec determines its answer), induction on two sequences at once, moving membership
across a multiset equation, a multiset difference fact kept in a lemma of its own, a forall
statement that proves a `forall k :: …` for a later call, cancelling a common front by slicing,
and an assert that mentions a term so that a `forall` hypothesis is used at it.

**Symbols.** `Sorted(s)`: `s[i] <= s[j]` for all indices `i < j`. `multiset(s)`: the bag of
`s`'s elements, each value with its number of copies; `multiset{x}` is the bag with one `x`, and
`X - Y` removes copies. `Item(key, tag)`: a record sorted by `key` only; `tag` is a payload the
order ignores, so items with equal keys can still differ. `SortedByKey(s)`: the keys of `s` are
sorted. `WithKey(s, k)`: the items of `s` whose key is `k`, in their order in `s`. A sort of an
input `s` with output `t` is **stable** when `t` keeps each key's items in input order, that is
`WithKey(t, k) == WithKey(s, k)` for every key `k`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H002` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the recursive call (R1), or the fact the proof is missing (R2, R3, R6) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` at these arguments; for the recursive call, usually "the tails have equal multisets" | a lemma call that supplies it (R3, W1) |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |
| possible violation of postcondition of forall statement | the body of a `forall k ensures P(k) { … }` does not prove `P(k)` for an arbitrary `k` | a lemma call or an assert in the body (R4, R5) |
| Verification out of resource | the verifier gave up; the proof may be true but is too expensive in this context | move the fact into a small lemma of its own and call it (R3, HeadsAgree) |

---

## Part 1 · `SortedUnique`

Statement: two sorted sequences of integers with the same multiset are equal. So "sorted and a
permutation of the input" leaves a sort no choice: any two correct sorts return the same output.
This is why the sort problems of `02_arrays_search_sort_partition` (H009 insertion sort, H010
merge sort, H012 quicksort) need no more than `Sorted` and `multiset` in their `ensures`.

### Induction on two sequences

**R1 · a recursive lemma call on both tails, `L(a[1..], b[1..]);`** changes the **context**: `L`'s
`ensures` at the two tails become known (the induction hypothesis), once its `requires` hold at
the tails. With `{:induction false}` Dafny adds no hypothesis of its own, so the call is the
induction. The verifier unfolds `Total(xs)` and `Total(ys)` one level by itself; what it lacks is the
fact about the tails. In the exercise the work is the `requires` of the call: sorted tails (free)
and tails with equal multisets (R2, R3). Placeholders: `Total(s)` is the sum of `s`, peeling off
the first element; `R1_TotalLe(xs, ys)` says pointwise `xs[i] <= ys[i]` gives `Total(xs) <= Total(ys)`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(xs[1..]) <= Total(ys[1..]);` | ✗ unknown |
| off R1 `R1_TotalLe(xs[1..], ys[1..]);` | ✗ postcondition `ensures Total(xs) <= Total(ys)` |
| probe `assert Total(ys[1..]) >= Total(xs[1..]);` | ✓ known |

The first probe sits before the call and the second after it: the call is what makes the tails'
fact known.

### Moving membership across a multiset equation

**R2 · `assert x in multiset(t);`** changes the **context**: it carries the membership of `x`
across an equation `multiset(s) == multiset(t)`. The verifier knows `s[i]` is in `s`, but does not
by itself ask whether `s[i]` is in `t`. Asserting it at the multiset makes it connect the two.
Afterwards `s[i] in t` is known, so a fact about every element of `t` applies to `s[i]`. In the
exercise that fact is "every element of `b` is `>= b[0]`" (b is sorted), applied to `a[0]`: the
minimum-element argument. Asserting `s[i] in t` directly fails (the first probe). Placeholders:
`R2_Bound(s, t, i)`: every element of `t` is `< 100`, so `s[i] < 100`.

| Experiment | Verifier |
|---|---|
| probe `assert s[i] in t;` | ✗ unknown |
| off R2 `assert s[i] in multiset(t);` | ✗ postcondition `ensures s[i] < 100` |
| probe `assert s[i] in t && s[i] < 100;` | ✓ known |

### A multiset fact in a lemma of its own

**R3 · a difference form, proved in its own lemma by one extensionality step,** changes the
**context** of every caller. Here: dropping the last element removes one copy of it,
`multiset(s[..|s| - 1]) == multiset(s) - multiset{s[|s| - 1]}`. The step
`assert s == s[..|s| - 1] + [s[|s| - 1]];` makes the verifier see `s` as front + `[last]`, so
`multiset(s)` splits into the two parts. The exercise needs the mirror image (drop the **first**
element). Keep it in its own lemma: in a small lemma the fact is cheap, inside the big proof the
same split does not give the caller what it needs (W1's probe, and the Traps). Placeholders:
`s: seq<int>`, non-empty.

| Experiment | Verifier |
|---|---|
| off R3 `assert s == s[..\|s\| - 1] + [s[\|s\| - 1]];` | ✗ postcondition `ensures multiset(s[..\|s\| - 1]) == multiset(s) - multiset{s[\|s\| - 1]}` |

### Worked combination

**W1 · R3 twice:** two sequences with the same multiset and the same **last** element have fronts
with the same multiset. Call the difference lemma at both sequences; the verifier then cancels the
common element by itself (`X - {x} == Y - {x}` from `X == Y`). The probe writes the two splits
inline, then the goal, in one assert: the verifier does not get the fronts' equation that way.

| Experiment | Verifier |
|---|---|
| probe `assert s == s[..\|s\| - 1] + [s[\|s\| - 1]] && t == t[..\|t\| - 1] + [t[\|t\| - 1]] && multiset(s[..\|s\| - 1]) == multiset(t[..\|t\| - 1]);` | ✗ unknown |
| off W1 `R3_DropLast(s);` | ✗ postcondition `ensures multiset(s[..\|s\| - 1]) == multiset(t[..\|t\| - 1])` |
| off W1 `R3_DropLast(t);` | ✗ postcondition `ensures multiset(s[..\|s\| - 1]) == multiset(t[..\|t\| - 1])` |

For `SortedUnique`: the heads agree (R2, twice, in `HeadsAgree`), the tails' multisets are each
"whole minus head" (`TailMultiset`, called at `a` and `b` as in W1), and then the recursive call on
the tails (R1).

## Part 2 · `StableUnique`

Statement: two key-sorted sequences of items with the same `WithKey(·, k)` for every key `k` are
equal. For records sorted by key, "sorted and same multiset" is not enough
(`[Item(1, 0), Item(1, 1)]` and its reverse both qualify); the stable-sort spec is. Same shape as
Part 1: equal heads, then the tails meet the `requires`, then recurse (R1). The milestones
`WithKeyMem` (membership in the filter, an induction like R1's on one sequence) and `WithKeyHead`
(the minimum-key argument) are `{:induction false}`.

### A forall statement

**R4 · `forall k ensures P(k) { … }`** changes the **context**. Inside, `k` is an arbitrary value
and the body proves `P(k)` for it (here by a lemma call at `k`). Afterwards `forall k :: P(k)` is
known. This is how to supply a `requires forall k :: …` (the recursive call of `StableUnique`) or
prove an `ensures forall k :: …`. The probes ask about one particular `k` before and after the
statement. `R4_LenAll` carries `{:induction false}`: otherwise Dafny's automatic induction proves
it alone and the step would teach nothing. Placeholders: `Below(s, k)`, the elements of `s` that
are `< k`, in order; `R4_Len(s, k)`: `|Below(s, k)| <= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Below(s, 7)\| <= \|s\|;` | ✗ unknown |
| off R4 `R4_Len(s, k);` | ✗ forall postcondition `forall k ensures \|Below(s, k)\| <= \|s\| {` |
| probe `assert \|Below(s, -3)\| <= \|s\|;` | ✓ known |

### Cancelling a common front

**R5 · `assert (p + t)[|p|..] == t;`** changes the **context**: equal sequences with the same
front `p` have equal rests. The verifier does not cancel `p` by itself. Slicing `p` off one side,
by extensionality, names the rest, and then `p + t == p + u` gives `t == u`. In the exercise the
front is "the head or nothing" (`[s[0]]` or `[]`), so the slice starts at 1 or 0. Placeholders:
`p t u: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert t == u;` | ✗ unknown |
| off R5 `assert (p + t)[\|p\|..] == t;` | ✗ postcondition `ensures t == u` |

### Mentioning a term

**R6 · an assert that mentions a term** changes the **context**: the verifier uses a `forall`
hypothesis, and unfolds a function, only at terms that appear in the proof. The `requires` says
`Below(xs, k) == Below(ys, k)` for every `k`, but the goal `xs[0] == ys[0]` mentions no `Below`.
Asserting what `Below(xs, 100)[0]` is picks `k = 100` (both heads are `< 100`, so both filters start
with their head): the verifier unfolds `Below(xs, 100)` one level, indexes it, and the `requires` at
100 carries that over to `Below(ys, 100)`. In the exercise the right `k` is the common head key.
Placeholders: `xs ys: seq<int>`, non-empty, heads `< 100`.

| Experiment | Verifier |
|---|---|
| probe `assert xs[0] == ys[0];` | ✗ unknown |
| off R6 `assert Below(xs, 100)[0] == xs[0];` | ✗ postcondition `ensures xs[0] == ys[0]` |

### Worked combination

**W2 · R4 + R5:** two sequences with the same first element and the same `Below(·, k)` for every
`k` have tails with the same `Below(·, k)` for every `k`. A forall statement over `k` (R4). In its
body, `Below(xs, k)` is "`xs[0]` or nothing" + `Below(xs[1..], k)`, so slicing that front (`n`
elements, 1 or 0) off names the tail's filter (R5). The `ys` side follows from the `requires` at
`k`. `W2_Tails` is `{:induction false}` so that automatic induction does not hide the error.

| Experiment | Verifier |
|---|---|
| off W2 `assert Below(xs, k)[n..] == Below(xs[1..], k);` | ✗ forall postcondition `forall k ensures Below(xs[1..], k) == Below(ys[1..], k) {` |

For `StableUnique`: `WithKeyHead` both ways (empty cases, equal head keys), one R6 assert for
equal heads, a W2-shaped forall statement for the tails, then the recursive call (R1).

## Traps

- **The heads argument goes through the multiset.** `assert a[0] in b;` fails even though
  `multiset(a) == multiset(b)`: assert `a[0] in multiset(b)` (R2). In the solution `HeadsAgree`
  does it once for each head.
- **Do not split inline.** Replacing the `TailMultiset` calls by `assert a == [a[0]] + a[1..];`
  and `assert b == [b[0]] + b[1..];` in `SortedUnique` gives "a precondition for this call could
  not be proved" at the recursive call: the verifier has the splits but does not cancel the
  heads. The difference form, in a lemma of its own (R3), is what the caller needs.
- **`HeadsAgree` looks optional.** Without the call the verifier can still find the heads
  argument, by an expensive search: `SortedUnique` then costs 9.5M resource units with Z3's
  default seed (35K with the call), so `./check` (10M) passes, just, and the solution check (5M)
  reports "Verification out of resource". Other Z3 random seeds give anywhere from 3M to 9.5M,
  so the result can change from machine to machine. A fact the verifier finds only by luck in a
  big proof belongs in a small lemma.
- **`{:induction false}` on `WithKeyMem` and `WithKeyHead`.** Dafny's automatic induction proves
  both with an empty body. The attribute makes them real holes: the induction hypothesis of
  `WithKeyMem` is the call `WithKeyMem(s[1..], k, x)` you write, and `WithKeyHead` needs
  `WithKeyMem` at the first element of `WithKey(s, k)`. The milestones are yours to change: delete
  the attribute and Dafny proves them for you.
- **The empty cases of `StableUnique` are not free.** When `a` is non-empty and `b` is empty, the
  contradiction is that `WithKey(a, a[0].key)` contains `a[0]` while `WithKey(b, ·)` is `[]`.
  `WithKeyHead(b, a[0].key)` says exactly that (its `ensures` has `|s| > 0`).
- **One slicing assert is enough in the forall body.** Either the `a` or the `b` one; the other
  follows from the `requires` at `k`. Without any: "possible violation of postcondition of forall
  statement".
- **Sorted by key and the same multiset do not pin down a sequence of items.** That is why Part 2
  states stability with `WithKey`, not with `multiset`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on two sequences | `if \|a\| > 0 { …; L(a[1..], b[1..]); }` | R1 |
| `x` of `s` is in `t`, given `multiset(s) == multiset(t)` | `assert x in multiset(t);` | R2 |
| the tail's multiset | a lemma: `multiset(s[1..]) == multiset(s) - multiset{s[0]}`, by `assert s == [s[0]] + s[1..];` | R3, W1 |
| tails with equal multisets | call that lemma at both sequences, after the heads are known equal | W1 |
| a `forall k :: P(k)` for a call | `forall k ensures P(k) { … }` | R4 |
| cancel a common front | `assert (p + t)[\|p\|..] == t;` | R5 |
| use a `forall` hypothesis at one value | an assert that mentions the term at that value | R6 |
| the tails of two filters | forall statement + slice `[n..]` with `n` = 1 or 0 | W2 |
| turn off automatic induction | `lemma {:induction false} L(…)` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

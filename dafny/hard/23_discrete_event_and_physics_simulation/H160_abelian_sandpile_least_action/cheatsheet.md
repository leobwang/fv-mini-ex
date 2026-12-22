# H160 · The Abelian sandpile: every stabilization topples the same sites equally often: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_prefix`, R2 `R2_closed` and `R2_order`, R3 `R3_mention`, R4 `R4_one_more`
and `R4_others`, R5 `R5_equal`, W1 `W1_never_higher`, W2 `W2_same`). Toggle its step and watch the
same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices, ghost
predicates, `if` in a lemma body, `forall` facts, induction by a recursive lemma call. M281 has the
same sandpile and proves that toppling stops; it helps, but is not needed. **New here:** describing
the result of a replay by counts alone, an induction on one log that compares it with another, a
bad case refuted by counting, and a `forall` fact that stays unused until two neighbouring terms are
mentioned.

**Symbols.** A **sandpile** here is a row of `n` sites, `0` to `n - 1`, each holding some grains. A
site with at least 2 grains may **topple**: it gives one grain to each neighbour. Beyond each end
lies a **sink**: a grain that goes there is gone. To **stabilize** is to topple until no site can.

| Name | Meaning |
|---|---|
| `h: seq<int>` | the configuration: `h[v]` grains on site `v`; `n` is `\|h\|`. The proof never needs `h[v] >= 0`, so any integers are allowed |
| `Topple(h, v)` | `h` after site `v` topples: `h[v]` drops by 2, `h[v - 1]` and `h[v + 1]` grow by 1 if they exist |
| `A`, `B` | logs: the sites that toppled, in order |
| `Run(h, A)` | the configuration after the topplings in `A`; peels off the **last** entry of `A` |
| `Legal(h, A)` | every entry of `A` was a site with at least 2 grains when it toppled |
| `Stable(h)` | every site has fewer than 2 grains, so nothing can topple |
| `Count(A, v)` | how many times `v` occurs in `A`; a `nat` |
| `InRange(n, A)` | every entry of `A` is a site, `0` to `n - 1` (given, outside the spec) |

Two ways to stabilize `[1, 2, 1]`. Site 1 has to go first. Then sites 0 and 2 can both topple, and
either may be next:

| Log so far | Configuration | | Log so far | Configuration |
|---|---|---|---|---|
| `[]` | `[1, 2, 1]` | | `[]` | `[1, 2, 1]` |
| `[1]` | `[2, 0, 2]` | | `[1]` | `[2, 0, 2]` |
| `[1, 0]` | `[0, 1, 2]` | | `[1, 2]` | `[2, 1, 0]` |
| `[1, 0, 2]` | `[0, 2, 0]` | | `[1, 2, 0]` | `[0, 2, 0]` |
| `[1, 0, 2, 1]` | `[1, 0, 1]` | | `[1, 2, 0, 1]` | `[1, 0, 1]` |

Both end in `[1, 0, 1]`, and in both the sites 0, 1, 2 topple 1, 2 and 1 times.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H160` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`. If the error is at the `{` of an `if`, the path through that `if` fails. If it is at the word `if` itself, the path that skips it fails: at `if A != [] {` that is the empty log | the recursive call (R1), a closed form (R2), or a neighbour to mention (R3) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma is called where its `requires` is not known, here mostly `InRange` | call the lemma that supplies it first (R1) |
| assertion might not hold | the asserted fact is not known there. At `assert false;` it means that the contradiction is not found yet | for an assert that compares counts: the call that compares them, the recursive one (R1, W1) or, in `Abelian`, `LeastAction` in the other order (W2). For `assert false;`: a closed form (R2), or a neighbour to mention (R3) |
| possible violation of postcondition of forall statement | the body of a `forall v \| … ensures Q(v) { … }` does not prove `Q(v)` | mention the neighbours in the body (R5) |

---

## Part 1 · `LegalInRange` and `ClosedForm`

Statement: a legal log lists only sites, and toppling keeps the number of sites. And after a log `A`
of sites, site `v` holds
`h[v] + Count(A, v - 1) + Count(A, v + 1) - 2 * Count(A, v)` grains. A site gets one grain each time
a neighbour topples, and loses two each time it topples itself. The order of the topplings does not
appear. In the example above, site 1 ends with `2 + 1 + 1 - 2 * 2 = 0` grains.

### Induction on a log

**R1 · a recursive lemma call on the list without its last entry** changes the **context**: the
lemma's `ensures` is known for `L[..|L| - 1]`. The functions here are defined from that same shorter
list, so they unfold one entry by themselves, and the two halves meet. The first probe shows what a
predicate such as `Allowed` gives with no call: the shorter list is allowed as well. The third shows
what it does not give: anything about an entry further back. (`{:induction false}` turns off Dafny's
automatic induction, which would make this call by itself.) Placeholders: `L: seq<int>` the buttons
pressed in a lift, `x: int` the floor where it starts.

| Experiment | Verifier |
|---|---|
| probe `assert Allowed(x, L[..\|L\| - 1]);` | ✓ known |
| probe `assert L[\|L\| - 1] == 0 \|\| L[\|L\| - 1] == 1;` | ✓ known |
| probe `assert L[0] == 0 \|\| L[0] == 1;` | ✗ unknown |
| off R1 `R1_prefix(x, L[..\|L\| - 1]);` | ✗ postcondition `ensures Buttons(L)` |

### A closed form of a replay

**R2 · a closed form** changes the **context** of everyone who calls it. A replay such as
`Floor(x, L)` is defined entry by entry. The closed form writes its result with counts, and the order
is gone. Its proof is R1. Its use is `R2_order`: two lists with the same counts lead to the same
floor, although nothing relates their entries. The lemma needs a `requires` on the entries. For a
number that is no button, `Floor` still goes down, but no count in the equation sees it.
Placeholders: `L M: seq<int>`, `x: int`, `Times(L, b)` how often `b` occurs in `L`.

| Experiment | Verifier |
|---|---|
| off R2 `requires Buttons(L)` | ✗ postcondition `ensures Floor(x, L) == x + 3 * Times(L, 0) - Times(L, 1)` |
| off R2 `R2_closed(x, L[..\|L\| - 1]);` | ✗ postcondition `ensures Floor(x, L) == x + 3 * Times(L, 0) - Times(L, 1)` |
| probe `assert Floor(x, L) == Floor(x, M);` | ✗ unknown |
| off R2 `R2_closed(x, L);` | ✗ postcondition `ensures Floor(x, L) == Floor(x, M)` |
| off R2 `R2_closed(x, M);` | ✗ postcondition `ensures Floor(x, L) == Floor(x, M)` |

In the exercise the result is a whole configuration, so the closed form is a `forall` over the sites.
Its proof is still one call.

## Part 2 · `LeastAction`

Statement: let `A` be legal, and let `B` be any log of sites that ends stable. Then no site topples
more often in `A` than in `B`. This is called the **least action** principle of the sandpile. Only the
name is borrowed from physics: here it means that a legal log does only topplings that every
stabilizing log has to do too.

### Mention both neighbours

**R3 · mentioning both neighbours** changes the **context**. The body of the first `requires` uses `f`
at `i - 1`, `i` and `i + 1`. The verifier uses such a `forall` at `i == v` only when `f(v - 1)` and
`f(v + 1)` are both in the proof already, and `s[v]` alone does not bring them in. An assert about a
neighbour does. The second probe looks as if the equation had been known all along. It is not: the
probe itself mentions the two terms. The asserts may be any true facts about them; the most useful
ones are the comparisons that the goal needs anyway. Placeholders: `s: seq<int>`, `f: int -> nat`,
`v` an index of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert s[v] <= 10;` | ✗ unknown |
| probe `assert s[v] == f(v - 1) + f(v + 1) - f(v);` | ✓ known |
| off R3 `assert f(v - 1) <= 5;` | ✗ postcondition `ensures s[v] <= 10` |
| off R3 `assert f(v + 1) <= 5;` | ✗ postcondition `ensures s[v] <= 10` |

`ClosedForm`'s second `ensures` has this shape, with `Count(A, ·)` in place of `f`.

### One bad case

**R4 · one more entry in a list** changes one count. If every count of `L` is at most the one of `M`,
then adding `b` to `L` leaves all other counts alone (first probe) and raises the count of `b` by one
(second probe). So the comparison can fail at `b` only, and only if the two counts were equal. The
verifier sees all this by itself. What is left for you is the one bad case,
`Times(L, b) == Times(M, b)`. Placeholders: `L M: seq<int>`, `b: int`.

| Experiment | Verifier |
|---|---|
| off R4 `requires Times(L, b) != Times(M, b)` | ✗ postcondition `ensures forall k :: Times(L + [b], k) <= Times(M, k)` |
| probe `assert forall k :: k != b ==> Times(L + [b], k) <= Times(M, k);` | ✓ known |
| probe `assert Times(L + [b], b) <= Times(M, b) + 1;` | ✓ known |
| probe `assert Times(L + [b], b) <= Times(M, b);` | ✗ unknown |

### Worked combination

**W1 · R1 + R3 + R4:** climbers on one rope go up one step at a time. Climber `v` must never be more
than `w[v]` steps above climber `v + 1`. In `M` they climbed until nobody could go up. Claim: after
any allowed climbs `L`, nobody is higher than in `M`.

- **Induction on `L`** (R1): after all climbs but the last, `L'`, nobody is higher than in `M`.
- **The bad case** (R4): the last climb was by `v`, and he was already as high as in `M`.
- **Contradiction:** in `L'` he had room to climb (second probe). In `M` he is at the same height, and
  climber `v + 1` is at least as high as in `L'`. So he has room in `M` too, and `M` is not stuck.
  Everything needed is known (the last three probes), so the case is empty and needs no line.
- **Mentions** (R3): `Stuck`'s body also uses two neighbouring counts. No assert is needed here. The
  room in `L'` mentions `Times(L', v + 1)`, and the recursive call compares it with
  `Times(M, v + 1)`.

| Experiment | Verifier |
|---|---|
| off W1 `W1_never_higher(w, L', M);` | ✗ postcondition `ensures forall k :: Times(L, k) <= Times(M, k)` |
| probe `assert Times(L', v) <= Times(M, v);` | ✓ known |
| probe `assert Times(L', v) < Times(L', v + 1) + w[v];` | ✓ known |
| probe `assert Times(M, v) >= Times(M, v + 1) + w[v];` | ✓ known |
| probe `assert false;` | ✓ known |

In the exercise "may topple" and "stable" speak about grains, not about counts. So one step comes in
between: translate both with the closed form (R2), and then the mentions are up to you.

## Part 3 · `Abelian`

Statement: two legal logs that both end stable lead to the same configuration, and each site topples
equally often in both.

### Equal entry by entry

**R5 · a `forall` statement** changes the **context**. The body proves `s[v] == t[v]` for one
arbitrary `v`, and afterwards it is known for every `v`. With equal lengths, `s == t` follows. The
statement gives the index a name, and that is what the asserts of R3 need. One assert mentions a
neighbour in both functions at once. Placeholders: `s t: seq<int>` of the same length,
`f g: int -> nat` with equal values.

| Experiment | Verifier |
|---|---|
| probe `assert s == t;` | ✗ unknown |
| probe `assert s[v] == t[v];` | ✗ unknown |
| off R5 `assert f(v - 1) == g(v - 1);` | ✗ forall postcondition `ensures s[v] == t[v]` |
| off R5 `assert f(v + 1) == g(v + 1);` | ✗ forall postcondition `ensures s[v] == t[v]` |

### Worked combination

**W2 · W1 both ways:** if the climbers are stuck after `L` and after `M`, and both were allowed, every
climber is equally high. `W1` asks that its first list is allowed and its second is stuck. Here both
lists are both, so it applies in either order, and `<=` both ways is `==`. The probes are between the
two calls.

| Experiment | Verifier |
|---|---|
| off W2 `W1_never_higher(w, L, M);` | ✗ postcondition `ensures forall k :: Times(L, k) == Times(M, k)` |
| probe `assert forall k :: Times(L, k) <= Times(M, k);` | ✓ known |
| probe `assert forall k :: Times(L, k) == Times(M, k);` | ✗ unknown |
| off W2 `W1_never_higher(w, M, L);` | ✗ postcondition `ensures forall k :: Times(L, k) == Times(M, k)` |

The exercise asks for one thing more: from equal counts to equal configurations. That is `R2_order`
for every site at once, inside R5's `forall` statement.

## Traps

- **Do not compare the two logs entry by entry.** They may differ from an early entry on. And a
  legal log without its last entry never ends stable, because the last site still has at least 2
  grains, so `Abelian` cannot be called on shorter logs. `LeastAction` can: only `A` gets shorter, and
  `B` stays whole.
- **Before or after the last toppling?** In `LeastAction`, legality says that `v` had at least
  2 grains *before* it toppled. A closed form for the log that already contains that toppling gives
  the grains after it, and with it the contradiction is not found.
- **A true `forall` fact can stay unused.** After both `ClosedForm` calls everything is there, and the
  verifier still fails until the neighbours' counts are mentioned (R3). A `forall` over `v` about
  `Count(A, v - 1)` and `Count(A, v + 1)` does not do it, and warns "Could not find a trigger for
  this quantifier". Name one `v`.
- **Entries that are no sites.** `Run` ignores them and `Count` counts them. `-1` in a log would look
  like a neighbour of site 0 that toppled. That is why `ClosedForm` has the `InRange` hypothesis, and
  why it fails without it.
- **The base case needs that a count is not negative.** For the empty log the claim is
  `0 <= Count(B, v)`. `Count` returns a `nat`, so it is known; with `int` the lemma would fail there.
- **`A` must be legal.** From `[0, 0, 0]` the log `[1]` leads to `[1, -2, 1]`, which is stable, but
  the toppling was illegal. The empty log is legal and ends stable too, and topples nothing.
- **`{:induction false}`** on the milestones turns off Dafny's automatic induction, so an empty body
  fails and you write the recursive call. Without it Dafny proves `LegalInRange` by itself.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every entry of a log | `if L != [] { Lem(x, L[..\|L\| - 1]); }` | R1 |
| the result of a replay without its order | a closed form in the counts, proved by R1 | R2 |
| the same result from two logs | the closed form for both, and equal counts | R2 |
| use a `forall` about `f(i - 1)` and `f(i + 1)` at `v` | an assert about `f(v - 1)` and one about `f(v + 1)` | R3 |
| keep `<=` between counts when a log grows by `b` | refute the one case where the counts of `b` are equal | R4 |
| compare a log with a finished one | induction on the first only; the finished one stays whole | W1 |
| check that a case is impossible | `assert false;` at its end | W1 |
| `==` from a lemma that gives `<=` | call it twice, with the arguments swapped | W2 |
| equal sequences | `forall v \| 0 <= v < \|s\| ensures s[v] == t[v] { … }` | R5 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

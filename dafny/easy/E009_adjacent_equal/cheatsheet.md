# E009 · Adjacent equal pair: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with `invariant`s, `if`,
arrays `a` with length `a.Length` and elements `a[i]`, sequences, `forall`. **New here:** proving a
bounded `exists` (a witness), proving that there is none (a negated `exists`, which is a `forall`),
`return` from inside a loop, and a range invariant that keeps every `a[…]` in an invariant in range.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E009` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end), what the verifier knows does not give the `ensures`; for an `exists`, no witness is in sight; for "there is none", the `forall` is missing | name the witness (R1); an invariant that supplies the `forall` (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again; in a search loop, usually the pass stepped past what it was looking for | `return` at the hit before stepping on (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass, e.g. `i < a.Length` with `a.Length == 0` | handle that case before the loop (`return`), or weaken the invariant |
| index out of range | `a[e]` with `e` not known to be in `0 .. a.Length - 1`, often inside an invariant | a range invariant on the counter (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| (warning, an error here) the quantifier has the form 'exists x :: A ==> B', which most often is a typo for 'exists x :: A && B' | the range of an `exists` was joined with `==>` | write `&&` (R1) |

---

## Part 1 · `HasAdjacentEqual`

Statement: return `b`, true exactly when some element of `a` equals its right neighbour: some `i`
with `0 <= i < a.Length - 1` and `a[i] == a[i + 1]`.

### Proving that there is one

**R1 · a bounded existential `exists k :: lo <= k < hi && P(k)`** as a **goal**. The verifier proves
it by finding a **witness**: one value of `k` for which the body holds. It tries only the terms
already in the **context**, so the step that proves an `exists` names the witness (here by
mentioning `Sq(7)`). The range is joined with `&&`: "some `k` in range with `P(k)`". With `==>` the
body is true for every `k` out of range, so the `exists` says nothing; Dafny warns about
`exists k :: A ==> B`, and the checker treats warnings as errors. The last probe silences the
warning with parentheses to show the vacuous statement verifying. Placeholders: `Sq(x) = x * x`,
the range `0 <= k < 10`, the witness `7`.

| Experiment | Verifier |
|---|---|
| probe `assert exists k :: 0 <= k < 10 && Sq(k) == 49;` | ✗ unknown |
| off R1 `assert Sq(7) == 49;` | ✗ postcondition `ensures exists k :: 0 <= k < 10 && Sq(k) == 49` |
| probe `assert exists k :: (0 <= k < 0 ==> Sq(k) == 50);` | ✓ known |

The `exists` is true, yet unknown until `Sq(7)` is in sight. In the exercise the witness costs
nothing: at `return true` the context holds `a[i] == a[i + 1]`, and `i` is the witness. The last
probe "proves" an `exists` over the empty range `0 <= k < 0`: with `==>`, `k = 7` makes the body
true because `7` is out of range.

### Proving that there is none

**R2 · a negated existential** as a **goal**: `!(exists k :: R(k) && P(k))` is the same as
`forall k :: R(k) ==> !P(k)`. Negating flips the quantifier and turns `&&` into `==>`. So the way
to know "there is none" is a `forall`: "every `k` in range fails `P`". The verifier makes the flip
by itself; what it needs is the `forall` in its **context**. In a loop that `forall` is an
invariant, with the loop counter as the bound. Placeholders: `s: seq<int>`, `R(k)` is the range
condition, here `0 <= k < |s|`, and `P(k)` is "`s[k]` is even".

| Experiment | Verifier |
|---|---|
| off R2 `requires forall k :: 0 <= k < \|s\| ==> s[k] % 2 == 1` | ✗ postcondition `ensures !(exists k :: 0 <= k < \|s\| && s[k] % 2 == 0)` |
| probe `assert forall k :: 0 <= k < \|s\| ==> s[k] % 2 != 0;` | ✓ known |
| probe `assert !(exists k :: (0 <= k < \|s\| ==> s[k] % 2 == 0));` | ✗ unknown |

The second probe negates the wrong form: `exists k :: R(k) ==> P(k)` is true (any `k` out of range
is a witness), so its negation is false, whatever `s` holds. Its parentheses silence the
`exists x :: A ==> B` warning, as in R1; without them the warning (an error here) appears as well.

### Leaving the method from the loop

**R3 · `return e;` inside a loop** leaves the **method** at once: it assigns the out-parameter, and
the `ensures` are proved right there, from what is known at that point (the invariants and the
guard from the top of the pass, plus the `if` condition that led to the `return`). The invariant is
**not** checked at a `return`, so a pass that returns need not maintain it. This changes the
**goal list**: each `return` is one more place where the `ensures` must hold. Placeholders:
`n: nat`, the result `r` (the smaller of `n` and `10`), a counter `i`, invariant
`i <= n && i <= 10`.

| Experiment | Verifier |
|---|---|
| probe `assert i < n;` | ✓ known |
| off R3 `return 10;` | ✗ invariant maintained `invariant i <= n && i <= 10` |
| probe `assert i == n;` | ✓ known |

Inside the `if` the guard is still known. Without the `return`, the pass at `i == 10` steps to
`11`, which breaks `i <= 10`. After the loop only the guard-false exit is left (the other exit left
the method), so `i == n` is known.

### Keeping indices in range

**R4 · the range invariant `invariant 0 <= i < a.Length`.** The verifier may infer a lower bound
for a counter that starts at `0`, but nothing bounds it from above unless an invariant does, and
every `a[e]` in an invariant or in the body must be provably in range: `0 <= e < a.Length`. So
write both sides. The guard is any boolean:
`while i + 1 < a.Length` makes `a[i + 1]` readable in the body. The upper bound `i < a.Length` must
hold on entry, so it needs `a.Length > 0` (here a `requires`; in the exercise, a `return` for the
empty array first). This changes the **goal list** (one more invariant to prove) and the
**context** (afterwards the bound is known everywhere in the loop). Placeholders: `a: array<int>`
with `a.Length > 0`, the result `m` (the last element), invariant `m == a[i]`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant 0 <= i < a.Length` | ✗ postcondition `ensures m == a[a.Length - 1]` · ✗ index `invariant m == a[i]` |
| probe `assert i + 1 < a.Length;` | ✓ known |

Without the range invariant, `a[i]` in the other invariant is not known to be in range, and after
the loop `!(i + 1 < a.Length)` alone does not say `i == a.Length - 1`.

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** does `key` occur in `a`? Invariants: `i` in range (R4), and "`key` is
not among the elements already scanned" as a `forall` (R2). Body: `return true` at a hit; the
current `i` is the witness (R1, R3). After the loop the `forall` covers the whole array, which is
"there is none" (R2). The counter here may reach `a.Length` (`0 <= i <= a.Length`), so the empty
array needs no special case.

| Experiment | Verifier |
|---|---|
| off W1 `invariant 0 <= i <= a.Length` | ✗ index `invariant forall k :: 0 <= k < i ==> a[k] != key` |
| off W1 `invariant forall k :: 0 <= k < i ==> a[k] != key` | ✗ postcondition `ensures b <==> exists k :: 0 <= k < a.Length && a[k] == key` |
| probe `assert exists k :: 0 <= k < a.Length && a[k] == key;` | ✓ known |
| off W1 `return true;` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] != key` |
| probe `assert forall k :: 0 <= k < a.Length ==> a[k] != key;` | ✓ known |

At the hit the `exists` is known with no extra step: `a[i] == key` is in the context, so `i` is
the witness. After the loop the guard-false exit gives `i == a.Length`, and the invariant becomes
the `forall` over the whole array.

The exercise is W1 on pairs: the guard must keep `a[i + 1]` in range, the "no pair so far"
invariant reads `a[j + 1]`, so `i` must stay below `a.Length`, which needs the empty array handled
first.

## Traps

- **`&&`, not `==>`, in a bounded `exists`.** `exists i :: 0 <= i < n ==> P(i)` is true for any
  `i` out of range. Dafny warns ("the quantifier has the form 'exists x :: A ==> B' …"), and the
  checker turns the warning into an error (R1).
- **"There is none" is a `forall`.** Write the invariant as `forall j :: 0 <= j < i ==> a[j] != …`,
  not as `!(exists …)`. Both mean the same, but the `forall` is the form you can read and keep (R2).
- **The empty array.** With `invariant 0 <= i < a.Length`, an empty `a` makes the invariant false
  on entry ("this loop invariant could not be proved on entry"). Return `false` before the loop.
- **The bound must reach `a[j + 1]`.** With the weaker `0 <= i <= a.Length`, `a[j + 1]` in the no-pair
  invariant is out of range at `j = a.Length - 1` ("index out of range"). Bound `i` below
  `a.Length`.
- **The lower bound `0 <= i` is inferred here.** Measured: `invariant i < a.Length` alone also
  verifies, because Dafny infers `0 <= i` for a counter that starts at `0` and only grows. Write
  both sides anyway: the inference is not something to rely on in general.
- **Invariants are not checked at a `return`.** What holds there goes straight to the `ensures`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "some `k` in range with `P(k)`" | `exists k :: lo <= k < hi && P(k)` (`&&`, never `==>`) | R1 |
| prove an `exists` | get a witness into the context: `assert P(7);`, or a fact about the current `i` | R1 |
| "no `k` in range has `P(k)`" | `forall k :: lo <= k < hi ==> !P(k)` (same as `!(exists …)`) | R2 |
| "nothing found so far" in a loop | `invariant forall j :: 0 <= j < i ==> !P(j)` | R2 |
| leave the method from inside a loop | `if c { return e; }` | R3 |
| keep `a[i]`, `a[j + 1]` in range | `invariant 0 <= i < a.Length`, after handling `a.Length == 0` | R4 |
| a guard that keeps the pair `(i, i + 1)` in range | `while i + 1 < a.Length` | R4 |
| search with an early hit | range invariant + "nothing so far" invariant + `return true` at the hit | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

# M001 · Sum of a concatenation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, `if`/`else`,
sequences, concatenation `s + t` and slices `s[i..]`, `s[..k]`. **New here:** proof by induction (a
lemma that calls itself) and `{:induction false}`, sequence extensionality for the tail of a
concatenation and for an empty concatenation, and splitting a sequence into pieces so that a
concatenation lemma applies. The guide's R4 also uses `multiset(s)`, defined there.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M001` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that branch does not imply that `ensures` | the missing fact: an extensionality `assert` (R2, R3, R4), the induction hypothesis (R1), or a lemma call |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource | the verifier kept unfolding definitions and gave up before finding a proof or a counterexample | the same missing step as for a postcondition error; it often shows up instead of one when the context holds sequence equalities |
| a precondition for this call could not be proved | the caller does not know the called lemma's `requires` | prove it before the call |
| cannot prove termination; try supplying a decreases clause (with an explicit `decreases`: decreases clause might not decrease) | a recursive lemma call is not on a smaller argument | call it on `s[1..]` (shorter) or `n - 1` |

---

## Part 1 · `SumConcat`

Statement: `Sum` adds up a sequence from the front (`s[0] + Sum(s[1..])`). Prove
`Sum(a + b) == Sum(a) + Sum(b)` for all sequences `a`, `b`.

### Induction

**R1 · a lemma that calls itself, `L(s[1..]);`** changes the **context**: the call puts the
lemma's own `ensures`, at the smaller argument, into the context. That is the induction
hypothesis. The verifier checks that the argument is smaller (`|s[1..]| < |s|`), so the recursion
is a proof by induction; the `if` on `|s| > 0` gives the base case (no call) and the step case. A
lemma marked `{:induction false}` gets the hypothesis only from this call. Without that attribute,
Dafny tries **automatic induction**: it may supply the call by itself, so the step can be
redundant (as it is in `SumConcat`). Placeholders: `s: seq<int>`, the guide's `Evens`.

| Experiment | Verifier |
|---|---|
| probe `assert Evens(s) == (if s[0] % 2 == 0 then 1 else 0) + Evens(s[1..]);` | ✓ known |
| probe `assert Evens(s[1..]) <= \|s[1..]\|;` | ✗ unknown |
| off R1 `R1_induction(s[1..]);` | ✗ postcondition `ensures Evens(s) <= \|s\|` |

The first probe shows that one unfolding of the definition is free; the second that the fact about
the shorter sequence is not, until the call.

### The tail of a concatenation

**R2 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**. When `s` is non-empty,
`Evens(s + t)` unfolds by itself to the first element's contribution plus `Evens((s + t)[1..])`.
To use a fact about `s[1..] + t` (such as an induction hypothesis), the verifier must see that
`(s + t)[1..]` and `s[1..] + t` are the same sequence. It does not by itself. The assert makes it
compare them element by element (extensionality); afterwards the two terms are interchangeable.
Placeholders: `s t: seq<int>` with `|s| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + t)[0] == s[0];` | ✓ known |
| probe `assert Evens(s + t) == (if s[0] % 2 == 0 then 1 else 0) + Evens((s + t)[1..]);` | ✓ known |
| off R2 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Evens(s + t) == (if s[0] % 2 == 0 then 1 else 0) + Evens(s[1..] + t)` |

### The empty case

**R3 · `assert s + [] == s;`** changes the **context**. Concatenating an empty sequence changes
nothing, but `Evens(s + [])` and `Evens(s)` are different terms until the verifier compares the
two sequences (extensionality, as in R2). The same holds with the empty sequence on the left:
when `|a| == 0`, write `assert a + b == b;`. Placeholders: `s: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert \|s + []\| == \|s\|;` | ✓ known |
| off R3 `assert s + [] == s;` | ✗ postcondition `ensures Evens(s + []) == Evens(s)` |

The probe shows that the lengths agree by themselves; the sequences as a whole do not.

### Worked combination

**W1 · R1 + R2 + R3:** `Zeros(n) + t` has `n` more even elements than `t`. Induction on `n` (R1).
For `n > 0` the tail of the concatenation is `Zeros(n - 1) + t` (R2's shape), then the induction
hypothesis at `n - 1`. For `n = 0` the concatenation is just `t` (R3's shape, empty on the left).

| Experiment | Verifier |
|---|---|
| off W1 `assert (Zeros(n) + t)[1..] == Zeros(n - 1) + t;` | ✗ postcondition `ensures Evens(Zeros(n) + t) == n + Evens(t)` |
| probe `assert Evens(Zeros(n - 1) + t) == n - 1 + Evens(t);` | ✗ unknown |
| off W1 `W1_zeros(n - 1, t);` | ✗ postcondition `ensures Evens(Zeros(n) + t) == n + Evens(t)` |
| off W1 `assert Zeros(n) + t == t;` | ✗ postcondition `ensures Evens(Zeros(n) + t) == n + Evens(t)` |

Each failure is reported on the branch that lost its step: the first two off rows (the tail assert
and the recursive call) on `if n > 0`, the last off row on `else`. `SumConcat` has the same three moves, on `a + b`.

## Part 2 · `SumLast`

Statement: for a non-empty `s`, `Sum(s) == Sum(s[..|s| - 1]) + s[|s| - 1]`: the sum peels the
**last** element, although `Sum` is defined by peeling the first.

**R4 · `assert s == s[..k] + s[k..];`** changes the **context**: `s` is now known to be the
concatenation of its two pieces, so a fact stated for "`x + y`" applies to `s` with `x = s[..k]`,
`y = s[k..]`. In the guide the fact is a built-in one about **multisets**: `multiset(s)` is the bag
of `s`'s elements, each counted as often as it occurs, order forgotten (so
`multiset([1, 2, 1])` has 1 twice and 2 once). Dafny knows the concatenation law
`multiset(x + y) == multiset(x) + multiset(y)`, where `+` on multisets adds the counts, but only for
a term of the form `x + y`; the assert turns `s` into one. In the exercise the fact is your
`SumConcat`, which you call at the pieces. Any split works the same way, including one whose second
piece is a one-element sequence `[s[k]]`. Placeholders: `s: seq<int>`, `k: nat` with `k <= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|s[..k]\| + \|s[k..]\| == \|s\|;` | ✓ known |
| off R4 `assert s == s[..k] + s[k..];` | ✗ postcondition `ensures multiset(s) == multiset(s[..k]) + multiset(s[k..])` |

### Worked combination

**W2 · R4 + a lemma call:** `u` starts with `n` zeros (`u[..n] == Zeros(n)`), so it has `n` more
even elements than its rest. Write `u` as the concatenation of its pieces (R4), then call W1 at
those pieces.

| Experiment | Verifier |
|---|---|
| off W2 `assert u == u[..n] + u[n..];` | ✗ out of resource `lemma W2_prefix(u: seq<int>, n: nat)` |
| probe `assert Evens(u) == Evens(Zeros(n) + u[n..]);` | ✓ known |
| off W2 `W1_zeros(n, u[n..]);` | ✗ out of resource `lemma W2_prefix(u: seq<int>, n: nat)` |

The probe shows what the split buys: `Evens(u)` is now the term W1 talks about. Without either
step the verifier does not report a postcondition error but runs out of resources: it keeps
unfolding `Evens` and `Zeros` along the sequence equalities in the context.

## Traps

- **Dafny's automatic induction stalls when an extensionality step is missing.** `SumConcat` has
  no `{:induction false}`, so Dafny tries the induction by itself and the call
  `SumConcat(a[1..], b)` is optional (removing it from the solution still verifies). What it cannot
  find are the two asserts (R2, R3). In a lemma marked `{:induction false}`, the call is required.
- **`{:induction false}` in the guide.** The guide's induction lemmas carry it so that toggling the
  recursive call shows an error; without it the call could be silently redundant.
- **The empty case needs its own step.** `a + b == b` when `a` is empty is an extensionality fact
  (R3), not something the verifier sees by itself; without it the error is on the `else` branch.
- **Peel the side the function peels.** `Sum` peels the first element, so the induction for
  `SumConcat` is on `a` (the left argument), and `SumLast` is not an induction at all: it reuses
  `SumConcat` after a split (R4).
- **The split for `SumLast` uses a one-element sequence** `[s[|s| - 1]]`, not the element itself:
  `SumConcat` is about two sequences.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false**, and neither does "out of resource". The verifier
  did not find a proof with what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an induction hypothesis | `if \|s\| > 0 { L(s[1..]); }` inside lemma `L` | R1 |
| make the recursive call required (no automatic induction) | `lemma {:induction false} L(…)` | R1 |
| the tail of a concatenation | `assert (s + t)[1..] == s[1..] + t;` (when `\|s\| > 0`) | R2 |
| an empty concatenation | `assert s + [] == s;` or, with `\|a\| == 0`, `assert a + b == b;` | R3 |
| split a sequence into two pieces | `assert s == s[..k] + s[k..];` | R4 |
| split off the last element | `assert s == s[..\|s\| - 1] + [s[\|s\| - 1]];` | R4 |
| use a concatenation lemma on `s` | split `s` (R4), then call the lemma at the pieces | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

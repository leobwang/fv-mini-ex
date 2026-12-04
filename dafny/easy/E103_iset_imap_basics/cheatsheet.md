# E103 · Infinite sets and total maps: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** ghost functions with `ensures`, lemmas; `set<int>` and `map<K, V>` with their
comprehensions `set x | x in A :: f(x)` and `map k | k in A :: v(k)`, which need a range that
bounds the variable (E013, E041); membership `x in s`; lookup `m[k]` when `k in m` is known.
**New here:** `iset<T>`, a set that may be infinite; `imap<K, V>`, a map that may have infinitely
many keys; their comprehensions `iset x: int | P(x)` and `imap x: int | P(x) :: v(x)`, whose range
need not be bounded; union `+`, intersection `*`, difference `-` and the empty iset `iset{}`; the
map update `m[k := v]`. Both types are ghost: specs, lemmas and ghost functions may use them,
compiled code may not.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E103` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the iset or imap the body builds is not the one the `ensures` (or a lemma about it) describes | fix the range (which members or keys) or the part after `::` (which value) |
| element might not be in domain | a lookup `m[k]` where `k in m` is not known: `k` is outside the comprehension's range, or `m` is a parameter you know nothing about | a range that admits `k`, or a `requires k in m` |
| Warning: Could not find a trigger for this quantifier | the comprehension gives the verifier no term to match on: a range `true` with a value `x`, `x + 1` or `-x`, or an iset with range `true`. Warnings fail the check | put a multiplication, `%`, `/` or a function call in the range or the value (`x % 2 == 0`, `x * x`) |
| Function body type mismatch (expected `iset<int>`, got `set<int>`) | `set` was written for `iset` (or `map` for `imap`): a resolution error, nothing is verified | write `iset` / `imap` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Evens`

Statement: `Evens()` is the iset of all even integers. `Odds()` (frozen) is the iset of all odd
integers. The frozen lemmas check that membership in `Evens()` is exactly the even test
(`EvensMembers`), and that `Evens()` and `Odds()` share no element and together hold every int
(`EvensOddsPartition`).

### The iset comprehension

**R1 · `iset x: int | P(x)`** changes the **context**: afterwards the verifier knows, for every
`y`, that `y` is in the iset exactly when `P(y)` holds. An iset may be infinite, so unlike a `set`
comprehension the range need not bound `x`: every conjunct of the range is a membership condition,
nothing more. The type is `iset<int>`. Placeholders: `P(x) = x % 3 == 0 && x >= 0`,
`ensures forall y :: y in R1_NonNegMult3() <==> y % 3 == 0 && y >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert 6 in (iset x: int \| x % 3 == 0);` | ✓ known |
| probe `assert -6 in (iset x: int \| x % 3 == 0);` | ✓ known |
| probe `assert 7 !in (iset x: int \| x % 3 == 0);` | ✓ known |
| off R1 `&& x >= 0` | ✗ postcondition `ensures forall y :: y in R1_NonNegMult3() <==> y % 3 == 0 && y >= 0` |

The probes ask about the iset of all multiples of 3, an infinite set: `set x: int | x % 3 == 0`
would be rejected as not finite. Without the step the iset has the negative multiples as well, and
the `ensures` (which excludes them) fails.

### Union, intersection, equality

**R2 · `A + B`, `A * B`, `A - B`, `iset{}`** change the **context**: membership in each is known
element by element (in `A` or in `B`; in both; in `A` but not in `B`). Two isets are equal when they
have the same members, and the verifier compares them that way by itself, so `A * B == iset{}`
follows from "no `x` is in both". Placeholders: `A B: iset<int>`, `A` positive, `B` negative.

| Experiment | Verifier |
|---|---|
| off R2 `requires forall x :: x in B ==> x < 0` | ✗ postcondition `ensures A * B == iset{}` |
| probe `assert forall x :: x in A + B <==> x in A \|\| x in B;` | ✓ known |
| probe `assert forall x :: x in A * B <==> x in A && x in B;` | ✓ known |
| probe `assert A - B == A;` | ✓ known |
| probe `assert forall x :: x in A + B;` | ✗ unknown |

`A - B == A` is an equality of isets, proved member by member with no help. The last probe fails:
`A` and `B` are arbitrary positive and negative sets, so `0` (and more) may be in neither. "Every
int is in `A + B`" needs a reason that covers every int, as in W1.

### Worked combinations

**W1 · R1 + R2:** the union of the three remainder classes mod 3 is every int. Each class is an iset
comprehension (R1); `+` joins them (R2).

| Experiment | Verifier |
|---|---|
| off W1 `+ (iset x: int \| x % 3 == 2)` | ✗ postcondition `ensures forall y :: y in W1_All()` |

Without the third class, `2`, `5`, `-1`, … are missing. In the exercise the classes are the even
and the odd ints, and `EvensOddsPartition` is this fact plus R2's disjointness.

## Part 2 · `Square`

Statement: `Square()` is the total imap that sends every integer `x` to `x * x`. The frozen lemmas
check that every int is a key with value `x * x` (`SquareTotal`), and read two values after the
update `Square()[3 := 0]` (`SquareUpdate`).

### The imap comprehension

**R3 · `imap x: int | P(x) :: v(x)`** changes the **context**: afterwards the verifier knows that the
keys are exactly the `x` the range allows (`k in m <==> P(k)`), and that looking up a key `k` gives
`v(k)`. The range need not be bounded. Without a range (`imap x: int :: v(x)`) every int is a key,
so the map is total. A lookup `m[k]` still needs `k in m` to be known. Placeholders:
`P(x) = x % 3 == 0`, `v(x) = x / 3`, ensures `forall x :: x in R3_Third() <==> x % 3 == 0` and
`forall x :: x in R3_Third() ==> 3 * R3_Third()[x] == x`.

| Experiment | Verifier |
|---|---|
| probe `assert 6 in (imap x: int \| x % 3 == 0 :: x / 3);` | ✓ known |
| probe `assert (imap x: int \| x % 3 == 0 :: x / 3)[6] == 2;` | ✓ known |
| probe `assert (imap x: int \| x % 3 == 0 :: x / 3)[7] == 2;` | ✗ unknown |
| probe `assert 7 in (imap x: int :: x / 3);` | ✓ known |
| off R3 `\| x % 3 == 0` | ✗ postcondition `ensures forall x :: x in R3_Third() <==> x % 3 == 0` |

The third probe fails with "element might not be in domain": `7` is not a key. The fourth shows that
a comprehension without a range is total. Without the step the body is exactly that total map, so
the key `ensures` fails.

### Updating one key

**R4 · `m[k := v]`** changes the **context**: it is a new imap in which `k` is a key mapped to `v`,
and every other key of `m` keeps its value. It adds `k` to the keys and nothing else, so a key
`j != k` is in `m[k := v]` only if it was in `m`. Placeholders: `m: imap<int, int>`, `k = 3`,
`v = 0`.

| Experiment | Verifier |
|---|---|
| off R4 `requires 5 in m` | ✗ postcondition `ensures 5 in m[3 := 0]` |
| probe `assert m[3 := 0][5] == m[5];` | ✓ known |
| probe `assert 4 in m[3 := 0];` | ✗ unknown |

The first `ensures` (key `3`, value `0`) holds for every `m`; key `5` survives the update only if
it was there. Nothing says `4 in m`, so the last probe fails.

### Worked combinations

**W2 · R3 + R4:** a total imap built by a comprehension with no range (R3), then updated at one
key (R4). The update changes key `1` only; key `2` still holds `3 * 2`.

| Experiment | Verifier |
|---|---|
| probe `assert (imap x: int :: 3 * x)[1 := 0][2] == 6;` | ✓ known |
| off W2 `[1 := 0]` | ✗ postcondition `ensures W2_TripleExcept1()[1] == 0 && W2_TripleExcept1()[2] == 6` |

`SquareUpdate` in the exercise reads a total map after an update in the same way.

## Traps

- **`set` is not `iset`.** `set x: int | x % 2 == 0` is the wrong type here ("Function body type
  mismatch (expected `iset<int>`, got `set<int>`)"); the same for `map` and `imap`. A `set`
  comprehension must also be finite, so it could not hold every even int anyway.
- **Triggers.** A comprehension over all ints needs a term the verifier can match on. `iset x: int
  | true` and `imap x: int | true :: x` (also `:: x + 1`, `:: -x`) give "Could not find a trigger
  for this quantifier", a warning that fails the check. `x % 2 == 0`, `x * x`, `3 * x`, `x / 3`
  are fine. To say "every int is a member or key", write `forall x :: x in m` in a lemma, as
  `SquareTotal` does, rather than a range `true` in an iset.
- **The range of an imap is its key set.** A range such as `x >= 0` leaves out the negative keys:
  `SquareTotal` fails, while `SquareUpdate` (keys `3` and `4`) still verifies. Use `true`, or no
  range at all.
- **Look up only keys you know are there.** `m[k]` needs `k in m`; otherwise "element might not be
  in domain". For a total comprehension the verifier knows it for every `k`.
- **`%` is never negative.** `-3 % 2 == 1` and `-1 % 3 == 2`, so `x % 2 == 0` and `x % 2 == 1`
  split all ints, negatives included.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the (possibly infinite) set of ints with property `P` | `iset x: int \| P(x)` | R1 |
| its type | `iset<int>`; ghost only | R1 |
| union, intersection, difference, empty | `A + B`, `A * B`, `A - B`, `iset{}` | R2 |
| two isets are equal | `A == B` (same members; the verifier checks member by member) | R2 |
| "every int is in `S`" | `forall x :: x in S` | W1 |
| a map with keys `P(x)` and values `v(x)` | `imap x: int \| P(x) :: v(x)` | R3 |
| a total map (every int a key) | `imap x: int :: v(x)` or `imap x: int \| true :: v(x)` | R3 |
| change one key | `m[k := v]`: `k` maps to `v`, other keys unchanged | R4 |
| look up a key | `m[k]`, with `k in m` known | R3 |
| a comprehension Dafny accepts over all ints | a range or value with `%`, `*`, `/` or a call | R1, R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

# E114 · Bloom filter insert: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and lemmas with `requires`/`ensures`, `assert`, sequences
(`|s|`, `s[i]`), `const`, and `%`. **New here:** the sequence update `s[i := v]` and chains of
updates, why a position computed by `% m` needs no bounds check, and a function `ensures` that
names its result and fixes every element with a per-position `<==>`. These are the topic's
conventions for a Bloom filter as a value: a `seq<bool>` of `M` bits, hash positions from a
`% M` function, and an exact description of which bits are true.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E114` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the result does not have the bits the `ensures` describes: a missing update, or a write of the wrong value | one update `[p := true]` per position that must become true |
| index out of range | an update `s[i := v]`, or an `r[j]` inside an `ensures`, where `i < \|s\|` (or `j < \|r\|`) is not known | a `requires` on the length, a `% m` position, or the length `ensures` first |
| function precondition could not be proved (+ related location: `requires i < K`) | `H(i, key)` is applied at an `i` that is not a valid hash index | use `H(0, key)`, `H(1, key)`, `H(2, key)`: the K hashes are numbered from 0 |

---

## Part 1 · `Insert`

Statement: a Bloom filter stores a set of keys approximately, as `M = 16` bits. Inserting `key`
sets the bit at each of its `K = 3` hash positions `H(0, key)`, `H(1, key)`, `H(2, key)`, where
`H(i, key) = (key * (2i + 1) + 5i) % 16`. `Insert(bits, key)` returns the new bits `r`: the same
length, and `r[j]` is true exactly when `bits[j]` was true or `j` is one of the three hash
positions. So no bit is cleared (old keys stay "maybe present") and no other bit is set (the
all-true filter, which answers "maybe" to everything, is ruled out).

### Setting one position

**R1 · `s[i := v]`** is a new sequence: `s` with position `i` replaced by `v`. It changes the
**goal list**: `0 <= i < |s|` must be known. Afterwards it changes the **context** with no step:
the same length, `v` at `i`, and every other position unchanged. Updating a position that already
holds `v` gives `s` back. Placeholders: `s: seq<bool>`, `i: nat`, `t := s[i := true]`.

| Experiment | Verifier |
|---|---|
| off R1 `requires i < \|s\|` | ✗ index `var t := s[i := true];` |
| probe `assert \|t\| == \|s\|;` | ✓ known |
| probe `assert t[i];` | ✓ known |
| probe `assert forall j :: 0 <= j < \|s\| && j != i ==> t[j] == s[j];` | ✓ known |
| probe `assert s[i] ==> t == s;` | ✓ known |
| probe `assert t == s;` | ✗ unknown |

The last two probes: setting a bit that is already set changes nothing, which is why inserting a
key twice leaves a Bloom filter unchanged.

### Hash positions are in range

**R2 · `x % m` with a literal `m > 0`** changes the **context**: Dafny's `%` is Euclidean, so the
result lies in `0 .. m - 1` even for a negative `x` (`-5 % 8 == 3`), with no step. A function whose
body ends in `% 8` is seen through (it is not `opaque`), so its result is a valid index into any
sequence of length 8. The step is that length; a position not reduced `% 8` is out of range.
Placeholders: `Slot(i, x) = (x + 3 * i) % 8`, `s: seq<bool>` with `|s| == 8`.

| Experiment | Verifier |
|---|---|
| off R2 `requires \|s\| == 8` | ✗ index `var t := s[Slot(1, x) := true];` |
| probe `assert 0 <= Slot(1, x) < 8;` | ✓ known |
| probe `assert (-5) % 8 == 3;` | ✓ known |
| probe `var bad := s[x + 3 := true];` | ✗ index `var bad := s[x + 3 := true];` |

### Several positions

**R3 · `s[i := v][j := w]` (chained updates)** changes the **context**: the updates apply left to
right. Position `j` holds `w`; position `i` still holds `v` only when `i != j`, because a later write
to the same position wins. Every other position keeps its value. When every write is the same
value (`true` in a filter), a collision `i == j` loses nothing, and the order of the updates does
not matter. Placeholders: `s: seq<int>`, `i j: nat` both `< |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `requires i != j` | ✗ postcondition `ensures s[i := 1][j := 2][i] == 1` |
| probe `assert s[i := 1][j := 2][j] == 2;` | ✓ known |
| probe `assert s[i := 1][i := 2][i] == 2;` | ✓ known |

### Describing every bit

**R4 · a named result `function F(..): (r: T)` with several `ensures`** changes the **goal list**.
Each clause is checked for well-formedness assuming only the clauses above it, so a clause that
reads `r[j]` needs `|r|` first. The per-position `forall j :: 0 <= j < |s| ==> (r[j] <==> …)` then
fixes every element of `r`: `<==>` says both which positions are true and that no other one is.
`==>` alone would allow extra true bits. Placeholders: `s: seq<bool>`, `i: nat` with `i < |s|`,
the rule "clear position `i`".

| Experiment | Verifier |
|---|---|
| off R4 `ensures \|r\| == \|s\|` | ✗ index `ensures forall j :: 0 <= j < \|s\| ==> (r[j] <==> s[j] && j != i)` |

In the exercise the length `ensures |r| == M` comes first for this reason. An update keeps the
length, so that clause needs nothing from you.

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** take both slots of item `x` in an 8-slot map. Each slot is one update
(R1), the slots are in range by `% 8` (R2), the two updates are chained (R3), and the `ensures`
gives the length and then every position with `<==>` (R4). The second update sits on its own line,
so you can toggle it. Placeholders: `Slot`, `s: seq<bool>` with `|s| == 8`, `x: int`.

| Experiment | Verifier |
|---|---|
| off W1 `[Slot(1, x) := true]` | ✗ postcondition `ensures forall j :: 0 <= j < 8 ==> (r[j] <==> s[j] \|\| j == Slot(0, x) \|\| j == Slot(1, x))` |

The exercise is the same shape with three hash positions instead of two slots.

## Traps

- **The hashes are numbered from 0.** `H` has `requires i < K`, so `H(3, key)` gives "function
  precondition could not be proved" with `requires i < K` as related location.
- **Write `true`, not "flip".** An update `[p := !bits[p]]` or `[p := false]` clears a bit that an
  earlier key set, and the postcondition fails. A Bloom filter never clears bits on insert, which
  is why it has no false negatives.
- **Every hash position needs its own update.** Leaving one out fails the postcondition; the
  related location is the second `ensures`.
- **All true is not an insert.** `seq(M, _ => true)` keeps every old bit and sets every hashed one,
  but sets others too. The `<==>` rules it out.
- **A comprehension also verifies.** `seq(M, j requires 0 <= j < M => bits[j] || …)` restates the
  `ensures` and passes, but it rebuilds all 16 bits. Without the `requires 0 <= j < M` in the
  lambda it gives "index out of range" at `bits[j]`. The chained updates are what an insert does:
  touch only K bits.
- **Collisions are harmless.** If two hashes of a key gave the same position, the second update
  would write `true` over `true` (R3). The proof does not need the positions to differ.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| set one position of a sequence | `s[i := true]` (needs `i < \|s\|`) | R1 |
| what an update keeps | same length, `v` at `i`, every other position unchanged: known with no step | R1 |
| a position that is surely in range | `e % m` with `m == \|s\|` a literal: `0 <= e % m < m` known, even for `e < 0` | R2 |
| set several positions | `s[p := true][q := true][u := true]`, applied left to right | R3 |
| two writes to one position | the later one wins: `s[i := 1][i := 2][i] == 2` | R3 |
| name a function's result | `function F(s: seq<bool>): (r: seq<bool>) ensures …r…` | R4 |
| `ensures` that index the result | the length clause first: `ensures \|r\| == \|s\|` | R4 |
| "exactly these bits are true" | `ensures forall j :: 0 <= j < \|s\| ==> (r[j] <==> s[j] \|\| j == p \|\| …)` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

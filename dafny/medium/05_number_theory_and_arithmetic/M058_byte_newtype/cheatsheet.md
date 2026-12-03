# M058 · Byte newtype: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and functions, `requires`/`ensures`, `if` statements and
if-then-else expressions, `for` loops with invariants, sequences. **New here:** a `newtype` with a
range constraint, conversions `as int` and `as T`, the range check on newtype arithmetic (no
wrap-around), deciding in int before building a newtype value, and a loop invariant over a ghost
function of the scanned prefix `s[..i]`, with the slice asserts that unfold it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M058` checks that. A probe that is a broken
alternative on purpose (a value that may leave the range) is listed as `✗ unknown`; the entry's text
says which error it gives.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| result of operation might violate newtype constraint for 'u8' | a newtype value is built (by `+`, `-`, `*`, `/` on newtype values, or by `e as u8`) and the verifier cannot show it satisfies the constraint `0 <= x < 256` | compute in int and narrow only the final result (R3), or put the operation in a branch whose test makes it safe (R2) |
| RHS (of type u8) not assignable to LHS (of type int) | a type error, before any verification: a newtype value used where an int is expected | convert: `a as int` (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a stronger invariant, or a body that keeps it |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized | a newtype out-parameter was never assigned on some path | assign it (`t := 0;`) before the loop |
| a call to a ghost function is allowed only in specification contexts | running code calls a `ghost function` such as `Sum` | compute the value with a loop; keep the ghost function in invariants and asserts (W1) |

---

## Part 1 · `SatAdd`

Statement: the sum of two bytes, saturated: 255 when the true sum exceeds 255.

### The newtype

**R1 · `newtype Pct = x: int | 0 <= x <= 100`** changes the **context**: for every value `p` of type
`Pct` the verifier knows the constraint, `0 <= p as int <= 100`, wherever `p` appears; for a plain
`int` it knows nothing. Literals such as `100` can be `Pct` values, and `Pct` values compare with `<`
and `<=` directly. But a `Pct` is not an `int`: to use one as an int, write `p as int`. The
exercise's `u8` is the same construct with the range `0 .. 255`. Placeholders: `p: Pct`, `x: int`,
and a result `n: int` that must lie in `0 .. 100`. The method first sets `n := x`; the step
overwrites it with `p as int`.

| Experiment | Verifier |
|---|---|
| probe `assert x <= 100;` | ✗ unknown |
| probe `assert p <= 100;` | ✓ known |
| probe `var k: int := p;` | ✗ unknown |
| off R1 `n := p as int;` | ✗ postcondition `ensures 0 <= n <= 100` |

The first two probes ask the same question of an `int` and of a `Pct`: only the `Pct` comes with its
range. Without the step, `n` is the `int` `x`, and the bound fails. The third probe is a type error
("RHS (of type Pct) not assignable to LHS (of type int)"): a newtype does not mix with `int` without
`as int`.

### Arithmetic in the newtype

**R2 · `p + q` on newtype values** changes the **goal list**: the result must satisfy the constraint
again (there is no wrap-around), reported as "result of operation might violate newtype
constraint". Inside a branch the verifier knows the branch condition, so a test written in int
(`p as int * 2 <= 100`) can supply that goal. The test itself must not build an out-of-range newtype
value: `p + p <= 100` computes `p + p` as a `Pct` first and already fails. A comparison of two
newtype values (`a < b`) computes nothing and is always fine. Placeholders: `p: Pct`, the rule
"double p if the double is still a percentage, else keep p".

| Experiment | Verifier |
|---|---|
| probe `var bad := p + p;` | ✗ unknown |
| probe `var fits := p + p <= 100;` | ✗ unknown |
| probe `assert p as int + p as int <= 100;` | ✓ known |
| off R2 `r := p + p;` | ✗ postcondition `ensures r as int == if p as int * 2 <= 100 then p as int * 2 else p as int` |

The first two probes are outside the branch and give "result of operation might violate newtype
constraint for 'Pct'" at the `+`. The third is inside the branch: there the test is known, so the
same `p + p` is safe.

## Part 2 · `SatSub`

Statement: the difference of two bytes, saturated: 0 when `b` exceeds `a`. It uses R1 (compare
`a < b` directly) and R2 (the branch where `b <= a` is known makes `a - b` safe). No new entry.

## Part 3 · `Avg`

Statement: the average of two bytes, rounded down, for every pair (also when `a + b > 255`).

**R3 · widen, compute, narrow.** `p as int` (widening) always succeeds. `e as Pct` (narrowing) changes
the **goal list**: it adds the goal "`e` satisfies `Pct`'s constraint", the same "result of operation
might violate newtype constraint" as R2. So compute an intermediate value that may leave the range
(here `p * q`, up to 10000) in int, and narrow only the final result. Placeholders: `p q: Pct`, the
rule "p percent of q" (`p * q / 100`).

| Experiment | Verifier |
|---|---|
| probe `var bad := p * q / 100;` | ✗ unknown |
| probe `var early := (p as int * q as int) as Pct;` | ✗ unknown |
| off R3 `r := (p as int * q as int / 100) as Pct;` | ✗ postcondition `ensures r as int == p as int * q as int / 100` |

Both probes give "result of operation might violate newtype constraint for 'Pct'": the first at
the `*` (the product is computed as a `Pct`), the second at the `as Pct` (narrowed before
dividing).

## Part 4 · `SumSat`

Statement: return the sum of the bytes of `s`, saturated at 255. `Sum(s)` is the true sum, as an
`int`; it splits off the **last** element of `s`. It is a `ghost function`, so `t` cannot simply be
computed from the postcondition: a loop has to build it.

### Unfolding a function of a prefix

**R4 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. The guide's `High(s)` counts
the entries `>= 50` and, like `Sum`, splits off the last entry. So `High(s[..k + 1])` unfolds to
`High(s[..k + 1][..k])` plus one more if `s[k] >= 50`. To connect that to `High(s[..k])`, the
verifier needs "`s[..k + 1]` without its last entry is `s[..k]`". It does not see that by itself:
the assert makes it compare the two sequences entry by entry (extensionality). Placeholders:
`s: seq<Pct>`, an index `k < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert High(s[..k + 1]) == High(s[..k + 1][..k]) + (if s[k] >= 50 then 1 else 0);` | ✓ known |
| off R4 `assert s[..k + 1][..k] == s[..k];` | ✗ postcondition `ensures High(s[..k + 1]) == High(s[..k]) + (if s[k] >= 50 then 1 else 0)` |

The probe shows that the one-level unfolding is known; only the link from `s[..k + 1][..k]` to
`s[..k]` is missing.

### Worked combination

**W1 · R1 + R2 + R4 + a loop:** `High(s)` capped at 100, as a `Pct` (a count above 100 is not a
`Pct`). Start at `c := 0` (R1). Invariant: `c` is the capped count of the entries scanned so far,
which is the postcondition with `s` replaced by the prefix `s[..i]`. Body: unfold `High` one entry
(R4), then count `s[i]` only while `c < 100`, which also makes `c + 1` safe (R2). Once the true count
passes 100, `c` stays 100. After the loop the invariant speaks of `s[..|s|]`, and `assert s[..|s|]
== s;` turns it into a fact about `s`. The loop rules are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md) (*Loops*).

| Experiment | Verifier |
|---|---|
| probe `c := (if High(s) > 100 then 100 else High(s)) as Pct;` | ✗ unknown |
| off W1 `invariant c as int == if High(s[..i]) > 100 then 100 else High(s[..i])` | ✗ postcondition `ensures c as int == if High(s) > 100 then 100 else High(s)` |
| off W1 `assert s[..i + 1][..i] == s[..i];` | ✗ invariant maintained `invariant c as int == if High(s[..i]) > 100 then 100 else High(s[..i])` |
| probe `assert c as int == if High(s[..\|s\|]) > 100 then 100 else High(s[..\|s\|]);` | ✓ known |
| probe `assert High(s[..\|s\|]) == High(s);` | ✗ unknown |
| off W1 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures c as int == if High(s) > 100 then 100 else High(s)` |

The first probe copies the postcondition into running code and is rejected before verification: "a
call to a ghost function is allowed only in specification contexts". The last two probes, after the
loop, show the gap the final assert closes: the invariant at `i = |s|` is known, but only about
`s[..|s|]`, and the verifier does not equate `High(s[..|s|])` with `High(s)` by itself.

The exercise runs the same loop on bytes: `t` grows through `SatAdd`, which does the capping, and
`Sum` takes the place of `High`. Once the true sum passes 255, `t` stays 255, because the elements
are never negative.

## Traps

- **Decide in int.** A test such as `a + b > 255` computes `a + b` as a `u8` first, so it fails with
  "might violate newtype constraint" before the comparison happens (R2). Write the test on
  `a as int + b as int`.
- **Narrow last.** `(a + b) / 2` overflows the newtype at the `+`, and `(a as int + b as int) as u8 / 2`
  at the `as u8`. Halve in int, then narrow (R3).
- **A newtype is not an int.** `var k: int := a;` is a type error; write `a as int`. Comparisons
  between two `u8` values need no conversion.
- **No wrap-around.** Newtype arithmetic never wraps modulo 256: a result that may leave the range is
  a verification error, not a smaller number.
- **A ghost function is not running code.** `Sum` may appear in invariants and asserts, but
  `t := (if Sum(s) > 255 then 255 else Sum(s)) as u8;` is rejected: build `t` with the loop (W1).
- **Two slice asserts.** `Sum(s[..i + 1])` unfolds to `Sum(s[..i + 1][..i])`, not `Sum(s[..i])`,
  and the invariant after the loop speaks of `s[..|s|]`, not `s`. Each needs its own assert (R4, W1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new numeric type with a range | `newtype u8 = x: int \| 0 <= x < 256` | R1 |
| use a newtype value as an int | `a as int` | R1 |
| compare two newtype values | `a < b`, `a <= b` (no conversion) | R1 |
| a newtype value from an int | `e as u8`, with `e` provably in range | R3 |
| an intermediate value outside the range | compute it in int, narrow the final result | R3 |
| newtype arithmetic that may overflow | a branch whose int test makes it safe, as in `if p as int * 2 <= 100 { r := p + p; }` | R2 |
| unfold a function of a prefix one element | `assert s[..i + 1][..i] == s[..i];` in the loop body | R4 |
| "t is the capped value of the scanned prefix" | an invariant on `F(s[..i])`: the postcondition with `s` replaced by `s[..i]` | W1 |
| the invariant at `i = \|s\|` as a fact about `s` | `assert s[..\|s\|] == s;` after the loop | W1 |
| a function only for specs and proofs | `ghost function F(s: seq<T>): int`; not callable from running code | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

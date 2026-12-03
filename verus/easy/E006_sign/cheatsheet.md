# E006 · Sign: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u8`/`u32`/`i64`, `assert`,
`if`/`else`. **New here:** `match` on an integer with literal, guarded and wildcard arms, and what
each arm knows; implication `P ==> Q` in `ensures`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E006` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `x > 0 ==> r == 1`) | some arm returns a value that breaks that clause, or a case falls into the wrong arm | check which arm the case reaches: an earlier arm may catch it, or a missing arm lets it fall through to the wildcard (R1) |
| possible arithmetic underflow/overflow (in an arm) | the arm's context does not bound the operands enough | an earlier arm or a guard that rules out the bad values (R1) |
| assertion failed (after a call) | the caller does not know that fact from the callee's `ensures` | for an implication `P ==> Q`, show `P` first, e.g. inside `if P { … }` (R2) |
| Not supported: match where the last arm has a match guard | the last arm of a match must catch everything | make the last arm `_` or a plain binding, with no `if` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

For a failed implication `P ==> Q` the tree marks only `Q` with `✘`: the verifier did assume `P`.
In the trees Verus writes a parameter `x` as `old(x)` (its value at the start of the function) and
the literal `-1` as `0 - 1`: without the guarded arm, `sign` shows `old(x) > 0 ==>` with `r == 1 ✘`
below it, and the stub `0` shows `r == 0 - 1 ✘`.

---

## Part 1 · `sign`

Statement: for `x: i64`, return `r: i8` with `r == 1` when `x > 0`, `r == 0` when `x == 0` and
`r == -1` when `x < 0`, computed with a `match`.

### Arms and what each one knows

**R1 · `match x { 10 => …, y if y < 10 => …, _ => … }`** changes the **context** of each arm. Arms
are tried top to bottom. Inside an arm the verifier knows that its pattern (and its guard) matched,
and that every **earlier** arm did not. A literal arm `10` knows `x == 10`; a guarded arm
`y if y < 10` binds `y` to `x` and knows `x < 10`; the wildcard arm `_` knows the negation of
everything above it, here `x != 10` and `!(x < 10)`, so `x > 10`. Removing an arm moves its cases
into a later arm, whose context is then weaker. Placeholders: `x: u8`, the distance
`r == |x - 10|`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == 10);` | ✓ known |
| off R1 `y if y < 10 => 10 - y,` | ✗ overflow `x - 10` · ✘ `0 <= x - 10` |
| probe `assert(x > 10);` | ✓ known |

Without the guarded arm the values below 10 fall into the wildcard arm, which then knows only
`x != 10`, so `x - 10` may go below zero.

### Implications in `ensures`

**R2 · `ensures P ==> Q`** changes the **context** of every caller: after the call it knows
`P ==> Q`, so it gets `Q` exactly where it can show `P` (for a literal argument, `P` is evaluated;
otherwise test it with `if`). Inside the function, a clause `P ==> Q` is a goal only where `P`
holds; elsewhere it is true by itself. `==>` is spec code only (`ensures`, `assert`), and it binds
looser than `&&` and `||`: `A && B ==> C` is `(A && B) ==> C`. Placeholders: `r2_half_if_even(x)`
with `x % 2 == 0 ==> r == x / 2` and `x % 2 == 1 ==> r == x`; the caller's `n: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(x % 2 == 1);` | ✓ known |
| off R2 `x % 2 == 0 ==> r == x / 2,` | ✗ assertion `assert(a == 4);` |
| probe `assert(b == n / 2);` | ✗ unknown |
| probe `assert(b * 2 == n);` | ✓ known |
| probe `assert(n % 2 == 0 && n > 0 ==> n >= 2);` | ✓ known |

The first probe is on the callee side: the `_` arm knows `x % 2 == 1`, so there the clause
`x % 2 == 0 ==> r == x / 2` has a false left side and holds by itself; only `x % 2 == 1 ==> r == x`
is a real goal. On the caller side, `assert(b == n / 2)` fails because the caller does not know
`n` is even; inside `if n % 2 == 0`, `assert(b * 2 == n)` verifies. The last probe verifies only
because it reads as `(n % 2 == 0 && n > 0) ==> n >= 2`.

## Traps

- **The last arm cannot have a guard.** `match x { 0 => …, y if y > 0 => …, y if y < 0 => … }` is
  rejected with "Not supported: match where the last arm has a match guard". End with `_ => …`; it
  knows that the earlier arms failed (R1).
- **Arm order matters.** An arm catches every case that reaches it; a wildcard placed early makes
  the arms after it unreachable, and their cases get the wildcard's value.
- **`==>` exists only in spec code.** In an `if` condition it gives "condition must have mode
  exec"; write `!P || Q` there, or nest the `if`.
- **`-1` needs no suffix** where the type is known (the return type `i8`); `-1i8` spells the type
  out. A negative literal for an unsigned type does not compile.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| three cases on one integer | `match x { 0 => a, y if y > 0 => b, _ => c }` | R1 |
| what an arm knows | its own pattern and guard, and the negation of every earlier arm | R1 |
| the catch-all last arm | `_ => …` (no guard on the last arm) | R1 |
| a result that depends on a case | `ensures P ==> Q,` one clause per case | R2 |
| use `P ==> Q` from a callee | show `P` first: `if P { … }` or a literal argument | R2 |
| implication next to `&&` | `A && B ==> C` means `(A && B) ==> C` | R2 |
| a typed negative literal | `-1i8` (or `-1` where the type is known) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

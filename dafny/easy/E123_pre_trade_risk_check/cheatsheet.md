# E123 · Pre-trade risk check: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or predicate **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E004: predicates, test lemmas with empty bodies, the remainder operator `%`, and one
rule per line with a leading `&&`. Dafny basics: datatypes, functions with `requires`/`ensures`.
**New here:** datatype values as test inputs, named constants, chained comparisons
`lo <= x <= hi`, a let `var x := e;` inside an expression, an if-then-else expression, and
boundary tests that pin a range rule down.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E123` checks that. A probe inside a
predicate body (R4) is an extra rule, not an `assert`: its row lists the test it breaks.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | for a test lemma, the predicate gives the wrong answer on the order in that `ensures`; for `PartialFillSafe`, the limit rule does not check the full fill; for `RejectedIff`, some rule is wrong on some order | find the rule that decides that order and fix its bound or its sign |
| related location: this proposition could not be proved (pointing into a predicate body) | the rule that made the predicate false on an order the test accepts; a predicate that is wrongly true shows up only as the failing `ensures`, with no location in the body | that rule is the one to fix |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| the two branches of an if-then-else expression must have the same type (got int and bool) | rejected before verification: an `if` inside a chain swallowed the rest of the line, so its `else` branch became `e2 <= hi` | put the `if … then … else …` in parentheses, or name it first with a let (R3) |
| unresolved identifier: post | a rule uses a name that no `var … ;` before it introduces | write the let first, at the top of the body (R3) |

Dafny reports only the first wrong `ensures` of a test lemma. After you fix it, the next one may
appear: that is why each rule has its own test lemma.

---

## Part 1 · `Accept`

Statement: an order `Order(side, px, qty)` asks to `Buy` or `Sell` `qty` lots at limit price `px`.
`ref` is the reference price (the last trade) and `pos` the account's position now, in lots: long if
`> 0`, short if `< 0`. `Accept(o, ref, pos)` holds iff four rules hold:

| Rule | Condition | Rejects |
|---|---|---|
| size | `0 < qty <= MAXQTY` (`MAXQTY = 100`) | an empty order, and a "fat finger" order far too large |
| grid | `px` is a multiple of `TICK = 5` | a price between two ticks |
| collar | `ref - COLLAR <= px <= ref + COLLAR` (`COLLAR = 50`) | a price far from the market |
| limit | after a **full** fill, `pos + qty` (Buy) or `pos - qty` (Sell) is in `-LIMIT .. LIMIT` (`LIMIT = 200`) | an order that could take the position past its limit |

Prices are `int` on an integer scale (no reals; a price may be negative), sizes are `nat` lots.
`SizeRule`, `GridRule`, `CollarRule` and `LimitRule` test one rule each, at and just past its
boundaries. `PartialFillSafe` says that an accepted order, filled only partly (`f <= qty` lots), also
keeps the position in range: checking the worst case, the full fill, is enough. `RejectedIff` covers
every order: it is rejected exactly when it breaks a rule, each rule written as the ways to break
it. All six have frozen empty bodies.

### Datatype values

**R1 · `datatype Dir = Up | Down`, `datatype Move = Move(dir: Dir, floors: nat)`** change the
**context**. Every value is built by exactly one constructor, so ruling one out decides it: from
`m.dir != Up` the verifier knows `m.dir == Down`. `m.dir == Up` and `m.dir.Up?` are the same test. A
constructor applied to literals, `Move(Up, 3)`, is a value whose fields are known, which is what a
test lemma's `ensures` is made of. A `nat` field is `>= 0` and nothing more. Placeholders: the lift's
`Move`, `requires m.dir != Up`.

| Experiment | Verifier |
|---|---|
| off R1 `requires m.dir != Up` | ✗ postcondition `ensures m.dir == Down` |
| probe `assert m.dir.Down?;` | ✓ known |
| probe `assert Move(Up, 3).floors == 3 && Move(Up, 3) != Move(Down, 3);` | ✓ known |
| probe `assert m.floors > 0;` | ✗ unknown |

### Constants and ranges

**R2 · `const TOP := 20` and `lo <= x <= hi`** change the **context**. A constant's value is known
everywhere it is used, so the verifier compares `x <= TOP` with `x <= 20` freely. A chained
comparison `lo <= x <= hi` means `lo <= x && x <= hi`, and `0 < x <= hi` means `0 < x && x <= hi`:
one range rule, written once. Placeholders: `x: int`, `TOP = 20`.

| Experiment | Verifier |
|---|---|
| off R2 `requires 0 < x <= TOP` | ✗ postcondition `ensures 1 <= x && x <= 20` |
| probe `assert TOP == 20;` | ✓ known |
| probe `assert x <= TOP && 0 < x;` | ✓ known |
| probe `assert x < TOP;` | ✗ unknown |

### Naming a value first

**R3 · `var g := e; body` and `if c then e1 else e2`** change the **context** where they are used.
Inside `body`, `g` is the value of `e`. The if-then-else is `e1` where `c` is known and `e2` where
`!c` is known, so a fact about the direction picks the branch. Naming the value first keeps the
rule after it a plain range. In the guide, `R3_Lands(f, m)` says that the move from floor `f` lands
on a floor `0 .. TOP`. Placeholders: floor `f`, move `m`.

| Experiment | Verifier |
|---|---|
| off R3 `requires m.dir == Down && m.floors <= f` | ✗ postcondition `ensures R3_Lands(f, m)` |
| probe `assert R3_Lands(f, Move(Down, 0));` | ✓ known |
| probe `assert R3_Lands(f, Move(Up, 1));` | ✗ unknown |

The failing probe points into the predicate body as well (`0 <= g <= TOP`): from floor `f = TOP` a
move up lands outside.

### Boundary tests

**R4 · boundary tests** change the **goal list**: each `ensures` of a test lemma is one goal on the
predicate. To pin a range rule down, test the boundary values themselves (accepted) and one step
outside each (rejected). Then `<` written for `<=`, or a missing bound, fails a test. In the guide,
`R4_ShortHop(m)` holds when the move covers 1 to `MAXHOP = 5` floors, one rule per line; the probe
line in its body adds a rule with the wrong bound. Placeholders: `R4_ShortHop`, `R4_tests`.

| Experiment | Verifier |
|---|---|
| off R4 `&& 0 < m.floors` | ✗ postcondition `ensures !R4_ShortHop(Move(Up, 0))` |
| off R4 `&& m.floors <= MAXHOP` | ✗ postcondition `ensures !R4_ShortHop(Move(Down, 6))` |
| probe `&& m.floors < MAXHOP` | ✗ postcondition `ensures R4_ShortHop(Move(Up, 1)) && R4_ShortHop(Move(Down, 5))` |

Each bound is caught by the case just past it; the wrong bound `<` is caught by the case exactly on
it, `Move(Down, 5)`, and the error also points at the rule that made it false.

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** `W1_Safe(f, m)`: the move is short (a chained range, R2) and lands in the
building (a let and an if-then-else, R3). One test lemma per rule (R4). `W1_on_the_way` is about
every move: if the lift starts in the building and the whole move lands in it, every floor passed on
the way (`k <= floors` floors along) is in it too. It verifies with an empty body: from
`W1_Safe(f, m)` the verifier unfolds the body, and a range contains everything between two of its
points.

| Experiment | Verifier |
|---|---|
| off W1 `&& 0 < m.floors <= MAXHOP` | ✗ postcondition `ensures !W1_Safe(0, Move(Up, 0)) && !W1_Safe(0, Move(Up, 6))` |
| off W1 `&& 0 <= g <= TOP` | ✗ postcondition `ensures !W1_Safe(4, Move(Down, 5)) && !W1_Safe(16, Move(Up, 5))` · ✗ postcondition `ensures 0 <= (if m.dir == Up then f + k else f - k) <= TOP` |
| off W1 `requires 0 <= f <= TOP` | ✗ postcondition `ensures 0 <= (if m.dir == Up then f + k else f - k) <= TOP` |
| probe `assert k <= MAXHOP;` | ✓ known |
| probe `assert f + k <= TOP;` | ✗ unknown |

Dropping the landing rule breaks both its test lemma and the on-the-way lemma; dropping the start
`requires` breaks only the latter (start on floor `-1`, move up 2: the start itself is outside). The
probe `f + k <= TOP` fails because the move may go down, where the bound to check is `f - k >= 0`.

The exercise is W1 on orders: the four rules one per line (R4), two of them chained ranges (R2), the
position after a full fill named by a let on the side (R1, R3), and `PartialFillSafe` playing the
part of `W1_on_the_way`, with `requires -LIMIT <= pos <= LIMIT` as the start in the building.

## Traps

- **`if` inside a chain needs parentheses.** `-LIMIT <= if c then a else b <= LIMIT` parses as
  `-LIMIT <= (if c then a else (b <= LIMIT))` and is rejected: "the two branches of an
  if-then-else expression must have the same type (got int and bool)". Write
  `(if c then a else b)`, or name the value first with `var post := …;` (R3).
- **The let comes first.** `var post := …;` must stand before the rules that use it, at the top of
  the body; a rule naming `post` without it is "unresolved identifier: post".
- **A Sell lowers the position.** Using `pos + qty` for both sides fails `LimitRule` at the Sell that
  reduces a long position (180 - 100 = 80 is fine, 180 + 100 is not) and fails `PartialFillSafe`.
- **Check the position after the fill, not before.** A range on `pos` alone fails `LimitRule` (a Buy
  of 51 at position 150 ends at 201) and `PartialFillSafe`.
- **Bounds are inclusive.** `< MAXQTY` rejects the legal 100-lot order; a strict collar rejects a
  price exactly `COLLAR` away. The accepted boundary cases catch both.
- **`%` on a negative price is never negative.** `-15 % 5 == 0` and `-13 % 5 == 2`, so
  `o.px % TICK == 0` is right for negative prices too (E004 R3).
- **Only the first wrong `ensures` of a lemma is reported.** Fix it and re-check; another may appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a value of a datatype | `Move(Up, 3)`, `Order(Buy, 1000, 10)` | R1 |
| test which constructor | `m.dir == Up` or `m.dir.Up?` | R1 |
| a named constant | `const TOP := 20` (its value is known everywhere) | R2 |
| a range rule | `lo <= x <= hi`, `0 < x <= hi` | R2 |
| name a value inside an expression | `var g := e; rule-using-g` | R3 |
| choose a value by a test | `if c then e1 else e2`, in parentheses inside a larger expression | R3 |
| several rules, one per line | `&& rule1` / `&& rule2` / … after the let | R4 |
| pin a range rule down | test the bound itself (accepted) and one past it (rejected) | R4 |
| a fact about every value, from a predicate | `lemma L(…) requires P(…) ensures Q { }` | W1 |
| "m divides x" | `x % m == 0` | E004 R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

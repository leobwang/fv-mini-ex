# E055 · Kleene conjunction: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and methods with `ensures`, a `datatype` with constructors
(`datatype D = A | B | C`), and `match` on one value (`match x case A => … case B => …`).
**New here:** matching on a pair `match (a, b)`, the wildcard pattern `_`, and overlapping cases,
where the first case that fits wins.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E055` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | for the pairs that reach the case it points to, that case's value breaks the `ensures` | the case lies above or below the one that should catch those pairs, or a case is missing and the final `_` caught them |
| missing case in match expression: `_#Make2(U, T)` | no case fits this pair (`_#Make2(x, y)` is Dafny's name for the pair `(x, y)`); reported once per such pair | add the case, or a final `case _` |
| Warning: this branch is redundant | the cases above already cover every pair this case fits, so it can never be taken. Warnings are errors here: the file fails even when everything verifies | delete the case, or move it above the cases that cover it |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `And3`

Statement: `Tri` has three values, `F` (false), `U` (unknown) and `T` (true). `And3(a, b)` is
Kleene's three-valued "and": `F` when either side is `F`, `T` when both are `T`, `U` otherwise.

### Matching on a pair

**R1 · `match (a, b)` with `case (p, q) => e`, wildcard `_`, first match wins.** Matching on the
pair `(a, b)` looks at both values at once; each case gives a pattern for each side. A constructor
(`Zero`) fits only itself, `_` fits any value. Cases may overlap: the verifier tries them from the
top and takes the **first** that fits. So each case changes the **context**: inside it, the verifier
knows that its pattern fits *and that no case above fits*. A final `case _` catches every pair left
over, and in it the verifier knows the negation of every case above. Every pair must reach some
case. Placeholders: `datatype Sign = Neg | Zero | Pos`, `Val(s)` the sign as `-1`, `0` or `1`, and
the sign of a product, `ensures Val(R1_mul(a, b)) == Val(a) * Val(b)`.

| Experiment | Verifier |
|---|---|
| off R1 `case (Zero, _) => Zero` | ✗ postcondition `ensures Val(R1_mul(a, b)) == Val(a) * Val(b)` |
| probe `assert a != Zero;` | ✓ known |
| probe `assert a != Zero && b != Zero;` | ✓ known |
| probe `assert a != b;` | ✓ known |
| probe `assert a == Neg;` | ✗ unknown |

Without the step, `(Zero, Neg)` and `(Zero, Pos)` fit none of the cases above the final `_`, so
they get `Neg` and the error points there (`(Zero, Zero)` still reaches `(_, Zero)`). The first
probe sits in the case `(_, Zero)`: `a != Zero` is known there only because `(Zero, _)` comes
first. The other three sit in the final `_`: it knows neither side is `Zero` and the signs are not
equal (else `(Neg, Neg)` or `(Pos, Pos)` would have fit), but not which side is `Neg`.

### Worked combinations

**W1 · R1 as a statement:** a door that is `Opened`, `Closed` or `Locked`, and the events `Push`,
`Pull`, `Key`. In a method the match is a statement: `match (s, e) { case (p, q) => stmts … }`,
each case a list of statements. Four cases name the pairs that change the door; a final `_` leaves
it as it is. The `ensures` say that a locked door ignores everything but the key, and that the key
changes a door that is not open.

| Experiment | Verifier |
|---|---|
| off W1 `case (Locked, Key) => t := Closed;` | ✗ postcondition `ensures e == Key && s != Opened ==> t != s` |
| probe `assert s != Locked \|\| e != Key;` | ✓ known |
| probe `assert s == Opened;` | ✗ unknown |

Without the step, `(Locked, Key)` falls through to the final `_` and the door stays locked. With
it, the final `_` knows the pair is not `(Locked, Key)`, but many pairs are left (an open door,
or a closed door with `Pull`), so `s == Opened` is unknown.

The exercise is R1 again: two cases with one wildcard each for `F`, one for `(T, T)`, and a final
`_`, which knows that every case above failed.

## Traps

- **The checker cannot force the match.** An `if … then … else` chain such as
  `if a == F || b == F then F else if …` also verifies. The exercise asks for the match because
  topics 03 and 20 use `match (s, e)` on pairs; R1's probes show what each case knows.
- **Order matters when cases overlap.** Each case is taken only if no case above fits. A case that
  is never reachable is a *warning* ("this branch is redundant"), and warnings are errors here: the
  final `_` placed above `(T, T)` gives that warning plus a postcondition error, and `(F, F)` after
  the two `F` cases gives the warning alone.
- **Every pair must reach a case.** Without a final `_` (or cases covering all nine pairs), Dafny
  reports "missing case in match expression" once for each pair left out, written `_#Make2(x, y)`.
- **A wildcard binds nothing.** To use the value in the result, write a name (`case (x, Zero)`)
  instead of `_`; a name fits any value too.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| look at two values at once | `match (a, b)` | R1 |
| one case for one combination | `case (Neg, Neg) => Pos` | R1 |
| any value on one side | `case (Zero, _) => Zero` | R1 |
| everything not matched above | a final `case _ => e` | R1 |
| the same in a method | `match (s, e) { case (p, q) => t := …; case _ => t := s; }` | W1 |
| what a case knows | its pattern fits, and no case above fits | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

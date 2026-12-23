# E019 · Shape area: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma, method or function
**Rn** there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions and methods with `ensures`, `if … else`, and the conditional expression
`if c then e1 else e2` (E001–E003); `requires` (E004); a `lemma` (E005); `assert F;`, a goal at
that point that, once proved, is a known fact for the lines after it. `nat` is the type of
integers `>= 0`. **New here:** a `datatype` with several constructors (the alternatives `A`,
`B(x)`, `C(y, z)` after `=` in a datatype declaration) and named fields (`x`, `y`, `z`),
discriminators `d.A?`, destructors `d.x`, and the `match` expression with patterns that bind the
fields.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E019` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | for the values that reach the case (or branch) it points to, that case's value breaks the `ensures` | fix the value computed in that case |
| missing case in match expression: `Rect(_, _)` | no case of the `match` covers values built by this constructor | add a case for it |
| destructor 'side' can only be applied to datatype values constructed by 'Square' | `s.side` is used where the verifier does not know `s.Square?` | use it under `s.Square? ==>` / `if s.Square?`, or bind the field in a `match` pattern instead |
| Warning: this branch is redundant | the cases above already cover every value this case could match. Warnings are errors here | usually a constructor written without its fields (`case Square =>`), which makes `Square` a plain name that matches everything |
| constructor Rect of arity 2 is applied to 1 argument(s) | a pattern names fewer (or more) fields than the constructor has | one name per field, in declaration order |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Area`

Statement: `Shape` is a square with a side length, or a rectangle with a width and a height.
`Area(s)` is the area: side × side for a square, width × height for a rectangle.

### The datatype and its fields

**R1 · `datatype D = A | B(x: nat) | C(y: nat, z: nat)` and discriminators `d.A?`** change the
**context**. Every value of `D` is built by exactly **one** constructor, so exactly one of `d.A?`,
`d.B?`, `d.C?` is true, and ruling out all but one decides it. Values built by different
constructors are different, and so are values of one constructor with different arguments. The
constructors are the alternatives `A`, `B(x)`, `C(y, z)` after `=`; `x`, `y`, `z` are their fields.
`C(2, 5)` builds a value; a constructor without fields is written without parentheses. Placeholders:
`datatype Ticket = Child | Adult(age: nat) | Group(size: nat, guides: nat)`, a lemma that rules out
`Child` and `Adult`.

| Experiment | Verifier |
|---|---|
| off R1 `requires !t.Adult?` | ✗ postcondition `ensures t.Group?` |
| probe `assert t != Child;` | ✓ known |
| probe `assert Group(2, 5) != Group(5, 2);` | ✓ known |
| probe `assert Adult(30) != Group(1, 30);` | ✓ known |
| probe `assert t.size > 0;` | ✗ unknown |

Without the step, `t` may still be an `Adult`, so `t.Group?` is unknown. The last probe: knowing
the constructor says nothing about the field values (here only `t.size >= 0`, from `nat`).

**R2 · the destructor `d.x`** changes the **goal list**. `t.size` reads the `size` field, and is
allowed only where the verifier knows `t.Group?`: every use adds that goal. Afterwards
`Group(n, g).size == n`. A spec guards a destructor with an implication
(`ensures t.Group? ==> … t.size …`, as both `ensures` of `Area` do); code guards it with a test
(`if t.Group? { … t.size … }`); a function guards it with `requires t.Group?`. Placeholders: a
function `R2_Size` that reads a group's size, and a method `R2_fee` that charges a group
`5 * size + 20 * guides` and an adult `10`.

| Experiment | Verifier |
|---|---|
| probe `function R2_SizeAny(t: Ticket): nat { t.size }` | ✗ "destructor 'size' can only be applied to datatype values constructed by 'Group'" |
| probe `assert t.guides >= 0;` | ✗ "destructor 'guides' can only be applied to datatype values constructed by 'Group'" |
| probe `assert t.Group? ==> t.guides >= 0;` | ✓ known |
| probe `assert t == Group(t.size, t.guides);` | ✓ known |
| off R2 `f := 5 * t.size + 20 * t.guides;` | ✗ postcondition `ensures t.Group? ==> f == 5 * t.size + 20 * t.guides` |

The first probe is `R2_Size` without its `requires t.Group?`: the goal the destructor adds is not
proved, and the error names it. That error is not "assertion might not hold": the goal comes
from the destructor, not from the `assert`. The second and third probes sit in `R2_fee` before
the test, where `t` may be a `Child` or an `Adult`: unguarded, `t.guides` fails the same way;
behind `t.Group? ==>` it is allowed. The fourth sits inside `if t.Group?`: there `t` is the
`Group` built from its own fields. The step is the guarded use itself: inside the test the
destructors are allowed and give the fields' values; without it `f` stays `0` for a group.

### The match expression

**R3 · `match d case A => e1 case B(x) => e2 case C(y, z) => e3`** changes the **context** of
each case. There is one case per constructor, and each pattern gives one new name per field (any
names: they are local to their case). Inside a case the verifier knows that `d` is that
constructor applied to those names: in `case Adult(a)`, `t == Adult(a)`, so `t.Adult?` and
`t.age == a`. That is how a body written with patterns meets an `ensures` written with `?` and
destructors. To probe inside a case, put `assert F;` in front of its expression. Placeholders: a
function `R3_Price`: a child pays `0`, an adult `5` from age 65 and `12` otherwise, a group `8`
per member.

| Experiment | Verifier |
|---|---|
| probe `assert t.Adult? && t.age == a;` | ✓ known |
| off R3 `if a >= 65 then 5 else` | ✗ postcondition `ensures t.Adult? && t.age >= 65 ==> R3_Price(t) == 5` |
| probe `assert t == Group(n, g);` | ✓ known |
| probe `assert g == 0;` | ✗ unknown |

Without the step, every adult pays `12`, and the error points at that case. The case's own name
`a` is the age: the `ensures` speaks of `t.age`, the case of `a`, and the first probe shows the
verifier knows they are equal. The last probe: a bound name is any value of the field's type.

The exercise is R3 with two cases, whose `ensures` are guarded by discriminators (R1) and use
destructors (R2).

## Traps

- **A constructor in a pattern needs its fields.** `case Square => …` does not mean "the Square
  case": `Square` without `(a)` is a new name that matches every shape, so the next case gets
  "this branch is redundant". What else you see depends on the value: `case Square => 0` adds a
  postcondition error on both `ensures`; `case Square => s.side * s.side` adds "destructor 'side'
  can only be applied to datatype values constructed by 'Square'", because `s` is not known to be
  a `Square` there.
- **One name per field, in declaration order.** `case Rect(w) => …` gives "constructor Rect of
  arity 2 is applied to 1 argument(s)". The names are yours: `case Rect(h, w) => w * h` also
  verifies, because the product does not care which is which.
- **Every shape needs a case.** Without one: "missing case in match expression: Rect(_, _)". (A case
  may be left out only when what is known there rules the constructor out, e.g. under
  `requires s.Square?`; `Area` takes any shape.)
- **A destructor needs its discriminator.** `s.side * s.side` as the whole body fails with
  "destructor 'side' can only be applied to datatype values constructed by 'Square'": `s` may be a
  `Rect`.
- **The checker cannot force the `match`.** `if s.Square? then s.side * s.side else s.w * s.h`
  also verifies. The exercise asks for the `match` because later problems match on datatypes with
  many constructors and recursive fields.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a type with several kinds of value | `datatype D = A \| B(x: nat) \| C(y: nat, z: nat)` | R1 |
| build a value | `C(2, 5)`, `A` (no parentheses without fields) | R1 |
| which constructor built `d` | `d.C?` (exactly one of `d.A?`, `d.B?`, `d.C?` holds) | R1 |
| read a field | `d.y`, only where `d.C?` is known | R2 |
| a function that reads a field | `function F(d: D): nat requires d.C? { d.y }` | R2 |
| a spec about one constructor | `ensures d.C? ==> … d.y …` | R2 |
| one case per constructor, fields named | `match d case A => e1 case B(x) => e2 case C(y, z) => e3` | R3 |
| what a case knows | `d` is that constructor applied to the bound names (`d.y == y`) | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

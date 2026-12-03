# E031 · Move money: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions with `ensures`, whose body is one expression (E003), and datatypes with
named fields (E019). **New here:** a one-constructor datatype used as a record, and the update
expression `p.(f := e)`, alone and with several fields.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E031` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing into a function body (+ related location: the `ensures`, at the conjunct that failed) | the record the body returns has a wrong value in the field that `ensures` talks about | check which fields the update replaces, and with what |
| a postcondition could not be proved on this return path, pointing at a method's `{` (+ related location) | at the end of the method, the out-parameter does not satisfy that `ensures` | assign it the record the `ensures` describes |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| (parse) gets expected | `a.(balance += amount)`: an update takes `:=` only | `p.(f := e)`, where `e` may read the old field, as in W1 |
| (parse) rbrace expected | `a.balance := …` in a function body: a field of a datatype value cannot be assigned | build a new record with an update expression |
| (resolution) duplicate update member 'balance' | the same field named twice in one update | name each field once |
| (resolution) incorrect argument type at index 0 for datatype constructor parameter 'owner' | constructor arguments out of order: they go by position, in the order of the declaration | follow the declaration, or use an update expression, which names fields |

---

## Part 1 · `Deposit`

Statement: `Deposit(a, amount)` is the account `a` with `amount` added to its balance; the owner and
the frozen flag stay as they were. It is defined only for an account that is not frozen.

### Records

**R1 · a one-constructor datatype is a record.** `Pixel(e1, e2, e3)` builds one, with the arguments
in the order of the declaration; `p.x` reads a field with no discriminator check (there is only one
constructor, so every `Pixel` has every field). An assignment `q := Pixel(…)` changes the
**context**: afterwards the verifier knows each field of `q`. Two records are equal exactly when all
their fields are equal. Placeholders: `datatype Pixel = Pixel(x: int, y: int, lit: bool)`, `p: Pixel`,
the result `q` starts as `p`.

| Experiment | Verifier |
|---|---|
| probe `assert q.x == p.x + 1;` | ✗ unknown |
| off R1 `q := Pixel(p.x + 1, p.y, p.lit);` | ✗ postcondition `ensures q.x == p.x + 1 && q.y == p.y && q.lit == p.lit` |
| probe `assert q.y == p.y && q.lit == p.lit;` | ✓ known |
| probe `assert q != p;` | ✓ known |

Without the step `q` is `p`, so only the `x` conjunct fails. After it, `q != p` is known because the
two differ in `x`: equality of records is field by field.

### Updating one field

**R2 · `p.(f := e)`** is a copy of `p` with the field `f` replaced by `e`. It is an expression, so it
may be a whole function body. It changes the **context**: the verifier knows `p.(f := e).f == e`
and that every other field equals `p`'s. `p` itself does not change: datatype values are immutable,
so "changing" one means making a new value. It is the same value as rebuilding with the constructor
(R1), without repeating the fields that stay. Placeholders: `p: Pixel`, the body `p.(lit := true)`
over two lines, `ensures R2_Light(p).lit` and `ensures R2_Light(p).x == p.x && R2_Light(p).y == p.y`.

| Experiment | Verifier |
|---|---|
| probe `assert p.(lit := true).y == p.y;` | ✓ known |
| probe `assert p.(lit := true) == Pixel(p.x, p.y, true);` | ✓ known |
| probe `assert p.(lit := true) == p;` | ✗ unknown |
| off R2 `.(lit := true)` | ✗ postcondition `ensures R2_Light(p).lit` |

Without the step the body is `p`, which keeps `x` and `y` but need not be lit. The last probe is
unknown because `p` may be lit already, or not: the update equals `p` only in the first case.

### Worked combinations

**W1 · R1 + R2:** move a pixel `dx` columns right and switch it off with one update that names two
fields, `p.(x := p.x + dx, lit := false)`. Every right-hand side is computed from the **old** `p`, so
`p.x + dx` uses `p`'s column. Two updates in a row give the same record, and so does the
constructor. Placeholders: `p: Pixel`, `dx: int`, the result `q` starts as `p`.

| Experiment | Verifier |
|---|---|
| off W1 `q := p.(x := p.x + dx, lit := false);` | ✗ postcondition `ensures q.x == p.x + dx && q.y == p.y && !q.lit` · ✗ postcondition `ensures q.x == p.x + dx && q.y == p.y && !q.lit` |
| probe `assert q == p.(x := p.x + dx).(lit := false);` | ✓ known |
| probe `assert q == Pixel(p.x + dx, p.y, false);` | ✓ known |

Without the step `q` is `p`: two conjuncts fail (`x`, and `!q.lit`), each reported once, both on the
same `ensures` line.

The exercise needs one field: an update of `balance` (R2) whose new value reads the old record's
field (R1), as `p.x + dx` does in W1.

## Traps

- **An update names fields; a constructor goes by position.** `Account(a.balance + amount, a.owner,
  a.frozen)` is a type error ("incorrect argument type at index 0"). The update cannot mix fields
  up.
- **Fields you do not name stay as they were.** Replacing one more field than asked with a new value
  breaks the `ensures` that says it is unchanged: adding `frozen := true` fails at the frozen
  conjunct, `owner := ""` at the owner conjunct. `frozen := false` happens to verify, because
  `requires !a.frozen` makes it the old value; it is still a field the exercise did not ask to touch.
- **There is no `+=` and no field assignment.** `a.(balance += amount)` is a parse error ("gets
  expected"), and `a.balance := …` is not allowed in a function body: datatype values never change.
- **The `requires` is not used by the body.** `requires !a.frozen` restricts who may call Deposit;
  the body does not need to test `frozen`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a record type | `datatype P = P(x: int, y: int, lit: bool)` (one constructor) | R1 |
| build a record | `P(1, 2, false)` (arguments in declaration order) | R1 |
| read a field | `p.x` (no discriminator needed: one constructor) | R1 |
| a copy with one field replaced | `p.(lit := true)` | R2 |
| a new value computed from the old field | `p.(x := p.x + dx)` (the right side reads the old `p`) | R2, W1 |
| several fields at once | `p.(x := e1, lit := e2)` (each field once) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

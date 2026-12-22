# E136 · Interrupt-disable nesting counter: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and their fields, functions and predicates with
`requires`/`ensures`, lemmas, `nat`; datatype update `d.(f := e)` (E031). **New here:** the
interrupt-disable nesting model of this topic (xv6's `push_off`/`pop_off`), a two-field update
whose flag must describe the **new** count, a function `requires` that makes `n - 1` a `nat`, and
an invariant-preservation postcondition `ensures Ok(i) ==> Ok(F(i))`.

**The model.** Kernel code that must not be interrupted (it holds a spinlock, say) turns interrupts
off on its CPU, and such sections nest: a function that disables interrupts may call another that
does the same. xv6 (a small teaching Unix) keeps a per-CPU counter `noff`: `push_off()` turns
interrupts off and adds one, `pop_off()` subtracts one and turns interrupts back on only when the
counter returns to 0, so the inner `pop_off` does not re-enable interrupts in the middle of the
outer section. `pop_off()` at counter 0 is a kernel bug (xv6 panics). The named subset: xv6-riscv
`push_off`/`pop_off`, with interrupts on outside every critical section (xv6's saved `intena`
flag is always 1 here). The state is `Irq(depth, enabled)`; the invariant `Ok` says interrupts are
on exactly when `depth == 0`. Safety only: each step keeps `Ok`, so `Ok` holds in every state
reached from `Irq(0, true)`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E136` checks that. To try a step of the
exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the depth `ensures`) | the body's `depth` is not one more (or one less) than `i.depth` | the `depth :=` part of the update |
| the same error, related locations the `Ok` `ensures` and the body of `Ok` | for some state where `Ok(i)` holds, your result breaks `enabled <==> depth == 0` | choose `enabled` from the **new** depth (R1) |
| function precondition could not be proved (related location: the function's `requires`) | `F(t)` is applied, in code or in a spec, where its `requires` is not known at `t` | a `requires` on the caller, or an `ensures` that supplies it (R3) |
| value does not satisfy the subset constraints of 'nat' | a value that may be negative (`i.depth - 1` with no `requires`) is stored in a `nat` field | the `requires` that rules it out (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Disable`

Statement: `Disable(i)` is the state after `push_off()`: one more outstanding disable, interrupts
off. The first `ensures` pins the new depth, `i.depth + 1`. The second says that `Disable` keeps
the invariant: if `Ok(i)` then `Ok(Disable(i))`.

### Setting both fields

**R1 · a two-field update `b.(n := e1, full := e2)`** changes the **context**: the result has
`n == e1` and `full == e2`, and **both** `e1` and `e2` are computed from the **old** `b`. A flag that
must describe the new count is therefore written in terms of the old one: after putting one item
in, the count is `b.n + 1` and the flag is `b.n + 1 == 3`. Writing `b.n == 3` tests the count before
the put. Placeholders: the guide's slot buffer `datatype Buf = Buf(n: nat, full: bool)` with room
for 3 items, `n` the items it holds and `full` the flag the producer reads.

| Experiment | Verifier |
|---|---|
| probe `assert b.(n := b.n + 1, full := b.n + 1 == 3).full <==> b.n == 2;` | ✓ known |
| probe `assert b.(n := b.n + 1, full := b.n == 3).full <==> b.n + 1 == 3;` | ✗ unknown |
| probe `assert b.(n := b.n + 1, full := b.n == 3).n == b.n + 1;` | ✓ known |

The second probe is the old-count mistake: its flag is up when the buffer held 3 *before* the put.
In the exercise, `Disable` sets `depth := i.depth + 1` and `enabled` to what `Ok` demands of a depth
of at least 1.

### Keeping the invariant

**R2 · `ensures Tidy(b) ==> Tidy(F(b))`** (an invariant-preservation postcondition) changes the
**goal**: the body is checked assuming `Tidy(b)`, and `Tidy`, a `ghost predicate` that is not
`opaque`, unfolds on both sides, so the verifier compares the result's fields with `Tidy`'s body.
The hypothesis matters: "`Tidy` of every result" (the probe on the `ensures`) is a stronger goal,
false here for `Buf(5, false)`. With the hypothesis and `requires !b.full` the count is below 3
(the probe in the body), so one more item still fits. Placeholders: the guide's invariant
`Tidy(b)` = `b.n <= 3 && (b.full <==> b.n == 3)`, and `R2_Put(b)`, "put one item in".

| Experiment | Verifier |
|---|---|
| off R2 `requires !b.full` | ✗ postcondition `ensures Tidy(b) ==> Tidy(R2_Put(b))` |
| probe `ensures Tidy(R2_Put(b))` | ✗ postcondition `ensures Tidy(R2_Put(b))` |
| probe `assert Tidy(b) ==> b.n < 3;` | ✓ known |

Without the `requires`, a full buffer (`Buf(3, true)`, which is `Tidy`) takes a fourth item. In the
exercise the invariant is `Ok`, and the error for a wrong `enabled` names the `Ok` `ensures` and
the part of `Ok`'s body that fails.

## Part 2 · `Enable`

Statement: `Enable(i)` is the state after `pop_off()`, which is allowed only when a disable is
outstanding (`requires i.depth > 0`). The first `ensures` pins the new depth, `i.depth - 1`; the
second says that `Enable` keeps `Ok`. Interrupts come back on only when the new depth is 0.

### The requires

**R3 · `requires P` on a function** changes the **context** inside it and the **goal list**
outside it. Inside, `P` is known, so with `requires b.n > 0` the value `b.n - 1` is a `nat` and may
be stored in the `nat` field `n`. Outside, every application `F(t)`, in code or in a spec (an
`ensures`, a lemma, a nested call), must prove `P` at `t`. Placeholders: `R3_Drop(b)`, "take one
item out" (only the count), and `R3_DropOne(b)`, a lemma whose `ensures` applies `R3_Drop(b)`.

| Experiment | Verifier |
|---|---|
| probe `assert b.n - 1 >= 0;` | ✓ known |
| off R3 `requires b.n > 0` | ✗ precondition `ensures R3_Drop(b).n == b.n - 1` |
| probe `assert R3_Drop(Buf(0, false)).n == 0;` | ✗ precondition `assert R3_Drop(Buf(0, false)).n == 0;` |

In the exercise, `i.depth - 1` needs no step: the `requires` is known in `Enable`'s body. The frozen
lemma `Nesting` applies `Enable` twice to nested calls; each application needs `depth > 0`, and the
depth `ensures` of `Disable` and `Enable` supply it (an `ensures` is known at every application).
`Enable`'s flag is R1 again, the other way round: the new depth is `i.depth - 1`, and interrupts
are on exactly when that is 0 (R2).

## Traps

- **Interrupts on after every `pop_off`.** `enabled := true` re-enables interrupts in the middle
  of an outer critical section (depth 2 to 1): "a postcondition could not be proved on this return
  path", related locations the `Ok` `ensures` and `Ok`'s body. That is the bug the nesting counter
  exists to prevent.
- **Testing the old depth.** `enabled := i.depth == 0` reads the depth before the `pop_off`: both
  right-hand sides of an update read the old `i` (R1). Same error. The new depth is `i.depth - 1`.
- **Updating only the depth.** `i.(depth := i.depth + 1)` keeps `enabled` as it was, so from
  `Irq(0, true)` interrupts stay on inside the section: the `Ok` `ensures` fails.
- **`i.depth - 1` is fine here.** Without `requires i.depth > 0` it would be "value does not satisfy
  the subset constraints of 'nat'" (R3). The `requires` is frozen; you need no `if`.
- **`Nesting` follows from the `ensures`.** It never shows an error of its own: while `Disable` or
  `Enable` is wrong, the error is on that function, and `Nesting` is checked against the `ensures`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change two fields at once | `i.(depth := e1, enabled := e2)`, both from the old `i` | R1 |
| a flag that describes the new count | write the new count in the old one's terms: `b.n + 1 == 3`, not `b.n == 3` | R1 |
| "F keeps the invariant" | `ensures Inv(x) ==> Inv(F(x))`: the body is checked assuming `Inv(x)` | R2 |
| what an invariant `ensures` compares | the result's fields against the predicate's body (it unfolds) | R2 |
| `n - 1` stored in a `nat` | a `requires n > 0` (known in the body) | R3 |
| apply a function with a `requires` | prove it at the argument: a `requires` on the caller, or an `ensures` that gives it | R3 |
| `push_off` | depth one more, interrupts off | R1 |
| `pop_off` | depth one less, interrupts on exactly when the new depth is 0 | R1, R2, R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
| try a step of the exercise | edit a copy, run `tools/check-file <copy>` | |

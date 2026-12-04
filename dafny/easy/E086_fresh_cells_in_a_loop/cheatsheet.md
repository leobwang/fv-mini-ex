# E086 · Fresh cells in a loop: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
(`|s|`, `s[k]`, `s + [x]`), and classes: a field, a constructor, `new C(args)`, and a method
writing a field of an object it allocated (E065). **New here:** making many objects in a loop:
`fresh` in a loop invariant, object identity (`o != p`) as an invariant, and why the fields of
objects made in earlier passes need an invariant.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E086` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | an invariant that carries the fact through the loop |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a stronger invariant (here: one that another invariant relies on, such as `\|s\| == i` or distinctness) |
| index out of range (on an invariant) | an invariant reads `r[k]` but nothing says `k < \|r\|` | the length invariant `\|r\| == i` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| assignment might update an object not in the enclosing context's modifies clause | the method writes a field of an object that is not in its `modifies` and not known to be fresh | allocate the object in this method and keep "it is fresh" in the invariants, or add `modifies` |

---

## Part 1 · `MakeCells`

Statement: `Cell` is a class with one `int` field `val`; its constructor promises `val == v`.
`MakeCells(n)` returns a sequence `r` of `n` cells. Each `r[i]` is **fresh**: it was allocated
after `MakeCells` started, so it is none of the objects that existed before the call, and the
caller may write it without a `modifies` clause. Each holds `0`. And `r[i] != r[j]` for `i < j`:
`!=` on objects compares **identity** (are they the same object?), not their fields. The frozen
`Client` writes `cs[0].val := 5` and checks that `cs[1]` and `cs[2]` still hold `0`, which is true
only because they are different objects from `cs[0]`.

### Fresh, in a loop

**R1 · `invariant forall k :: 0 <= k < |s| ==> fresh(s[k])`** changes the **goal list**.
`fresh(o)` means "`o` was allocated after **this method** started", not "in this pass of the loop".
So an object made before the loop already satisfies it on entry, and one made in any earlier pass
still does at the end. The loop changes `s`, so at the loop head the verifier forgets every fact
about `s` that no invariant states: "every element is fresh" must be an invariant. After the loop
it gives the postcondition, and that each element differs from every object the method was given.
Placeholders: the guide's class `Box` (one field `w`), a parameter `t: seq<Box>`, a box `a` made
before the loop.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall k :: 0 <= k < \|s\| ==> fresh(s[k])` | ✗ postcondition `ensures forall k :: 0 <= k < \|s\| ==> fresh(s[k])` |
| probe `assert fresh(b);` | ✓ known |
| probe `assert \|t\| > 0 && \|s\| > 0 ==> t[0] != s[0];` | ✓ known |

### New objects are different objects

**R2 · `var b := new C(args);` in a loop, and `invariant forall k, l :: 0 <= k < l < |s| ==> s[k] != s[l]`**
changes the **context** and the **goal list**. `new` gives an object that did not exist before the
statement, so the verifier knows by itself, in every pass, that `b` differs from every object
already stored in `s` (the first probe). "The elements of `s` are pairwise different" is a fact
about all of `s`, which the loop changes, so it must be an invariant. Values do not help: every
box holds `1`, and still no two are the same object. Placeholders: boxes made with `new Box(1)`,
put at the front of `s`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k, l :: 0 <= k < l < \|s\| ==> s[k] != s[l]` | ✗ postcondition `ensures forall k, l :: 0 <= k < l < \|s\| ==> s[k] != s[l]` |
| probe `assert forall k :: 0 <= k < \|s\| ==> b != s[k];` | ✓ known |
| probe `assert \|s\| >= 2 ==> s[0] != s[1];` | ✓ known |

### Fields of the objects made so far

**R3 · `invariant forall k :: 0 <= k < |s| ==> s[k].w == 1`** changes the **goal list**. A method
may write every object it allocated, so a loop whose body allocates or writes objects may, as far
as the verifier knows at the loop head, have changed the fields of every object allocated in this
method: those made in earlier passes, and also `a`, made before the loop with `w == 5` (the probe).
Their field values must be restated by an invariant. Placeholders: boxes made with `new Box(1)`,
and a box `a` made before the loop.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall k :: 0 <= k < \|s\| ==> s[k].w == 1` | ✗ postcondition `ensures forall k :: 0 <= k < \|s\| ==> s[k].w == 1` |
| probe `assert a.w == 5;` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3:** make `n` boxes in one loop, then number them in a second loop, box `k`
getting `w == k`. The second loop writes `s[i]` with no `modifies` clause because `s[i]` is fresh
(R1; delete the first loop's `fresh` invariant and the write is rejected with "assignment might
update an object not in the enclosing context's modifies clause"). Writing `s[i]` keeps the numbers
already written only because `s[i]` is a different object from each `s[k]`, `k < i` (R2): if it
were the same box, its `w` would now be `i`. The second loop's invariant is R3's.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k, l :: 0 <= k < l < i ==> s[k] != s[l]` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> s[k].w == k` |
| off W1 `invariant forall k :: 0 <= k < i ==> s[k].w == k` | ✗ postcondition `ensures forall k :: 0 <= k < n ==> s[k].w == k` |
| probe `assert fresh(s[i]);` | ✓ known |

The exercise is W1's first loop, plus R3's field invariant, and its `Client` is W1's reason for
distinctness: a write to one cell must leave the others alone.

## Traps

- **Equal values are not the same object, and different objects can hold equal values.** Every
  cell holds `0`, so "every cell holds 0" says nothing about which cells are the same object; the
  distinctness invariant is needed on its own (R2). Had the cells held `val == i`, distinctness
  would follow from the values, and the lesson would disappear.
- **`fresh` is measured from the start of the method,** not from the start of the pass. Objects
  made before the loop are fresh too (R1).
- **Fields of objects made in this method are forgotten at the loop head** unless an invariant
  restates them, even when the loop body never writes them: `new Cell(0)` writes the new cell, and
  the verifier does not track which objects a loop may touch beyond "anything allocated here"
  (R3's probe).
- **Keep `|r| == i`.** Without it every `r[k]` in the other invariants is "index out of range".
- **A recursive `MakeCells`** (`rest := MakeCells(n - 1); r := rest + [new cell]`) also verifies,
  with no invariants: the recursive call's `ensures` carry the same facts. The exercise is the loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| make an object in each pass | `var b := new C(args); s := s + [b];` | R2 |
| "every element was made by this call" | `invariant forall k :: 0 <= k < \|s\| ==> fresh(s[k])` | R1 |
| "no two elements are the same object" | `invariant forall k, l :: 0 <= k < l < \|s\| ==> s[k] != s[l]` | R2 |
| a field fact about the objects made so far | `invariant forall k :: 0 <= k < \|s\| ==> s[k].f == …` | R3 |
| the new object differs from all older ones | nothing: `new` gives it | R2 |
| index `s[k]` inside the invariants | keep the length: `invariant \|s\| == i` | W1 |
| write an object this method allocated | no `modifies` needed, if it is known `fresh` | R1, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

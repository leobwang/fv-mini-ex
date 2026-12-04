# E089 · Use a type invariant: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E064: `#[verifier::type_invariant]`, `use_type_invariant` on a `&self` and on a
by-value `self`, struct literals checked against `inv`. E088: `impl View`, `self@`. Verus basics:
`&mut self` with `old(self)` and `final(self)` in `ensures`, `u8`/`u16` overflow checks.
**New here:** `use_type_invariant(&*self)` in a `&mut self` method, and the invariant goal that
Verus adds after every field assignment.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E089` checks that.
Some probes fail with a message that is not a proof goal (an assignment that breaks the invariant,
an error that stops Verus before it verifies); their rows read `✗ unknown` followed by Verus's
message.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on a bound such as `r <= 100` (✘ `r <= 100`) | the bound is the type invariant of `self`, which is not known here | `proof { use_type_invariant(self); }` before the return (R1) |
| possible arithmetic underflow/overflow on `100 - self.v` (✘ `0 <= 100 - (mut_ref_current(self)).v`) | the subtraction may go below 0: the invariant of `self` is not known here | `proof { use_type_invariant(&*self); }` before it (R2) |
| this type is not a datatype (at `use_type_invariant(self)`) | `self` is a `&mut` reference, and `use_type_invariant` does not take one. Verus stops before verifying anything | `use_type_invariant(&*self)` (R2) |
| value may fail to meet its declared type invariant after assignment (with the invariant's `spec fn inv` line) | a field assignment `self.f = e` whose new value of `self` is not shown to satisfy `inv` | assign a value that keeps `inv`, or change the fields in an order that keeps it (R3) |

In the trees Verus writes the current value of a `&mut self` as `mut_ref_current(self)`, and
`old(self)` for `self` at the start of the function.

---

## Part 1 · `get`

Statement: `Percent` has one private field `v: u8`, the view `self@ == v as nat`, and the type
invariant `inv`: `v <= 100`. `get(&self)` returns `v`, and its second `ensures` hands the bound
`r <= 100` to every caller.

### Using the invariant of `&self`

**R1 · `proof { use_type_invariant(self); }`** changes the **context**. Every value of a type
with a `#[verifier::type_invariant]` satisfies `inv`, but Verus does not put `inv` into the
context by itself: for the `self` you are handed it is unknown until this line. From the line on,
`self.inv()` is known, and through it `charge <= cap`, so the `u16` subtraction `cap - charge`
cannot go below 0. In the exercise the same line proves the `ensures` bound instead of an
overflow check. Placeholders: `Battery` with private fields `charge cap: u16`, the view
`(charge, cap)` and `inv`: `charge <= cap`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.charge <= self.cap);` | ✗ unknown |
| off R1 `proof { use_type_invariant(self); }` | ✗ overflow `self.cap - self.charge` · ✘ `0 <= self.cap - self.charge` |
| probe `assert(self@.0 <= self@.1);` | ✓ known |

The first probe sits above the step, the last one below it. Inside the file that declares the
view, `self@.0` is just `charge as nat`, so the last probe is the invariant again.

## Part 2 · `complement`

Statement: `complement(&mut self)` replaces the percentage `p` by `100 - p`:
`final(self)@ == 100 - old(self)@`.

### Using the invariant of `&mut self`

**R2 · `proof { use_type_invariant(&*self); }`** changes the **context** as R1 does, in a method
that takes `&mut self`. There `self` is a `&mut Battery`, and `use_type_invariant` wants a shared
reference to the value. `&*self` is that reference (a reborrow). Passing `self` itself is refused
before verification. Ask before the first assignment to a field: from then on `self` is the new
value. Placeholders: `Battery`; the result `added: u16`.

| Experiment | Verifier |
|---|---|
| probe `proof { use_type_invariant(self); }` | ✗ unknown: Verus error "this type is not a datatype"; nothing is verified |
| off R2 `proof { use_type_invariant(&*self); }` | ✗ overflow `let added = self.cap - self.charge;` · ✘ `0 <= (mut_ref_current(self)).cap - (mut_ref_current(self)).charge` |

### Assigning a field

**R3 · a field assignment `self.f = e`** adds a **goal** right after it: `inv` for the new value of
`self` ("value may fail to meet its declared type invariant after assignment"). An assignment that
keeps `inv` passes with no help. That check is why R1 and R2 may assume `inv`: no exec code can
leave a value that breaks it. In the exercise the new field `100 - v` is at most 100, so the
assignment passes. Placeholders: `Battery`.

| Experiment | Verifier |
|---|---|
| probe `self.cap = 0;` | ✗ unknown: value may fail to meet its declared type invariant after assignment |
| probe `self.charge = self.cap;` | ✓ known |

`self.cap = 0` breaks `charge <= cap` for any charge above 0. `self.charge = self.cap` keeps it.

## Traps

- **The invariant is not assumed by itself** (R1, R2). Every `Percent` satisfies it, but Verus
  adds it to the context only at a `use_type_invariant` line.
- **`&mut self` needs `&*self`** (R2). `use_type_invariant(self)` there is "this type is not a
  datatype", an error that stops Verus before it verifies anything.
- **Ask before you assign.** After `self.v = …`, `self` is the new value. Put the
  `use_type_invariant` line first, where the subtraction still needs the old value's invariant.
- **Type invariant mutation rules (Style T, pinned Verus).** A plain field assignment
  `self.f = e` is allowed and re-checks `inv` right after it (R3), so with several fields the
  order of assignments matters. A `&mut` call on a field that is not `no_unwind`, such as
  `self.items.push(x)`, is rejected. An index write `self.v[i] = x` is checked before `x` is
  stored, so it fails whenever `inv` constrains cell `i`, even for a good `x`. Updates that pass through a broken state swap the whole value out and rebuild it, as in
  the topic's medium problems.
- **The second `ensures` of `get` is there for callers.** A caller of `get` knows only its
  `ensures`, not the invariant: `r <= 100` is how the bound leaves `Percent`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the invariant of `&self` | `proof { use_type_invariant(self); }` | R1 |
| use the invariant of `&mut self` | `proof { use_type_invariant(&*self); }`, before the first assignment | R2 |
| change a field of a type-invariant struct | `self.f = e;` where the new value keeps `inv` | R3 |
| hand the invariant to callers | an `ensures` clause that states it, such as `r <= 100` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

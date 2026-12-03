# E039 · Double every element: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, `Vec::new` and
`push` (E015), `for` loops with invariants, `seq![…]` and `subrange` (E019). **New here:** spec
closures `|x: T| e`, `Seq::map_values`, an invariant that describes a mapped partial copy, and
widening before a multiplication.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E039` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the view of the Vec you return is not the mapped sequence the `ensures` asks for | an invariant that describes the Vec built so far (R2), or the missing `push` |
| invariant not satisfied before loop | the invariant is false at the start: the empty Vec is not what the invariant says at the first `i` | let the invariant talk about the part scanned so far, a `subrange` ending at `i` (R2) |
| invariant not satisfied at end of loop body | one pass of the body does not turn the invariant at `i` into the invariant at `i + 1` | the body must push exactly the mapped next element, `f(v[i])` |
| possible arithmetic underflow/overflow | an exec `*` may leave its type's range | widen the operand before multiplying (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| error[E0282]: type annotations needed (on a closure) | a spec closure's parameter has no type, and Rust cannot infer it where it is used (an untyped `x` as the left operand, as in `\|x\| (x * 2)` or `\|x\| (x + 1)`, fails; `\|x\| (2 * x)` happens to pass) | always type it: `\|x: u32\| …` (R1) |

A failed postcondition about a whole sequence shows no ✔/✘ tree. `note: diagnostics via expansion`
repeats the clause as the verifier sees it, followed by `datatype is opaque here`. On the stub it
reads `r.view() =~= old(v).view().map_values((|x| clip(u64, 2 * x)))`. Read `x.view()` as `x@`,
`=~=` as "equal element by element", `old(v)` as the parameter `v` as it was passed in, and
`clip(u64, e)` as `e as u64`; "opaque" is not a separate error.

---

## Part 1 · `double_all`

Statement: return a new `Vec<u64>` `r` with every element of `v: &Vec<u32>` doubled,
`r@ == v@.map_values(|x: u32| (2 * x) as u64)`: element `k` of `r` is `2 * v[k]`.

### Spec closures and `map_values`

**R1 · a spec closure `|x: u8| (x + 1) as u16` and `s.map_values(f)`** change the **context**.
`s.map_values(f)` is the `Seq` with `f` applied to every element: it has the same length as `s`,
and element `k` is `f(s[k])`. The verifier knows both facts about any `map_values` it meets, so
`w@ == s.map_values(f)` is checked element by element like any `Seq` equality. Type the closure's
parameter (`|x: u8|`). The body is spec code, so `x + 1` is an `int`; `as u16` casts it back to
the element type the `Seq` must have. Placeholders: `a b: u8`, the result `w: Vec<u16>`, the
closure `|x: u8| (x + 1) as u16`.

| Experiment | Verifier |
|---|---|
| probe `assert(seq![a, b].map_values(\|x: u8\| (x + 1) as u16).len() == 2);` | ✓ known |
| probe `assert(seq![a, b].map_values(\|x: u8\| (x + 1) as u16)[1] == b + 1);` | ✓ known |
| probe `assert(seq![a, b].map_values(\|x: u8\| (x + 1) as u16)[1] == b);` | ✗ unknown |
| off R1 `w.push(b as u16 + 1);` | ✗ postcondition `w@ == seq![a, b].map_values(\|x: u8\| (x + 1) as u16),` |

The probes carry the lesson: the first two are the two facts the verifier knows about every
`map_values`; the third is false (element 1 is `b + 1`, not `b`). The step is only the last
`push`, which makes `w@` equal the mapped `Seq`; without it `w@` has one element and the two-element
`map_values` is not equal to it.

### A mapped partial copy in the invariant

**R2 · `w@ == v@.subrange(k as int, i as int).map_values(f)` as a loop invariant** changes the **goal
list**. A loop that maps elements one by one keeps "`w` holds the part scanned so far, mapped": at
the first `i` the part is empty, and so is `w`; each `push` of `f(v[i])` extends both sides by one
element; and after the loop the part is the whole range asked for. Placeholders: `v: &Vec<u8>`,
the start index `k: usize` with `k <= v.len()`, the result `w: Vec<u16>`, the closure
`|x: u8| (3 * x) as u16`.

| Experiment | Verifier |
|---|---|
| off R2 `w@ == v@.subrange(k as int, i as int).map_values(\|x: u8\| (3 * x) as u16),` | ✗ postcondition `w@ == v@.subrange(k as int, v.len() as int).map_values(\|x: u8\| (3 * x) as u16),` |
| probe `w@ == v@.subrange(k as int, v.len() as int).map_values(\|x: u8\| (3 * x) as u16),` | ✗ invariant on entry `w@ == v@.subrange(k as int, v.len() as int).map_values(\|x: u8\| (3 * x) as u16),` |
| probe `assert(w.len() == i - k);` | ✓ known |

The first probe is an extra invariant about the whole range instead of the part scanned so far:
at `i = k` the Vec is empty but the whole range, mapped, is not, so it fails before the loop. The
second shows that the length follows from the `Seq` equality: no separate `w.len() == …` invariant
is needed.

### Widening before a multiplication

**R3 · widening with `as u16`** changes the **goal list**: exec `3 * x` on `u8` adds an overflow
obligation, `3 * x < 256`, that nothing guarantees for an arbitrary `x`. The step replaces `x` by
its `u16` copy, so `3 * x` is done on `u16` and cannot overflow. Without the step the same line
multiplies on `u8`, and its `as u16` comes too late: the cast is applied after the product.
Arithmetic in spec code (the `ensures`, a closure's body) is on `int` and never overflows.
Placeholders: `x: u8`, the result `y: u16`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = 3 * x;` | ✗ overflow `let bad: u8 = 3 * x;` · ✘ `3 * x < 256` |
| off R3 `let x = x as u16;` | ✗ overflow `(3 * x) as u16` · ✘ `3 * x < 256` |

The exercise combines the three: R2's loop with a prefix (`subrange` from `0`) in place of the tail,
mapped with the `ensures`' closure (R1), and a body that widens `v[i]` to `u64` before doubling it
(R3).

## Traps

- **Always type the closure's parameter.** An untyped one *can* fail with "type annotations needed":
  `|x| (x * 2) as u64` and `|x| (x + 1) as u16` do (`x` is the left operand of an operator, and its
  type is not known yet), while `|x| (2 * x) as u64` happens to pass. Write `|x: u32| …` and the
  question never comes up.
- **The closure's body is spec code:** `2 * x` there is an `int`. Without `as u64` the mapped `Seq`
  is a `Seq<int>`, and `r@ == …` does not type-check against `r@: Seq<u64>`.
- **Widen before multiplying.** `(2 * v[i]) as u64` multiplies on `u32` first and may overflow;
  `2 * (v[i] as u64)` cannot (R3).
- **The invariant must hold before the first pass.** `r` is empty when the loop starts, so an
  invariant about all of `v@` fails "before loop" (R2's first probe); map only the prefix
  `v@.subrange(0, i as int)`.
- **`subrange` takes `int`.** In spec code a bare `i` is a `usize`: write `v@.subrange(0, i as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function on elements, in spec code | `\|x: u32\| (2 * x) as u64` (type the parameter, cast back) | R1 |
| a Seq with `f` applied to every element | `s.map_values(f)`: same length, element `k` is `f(s[k])` | R1 |
| "w holds the part of v scanned so far, mapped" | `invariant w@ == v@.subrange(k as int, i as int).map_values(f)`, `k` the start index | R2 |
| multiply a `u32` without overflow | `2 * (x as u64)`, not `(2 * x) as u64` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

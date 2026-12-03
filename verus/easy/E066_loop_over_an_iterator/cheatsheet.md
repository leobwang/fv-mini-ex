# E066 · Loop over an iterator: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `ensures`, `for i in 0..n` loops with invariants, early
`return` inside a loop, `Vec` and its view `v@`. E013 (*All below a bound*): the same question,
answered with an index loop. **New here:** the iterator loop `for x in it: v.iter()` and its
ghost loop index `it.index@`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E066` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition`, `at the end of the function body` on the final `true`) | after the loop the verifier knows nothing about the elements: no invariant carried it there | an invariant over `it.index@` (R1) |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant for the next `it.index@` | the code that makes the current element satisfy it: the early `return`, or the update (W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| error[E0308]: mismatched types, expected `usize`, found `int` | exec code used the ghost index `it.index@` | keep your own `usize` counter if exec code needs a position |
| error[E0609]: no field `pos` on type `VerusForLoopWrapper<…>` | an older tutorial's field name | `it.index@` (the fields are `index`, `snapshot`, `iter`, `history`) |
| banned for this problem: len | `len` (or `get`) appears outside the spec | the iterator loop (R1); its invariant needs no length |

In the trees Verus writes `v@` as `v.view()`, `v@[i]` as `v.view().index(i)`, and `old(v)` is `v`
at the start of the function.

---

## Part 1 · `all_below`

Statement: return `true` exactly when every element of `v: &Vec<u8>` is strictly below `k: u8`
(the empty `Vec` gives `true`). `len` and `get` are banned outside the spec, so the scan is an
iterator loop.

### The iterator loop

**R1 · `for x in it: v.iter()` with `invariant J`** changes the **goal list** the same way as
`for i in 0..n`: `J` before the first pass, `J` kept by one pass of the body, and the code after
the loop from `J` at the end. The difference is the index. There is no exec index variable; `x`
is a reference `&T` to the current element, and its position is the **ghost** value
`it.index@`: an `int` that exists in proof code only (invariants, `assert`), counting the
elements visited before `x`. It also changes the **context**: in the body the verifier knows
`it.index@ < v@.len()` and `*x == v@[it.index@ as int]`, and after the loop `J` holds with
`it.index@` at the end of `v`. So `J` speaks about `it.index@` where E013's invariant spoke about
`i`. The wrapper `it` has the fields `index`, `snapshot`, `iter` and `history`. Placeholders:
`v: &Vec<u64>`, the property "no element is 0", written in `ensures` as `!v@.contains(0u64)`
because this folder bans `len`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|j: int\| 0 <= j < it.index@ ==> v@[j] != 0,` | ✗ postcondition `r == !v@.contains(0u64),` · ✘ `!(old(v).view().contains(0))` |
| probe `assert(*x == v@[it.index@ as int]);` | ✓ known |
| probe `assert(it.index@ < v@.len());` | ✓ known |
| probe `let i: usize = it.index@;` | ✗ does not compile (E0308): expected usize, found int |
| probe `assert(it.pos == 0);` | ✗ does not compile (E0609): no field pos on the loop wrapper |
| probe `assert(v@[it.index@ as int] != 0);` | ✓ known |

Without the invariant the postcondition fails at the final `true`: the loop forgot every element
it checked. The last probe sits after the `if`: on the path that did not return, the current
element passed the test, which is exactly what the invariant needs for one more element.

### Worked combinations

**W1 · R1 with a variable the loop changes:** a running maximum `m: u64` over `v: &Vec<u64>`.
The invariant ties `m` to the visited part, "every element before `it.index@` is at most `m`",
and the body keeps it by raising `m` when `*x` is larger. After the loop the invariant covers
all of `v`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j < it.index@ ==> v@[j] <= m,` | ✗ postcondition `forall\|x: u64\| v@.contains(x) ==> x <= m,` |
| off W1 `m = *x;` | ✗ invariant maintained `forall\|j: int\| 0 <= j < it.index@ ==> v@[j] <= m,` |
| probe `assert(forall\|j: int\| 0 <= j < v@.len() ==> v@[j] <= m);` | ✓ known |

The probe after the loop shows what `J` at the end gives: the same statement with `it.index@`
replaced by the length of `v`. The exercise is R1 with E013's invariant: one `forall` over the
visited part, an early `return false`, and `true` after the loop.

## Traps

- **`it.index@` is ghost.** Exec code cannot read it (`let i: usize = it.index@;` does not compile).
  A function that must return a position keeps its own `usize` counter beside the iterator.
- **A counter tied to `it.index@` needs a machine bound.** `c == it.index@` alone does not rule
  out overflow of `c + 1`: `it.index@` is an `int`, and `it.index@ < v@.len()` gives no `usize`
  bound. Mentioning `v.len()` (an `assert(it.index@ < v.len());` in the body, or
  `it.index@ <= v.len()` in the invariant) does.
- **`pos` and `elements` are gone.** Older Verus tutorials name the loop wrapper's fields `pos` and
  `elements`; at this pin they are `index`, `snapshot`, `iter` and `history`.
- **`len` and `get` are banned outside the spec,** which rules out E013's `for i in 0..v.len()` and
  a `v.get(i)` loop; with them the exercise would be E013 again. Routes the ban leaves open, such
  as recursion over `v.as_slice()` with `split_first`, take more work than the iterator.
  `v.iter().all(…)` compiles but has no specification, so its result proves nothing.
- **`v.iter().rev()` works too:** then `*x == v@[v@.len() - 1 - it.index@]`, and the invariant
  covers the suffix. The exercise does not need it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| loop over the elements of a Vec | `for x in it: v.iter() invariant … { … }` | R1 |
| the current element | `*x` (a `&T`); known: `*x == v@[it.index@ as int]` | R1 |
| the position, in proof code | `it.index@` (an `int`, ghost); known: `it.index@ < v@.len()` | R1 |
| "the visited part is fine" | `invariant forall\|j: int\| 0 <= j < it.index@ ==> P(v@[j])` | R1 |
| after the loop | the invariant with `it.index@` at the length of `v` | R1 |
| a loop variable kept in step | an invariant relating it to the visited part, e.g. a running max | W1 |
| a position in exec code | your own `usize` counter beside the iterator | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

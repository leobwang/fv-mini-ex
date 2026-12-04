# M058 · Canonical polynomial: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (W1 is
`w1_all_thin`). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, loop isolation (M037), `Vec` and its view `v@`, `spec fn`, `proof { }` blocks; Rust
modules (`mod m { pub … }`, private fields); `impl View` and `self@` (E088);
`#[verifier::type_invariant]` and `use_type_invariant(self)` (E089); a struct literal is checked
against `inv` (E090); a client outside the module sees only contracts (M051). **New here:**
`Vec::pop` on a local, a trimming loop, `use_type_invariant` on a second value, a witness for a
`!forall` goal, and a canonical form that turns "same meaning" into "same representation".

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M058` checks that.
Some probes fail with a message that is not a proof goal (a struct literal that breaks the
invariant); their rows read `✗ unknown` followed by Verus's message.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| constructed value may fail to meet its declared type invariant | a struct literal whose fields are not known to satisfy `inv` | build the struct only where `inv` is known: after the trimming loop (R2, R3) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | an invariant (R2, W1), a `use_type_invariant` line (R4), or a witness (R5) |
| postcondition not satisfied on `r == (forall …)` at a `return false`, ✘ `r` | the result is `false`, so the goal is `!forall …`, and no witness term is in the context | `assert(P(w));` at a chosen `w` (R5) |
| invariant not satisfied at end of loop body | invariant + loop condition, then one pass of the body, do not give the invariant again | another invariant that the marked one depends on (in `from_vec`, "popped was 0" needs "agrees with `v`") |
| precondition not satisfied (pointing into `std_specs/vec.rs`) | an index `v[i]` not known to be `< v.len()` | restate the length in the loop invariant (loop isolation) |
| possible arithmetic underflow/overflow on `w.len() - 1` | the `- 1` may go below 0 | test `w.len() > 0` first in the `&&` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it (for a witness: R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, every
parameter as `old(x)` (`old(self).width(k)` is `self.width(k)`), and a value it computed on the way
as `tmp%`, its name for a temporary: in `w.len() - 1`, `tmp%` is `w.len()`.

---

## Part 1 · `from_vec`

Statement: `Poly` holds one private field `c: Vec<i64>`, the coefficients of
`c[0] + c[1]·x + c[2]·x² + …`, lowest degree first. `p.coeff(k)`, a closed spec fn, is the
coefficient of `x^k`: `c[k]` for `k < c.len()`, 0 past the end. The frozen type invariant says `c`
has **no trailing zero**: `c.len() > 0 ==> c@.last() != 0`. `from_vec(v)` returns the `Poly` with
`coeff(k) == v[k]` for `k < v.len()` and 0 beyond. `v` may end in zeros, so they must go before
the `Poly` is built.

### Popping from a local Vec

**R1 · `w.pop()`** on a Vec the function owns changes the **context**: afterwards `w@` is the old
`w@` without its last entry (`drop_last`), and the call returns `Some(old last)`. A `Poly`'s own
field cannot be popped (a type-invariant struct rejects `&mut` calls on its fields), so take `v`
over in a local, `let mut w = v;`. Spec code (an invariant, an `assert`) may still name `v` after
the move: it means the value `v` had. Placeholders: a line of text `line: Vec<u8>`, `w` its local.

| Experiment | Verifier |
|---|---|
| probe `assert(w@ == line@);` | ✓ known |
| off R1 `w.pop();` | ✗ postcondition `out@ == line@.drop_last()` |
| probe `assert(w.len() == line.len() - 1);` | ✓ known |

### The trimming loop

**R2 · `while w.len() > 0 && w[w.len() - 1] == 32 { w.pop(); }`** changes the **goal list**:
the invariants describe what is left. `w` is no longer than `line`, and `w` agrees with `line` on
`w`'s slots (a prefix). `decreases w.len()` ends it. When the loop stops, its negated condition
says `w` is empty or ends in a non-space, which is the trimmed form. Test the length first: `&&`
evaluates its right side knowing the left, so `w.len() - 1` and `w[w.len() - 1]` are safe.
Placeholders: `line`, `w`; `r2_strip_spaces` strips trailing spaces.

| Experiment | Verifier |
|---|---|
| off R2 `w.len() <= line.len(),` | ✗ postcondition `out.len() <= line.len()` · ✘ `spec_vec_len(out) <= spec_vec_len(old(line))` |
| off R2 `forall\|k: int\| 0 <= k < w.len() ==> w[k] == line[k],` | ✗ postcondition `forall\|k: int\| 0 <= k < out.len() ==> out[k] == line[k]` · ✘ `out.view().index(k) == old(line).view().index(k)` |
| probe `assert(w.len() == 0 \|\| w[w.len() - 1] != 32);` | ✓ known |
| probe `assert(forall\|k: int\| w.len() <= k < line.len() ==> line[k] == 32);` | ✗ unknown |

The last probe is true (only spaces were popped), but after the loop the verifier knows only the
invariants and the negated condition, and none of them mentions the popped slots. An `ensures`
about those slots needs an invariant about them, kept by every pass of the body; write it in the
same `forall|k: int|` shape, over the range the popped slots occupy.

### Building the struct once

**R3 · a struct literal `Shelf { books: b }`** adds a **goal**: `inv` of the new value, here on
the Vec `b` as it is at that line. So build the Vec first and the struct once, at a point where
`inv` is known; there is no way to fix the value afterwards. In `r3_single(w)` a guard returns an
empty `Shelf` when `w == 0`, so only a non-zero `w` reaches the literal. R3 has no step to toggle,
only probes. Inside the module a closed spec fn (`width`, `coeff`) has a known body, so `ensures`
about it become facts about the field.
Placeholders: `Shelf` in `mod shelf`, with private `books: Vec<u8>` (a book's width per slot, 0
for an empty slot), `inv` "a non-empty shelf starts with a book" (`books@[0] != 0`), and the
closed `width(k)`: `books[k]`, 0 past the end.

| Experiment | Verifier |
|---|---|
| probe `return Shelf { books: b };` | ✗ unknown: constructed value may fail to meet its declared type invariant, at the literal |
| probe `let z = Shelf { books: vec![0u8, w] };` | ✗ unknown: constructed value may fail to meet its declared type invariant, at the literal |
| probe `assert(b.len() > 0 ==> b@[0] != 0);` | ✓ known |

The first probe builds the struct before the guard, where `w` may be 0. The second is never
used and is built from a value known to break `inv` (slot 0 holds 0): `inv` is checked at every
literal, wherever it stands and whether or not the value is used. The third shows what does hold
after the guard.

In the exercise the literal is `Poly { c: w }` right after the loop: R2's negated condition with
0 for 32 is `inv` for `w`.

## Part 2 · `same`

Statement: `same(&self, o)` returns `r == (forall|k: nat| self.coeff(k) == o.coeff(k))`: whether
the two polynomials are equal as functions of `k`. A Vec may end in any number of zeros
without changing its coeffs, so in general two different Vecs can mean the same polynomial. The
canonical form rules that out: two `Poly`s mean the same polynomial exactly when their `c`s are
equal. So `same` compares lengths, then entries; the proof's work is the `false` answers.

### Using the invariant of a second value

**R4 · `proof { use_type_invariant(o); }`** for a parameter `o: &Shelf` changes the **context**
as `use_type_invariant(self)` does: `inv` of `o` is known from that line on. Each call covers only
the value it names, so a method that relies on two values' invariants asks twice. `o` is already a
shared reference: pass it as it is. Placeholders: `Shelf`; `r4_first_two` adds the first books of
two non-empty shelves, each at least 1 wide by `inv`.

| Experiment | Verifier |
|---|---|
| off R4 `proof { use_type_invariant(self); }` | ✗ postcondition `r >= 2` |
| probe `assert(o.books[0] != 0);` | ✗ unknown |
| off R4 `proof { use_type_invariant(o); }` | ✗ postcondition `r >= 2` |

The probe sits after `self`'s line and before `o`'s: `self`'s invariant says nothing about `o`.

### A witness for a `false` answer

**R5 · `assert(P(w));`** at one chosen `w` changes the **context** so that a **goal**
`!forall|k| …` (the same as `exists|k| !…`) can be proved. A `bool` result `r == (forall …)` that
returns `false` has exactly that goal. The verifier never searches for a `k`: it needs the term
(`width(w)`, `coeff(w)`) to appear, and an `assert` that mentions it with the differing value
supplies both. Where does `w` come from? Often from the invariant: on a non-empty `Shelf`, slot 0
holds a book. Placeholders: `Shelf`; `r5_is_bare` asks whether every slot is empty.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: nat\| self.width(k) != 0);` | ✗ unknown |
| off R5 `proof { assert(self.width(0) != 0); }` | ✗ postcondition `r == (forall\|k: nat\| self.width(k) == 0)` · ✘ `old(self).width(k) == 0` |

The probe sits above the step: the `exists` is true, but with no `width(0)` term in sight the
verifier does not find it. The step names the witness, and then the `exists` and the
postcondition both follow.

### Worked combination

**W1 · a loop + R5:** is every book at most `cap` wide? The loop invariant covers the slots
scanned so far; an early `return false` names its witness slot `i`; after the loop the slots past
the end have width `0 <= cap`, which the verifier sees from `width`'s body.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < i ==> self.books[k] <= cap,` | ✗ postcondition `r == (forall\|k: nat\| self.width(k) <= cap)` · ✘ `old(self).width(k) <= old(cap)` |
| off W1 `proof { assert(self.width(i as nat) > cap); }` | ✗ postcondition `r == (forall\|k: nat\| self.width(k) <= cap)` · ✘ `old(self).width(k) <= old(cap)` |

The first row fails at the final `true`, the second at `return false`. The exercise's loop is W1
over two Vecs of the same length, with the mismatching `i` as the witness. Before the loop comes
the case W1 does not have: different lengths. There R4 (on both values) and R5 combine: the longer
`Poly`'s last entry is not 0 by its `inv`, and the shorter one's coeff at that index is 0, so that
index is the witness.

## Traps

- **The invariant is not assumed until you ask** (R4), and asking for `self` says nothing about
  `o`. Without `use_type_invariant(o)`, the witness assert of the branch where `o` is longer
  fails ("assertion failed"): nothing says `o`'s last entry is not 0.
- **A `false` result needs a witness** (R5). `r == (forall …)` at `return false` fails with ✘ `r`
  until an `assert` names a `k` where the two sides differ.
- **Build once, after the loop** (R3). A struct literal is checked on the spot, and a
  type-invariant struct cannot pop its own field: trim a local Vec, then write `Poly { c: w }`.
  `Poly { c: v }` gives "constructed value may fail to meet its declared type invariant".
- **What a loop popped is forgotten** (R2's last probe). After the loop only the invariants and the
  negated condition are known; an `ensures` about the popped slots needs its own invariant.
- **Test the length first** (R2). `w[w.len() - 1] == 0 && w.len() > 0` gives "possible
  arithmetic underflow/overflow" on `w.len() - 1` (✘ `0 <= tmp% - 1`).
- **Loop isolation hides the `if`.** After `if n != m { return false; }` the loop body does not
  know `n == m`: restate both lengths in the invariant, or the read `o.c[i]` gives "precondition
  not satisfied".
- **How a type invariant constrains mutation** (pinned Verus): a `&mut` call on a field
  (`self.c.push(x)`, `self.c.pop()`) is rejected outright; a plain field assignment re-checks
  `inv` right after it; an IndexMut write `self.c[i] = x` is checked before `x` is stored. To
  change constrained cells, swap the struct out, change the locals, and rebuild it with a literal.
  This exercise never mutates a `Poly`: it builds a local Vec and wraps it once.
- **An invariant that is too weak fails in methods, one that is too strong fails at literals.**
  Here `inv` is frozen; read an error's location to see which side a failure is on.
- **The client sees only contracts.** It cannot read `c`, unfold `coeff` or use `inv`: it verifies
  from `from_vec`'s and `same`'s `ensures`, which is why `from_vec` states every `coeff(k)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| remove the last entry of a local Vec | `let mut w = v; … w.pop();` | R1 |
| trim trailing zeros | `while w.len() > 0 && w[w.len() - 1] == 0 invariant … decreases w.len() { w.pop(); }` | R2 |
| what a trimming loop keeps | `w.len() <= v.len()`, `forall\|k: int\| 0 <= k < w.len() ==> w[k] == v[k]` | R2 |
| what it dropped | one more invariant over the popped slots, when the `ensures` mentions them | R2 (last probe) |
| build a type-invariant struct | `S { f: w }` once, where `inv` of `w` is known | R3 |
| the invariant of a second value `o: &S` | `proof { use_type_invariant(o); }` | R4 |
| prove a `false` answer to `r == (forall\|k\| A(k) == B(k))` | `proof { assert(A(w) != B(w)); }` at a chosen `w`, then `return false;` | R5 |
| a witness from a canonical form | the longer value's last index (its last entry is not 0) | R4, R5 |
| scan and stop at the first mismatch | W1's loop: invariant on the scanned prefix, witness at `return false` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

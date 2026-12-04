# M052 · Mutating a type-invariant struct: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **W1** is
`w1_top_up`. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, `u8`/`u16` and overflow checks, `Vec` and `v@`, `proof { }` blocks, `&mut self` with
`old(self)`/`final(self)`; Rust modules (`mod m { pub … }`, private fields); `impl View` and `self@`
(E088); `use_type_invariant(self)` and `use_type_invariant(&*self)`, and field assignments that
re-check the invariant (E089); a literal checks the invariant of its fields (E090). **New here:**
what Verus refuses when a type invariant constrains the cells of a `Vec` field, and the move that
works instead: take the `Vec` out with `std::mem::swap`, change the local, put it back (or the same
for the whole struct), with a loop over the local in between.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M052` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to `vstd::std_specs::vec::vec_index_mut`) | an in-place write `self.v[i] = x` into a cell that `inv` constrains. The check runs before `x` is stored, so even a valid `x` fails | take the `Vec` out, write the local, put it back (R1, R2) |
| this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind | a `&mut` method call on a field, such as `self.v.set(i, x)` or `self.v.push(x)`. Verus stops before verifying anything | call the method on a local `Vec` taken out with `std::mem::swap` (R1) |
| value may fail to meet its declared type invariant after assignment | after `self.f = e;`, `inv` of the whole struct is not known. For a put-back: some cell of the new `Vec` is not known to satisfy `inv` | `use_type_invariant(&*self)` before the take-out, for the untouched cells (R2); cap the new values |
| constructed value may fail to meet its declared type invariant | a literal (also `*self = S { .. }`) whose fields are not known to satisfy `inv` | as above, for R3's rebuild; in `new`, valid initial values |
| this type is not a datatype | `use_type_invariant(self)` with `self: &mut S` | `use_type_invariant(&*self)` (E089) |
| note: automatically chose triggers for this expression … low confidence in the chosen triggers | a note, not an error: Verus picked the pattern (here `levels[k]` or `final(self)@[k]`) that makes the SMT solver use a `forall` line. The ensures of `boost_all` and its loop's `forall` lines print it | nothing; the file still verifies |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing put-back (R2, R3), loop invariant line (R4) or `set` (W1) |
| invariant not satisfied at end of loop body | one pass of the body does not give that invariant line back | the line that says what the next cell holds before the pass (R4) |
| precondition not satisfied | at a call, the callee's `requires` is not known; for `v.set(i, x)`, `i < v.len()` | take the `Vec` out before working on the local (R1) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | widen first (`x as u16`), then narrow the capped result (W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the value of `self` at the start of a `&mut self` method as
`mut_ref_current(old(self))`, its value at the end as `mut_ref_future(old(self))`, and a value read
from a `Vec` in exec code as `tmp%`. The type-invariant errors have no tree.

---

## Part 1 · `new`

Statement: `Mixer` holds `levels: Vec<u8>`, one volume level per channel, in a private field of
`mod mixer`. Its view `m@` is `levels@`, and its frozen type invariant `inv` is "every level is at
most 100". `new(n)` returns `n` channels at level `0`: `m@.len() == n` and every `m@[k] == 0`.

No new entry: `vec![x; n]` has length `n` and every entry `x` (ANNOTATION_EFFECTS.md, Vec), and a
literal `Mixer { levels: … }` adds the goal `inv` of its field, as in E090. A `Vec` of zeros
satisfies it; `vec![200u8; n]` would give "constructed value may fail to meet its declared type
invariant".

## Part 2 · `set_level`

Statement: `set_level(&mut self, i, x)` with `i < old(self)@.len()` sets channel `i` to
`cap100(x)`, the value `x` capped at 100: `final(self)@ == old(self)@.update(i, cap100(x))`, where
`s.update(i, v)` is `s` with entry `i` replaced by `v`.

### Taking the `Vec` out

**R1 · `std::mem::swap(&mut self.eggs, &mut v);`** with a fresh local `v = Vec::new()` changes the
**context**: afterwards `v@` is the old `self.eggs@`, and `self.eggs` is empty, which satisfies
`inv`, so the swap itself passes. The local `v` carries no invariant, so `v.set` and `v.push` are
ordinary `Vec` calls. Changing the field in place is refused, which is why this step exists: an
IndexMut write `self.eggs[i] = 12` is checked at the end of `vec_index_mut`, before 12 is stored,
so it fails although 12 is valid; and a `&mut` method call on the field (`set`, `push`) is rejected
outright. The rule behind that error: a call that takes `&mut` of a field of a type with a type
invariant must go to a function marked `no_unwind` in its signature, one that cannot panic out
halfway with the field in a state that breaks `inv`. `std::mem::swap` is such a function, so
`std::mem::swap(&mut self.eggs, &mut v)` is accepted (and `inv` is checked after it, as after an
assignment); `Vec::set` and `Vec::push` can panic (index out of range, allocation) and are not
marked. Both probes sit after `use_type_invariant(&*self)`, so every cell is known to be at most
12 there: the IndexMut write fails all the same. Placeholders: `Cartons`
with a private `eggs: Vec<u8>` in `mod pantry`, `inv`: every carton holds at most 12 eggs, view
`eggs@`; `r1_fill(i)` fills carton `i`.

| Experiment | Verifier |
|---|---|
| probe `self.eggs[i] = 12;` | ✗ unknown: value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to vstd::std_specs::vec::vec_index_mut) |
| probe `self.eggs.set(i, 12);` | ✗ unknown: this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind (Verus stops before verifying) |
| off R1 `std::mem::swap(&mut self.eggs, &mut v);` | ✗ postcondition `final(self)@ == old(self)@.update(i as int, 12)` · ✗ precondition `v.set(i, 12);` |

Without the swap, `v` stays empty, so `v.set(i, 12)` has no cell `i`, and `self.eggs` is replaced
by that empty `Vec`.

### Putting it back

**R2 · `self.eggs = v;`** is a field assignment, so it adds a **goal** right after the line: `inv`
of the struct with the new `Vec`, every cell of it, the cells you never touched included. Those are
known to satisfy `inv` only through `proof { use_type_invariant(&*self); }` before the take-out: its
facts are about the old `self.eggs`, which the swap handed to `v`. The check runs once, on the
finished `Vec`, so the local may pass through any state in between. Without the put-back, `self`
keeps the empty `Vec` of the swap. Placeholders: `Cartons`; `r2_add_carton` appends an empty
carton.

| Experiment | Verifier |
|---|---|
| probe `self.eggs.push(0);` | ✗ unknown: the no_unwind error of R1's second probe (Verus stops before verifying) |
| probe `let mut t: Vec<u8> = Vec::new(); std::mem::swap(&mut self.eggs, &mut t); self.eggs = t;` | ✗ unknown: value may fail to meet its declared type invariant after assignment |
| probe `v.push(13);` | ✗ unknown: value may fail to meet its declared type invariant after assignment, on the put-back |
| off R2 `self.eggs = v;` | ✗ postcondition `final(self)@ == old(self)@.push(0)` |

The second probe sits above the `use_type_invariant` line: it takes the `Vec` out and puts the same
`Vec` back, yet fails, because nothing is known about its cells there. The third adds a carton of
13 eggs just before the put-back; the error is reported at the put-back, not at the push.

## Part 3 · `add_channel`

Statement: `add_channel(&mut self, x)` appends a channel at level `cap100(x)`:
`final(self)@ == old(self)@.push(cap100(x))`, where `s.push(v)` is `s` with `v` appended. Its
SKELETON uses the whole-struct form R3 below (set_level's field form, with `Vec::push` on the
local, works too): ask for `inv`, swap `self` with an empty placeholder, take the old `Mixer` apart,
push the capped value, rebuild.

### The same move for the whole struct

**R3 · `std::mem::swap(self, &mut tmp);` then `*self = Cartons { eggs };`** is the other form of
R1 + R2: swap the whole struct with a valid placeholder `tmp` (an empty row), take it apart with
`let Cartons { mut eggs } = tmp;`, change the locals, and rebuild. The rebuild is a literal, so it
adds the **goal** `inv` of its fields, checked once; without `use_type_invariant(&*self)` first it
fails with "constructed value may fail to meet its declared type invariant". After the swap, `self`
is the placeholder. With one field either form works; with several fields that `inv` ties
together, this form avoids R2's check after each single field assignment. Placeholders: `Cartons`;
`r3_empty_carton(i)` empties carton `i`.

| Experiment | Verifier |
|---|---|
| probe `assert(self@.len() == 0);` | ✓ known |
| off R3 `*self = Cartons { eggs };` | ✗ postcondition `final(self)@ == old(self)@.update(i as int, 0)` |

## Part 4 · `boost_all`

Statement: `boost_all(&mut self, d)` raises every channel by `d`, capped at 100: the length is
unchanged, and `final(self)@[k] == cap100(old(self)@[k] + d)` for every `k`.

### A loop over the taken-out `Vec`

**R4 · the loop invariant line `forall|k: int| j <= k < v.len() ==> v[k] == old(self)@[k]`**
changes the **context** of each pass: it is the only fact that says which value cell `j` holds when
the pass starts. A loop that rewrites every cell of the local keeps three lines: the length is
unchanged; every cell before `j` holds its new value; every cell from `j` on holds its old value,
`old(self)@[k]` (the swap made `v@` equal to `old(self)@`). Inside the loop body only the
invariant is known: not the `requires`, and not the facts of `use_type_invariant`. After the loop,
`j == v.len()` and the second line covers every cell. Leaving out the length line or the second line
also makes the put-back or a postcondition fail. Placeholders: `Cartons`; `r4_eat_one` takes one egg
from every carton that has one.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| j <= k < v.len() ==> v[k] == old(self)@[k],` | ✗ invariant maintained `0 <= k < j ==>` |
| probe `assert(v[j as int] <= 12);` | ✗ unknown |

Without the third line the second is not maintained: the pass reads `v[j]`, but nothing says that
it is still `old(self)@[j]`. The probe sits in the loop body, where the bound that
`use_type_invariant` gave before the loop is not known.

### Worked combination

**W1 · R1 + R2 with a capped sum:** carton `i` gets `k` more eggs, at most 12. Take the `Vec` out
(R1), compute the sum in `u16` (`v[i] as u16 + k as u16`; two `u8` values add in `u8` and can
overflow), cap it at 12 and narrow it with `as u8`, `set` it on the local, and put the `Vec` back
(R2). Every capped value satisfies `inv`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = v[i] + k;` | ✗ overflow `let bad: u8 = v[i] + k;` · ✘ `tmp% + k < 256` |
| off W1 `v.set(i, c);` | ✗ postcondition `final(self)@[i as int] == if` · ✘ `(mut_ref_future(old(self))).view().index(old(i)) == if` |

The exercise's `boost_all` is R4's loop with W1's capped sum in its body, and `set_level` is W1
with the cap applied to `x` alone.

## Traps

- **How a type invariant constrains mutation** (pinned Verus). An in-place write `self.levels[i] = c`
  fails even when `c <= 100`: the invariant is checked at the end of `vec_index_mut`, before `c` is
  stored (R1). A `&mut` method call on a field (`self.levels.set(…)`, `self.levels.push(…)`) is
  rejected outright with the no_unwind error. A plain field assignment `self.f = e` is allowed and
  re-checks `inv` right after it. So: swap the `Vec` out, change the local, assign it back (R1, R2),
  or swap the whole struct out and rebuild it with a literal (R3). `std::mem::replace` is not
  supported.
- **The invariant is not assumed by itself.** Every `Mixer` satisfies it, but Verus adds it to the
  context only at a `use_type_invariant` line. Ask before the take-out (R2), or the put-back fails
  for the levels you never touched. `boost_all` is the exception: it rewrites every level with a
  capped value, so it never needs the old bounds.
- **`&mut self` needs `&*self`**: `use_type_invariant(self)` there stops Verus with "this type is
  not a datatype".
- **Ask before you assign.** A `use_type_invariant(&*self)` after the swap talks about the empty
  placeholder, not the old levels.
- **Read the error's location.** When you write `inv` (E090), one that is too weak fails in the
  methods and one that is too strong fails at literals. Here `inv` is frozen, so an error at a
  put-back or rebuild means a value you wrote is not capped, or the old bounds were never asked for.
- **Inside a loop only the invariant is known** (R4): not the `requires` and not the facts of
  `use_type_invariant`. The untouched-suffix line is what lets each pass know the cell it reads.
- **Compute in `u16`.** `levels[j] + d` on two `u8` values overflows; widen both with `as u16`,
  cap, then narrow with `as u8`: a value below 100 fits. Test before you narrow: `s as u8` is the
  right value only under `s < 100`, just as a subtraction goes after its test
  (`x >= a && x - a < len`).
- **The client sees only contracts.** It cannot read `levels` or unfold the view: `client`
  verifies from the `ensures` alone, `cap100` being an open spec fn it can unfold.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the invariant of `&mut self` | `proof { use_type_invariant(&*self); }` before the take-out | E089, R2 |
| take a `Vec` field out | `let mut v: Vec<u8> = Vec::new(); std::mem::swap(&mut self.f, &mut v);` | R1 |
| change the local | `v.set(i, x);`, `v.push(x);` | R1 |
| put it back (`inv` checked once, on the whole `Vec`) | `self.f = v;` | R2 |
| take the whole struct apart and rebuild it | `std::mem::swap(self, &mut tmp); let S { mut f } = tmp; … *self = S { f };` | R3 |
| loop over every cell of the local | invariant: length kept, prefix new, suffix `v[k] == old(self)@[k]` | R4 |
| a capped sum of two `u8` | `let s = a as u16 + b as u16; let c = if s < M { s as u8 } else { M };` | W1 |
| a `Vec` of `n` copies | `vec![0u8; n]` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

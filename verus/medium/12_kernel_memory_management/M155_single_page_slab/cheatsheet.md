# M155 · Slab on one page: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u8`/`u64`, `Vec`
and its view `v@`, `spec fn`, `proof fn`; `for` loops that push, with restated `requires` (M037);
`assert forall … implies … by { }`; `by (nonlinear_arith)` with `requires`; the allocator pattern
of E115: a `&mut self` method with `old(self)`/`final(self)`, a `Ghost<Set<nat>>` field updated in
`proof { }`, a `wf()` predicate, an `Option` result specified with `match`. **New here:** proving
`Seq::contains` by naming the index, the vstd lemmas for `(t * w) % w` and `(t * w) / w`,
nonlinear_arith with a division in its `requires` (a product bound before an exec `*`, no overlap
of two slots, rebuilding an offset from its slot), a lemma call inside an `assert forall`, and what
`Vec::pop` and `Vec::push` do to `contains`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M155` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `s.wf()` (`new`) | some slot below `nslots()` is not known to be on the free list | the witness assert (R1) inside an `assert forall` |
| postcondition not satisfied on `match r { … }` | the arm for the value returned there is not proved; the tree marks the part with ✘ | `None`: R2's lemmas inside an `assert forall` (R5). `Some`: R2's lemmas on the popped slot, R3's bound |
| assertion failed on an `assert forall` | its body does not prove the statement for an arbitrary element | the lemma call or nonlinear step for that element (R5, R4, R7), or the contains facts of R6/R8 |
| possible arithmetic underflow/overflow | an exec `*` or `+` may leave `u64`; for two variables the verifier never multiplies their bounds | a nonlinear_arith bound on the product first (R3) |
| invariant not satisfied at end of loop body (`new`) | the loop does not see the `requires`, so `i as u16 == i` is not known | restate the size bounds and `n == 4096nat / (size as nat)` in the invariant |
| assert_nonlinear_by: Resource limit (rlimit) exceeded | nonlinear_arith gave up | `(t * w) % w == 0` is one it cannot do: use R2's lemma |
| requires not satisfied (after `by (nonlinear_arith) requires`) | that fact is not known where the assert stands | prove it first, or put the fact it comes from in the `requires` instead |
| type annotations needed … `hint_please_add_suffix_on_literal` | a literal divided by a `nat` in spec code has no type | write `4096nat / z` |
| Could not automatically infer triggers for this quantifier | a `forall` over a term with arithmetic in it (`t * w`) | mark the set membership `#[trigger] s.contains(t * w)` |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))`, `old(self)` as
`mut_ref_current(old(self))`, a ghost field `s.used@` as `s.used`, `s.contains(o)` on a set as
`s.to_iset().contains(o)`, and `(m * w) as nat` as `clip(nat, m * w)`. A parameter `t` in an
`ensures` appears as `old(t)`.

---

## Part 1 · `new`

Statement: for `16 <= size <= 4096`, return a slab with that `size`, every slot free and `used`
empty. A slot `t` is the object at byte offset `t * size`; `nslots() = 4096 / size` (rounded down)
slots fit in the page. `wf()` then needs every slot `t < nslots()` on `freelist`, since `used` is
empty.

### "Every slot is on the list"

**R1 · `assert(s[k] == x);` inside an `assert forall`** changes the **context**. `s.contains(x)`
is "there is an index `i` with `s[i] == x`". The verifier proves such an exists only from a term
that names the index, and nothing in a bare `contains` goal does. Writing the entry `s[k]` once
gives it the witness. Placeholders: a byte list `s: Seq<u8>` of length 50 whose entry `k` is
`2 * k`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(s[k as int] == (2 * k) as u8);` | ✗ assertion `assert forall\|k: nat\| k < 50 implies #[trigger] s.contains((2 * k) as u8) by {` |

In the exercise the loop leaves `freelist@[k] == k` for every `k < n`. The `assert forall` over
slots `k < s.nslots()` names `s.freelist@[k as int]`. The cast `k as u16` is exact because
`k < 4096`.

## Part 2 · `alloc`

Statement: `alloc` keeps `wf()` and `size`. It returns `Some(off)`: `off % size == 0`,
`off + size <= 4096`, `off` not in `used` before, the object `[off, off + size)` overlapping no
object `[o, o + size)` with `o` in `used`, and `used` grown by exactly `off`. Or it returns `None`
only when every slot `t < nslots()` has `t * size` in `used`, and then nothing changes.

The guide's objects are tiles on a board 1000 units long, of width `w` (a variable, `w > 0`). Tile
`t` starts at `t * w`. A position `p` is a tile start when `p % w == 0`, and then it starts tile
`p / w`.

### Slot offsets: the div/mod facts

**R2 · `lemma_mod_multiples_basic(t, w)` and `lemma_div_by_multiple(t, w)`** change the
**context**: afterwards `(t * w) % w == 0` and `(t * w) / w == t` are known. Both are in
`vstd::arithmetic::div_mod`, take `int` arguments (`t as int`), and require `w > 0`. With a literal
width the verifier knows both facts by itself. With a variable `w` it knows neither, and
nonlinear_arith runs out of resources on the `%` one. Placeholders: tile `t: nat`, width `w: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert((t * 96) % 96 == 0 && (t * 96) / 96 == t);` | ✓ known |
| probe `assert((t * w) % w == 0) by (nonlinear_arith) requires w > 0;` | ✗ out of resource `assert((t * w) % w == 0) by (nonlinear_arith) requires w > 0;` |
| off R2 `lemma_mod_multiples_basic(t as int, w as int);` | ✗ postcondition `(t * w) % w == 0,` · ✘ `clip(nat, old(t) * old(w)) % old(w) == 0` |
| off R2 `lemma_div_by_multiple(t as int, w as int);` | ✗ postcondition `(t * w) / w == t,` · ✘ `clip(nat, old(t) * old(w)) / old(w) == old(t)` |

In the exercise these give `off % size == 0` and `off / size == k` for the popped slot `k`, and
then freshness follows from `wf()`: slot `k` was on the free list, so `off` was not in `used`.

### The product bound

**R3 · `assert(t * w + w <= 1000) by (nonlinear_arith) requires t < m, m == 1000nat / (w as nat), w > 0;`**
changes the **context** before an exec product. `m = 1000 / w` tiles fit on the board, and the
assert says tile `t < m` ends inside it. nonlinear_arith may have the division in its `requires`.
The exec `t * w + w` multiplies two variables, and the verifier never multiplies bounds on its
own, so the overflow goal needs exactly this fact. Placeholders: `t, w: u64`, the ghost
`m = 1000nat / (w as nat)`.

| Experiment | Verifier |
|---|---|
| probe `assert(t * w + w <= 1000);` | ✗ unknown |
| off R3 `assert(t * w + w <= 1000) by (nonlinear_arith) requires t < m, m == 1000nat / (w as nat), w > 0;` | ✗ overflow `t * w + w` · ✗ postcondition `e <= 1000,` · ✘ `clip(u64, t * w) + w < 18446744073709551616` |

Two overflow errors appear, one for the `*` and one for the `+`, both on `t * w + w`.

### No overlap

**R4 · `assert(a * w + w <= b * w || b * w + w <= a * w) by (nonlinear_arith) requires a != b, w > 0;`**
changes the **context**: two different tiles do not overlap, one ends before the other starts. The
verifier does not multiply `a != b` through by `w` on its own. Placeholders: tiles `a, b: nat`,
width `w: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(a * w + w <= b * w \|\| b * w + w <= a * w) by (nonlinear_arith) requires a != b, w > 0;` | ✗ postcondition `a * w + w <= b * w \|\| b * w + w <= a * w,` |

In the exercise the other object `o` is known only through `wf()`: `o % z == 0` and `o / z` is a
slot not on the free list, so `o / z != k`. Those two facts can go straight into the `requires`;
nonlinear_arith knows `o == z * (o / z) + o % z`.

### A lemma for every element

**R5 · a lemma call inside `assert forall|t| R(t) implies #[trigger] P(t) by { … }`** changes the
**context** for every `t` at once. The body proves `P(t)` for one arbitrary `t`, here by calling
R2's lemma on that `t`, and afterwards the `forall` is known. A `forall` over `t * w` needs a
`#[trigger]`: Verus picks none for a term with arithmetic in it. Placeholders: `marks: Set<nat>`,
the tile starts below 1000.

| Experiment | Verifier |
|---|---|
| off R5 `lemma_mod_multiples_basic(t as int, w as int);` | ✗ assertion `assert forall\|t: nat\| t * w < 1000 implies #[trigger] marks.contains(t * w) by {` |

The `None` arm of the exercise is this shape, with both of R2's lemmas in the body.

### Popping the free list

**R6 · `assert(old(v)@ =~= v@.push(x));` after `let x = v.pop().unwrap();`** changes the
**context**. `pop` says `v@` is `old(v)@` without its last element and `x` was that element. The
assert restates it as "`old(v)@` is `v@` with `x` pushed". That links `old(v)@.contains(y)` to
`y == x || v@.contains(y)`. With `no_duplicates` on the old list, `x` is not on the new one (the
probe). Placeholders: a byte list `v: &mut Vec<u8>`, non-empty, with no duplicates.

| Experiment | Verifier |
|---|---|
| probe `assert(!v@.contains(x));` | ✓ known |
| off R6 `assert(old(v)@ =~= v@.push(x));` | ✗ postcondition `forall\|y: u8\| #[trigger] old(v)@.contains(y) <==> y == x \|\| final(v)@.contains(y),` · ✘ `(mut_ref_future(old(v))).view().contains(y)` |

Test `self.freelist.len() == 0` before popping. `pop()` on an empty `Vec` returns `None` but does
not give `*final(self) == *old(self)`, so a `match self.freelist.pop()` fails the `None` arm.

### Rebuilding an offset from its slot

**R7 · `assert(p == t * w) by (nonlinear_arith) requires p % w == 0, p / w == t, w > 0;`** changes
the **context**: it rebuilds a tile start from its tile number. nonlinear_arith knows the division
equation `p == w * (p / w) + p % w` for a variable `w`. It starts from its `requires` alone, so the
other product facts in the context cannot get in its way (see Traps). Placeholders: `p, t, w: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(p == t * w);` | ✗ unknown |
| off R7 `assert(p == t * w) by (nonlinear_arith) requires p % w == 0, p / w == t, w > 0;` | ✗ postcondition `p == t * w,` |

### Worked combination

**W1 · R2 + R5 + R7:** one more tile. `marks` holds the starts of tiles `0 .. m - 1` and `more`
those of tiles `0 .. m`, both as "`p % w == 0` and `p / w` in range". Then `more` is `marks` with
`m * w` inserted. R2's lemmas show that `m * w` is in `more`. The `assert forall` compares the two
sets at every `p`, and inside it an `if` picks the one case the verifier cannot settle alone: `p`
starts tile `m`, so `p == m * w` (R7). The `ensures` equality of sets is then proved member by
member, with no `=~=` line.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mod_multiples_basic(m as int, w as int);` | ✗ assertion `assert forall\|p: nat\| #[trigger] more.contains(p) <==> marks.insert(m * w).contains(p) by {` · ✘ `more.to_iset().contains(p)` |
| off W1 `lemma_div_by_multiple(m as int, w as int);` | ✗ assertion `assert forall\|p: nat\| #[trigger] more.contains(p) <==> marks.insert(m * w).contains(p) by {` · ✘ `more.to_iset().contains(p)` |
| off W1 `assert(p == m * w) by (nonlinear_arith) requires p % w == 0, p / w == m, w > 0;` | ✗ assertion `assert forall\|p: nat\| #[trigger] more.contains(p) <==> marks.insert(m * w).contains(p) by {` · ✘ `marks.insert(clip(nat, m * w)).to_iset().contains(p)` |

W1 has no free list. In the exercise, membership in `used` also depends on the slot being off
`freelist`, through the cast `(o / z) as u16`, so the hard case reads "the slot of `o` casts to the
popped `s`". Combining that with R6 is yours.

## Part 3 · `free`

Statement: for an `off` in `used`, `free(off)` keeps `wf()` and `size` and leaves
`used == old used.remove(off)`. Freeing twice breaks the precondition, so a double free is not
handled here.

### Pushing onto the free list

**R8 · `broadcast use lemma_seq_contains_after_push;`** (`vstd::seq_lib`) changes the **context**:
from that line on, `s.push(x).contains(y) <==> x == y || s.contains(y)` is known for every `s`,
`x`, `y` that appear. Without it the verifier cannot show that a `y` that is neither on the old list
nor equal to `x` is missing from the new one. Placeholders: `v: &mut Vec<u8>`, a byte `x`.

| Experiment | Verifier |
|---|---|
| off R8 `broadcast use lemma_seq_contains_after_push;` | ✗ postcondition `forall\|y: u8\| #[trigger] final(v)@.contains(y) <==> old(v)@.contains(y) \|\| y == x,` · ✘ `y == old(x)` |

### Worked combination

**W2 · R6 + R8:** move the last byte of `a` onto `b`. Every byte that was on one of the two lists is
still on one of them, and no new byte appears: R6 for the pop, R8 for the push.

| Experiment | Verifier |
|---|---|
| off W2 `assert(old(a)@ =~= a@.push(x));` | ✗ postcondition `#[trigger] final(a)@.contains(y) \|\| #[trigger] final(b)@.contains(y),` · ✘ `(mut_ref_future(old(b))).view().contains(y)` |
| off W2 `broadcast use lemma_seq_contains_after_push;` | ✗ postcondition `#[trigger] final(a)@.contains(y) \|\| #[trigger] final(b)@.contains(y),` · ✘ `(mut_ref_future(old(b))).view().contains(y)` |

In the exercise, `free`'s set clause is W1's shape again after an R8 push: the hard case is an `o`
whose slot casts to `s = off / size`, and then `o == off` by R7, with `off % z == 0` and
`o / z == off / z` in the `requires`.

## Traps

- **A literal divided by a `nat` needs a suffix** in spec code: `4096 / z` gives "type annotations
  needed"; write `4096nat / z`. The spec's `nslots()` is written that way.
- **nonlinear_arith cannot prove `(t * w) % w == 0`** for a variable `w` (it runs out of
  resources). Call R2's lemmas.
- **A lemma's product facts in the context can block a later nonlinear step.** Measured on the
  guide's W1: with R2's lemmas on `(m, w)` called in the function body,
  `lemma_fundamental_div_mod(p as int, w as int)` no longer proves `p == m * w` from `p % w == 0`
  and `p / w == m`; without them it does. nonlinear_arith with the facts in its `requires` (R7)
  starts clean and works in both cases.
- **The verifier never multiplies two bounds.** `s as u64 * self.size` with `s < nslots()` and
  `size <= 4096` known still gives "possible arithmetic underflow/overflow". Assert the product
  bound with nonlinear_arith first (R3).
- **Pop only a non-empty list.** Test `self.freelist.len() == 0` and return `None` before popping:
  after a `pop()` that returns `None` the verifier does not know `*final(self) == *old(self)`.
- **Always `None` does not pass.** The `None` arm demands that every slot's offset is in `used`,
  which fails while the free list holds a slot.
- **The slot casts `k as u16` and `(o / z) as u16` are exact** with no assert: `4096 / z <= 4096`
  is known for `z > 0`, so every slot is below `2^16`.
- **The loop in `new` does not see the `requires`.** Restate `16 <= size <= 4096` and
  `n == 4096nat / (size as nat)`, or `i as u16 == i` is unknown and the entry invariant fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x` is on a list, from an entry | `assert(s[k as int] == x);` inside the `assert forall` | R1 |
| `(t * z) % z == 0`, `(t * z) / z == t` | `lemma_mod_multiples_basic(t as int, z as int); lemma_div_by_multiple(t as int, z as int);` | R2 |
| bound a product before exec `*` | `assert(k * z + z <= N) by (nonlinear_arith) requires k < n, n == Nnat / z, z > 0;` | R3 |
| two slots do not overlap | `assert(a * z + z <= b * z \|\| b * z + z <= a * z) by (nonlinear_arith) requires a != b, z > 0;` | R4 |
| a lemma for every element | `assert forall\|t: nat\| R(t) implies #[trigger] s.contains(t * z) by { lemma(t, z); }` | R5 |
| what `pop` did to `contains` | `let x = v.pop().unwrap(); assert(old(v)@ =~= v@.push(x));` | R6 |
| offset from its slot | `assert(o == k * z) by (nonlinear_arith) requires o % z == 0, o / z == k, z > 0;` | R7 |
| what `push` did to `contains` | `broadcast use lemma_seq_contains_after_push;` | R8 |
| re-prove a set clause after a change | `assert forall\|o: nat\| #[trigger] used.contains(o) <==> … by { if <the hard case> { … } }` | W1 |
| record / forget an offset | `proof { self.used@ = self.used@.insert(off as nat); }` / `.remove(off as nat)` | E115 |
| short names for proofs | `let ghost z = self.size as nat;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

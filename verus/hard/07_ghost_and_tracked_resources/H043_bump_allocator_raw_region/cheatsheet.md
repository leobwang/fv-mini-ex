# H043 · Bump allocator over a raw region with marks: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `int`/`nat` and `as`,
overflow checks on exec arithmetic, `old(x)`/`final(x)` for `&mut` parameters. From E071, M086
and M087: tracked values, `let tracked`, `proof { }` blocks, a `Tracked<T>` field in an exec
struct with a `wf()` predicate, changed in place through `.borrow_mut()` (M087 R2) and refilled
with `s.f = Tracked(v)` (M089 R2). From M091: the raw permission `PointsToRaw` (`split`, `join`,
`empty`, `is_range`) and `Set::range`. From M095: a `Tracked` inside an `Option` result, unwrapped
after the `match` (E0532). Arithmetic: `lemma_fundamental_div_mod` (E030),
`lemma_mod_multiples_basic` (M027), `by (nonlinear_arith) requires` (E017), and the
`n <= cap - used` test (E005). Entries R2, R3, R4, R6, R7, R8 and R9 are reminders of those, on
this problem's objects. **New here:** moving a tracked value out from behind `&mut` with
`vstd::modes::tracked_swap` and a blank in its place (R1; H040 only mentioned it), and with it
splitting or joining a permission that lives in a `Tracked` field (W1);
`lemma_div_multiples_vanish_fancy` (R5); rounding **up** to a multiple of a variable, with the
usize sums around it kept from overflowing without a wider type (`u128` and `i128` are banned).

**The model.** A `PointsToRaw` (from `vstd::raw_ptr`) is the permission to use a set of byte
addresses, `p.dom()`, all inside one allocation, `p.provenance()`. Both are **uninterpreted**:
what is known about them comes from the `ensures` of `empty`, `split` and `join`.
`p.is_range(s, n)` says `p.dom()` is exactly `[s, s + n)`. A **bump allocator** owns one region
`[base, end)` and a pointer `top`: `[base, top)` has been handed out, `[top, end)` is free, and
the field `rest` holds the permission for the free part (`wf()`). Allocating moves `top` up; a
**mark** is a saved `top`, and releasing to a mark gives back everything allocated since, in one
permission, and moves `top` down again. `align_up(x, a) = (x + a - 1) / a * a` is `x` rounded up
to a multiple of `a` (for `x >= 0`, `a >= 1`): `align_up(13, 8) == 16`, `align_up(16, 8) == 16`.
A block of `size` bytes aligned to `align` starts at `a = align_up(top, align)`; the bytes
`[top, a)` in front of it are **padding**, handed out with the block. `align` is any value in
`1..=4096`, not only a power of two (Rust's `Layout` requires one), so bit-mask tricks such as
`(x + a - 1) & !(a - 1)` do not apply. Every permission handed out (`chunk`) or taken back (`p` in
`release_to`) has the region's provenance, `prov()`: the spec says so in both directions.

**The guide's objects.** The guide does not use `Bump`. Its struct is a **Spool**
`{ from: usize, to: usize, left: Tracked<PointsToRaw> }`, a reel of ribbon modeled as a raw
region: the addresses `[from, to)` are still on the reel and `left` is the permission for exactly
those addresses. Its predicate `s.ok()` (the Spool's `wf()`) says `from <= to` and
`left@.is_range(from, to - from)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H043` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()` (✘ on `rest.is_range(..)`) | the permission left in `self.rest` does not cover `[top, end)`: the blank from `take_all` is still there, a piece was not joined, or `top` was not moved | put the right permission back (R3) and set `top` |
| postcondition not satisfied on the `r matches Some((a, chunk))` clause, ✘ `a % old(align) == 0` | the verifier does not know that `align_up(..)` is a multiple of `align` | call `lemma_align_up` in a `proof { }` block (R7 proves that part) |
| postcondition not satisfied on a fact about `x / d` or `x % d` | division by a variable: only bounds are known | the div_mod lemmas (R4, R5, R7), with products put in their shape (R6) |
| possible arithmetic underflow/overflow on `top + pad` or `top + align` | an exec sum may pass `usize::MAX`; with a ✘ for `4294967296` and one for `18446744073709551616`, the two possible widths of `usize` | compare against a difference instead (R8) |
| precondition not satisfied at `release_to` (✘ on `is_range`) | the permission given back is not exactly `[m, top)`: a chunk was dropped, or not joined | join the chunks (M091 R5) |
| postcondition not satisfied on the `r matches Some((h, a, both))` clause (✘ on `both.is_range(..)`) | `alloc_pair` returned only one of the two chunks | join them first (M091 R5) |
| postcondition not satisfied on `r is None ==> final(b).top == old(b).top` | the header was allocated, the body did not fit, and the header was not given back | `release_to(m, ..)` in that arm |
| precondition not satisfied at `split` (vstd's `raw_ptr.rs`) | the permission is not known to cover the range: often it is still the blank, before the swap | swap first (R1, R2) |
| ``E0507 cannot move out of `self.rest` which is behind a mutable reference`` | `let Tracked(all) = self.rest;` in a fn that only borrows `self`: that would leave `self` without its permission | lend the field (R2) and swap the permission out (R1) |
| E0507 `cannot move out of a shared reference` | `let Tracked(all) = &self.rest;`: rustc's "consider borrowing here" help for the error above. The pattern `Tracked(all)` still moves; the further `clone` help does not apply, since a tracked value is never copied | `.borrow_mut()` (R2), not a pattern |
| E0507 `cannot move out of a mutable reference` | `self.rest.borrow_mut().split(..)`: `split` takes the permission by value, and a borrow only lends it | swap it out first (R1), then split the owned value |
| ``E0507 cannot move out of `*slot` which is behind a mutable reference`` | `let tracked p = *slot;` in a proof fn with `tracked slot: &mut PointsToRaw` | `vstd::modes::tracked_swap` (R1) |
| ``E0425 cannot find function `tracked_swap` `` | it is not in the prelude | the full path `vstd::modes::tracked_swap(..)` (R1) |
| cannot call function `vstd::modes::tracked_swap` with mode proof | the swap was written as an exec statement | put it in `proof { }` (R2) |
| expression has mode spec, expected mode proof | `self.rest@.split(..)` or `p.join(self.rest@)`: `@` is a spec copy, not the tracked value | lend the field with `.borrow_mut()` (R2) |
| cannot take mutable borrow of ghost-mode place | `take_all(&mut self.rest@)` | `take_all(self.rest.borrow_mut())` (R2) |
| E0532 ``expected tuple struct or tuple variant, found struct `Tracked` `` | `Some((a, Tracked(c))) =>`: a `Tracked(..)` pattern inside a tuple pattern | `Some((a, t)) => { let Tracked(c) = t; .. }` (R9) |

In the trees `old(self)` is `mut_ref_current(old(self))` and `final(self)` is
`mut_ref_future(old(self))`; a parameter `n` prints as `old(n)`, and a value computed before a
call as `tmp%`. A failed `is_range` prints as `=~=` followed by `datatype is opaque here`, which is
a note, not a separate error.

---

## Part 1 · `alloc`

Statement: with `a = align_up(top, align)`, return `None` and change nothing exactly when
`a + size > end`. Otherwise move `top` to `a + size` and return `Some((a, chunk))`, `chunk` the
permission for `[old top, a + size)` (padding included) with the region's provenance. The
milestones `lemma_align_up`, `pad_to` and `take_all` are the arithmetic and the swap.

### A tracked value behind `&mut`

**R1 · `vstd::modes::tracked_swap(a, b)`** changes the **context**: afterwards `*a` holds `b`'s
old value and `*b` holds `a`'s. It is the way to get a tracked value out from behind `&mut`: a
move (`*slot`) is E0507, so a replacement goes in its place. For a `PointsToRaw` the replacement
is a blank, `PointsToRaw::empty(prov)`. It is not in the prelude: call it by its full path, in
proof code. Placeholders: `slot` (tracked `&mut PointsToRaw`), `fresh`, `was`.

| Experiment | Verifier |
|---|---|
| off R1 `vstd::modes::tracked_swap(slot, &mut q);` | ✗ postcondition `was == *old(slot),` · ✗ postcondition `*final(slot) == fresh,` · ✘ `was == (mut_ref_current(old(slot)))` |
| probe `assert(q.dom() == old(slot).dom());` | ✓ known |

**R2 · `s.left.borrow_mut()`** changes the **context** (a reminder of M087 R2, where the lent
value was changed in place by its own method): on a `Tracked` field of a struct behind `&mut`,
it lends the tracked value to a `tracked &mut` parameter of a proof fn (here `tracked_swap`, in
the exercise `take_all`), in proof code: inside `proof { }`, or in a bare
`let tracked x = f(s.left.borrow_mut());`. Afterwards `s.left@` is the changed value. The value is
lent, never moved out. Placeholders: the Spool `s`, its field `left`, a permission `p`.

| Experiment | Verifier |
|---|---|
| off R2 `vstd::modes::tracked_swap(s.left.borrow_mut(), &mut q);` | ✗ postcondition `out@ == old(s).left@,` · ✗ postcondition `final(s).left@ == p,` · ✘ `out == (mut_ref_current(old(s))).left` |
| probe `assert(s.left@ == p);` | ✓ known |

**R3 · `s.left = Tracked(v);`** changes the **context** (a reminder of M089 R2): `s.left@ == v`
afterwards. A tracked value
the function owns goes into the field, and whatever was there is dropped (tracked values are
affine). Exec fields change by plain assignment; `ok()` may be false in between and must hold at
the end. Placeholders: `s`, `p` for `[f, t)`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.ok());` | ✗ unknown |
| off R3 `s.left = Tracked(p);` | ✗ postcondition `final(s).ok(),` · ✘ `(mut_ref_future(old(s))).ok()` |

### Division by a variable

For a divisor that is a literal, `x / 8` and `x % 8` are handled by the verifier itself. For a
variable `d` it knows only bounds (`0 <= x % d < d`); the equations come from lemmas in
`vstd::arithmetic::div_mod`, imported by name at the top of the file.

**R4 · `lemma_fundamental_div_mod(x, d)`** (requires `d != 0`; a reminder of E030) changes the
**context**: `x == d * (x / d) + x % d`. Placeholders: `x: int >= 0`, `d: int >= 1`.

| Experiment | Verifier |
|---|---|
| off R4 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `d * (x / d) <= x,` |
| probe `assert(x - x % d == d * (x / d));` | ✓ known |

**R5 · `lemma_div_multiples_vanish_fancy(q, b, d)`** (requires `0 < d`, `0 <= b < d`) changes the
**context**: `(d * q + b) / d == q`. The fact is about that exact term. `(q * d + 1) / d` is a
different term to the verifier, so first bring what you have into the shape `(d * q + b) / d`
(R6). Placeholders: `q: int >= 0`, `d: int >= 2`.

| Experiment | Verifier |
|---|---|
| off R5 `lemma_div_multiples_vanish_fancy(q, 1, d);` | ✗ postcondition `(d * q + 1) / d == q,` |
| probe `assert((q * d + 1) / d == q);` | ✗ unknown |

**R6 · `assert(F) by (nonlinear_arith) requires A;`** (a reminder of E017) changes the
**context**: `F` is known afterwards. It proves `F` from `A` alone, with nonlinear reasoning
(distributing and reordering products) that the verifier does not do by itself. The function's `requires` and earlier facts
are not visible inside: what `F` needs goes in `A`. Placeholders: `y q d: int`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(y == d * (q + 1) + 3) by (nonlinear_arith) requires y == d * q + d + 3;` | ✗ postcondition `y == d * (q + 1) + 3,` |
| probe `assert(y == d * (q + 1) + 3) by (nonlinear_arith);` | ✗ assertion `assert(y == d * (q + 1) + 3) by (nonlinear_arith);` |

**R7 · `lemma_mod_multiples_basic(k, d)`** (requires `d > 0`; a reminder of M027 R5) changes the
**context**: `(k * d) % d == 0`. Placeholders: `k: int`, `d: int >= 1`.

| Experiment | Verifier |
|---|---|
| off R7 `lemma_mod_multiples_basic(k, d);` | ✗ postcondition `(k * d) % d == 0,` |

### A size test that cannot overflow

**R8 · `n <= cap - used` instead of `used + n <= cap`** (a reminder of E005) changes the **goal
list**: exec `used + n` adds the overflow goal `used + n <= usize::MAX`, which nothing gives for an arbitrary
`n`. The subtraction asks the same question and needs only `used <= cap`, which a `requires` or
`wf()` gives. Two `✘` lines appear because `usize` may be 32 or 64 bits. Placeholders:
`used cap n: usize`.

| Experiment | Verifier |
|---|---|
| off R8 `used <= cap,` | ✗ overflow `n <= cap - used` · ✘ `0 <= cap - used` |
| probe `let bad = used + n <= cap;` | ✗ overflow `let bad = used + n <= cap;` · ✘ `used + n < 4294967296` · ✘ `used + n < 18446744073709551616` |

### Worked combinations

**W1 · R2 + R1 + R3:** snip `n` bytes off the **far** end of a Spool. The permission in `s.left`
cannot be split where it sits (`split` takes it by value): swap it out against a blank (R2, R1),
split off `[to - n, to)` (M091), put the rest back (R3), and move `to` down.

| Experiment | Verifier |
|---|---|
| off W1 `vstd::modes::tracked_swap(s.left.borrow_mut(), &mut all);` | ✗ precondition `let tracked (piece, keep) = all.split(Set::range(cut as int, s.to as int));` · ✗ postcondition `final(s).ok(),` |
| off W1 `s.left = Tracked(keep);` | ✗ postcondition `final(s).ok(),` · ✘ `(mut_ref_future(old(s))).ok()` |

Without the swap, `all` is still the blank, which covers no address, so the split's range is not
inside it.

**W2 · R4 + R6 + R7:** rounding **down** to a multiple of `d`. `x / d * d` is a multiple of `d`
(R7), at most `x` and more than `x - d` (R4). R4's equation has `d * (x / d)`, and the
postcondition `x / d * d`: R6 says they are equal.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `x - d < x / d * d <= x,` |
| off W2 `assert(x / d * d == d * (x / d)) by (nonlinear_arith);` | ✗ postcondition `x - d < x / d * d <= x,` |
| off W2 `lemma_mod_multiples_basic(x / d, d);` | ✗ postcondition `(x / d * d) % d == 0,` · ✘ `old(x) / old(d) * old(d) % old(d) == 0` |

The exercise rounds **up**: `align_up(x, a)` divides `x + a - 1`, not `x`, so after R4 it splits
on whether `x % a` is `0` and uses R5 in each case. `alloc` itself is W1's shape on the near end,
plus the padding (`pad_to`) and the `None` test (R8). Its result type is R9's.

## Part 2 · `release_to`

Statement: `p` is the permission for `[m, top)`, with the region's provenance, and
`base <= m <= top`. Take it back: afterwards `top == m` and `wf()` holds. Nothing new is needed:
swap the free part out (R2, R1), join `p` with it (M091 R5: `[m, top)` and `[top, end)` give
`[m, end)`, and the set reasoning is automatic), put the result back (R3), and set `top`.

## Part 3 · `alloc_pair`

Statement: from a mark `m`, allocate a 16-byte header aligned to 8, then a 100-byte body aligned
to 64, all or nothing. If both fit, return `Some((h, a, both))`: `h` and `a` the two block
addresses and `both` one permission for `[old top, a + 100)` (both blocks and their padding),
with `top` left at `a + 100`. If not, return `None` with `top` where it was. The result carries a
permission, so it cannot be worked out by arithmetic alone: it has to come out of `alloc`.

### Results that carry a permission

**R9 · a result `Option<(usize, Tracked<PointsToRaw>)>`** (M095 had the E0532 rule) changes the
**context** of the caller only through the callee's `ensures`: `r is Some`, and
`r matches Some((a, t)) ==> P(a, t)` with `t@` the permission. The callee builds it as
`Some((a, Tracked(c)))` (in the exercise also a triple, `Some((h, a, Tracked(c)))`). The caller
matches on `Some((a, t))` and unwraps with `let Tracked(c) = t;`: a `Tracked(c)` pattern inside
the tuple pattern is E0532. Placeholders: `k: usize`, `p` for `[k, k + 16)`.

| Experiment | Verifier |
|---|---|
| off R9 `r is Some,` | ✗ postcondition `ok,` |
| off R9 `r matches Some((a, t)) ==> a == k + 8 && t@.is_range(a as int, 8),` | ✗ postcondition `ok,` |
| probe `assert(c.dom().contains(a + 7));` | ✓ known |
| probe `assert(c.dom().contains(k as int));` | ✗ unknown |

Without `r is Some`, the `None` arm may run and returns `false`. Without the `matches` clause,
nothing is known about `a`.

In `alloc_pair`, the arm where only the first `alloc` succeeded must undo it: its chunk alone
covers `[m, top)`, and `release_to(m, ..)` takes it back. Where both succeeded, the two chunks are
joined (M091 R5) into the one permission the result carries. A tracked value that is dropped is
not an error by itself: the `top` postcondition (first case) or the result's `is_range` (second
case) is what fails.

## Traps

- **`split` and `join` take permissions by value.** A permission in a field behind `&mut` cannot
  be split in place: swap it out against a blank first (R1, R2), and put the result back (R3).
- **`@` is a spec copy.** `self.rest@` can be read in specs, never split, joined or lent.
- **`tracked_swap` is not in the prelude**: `vstd::modes::tracked_swap(..)`, inside `proof { }`.
- **`take_all` leaves a blank in the field.** Forgetting `self.rest = Tracked(..)` is not an
  error at once; `final(self).wf()` fails at the end.
- **Overflow.** `top + pad + size` and `top + align - 1` can pass `usize::MAX` even when the
  answer is `None` or `Some`; compare against `end - top` (R8). With `pad < align` and the room
  test passed, `top + pad` and `top + pad + size` are safe.
- **The None case must be exact.** `None` exactly when `align_up(top, align) + size > end`: a
  shortcut such as "None when `top + align - 1` would overflow" is wrong. `top` may already be
  aligned, and even an unaligned `top` can have its next multiple at or below `usize::MAX` while
  `top + align - 1` overflows (e.g. `align = 3`, `top = usize::MAX - 1`, `end = usize::MAX`,
  `size = 0`: `usize::MAX` is a multiple of 3 on both widths).
- **Division by a variable** is not unfolded by the verifier (R4–R7), and a lemma's fact is about
  its exact term: put `x + a - 1` in the shape `a * q' + b` first (R5, R6). Even `q * a` and
  `a * q` may need R6 to be seen as equal (W2).
- **`Tracked(..)` patterns do not nest** inside a tuple pattern (E0532): bind `t`, then
  `let Tracked(c) = t;` (R9).
- **Tracked values can be dropped.** A chunk that is never given back makes the `release_to`
  precondition or the `top` postcondition fail, not the drop.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take a tracked value from behind `&mut` | `let tracked mut q = PointsToRaw::empty(prov); vstd::modes::tracked_swap(slot, &mut q);` | R1 |
| lend a Tracked field to a proof fn | `proof { f(s.left.borrow_mut()); }` or `let tracked x = f(s.left.borrow_mut());` | R2 |
| put a tracked value into a field | `s.left = Tracked(v);` | R3 |
| `x == d * (x / d) + x % d` | `lemma_fundamental_div_mod(x, d);` | R4 |
| `(d * q + b) / d == q` for `0 <= b < d` | `lemma_div_multiples_vanish_fancy(q, b, d);` | R5 |
| distribute or reorder products | `assert(F) by (nonlinear_arith) requires A;` | R6 |
| `(k * d) % d == 0` | `lemma_mod_multiples_basic(k, d);` | R7 |
| "does n more fit?" without overflow | `n <= cap - used` (with `used <= cap`) | R8 |
| return a value and a permission | `Some((a, Tracked(c)))`; ensures `r matches Some((a, t)) ==> … t@ …` | R9 |
| use such a result | `Some((a, t)) => { let Tracked(c) = t; … }` | R9 |
| cut a range off a raw permission / glue two | `p.split(Set::range(lo, hi))` / `a.join(b)` | M091 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

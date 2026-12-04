# M144 · Little-endian loads and stores with traps: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `spec fn`, enums, `Vec`
and its view `v@`, `&mut` parameters with `old`/`final`, `u16`/`u32`. E111's
`assert(F) by (bit_vector) requires A;` (the bit-vector solver proves `F` about `&`, `|`, `<<`,
`>>` from its own `requires` only), E112's `signed(x)` convention, and E062's `Result`.
**New here:** early returns that must match a spec's trap order; a range test that cannot
overflow; a bit-vector fact that names a spec fn; the bound of a masked value; a bit-vector fact
with variable shift amounts; an `assert forall` that proves a view equality index by index after
a `set`.

**The model.** RV32I has loads `LW` (32 bits), `LB` (8 bits, sign-extended to 32) and the store
`SB` (the low 8 bits of a register), on a byte-addressed little-endian memory: the byte at the
lowest address is the least significant. The ISA sees `MEM = 4096` bytes. A real data RAM is
word-wide: it reads and writes 32-bit words, and a byte store writes one byte lane of a word
under a byte enable (a mask), leaving the other three lanes alone. Here the RAM `m` holds 1024
`u32` words; `lane(x, k)` is the value of bits `8k..8k+7` of the word `x` (a `u32` below
`0x100`), and `bytes(m@)` is the sequence of byte values the ISA sees, as `nat`s: byte `i` is
`lane(m@[i / 4], i % 4)`. `lw_spec(b, a)` is the little-endian
value of the four bytes `b[a..a+4]`, and `sext8(x)` the byte `x` read as signed. A trap is
**precise**: the access does nothing and reports why. The ISA leaves misaligned accesses to the
execution environment (they may complete, or trap as misaligned or as an access fault); this
machine traps them. A word access at `a` is `Misaligned` when `a % 4 != 0`, else an
`AccessFault` when `a > MEM - 4`; a byte access is an `AccessFault` when `a >= MEM`. `word_trap(a)` and `byte_trap(a)` return that trap, or `None` for a good address.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M144` checks that.
To try a step of the exercise, copy `problem.rs` and run `tools/check-file <copy>` on the copy.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on an `ensures match fault(…) { … }`, pointing at a `return` | that return gives the wrong arm: a check is missing, or two checks are in the wrong order (R1) | the checks in the spec's order |
| postcondition not satisfied, ✘ on `r.0 == spec_fn(…)` | the value is right but the ordinary solver cannot see it: it does not read `>>` and `&` | a bit-vector fact (R3) |
| possible arithmetic underflow/overflow on a range test such as `i + 2 > 64` | the test itself is an exec `+` | compare with a constant: `i > 62` (R1) |
| possible arithmetic underflow/overflow on `n * K` or `n + K`, `n` a masked value | outside bit_vector a masked value has no known bound | its bound as a bit-vector fact (R2) |
| possible bit shift underflow/overflow (✘ `s < 16`) | an exec `x >> s` needs the shift amount below the width | a `requires` on `s`, or compute `s` so its range is known (`8 * (p % 2)`) |
| postcondition not satisfied after `(e) as u8`, `e` a masked value | the cast is a clip, and the solver does not know that `e` fits | its bound as a bit-vector fact (W2) |
| error[E0282]: type annotations needed (cannot infer type) on `0xFF << s` inside `by (bit_vector)` | a literal under `<<` with nothing to fix its width | type the literal: `0xFFu16 << s` (R4) |
| bitvector assertion not satisfied | the fact is false for some values of its variables, often a shift amount the function's `requires` restrict but the assert's own `requires` do not | restate the range in the assert's `requires` (R4) |
| assertion failed on an `assert forall … by { … }` | the block does not prove the body for some index | the fact for the case that is missing (R5) |
| assertion failed on a plain `assert` about `>>`, `&` | the ordinary solver does not know what they compute | add `by (bit_vector)` (R3) |
| precondition not satisfied at `t[i]` or `t.set(i, …)` | the index is not known to be in range: a trap check is missing | the check (R1) |

In the ✔/✘ tree a parameter `a` prints as `old(a)`, `r->Ok_0` as `r.0`, `x as u8` as
`clip(u8, x)`, and `final(m)`/`old(m)` of a `&mut` parameter as `mut_ref_future(old(m))`/
`mut_ref_current(old(m))`.

---

## Part 1 · `lw`

Statement: return the trap `word_trap(a)` gives, or else `Ok` of the word at `a`, which must
equal `lw_spec(bytes(m@), a)`, the little-endian value of the four bytes the ISA sees there.

### Traps as early returns

**R1 · `if c { return Err(f); }`** against an `ensures match fault(i) { Some(f) => r == Err(f),
None => r is Ok && … }` changes the **goal list**: each `return` proves only the arm for the
value it returns, knowing the conditions that led to it. So the checks must come in the spec's
order: when `i` is odd and also too large, the spec says `Odd`, and a range check placed first
returns `Range` (first probe). A missing range check shows up first as an index out of range,
where the table is read. The check itself must not overflow: `i + 2 > 64` is an exec `+` on
`u16` (second probe); `i > 62` compares with a constant. Placeholders: the table `t: &Vec<u16>`
of 64 entries read in pairs, `Fault { Odd, Range }`, `pair_fault(i)`.

| Experiment | Verifier |
|---|---|
| probe `if i > 62 { return Err(Fault::Range); }` | ✗ postcondition `if i > 62 { return Err(Fault::Range); }` · ✘ `r.0 == f` |
| off R1 `if i % 2 != 0 { return Err(Fault::Odd); }` | ✗ postcondition `Ok((t[i as usize], t[(i + 1) as usize]))` · ✗ postcondition `if i > 62 { return Err(Fault::Range); }` · ✘ `!(r is Ok)` |
| probe `if i + 2 > 64 { return Err(Fault::Range); }` | ✗ overflow `if i + 2 > 64 { return Err(Fault::Range); }` · ✘ `i + 2 < 65536` |
| off R1 `if i > 62 { return Err(Fault::Range); }` | ✗ precondition `Ok((t[i as usize], t[(i + 1) as usize]))` |

Without the `Odd` check, an odd `i` either reaches `Ok` or meets the range check and returns
`Range`: both returns fail. The last row has two failures on the same line, one per index.

### A word is the sum of its parts

**R3 · `assert(x == part(x, 0) + 0x100 * part(x, 1)) by (bit_vector);`** changes the **context**.
A bit-vector fact may name a spec fn: the bit-vector solver unfolds `part`'s body, shifts and
mask, by itself. Spec `+` and `*` are `int` inside `bit_vector` too, so the
sum cannot wrap, and outside the fact means exactly what it says. The view does the rest by
itself: `parts(w)[2c + k]` unfolds to `part(w[c], k)` (second probe), so one fact about the
cell `x` closes the proof. The same fact without `by (bit_vector)` is unknown (first probe).
Placeholders: `w: Seq<u16>`, `part(x, k)` = the value of bits `8k..8k+7` of `x`, `parts(w)`
two part values per cell (as `nat`s), `c` a cell index.

| Experiment | Verifier |
|---|---|
| probe `assert(x == part(x, 0) + 0x100 * part(x, 1));` | ✗ unknown |
| probe `assert(parts(w)[2 * c + 1] == part(x, 1));` | ✓ known |
| off R3 `assert(x == part(x, 0) + 0x100 * part(x, 1)) by (bit_vector);` | ✗ postcondition `w[c] == parts(w)[2 * c] + 0x100 * parts(w)[2 * c + 1]` |

In the exercise the word has four lanes, with weights `1`, `0x100`, `0x1_0000`, `0x100_0000`.

## Part 2 · `lb`

Statement: return the trap `byte_trap(a)` gives, or else `Ok(r)` with `signed(r)` equal to the
byte at `a` read as signed, `sext8(bytes(m@)[a])`.

### The bound of a masked value

**R2 · `assert((x >> s) & 0xF < 0x10) by (bit_vector);`** changes the **context**. Outside
`bit_vector` the solver knows nothing about what `&` computes, not even that a masked value is
small (the probe). The bound is a bit-vector fact; afterwards the ordinary solver uses it, here
for the overflow goal of `n * 0x1000`. A narrowing cast `as u8` needs the same bound to keep the
value (W2), so holding a masked value in a smaller type does not avoid the bound. Placeholders: `x s: u16` with `s < 16`, `n = (x >> s) & 0xF`.

| Experiment | Verifier |
|---|---|
| probe `assert(n < 0x10);` | ✗ unknown |
| off R2 `assert((x >> s) & 0xF < 0x10) by (bit_vector);` | ✗ overflow `n * 0x1000` · ✘ `n * 4096 < 65536` |

The exec shift `x >> s` is a goal of its own, `s < 16`; that is what the `requires` is for.

## Part 3 · `sb`

Statement: return the trap `byte_trap(a)` gives, with `m` unchanged; or else `Ok(())`, with the
ISA's bytes equal to the old bytes with byte `a` replaced by the low byte of `v`.

### A fact with shift amounts that are variables

**R4 · `assert(F) by (bit_vector) requires s == 0 || s == 8, t == 0 || t == 8;`** changes the
**context**: a bit-vector fact about shifts by variables holds only for the shift amounts that
pick a part, and its `requires` must say so. The function's own `requires` do not reach the
bit-vector solver (E111): restate them in the assert. Here the fact says what clearing part `s`
of a cell does to part `t`: `0` if `t == s`, the old part otherwise. Without either `requires`
the fact is false (`t = 4` reads half of each part), and the failure is "bitvector assertion not
satisfied". The mask's literal carries its width, `0xFFu16 << s`: inside `bit_vector` nothing
else fixes it, and an untyped `0xFF << s` is a compile error, `error[E0282]: type annotations
needed` ("cannot infer type"). In exec code the same untyped mask compiles. Placeholders:
`x s t: u16`, the mask `!(0xFFu16 << s)`.

| Experiment | Verifier |
|---|---|
| off R4 `s == 0 \|\| s == 8,` | ✗ assertion `assert(((x & !(0xFFu16 << s)) >> t) & 0xFF == if t == s { 0 } else { (x >> t) & 0xFF }) by (bit_vector)` |
| off R4 `t == 0 \|\| t == 8,` | ✗ assertion `assert(((x & !(0xFFu16 << s)) >> t) & 0xFF == if t == s { 0 } else { (x >> t) & 0xFF }) by (bit_vector)` |

### A view equality, index by index

**R5 · `assert forall|j: int| 0 <= j < n implies #[trigger] V(w@)[j] == V(o).update(p, e)[j] by
{ if j / 2 == p / 2 { … } }`** changes the **context**: it proves the two views equal at every
index, after which the `==` in the `ensures` follows by itself. Without it the equality is
unknown (first probe). After `w.set(i, y)` only cell `i` changed. For an index `j` in another
cell, `set`'s own facts are enough (the probe in the `else` branch). For `j` in cell `i`, the
block needs a fact about part `j` of the new cell, here the call of R4's lemma with `t` the shift
of `j`'s part. Placeholders: `parts(w)`, the old view `o` (a `let ghost` of `old(w)@`), the
cleared part `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(parts(w@) =~= parts(o).update(p as int, 0nat));` | ✗ unknown |
| off R5 `r4_clear(x, s, (8 * (j % 2)) as u16);` | ✗ assertion `parts(w@)[j] == parts(o).update(p as int, 0nat)[j]` |
| probe `assert(w@[j / 2] == o[j / 2]);` | ✓ known |

In the exercise the cell is a word with four lanes, the stored word both clears a lane and ORs
in a new one, and the fact can be an inline bit-vector assert instead of a lemma call.

### Worked combinations

**W1 · R1 with a `&mut` table:** the checks come before the write, so on every `Err` return the
table is the old one and `final(t)@ == old(t)@` needs nothing. The probe writes first: then all
three returns fail, each on its arm's equality of the table.

| Experiment | Verifier |
|---|---|
| probe `t.set(0, v);` | ✗ postcondition `if i % 2 != 0 { return Err(Fault::Odd); }` · ✗ postcondition `if i > 62 { return Err(Fault::Range); }` · ✗ postcondition `Ok(())` · ✘ `(mut_ref_future(old(t))).view() =~= (mut_ref_current(old(t))).view()` |
| off W1 `if i % 2 != 0 { return Err(Fault::Odd); }` | ✗ postcondition `Ok(())` · ✗ postcondition `if i > 62 { return Err(Fault::Range); }` · ✘ `!(r is Ok)` |
| off W1 `if i > 62 { return Err(Fault::Range); }` | ✗ precondition `t.set(i as usize, v);` · ✗ postcondition `Ok(())` |

**W2 · R2 for a narrowing cast:** read part `p` of the cells as a `u8`, from cell `p / 2`
shifted by `8 * (p % 2)`. The view's part is a `u16` value, and the cast `as u8` keeps it only
when the value is known to fit: that is the masked value's bound (R2). Without it the
postcondition fails, though the code is right.

| Experiment | Verifier |
|---|---|
| off W2 `assert((x >> s) & 0xFF < 0x100) by (bit_vector);` | ✗ postcondition `b == parts(w@)[p as int]` |

The exercise: `lw` is R1 + R3, `lb` is R1 + R2 (or W2, if the byte is cast `as u8`) with W2's
steering, `sb` is W1 + R4 + R5.

## Traps

- **Range tests overflow.** `a + 4 > MEM` is an exec `+` on `u32` that wraps near `2^32`;
  compare with the constant `MEM - 4` (R1).
- **Trap order is part of the spec.** A misaligned address that is also out of range must
  report `Misaligned`: test alignment first (R1).
- **Check before you write.** The trap arm says memory is unchanged; a write before the check
  breaks it (W1).
- **A masked value needs its bound however you hold it.** Kept wide, the next `+` is an
  overflow goal (R2); cast to a smaller type, the cast keeps the value only if it fits (W2).
- **Sign fill with `+`, not `|`.** The ordinary solver reads `b + K` but not `b | K`: with `|`
  the postcondition fails unless you add a bit-vector fact for it.
- **A bit-vector fact can name the spec's own lane function.** There is no need to spell lanes
  out as shifts and masks when the fact is about the function itself (R3).
- **A shifted literal in a bit-vector fact needs its type.** `!(0xFF << s)` compiles in exec
  code but not inside `by (bit_vector)`: write `0xFFu16 << s` (R4).
- **Shift amounts in a bit-vector fact need their range in the fact's `requires`.** The
  function's `requires` and `let` names do not reach the bit-vector solver (R4, E111).
- **Only the written word needs a proof** in a store's `assert forall`; other words come from
  `set` (R5).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a trap the spec names, in its order | `if i % 2 != 0 { return Err(Fault::Odd); }` then `if i > 62 { return Err(Fault::Range); }` | R1 |
| a range test that cannot overflow | `i > 62`, not `i + 2 > 64` | R1 |
| a masked value's bound | `assert((x >> s) & 0xF < 0x10) by (bit_vector);` | R2 |
| a narrowing cast that keeps the value | the bound first, then `((x >> s) & 0xFF) as u8` | W2 |
| a cell as the sum of its parts | `assert(x == part(x, 0) + 0x100 * part(x, 1)) by (bit_vector);` | R3 |
| a fact with variable shift amounts | `assert(F) by (bit_vector) requires s == 0 \|\| s == 8, t == 0 \|\| t == 8;` | R4 |
| a view equal after `set`, index by index | `assert forall\|j: int\| 0 <= j < n implies #[trigger] parts(w@)[j] == parts(o).update(p, e)[j] by { if j / 2 == p / 2 { … } }` | R5 |
| a trap that leaves state unchanged | check before the first write | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

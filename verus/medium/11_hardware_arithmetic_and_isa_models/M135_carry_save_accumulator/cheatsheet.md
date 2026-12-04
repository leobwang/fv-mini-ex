# M135 · Carry-save accumulation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `Vec` and its view `v@`, `Seq` with `s.len()`, `s.last()`, `s.drop_last()` and
`s.subrange(a, b)`. From E111: `assert(F) by (bit_vector) requires A;`, and `wrap` as the meaning of
a 32-bit result. From M132: induction by a recursive `proof fn`, tuple lets `let (x, y) = e;`. From
M037: unfolding a last-element spec fn on a prefix with `=~=`. **New here:** a bit_vector fact
about `let` names with no `requires`, a fact about a truncated shift stated with `wrap`, congruence
mod a literal (automatic), a loop that keeps a pair equal to a spec fold, `proof { lemma(..); }`
in an exec fn.

**The model (this topic's convention).** Words are `u32`. `wrap(x)` is `x mod 2^32` as a `u32`.
A **carry-save adder** (3:2 compressor) `csa(x, y, z)` is 32 full adders side by side whose
carries are *not* chained: bit i of the sum word is `x ^ y ^ z` at bit i, and bit i of the carry
word is the majority of the three bits. The carry word is shifted left one place, because a carry
out of bit i is worth bit i + 1, and the shift drops the carry out of bit 31. So
`sum word + carry word == x + y + z` holds only mod 2^32. Wallace and Dadda multipliers and
multiply-accumulate units keep a running total in this redundant pair form, (sum register, carry
register), because one step costs one full-adder delay whatever the width; a single
carry-propagate addition at the end resolves it. `csa_fold(v)` is that accumulator after the words
of `v`, starting from (0, 0); `sum(v)` is the integer total.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M135` checks that.
To try a SKELETON checkpoint on the exercise, edit a copy of the file and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: the induction call (R1), the bit_vector identity (R2), the loop invariant or an `=~=` (R5), the lemma call (R6) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact at that width: it is false there, or it needs a fact the solver cannot see | state it with `wrap` when a shift dropped a bit (R3); add a `requires` when it depends on what a name stands for |
| unsupported for bit-vector: expression conversion … `Seq::last` … | a `Seq` operation (or another non-word term) appears inside `by (bit_vector)`. Verus stops before verifying | name the word with a `let` first and use the name (R2) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | unfold the fold one element with `=~=` (R5) |
| cannot call function `…` with mode proof | a lemma was called in exec code outside `proof { }` | wrap the call in `proof { … }` (R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v@` as `v.view()`, and `old(v)` for the parameter `v` (it is never
modified here, so `old(v)` is just `v`). An `==` between pairs or sequences is printed as `=~=`,
and a pair equality is split into its `.0` and `.1` parts.

---

## Part 1 · `csa_fold_correct`

Statement: for every sequence of words `v`, the accumulator's two registers add up to the total,
mod 2^32: `wrap(csa_fold(v).0 + csa_fold(v).1) == wrap(sum(v))`.

### Induction on a fold that peels the last element

**R1 · a proof fn that calls itself on `s.drop_last()`** is a proof by induction that follows a
spec fn peeling the last element. The call changes the **context**: after it, the lemma's own
`ensures` for the prefix (the induction hypothesis) is known. `decreases s.len()` adds the goal
that the prefix is shorter, which the branch `s.len() > 0` gives. Placeholders: the guide's
`twice(s)` = `2 * s[0] + 2 * s[1] + …`, an integer.

| Experiment | Verifier |
|---|---|
| probe `assert(twice(s.drop_last()) % 2 == 0);` | ✗ unknown |
| off R1 `r1_twice_even(s.drop_last());` | ✗ postcondition `twice(s) % 2 == 0` |

The probe sits before the call: there the hypothesis is not known yet.

### A bit_vector fact about named words

**R2 · `assert(F) by (bit_vector);` with no `requires`, about words named by `let`** changes the
**context**: the bit-vector solver proves `F` for every value the names could have, and afterwards
`F` is known about those names. It never sees what a name was bound to. When `F` holds for all
words, that is all it needs. A `requires` is needed only when `F` depends on what the names stand
for: that was E111's case, where every wire's equation had to be restated. Inside the assert, Verus
accepts words, literals, integer `+`, `*` and `%` of them (R3's sums are ints), and non-recursive
spec fns over them, which unfold there (so `wrap8` is fine). A `Seq` operation such as `s.last()`
is not accepted: it stops Verus with "unsupported for bit-vector". So name the words with `let`
first. Placeholders: the guide's `ox(s)` = (OR of all bytes, XOR of all
bytes), and `o`, `x`: the OR of the prefix and the last byte.

| Experiment | Verifier |
|---|---|
| probe `assert((o \| x) & x == x);` | ✗ unknown |
| off R2 `assert((o \| x) & x == x) by (bit_vector);` | ✗ postcondition `ox(s).0 & s.last() == s.last()` |

Without `by (bit_vector)` the ordinary solver knows nothing about `|` and `&` on words.

### A truncated shift: state the fact with wrap

**R3 · a fact about a truncated shift, stated with `wrap8`,** changes the **goal**. `y << 1u8`
drops bit 7 of `y`, so the exact equation `x + (y << 1u8) == x + 2 * y` is false for `y >= 128`:
`+` in spec code is an integer `+`, even inside bit_vector, and does not wrap. The dropped bit is
worth 256, which is 0 mod 2^8, so the `wrap8` form is true. Write the bit_vector fact with `wrap8`
(or `wrap`) on both sides, the form the goal uses. `(e) as u8` means the same to the bit-vector
solver, but outside it the ordinary solver cannot match it to `wrap8(e)` (E111 R2). Placeholders:
the guide's `wrap8(x)` = `x mod 256` as a `u8`; `x y: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(x + (y << 1u8) == x + 2 * y) by (bit_vector);` | ✗ unknown |
| off R3 `assert(wrap8(x + (y << 1u8)) == wrap8(x + 2 * y)) by (bit_vector);` | ✗ postcondition `wrap8(x + (y << 1u8)) == wrap8(x + 2 * y)` |

The failing probe is reported as "bitvector assertion not satisfied". In the exercise the same
thing happens to the compressor identity: the shifted carry word dropped its top bit.

### Congruence mod a literal: nothing to write

**R4 · congruence modulo a literal** needs no step: from `wrap8(a) == wrap8(b)` the verifier knows
`wrap8(a + k) == wrap8(b + k)` by itself. `x % 256` with the literal 256 is a linear fact to it
(`x == 256 * q + r` with `0 <= r < 256`), and the rest is linear arithmetic. Two numbers with the
same low 8 bits still have equal low bits after the same `k` is added to both. The numbers
themselves are not known to be equal. In the exercise this joins the induction hypothesis (about
the prefix's registers) to the bit_vector identity (about one compressor step); no
`vstd::arithmetic` lemma is needed. Placeholders: `a b k: int` with `wrap8(a) == wrap8(b)`.

| Experiment | Verifier |
|---|---|
| probe `assert(wrap8(a + k) == wrap8(b + k));` | ✓ known |
| probe `assert(wrap8(a + k + 256) == wrap8(b + k));` | ✓ known |
| probe `assert(a == b);` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** the 8-bit register `treg(s)`, which adds each byte doubled by a shift
(`x << 1u8`, top bit dropped), holds `wrap8(twice(s))`. Induction on `s`, base case first. Step:
name the prefix's register value `h` and the last byte `x`, call the lemma on the prefix (R1), then
prove one bit_vector fact about `h` and `x` with no `requires`, stated with `wrap8` (R2, R3).
Joining it to the hypothesis is congruence (R4), with nothing to write.

| Experiment | Verifier |
|---|---|
| off W1 `w1_treg(s.drop_last());` | ✗ postcondition `treg(s) == wrap8(twice(s))` |
| off W1 `assert(wrap8(h + (x << 1u8)) == wrap8(h + 2 * x)) by (bit_vector);` | ✗ postcondition `treg(s) == wrap8(twice(s))` |

The exercise has the same shape, with a pair of registers in place of one (name both parts with a
tuple `let`) and three words in the bit_vector fact.

## Part 2 · `accumulate`

Statement: compute the accumulator's registers for the words of `v` with a loop, returning exactly
`csa_fold(v@)`, and promise that they add up to the total mod 2^32.

### A loop that computes a spec fold

**R5 · a loop that keeps `(p, q) == f(v@.subrange(0, i as int))`** changes the **goal list**:
the invariant says the registers hold the fold of the prefix read so far, and it gives the
postcondition at `i == v.len()`. Two `=~=` steps go with it. In the body, `f` of the longer prefix
unfolds one element only after `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));`.
After the loop, the prefix `v@.subrange(0, v.len() as int)` is turned into `v@` with one more `=~=`,
because the equality is needed inside `f`'s argument, where Verus does not compare sequences by
itself. Exec `|`, `^`, `&` and `<<` compute exactly what the same operators mean in spec code, so
the new pair needs no proof. Placeholders: the guide's `ox`, registers `o p: u8`, `v: &Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R5 `(o, p) == ox(v@.subrange(0, i as int)),` | ✗ postcondition `r == ox(v@)` · ✘ `r.0 =~= ox(old(v).view()).0` · ✘ `r.1 =~= ox(old(v).view()).1` |
| off R5 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `(o, p) == ox(v@.subrange(0, i as int))` |
| probe `assert((o \| x, p ^ x) == ox(v@.subrange(0, i + 1)));` | ✓ known |
| off R5 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `r == ox(v@)` · ✘ `r.0 =~= ox(old(v).view()).0` · ✘ `r.1 =~= ox(old(v).view()).1` |

The probe sits after the first `=~=`: with it, the fold of the longer prefix is known to be the
new pair.

### A lemma inside an exec fn

**R6 · `proof { lemma(x); }`** inside an exec fn changes the **context**: the lemma's `ensures` at
`x` is known for the rest of the function, here for its postcondition. A lemma called in exec code
outside a `proof` block is rejected: "cannot call function … with mode proof". Placeholders: the
guide's lemma `r1_twice_even` from R1, called on `v@`.

| Experiment | Verifier |
|---|---|
| off R6 `r1_twice_even(v@);` | ✗ postcondition `twice(v@) % 2 == 0` |

### Worked combination

**W2 · R5 + R6:** compute `ox` with a loop and promise what R2's lemma proved: when `v` is not
empty, the last byte's bits are in the OR register. The lemma goes under `if v.len() > 0` because
it `requires` a non-empty sequence.

| Experiment | Verifier |
|---|---|
| off W2 `(o, p) == ox(v@.subrange(0, i as int)),` | ✗ postcondition `r == ox(v@)` · ✗ postcondition `v.len() > 0 ==> r.0 & v@.last() == v@.last()` · ✘ `r =~= ox(old(v).view())` |
| off W2 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `(o, p) == ox(v@.subrange(0, i as int))` |
| off W2 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `r == ox(v@)` · ✗ postcondition `v.len() > 0 ==> r.0 & v@.last() == v@.last()` · ✘ `r =~= ox(old(v).view())` |
| off W2 `r2_last_in_or(v@);` | ✗ postcondition `v.len() > 0 ==> r.0 & v@.last() == v@.last()` · ✘ `r.0 & old(v).view().last() == old(v).view().last()` |

Without the invariant (or the final `=~=`) both clauses fail: the lemma is about `ox(v@)`, and
nothing links `r` to it any more.

## Traps

- **The identity holds only mod 2^32** (R3). With the carry word shifted inside `u32`, its top bit
  is gone, so `sum word + carry word == x + y + z` stated over `int` gives "bitvector assertion not
  satisfied". Put `wrap` on both sides.
- **`wrap(e)`, not `(e) as u32`.** Both verify inside bit_vector, but then the ensures (written
  with `wrap`) is "not satisfied": outside bit_vector the two are not known to be equal.
- **No `Seq` operations inside `by (bit_vector)`.** `v.last()` there stops Verus before it
  verifies anything ("unsupported for bit-vector"). Name it, `let z = v.last();`, and the prefix's
  pair with a tuple `let`. A call of the non-recursive `csa` on those names is allowed there too.
- **No `requires` on the bit_vector assert.** The identity is true for all three words, so the
  hypothesis (about `sum`, an `int` over a sequence, which the bit-vector solver cannot take
  anyway) stays outside it. Congruence mod the literal 2^32 joins the two (R4).
- **Either shape works.** Unlike M132's product, this proof has no factor whose value matters:
  base case first or step first, the base needs nothing.
- **Pair equalities inside a function argument need `=~=`** (R5). After the loop, the invariant
  is about `v@.subrange(0, v.len() as int)`, and the ensures about `v@`.
- **The second `ensures` of the exec fn is the lemma's** (R6). Verus does not look into
  `csa_fold_correct`'s body; it needs the call, inside `proof { }`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a last-element fold | `decreases s.len()` and, where `s.len() > 0`, `lemma(s.drop_last());` | R1 |
| a word fact true for all values | `let x = s.last(); assert(F(o, x)) by (bit_vector);` | R2 |
| a fact after a truncating shift | `assert(wrap8(x + (y << 1u8)) == wrap8(x + 2 * y)) by (bit_vector);` | R3 |
| from equal low bits to equal low bits of `+ k` | nothing: `wrap8(a) == wrap8(b)` gives `wrap8(a + k) == wrap8(b + k)` | R4 |
| registers hold the fold of the prefix | `invariant (o, p) == f(v@.subrange(0, i as int)),` | R5 |
| unfold a last-element fold on the next prefix | `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | R5 |
| from the whole prefix to `v@` | `assert(v@.subrange(0, v.len() as int) =~= v@);` | R5 |
| use a lemma in an exec fn | `proof { lemma(v@); }` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

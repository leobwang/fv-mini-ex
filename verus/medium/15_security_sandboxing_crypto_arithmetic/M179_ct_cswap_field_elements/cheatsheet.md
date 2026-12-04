# M179 · Constant-time conditional swap: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `proof fn` and `proof { }` blocks,
fixed-size arrays `[T; N]` with their view `a@`, `old(a)`/`final(a)` on a `&mut` parameter, a
struct with a `closed spec fn view` inside a `mod`.
**New here:** a secret type behind module privacy as the constant-time discipline, a mask from a
secret bit with `wrapping_sub`, `assert … by (bit_vector)`, case splits written as `==>` inside a
bit_vector formula, a u64 bit lemma called on the views of the current entries, writes into a
`&mut [T; N]` of secrets.

**Words.** A *field element* here is five limbs of a number mod `p = 2^255 - 19`
(curve25519-dalek's u64 backend). This problem never looks at the number, only at the limbs. A
*mask* is a `u64` that is either `0` (every bit clear) or `0xFFFF_FFFF_FFFF_FFFF` (every bit set,
`u64::MAX`): `m & x` is then `0` or `x`. *Constant time* means the instructions run and the memory
addresses touched do not depend on secret data. RFC 7748 §5 swaps the two ladder points with
`cswap(swap, a, b)` on every step of an X25519 scalar multiplication, and `swap` is a bit of the
secret scalar: a branch on it leaks it through timing, an array index on it through the cache.

**How the spec enforces constant time.** Every secret (the bit and all ten limbs) is a
`ct::SecretU64`. Its `u64` is a private field of `mod ct`, and its view `x@` is a closed spec fn.
Outside `mod ct`, exec code cannot read a secret (`swap.v` is rustc error E0616), cannot use `x@`
(spec mode only), and cannot build one (`ct::SecretU64 { v: 0 }` is rejected). So no `if`, `match`,
loop bound, `?`, `let … else` or array index can depend on a secret: the only things exec code can
do with one are the four `ct` fns, whose bodies are branch-free (the trusted constant-time
instructions). Whatever body verifies therefore makes the same calls on the same indices for every
secret value; the `ensures` only has to say what it computes. No `BANNED:` list is needed.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M179` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause; here usually a limb whose new value is not known | call the bit lemma on that limb's views before writing it (R4) |
| assertion failed (on a bit fact such as `(x ^ y) ^ y == x`) | the default solver does not know what `^`, `&`, `\|`, `!` compute | `by (bit_vector)` (R2) |
| bitvector assertion not satisfied | the formula is false on 64-bit words **as written**: bit_vector sees only the formula (and its own `requires`), not the function's `requires` or earlier facts | put the case on the left of `==>` (R3) |
| unsupported for bit-vector: expression conversion Call(… view …) | a secret's view `m@` inside a bit_vector formula | state the fact in a lemma on plain `u64` words and pass `m@` to it (R4) |
| `old` is not supported in `bit_vector` assert | `old(a)` inside a bit_vector formula | call a lemma on the views before the write (R4) |
| error[E0616]: field `v` of struct `ct::SecretU64` is private | exec code (or a helper `impl` outside `mod ct`) read a secret | work with the `ct` fns only |
| cannot call function `vstd::view::View::view` with mode spec | exec code used `swap@` (in an `if`, a `let`, …) | `@` is for specs and proofs; select with masks instead |
| disallowed: constructor for an opaque datatype | `ct::SecretU64 { v: … }` outside `mod ct` | `ct::zero()`, or a `ct` fn on existing secrets |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `limbs(…) =~= limbs(…) ✘` followed by `datatype is opaque here` | a failed `==` between two sequences, compared entry by entry; the note only says the tree cannot split it further. It is not about the closed view or the private field of `ct::SecretU64`, and it is not an extra error | find the limb whose new value is not known: a missing lemma call (R4), the wrong mask (R1) or a missing write (R5) |

In the trees Verus writes `final(a)` as `mut_ref_future(old(a))` and `old(a)` as
`mut_ref_current(old(a))`; a failed sequence equality shows as `=~=`.

---

## Part 1 · `ct_cswap`

Statement: given a secret bit `swap` with `swap@ <= 1` and two arrays `a, b` of five secret limbs,
swap their contents when `swap@ == 1` and leave both unchanged when `swap@ == 0`, using only the
`ct` fns, so the code is constant time by construction (see *How the spec enforces constant time*).
`limbs(a)` is the sequence `a[0]@, …, a[4]@`.

### The mask

**R1 · a mask from a bit, `sub(zero, s)`,** changes the **context**: the result's view is
`0u64.wrapping_sub(s@)`, the difference wrapped into `0 .. 2^64 - 1` (no overflow goal). So
`0 - 1` wraps to `2^64 - 1` (all ones) and `0 - 0` is `0`: a bit becomes a mask without a branch,
and the verifier knows both cases by itself. Only for a bit: the `requires s@ <= 1` is what makes the
mask one of the two values the bit lemma covers (`s@ == 2` gives `0xFFFF_FFFF_FFFF_FFFE`). In the
exercise that `requires` is frozen, and the operand order matters. Placeholders: the guide's
`toy::Word` secrets `s` (the bit), `z` (zero) and `m` (the mask).

| Experiment | Verifier |
|---|---|
| off R1 `requires s@ <= 1,` | ✗ postcondition `m@ == 0 \|\| m@ == 0xFFFF_FFFF_FFFF_FFFF,` · ✘ `m.view() == 18446744073709551615` |
| probe `let m = toy::sub(s, &z);` | ✗ postcondition `s@ == 1 ==> m@ == 0xFFFF_FFFF_FFFF_FFFF,` · ✗ postcondition `m@ == 0 \|\| m@ == 0xFFFF_FFFF_FFFF_FFFF,` |
| probe `assert(m@ == (0 - s@) % 0x1_0000_0000_0000_0000);` | ✓ known |

### Bit facts

**R2 · `assert(F) by (bit_vector);`** changes the **goal**: `^`, `&`, `|` and `!` on machine words
mean nothing to the default solver, so a plain `assert` of a true bit fact fails. `by (bit_vector)`
proves `F` on the 64-bit words themselves; afterwards `F` is known. Placeholders: `x y: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert((x ^ y) ^ y == x);` | ✗ assertion `assert((x ^ y) ^ y == x);` |
| off R2 `assert((x ^ y) ^ y == x) by (bit_vector);` | ✗ postcondition `(x ^ y) ^ y == x` |

**R3 · the case inside the formula, `c ==> F`,** changes the **goal**: bit_vector proves `F` from `F`
alone. The function's `requires` and earlier facts are invisible to it, so `m & y == 0` fails even
where `m == 0` is known. Put the case on the left of `==>` (or in a `requires` attached to the
assert); the ordinary solver then combines `c ==> F` with what it knows. Placeholders: `m x y: u64`
with `requires m == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x \| (m & y) == x) by (bit_vector);` | ✗ assertion `assert(x \| (m & y) == x) by (bit_vector);` |
| off R3 `assert(m == 0 ==> x \| (m & y) == x) by (bit_vector);` | ✗ postcondition `x \| (m & y) == x` |

### Using the facts on the limbs

**R4 · `proof { lemma(m@, a[0]@); }` in an exec fn** changes the **context**: the lemma's `ensures`,
with its parameters replaced by those views at that point, become known. bit_vector accepts plain
`u64` variables only, not a secret's view `m@` and not an array entry, so the lemma takes `u64`
words and the caller passes the views. Called on `a[0]@` before `a[0]` is overwritten, it speaks
about the old entry, so no `old()` and no ghost copy are needed. Placeholders: the lemma
`r4_and_mask(m, x)` with `m == 0xFFFF_FFFF_FFFF_FFFF ==> m & x == x` and `m == 0 ==> m & x == 0`;
a secret mask `m`, `a: &mut [toy::Word; 3]`, and `words3(a)`, the sequence of its three views.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r4_and_mask(m@, a[0]@); }` | ✗ postcondition `m@ == 0xFFFF_FFFF_FFFF_FFFF ==> words3(*final(a)) == words3(*old(a)),` · ✗ postcondition `m@ == 0 ==> words3(*final(a)) == seq![0u64, 0u64, 0u64],` · ✘ `words3((mut_ref_future(old(a)))) =~= words3((mut_ref_current(old(a))))` · ✘ `words3((mut_ref_future(old(a)))) =~= [0, 0, 0].view()` |
| off R4 `proof { r4_and_mask(m@, a[2]@); }` | ✗ postcondition `m@ == 0xFFFF_FFFF_FFFF_FFFF ==> words3(*final(a)) == words3(*old(a)),` · ✗ postcondition `m@ == 0 ==> words3(*final(a)) == seq![0u64, 0u64, 0u64],` · ✘ `words3((mut_ref_future(old(a)))) =~= words3((mut_ref_current(old(a))))` · ✘ `words3((mut_ref_future(old(a)))) =~= [0, 0, 0].view()` |

**R5 · `a[i] = e` on a `&mut [T; N]`** changes the **context**: `a@` becomes the old `a@` with
entry `i` replaced, with the same length `N`; the other entries keep their old values. An
`ensures` between two sequences is proved entry by entry, so every entry of the final array must
be known; a missing write leaves that entry at its old value. Placeholders: `a: &mut [toy::Word; 3]`,
`words3` as in R4.

| Experiment | Verifier |
|---|---|
| off R5 `a[2] = toy::zero();` | ✗ postcondition `words3(*final(a)) == seq![0u64, 0u64, 0u64],` |
| probe `assert(a[2]@ == old(a)[2]@);` | ✓ known |
| probe `assert(words3(*a) == words3(*old(a)).update(0, 0).update(1, 0).update(2, 0));` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3 + R4 + R5:** dalek-style conditional assign: `a = b` when `c@ == 1`, `a`
unchanged when `c@ == 0`, with the select idiom `(x & !m) | (y & m)`. A one-limb lemma on `u64`
words states the select for each mask value as an implication, proved by bit_vector; the exec fn
derives the mask with `sub(zero, c)` and calls the lemma on each limb's views before writing it.

| Experiment | Verifier |
|---|---|
| off W1 `assert(m == 0xFFFF_FFFF_FFFF_FFFF ==> (x & !m) \| (y & m) == y) by (bit_vector);` | ✗ postcondition `m == 0xFFFF_FFFF_FFFF_FFFF ==> (x & !m) \| (y & m) == y` |
| off W1 `assert(m == 0 ==> (x & !m) \| (y & m) == x) by (bit_vector);` | ✗ postcondition `m == 0 ==> (x & !m) \| (y & m) == x` |
| off W1 `proof { w1_select(m@, a[1]@, b[1]@); }` | ✗ postcondition `c@ == 1 ==> words3(*final(a)) == words3(*b),` · ✗ postcondition `c@ == 0 ==> words3(*final(a)) == words3(*old(a)),` · ✘ `words3((mut_ref_future(old(a)))) =~= words3(old(b))` |

The exercise follows the same plan with two outputs and a different identity: XOR-swap under a
mask, `t = m & (x ^ y)`, then `x ^ t` and `y ^ t`. Its lemma has four implications, one per mask
value and per output.

## Traps

- **There is no way to branch on `swap`, and that is the point.** `if swap@ == 1 { … }` is "cannot
  call function `vstd::view::View::view` with mode spec"; `swap.v` (also inside your own
  `impl ct::SecretU64 { … }`) is E0616. A plain `core::mem::swap(a, b)` compiles but fails the
  `swap@ == 0` ensures, and an empty body fails the `swap@ == 1` ones.
- **The default solver knows nothing about `^` and `&`** (R2). Without the lemma calls, even
  `swap@ == 0 ==> limbs(*final(a)) == limbs(*old(a))` fails, although `mask@ == 0` is known:
  `0 & (x ^ y) == 0` is itself a bit fact.
- **bit_vector does not see the function's `requires`** (R3). A lemma with `requires m == 0xFFFF…`
  and an assert without the case gives "bitvector assertion not satisfied".
- **Never write a view or an array entry inside a bit_vector formula.** `assert(mask@ == 0 ==>
  mask@ & 7 == 0) by (bit_vector);` is "unsupported for bit-vector"; with `a[0]@` in it this Verus
  version crashes (a panic in its interpreter, no verification result), and `old(a)[0]@` is
  rejected ("`old` is not supported in `bit_vector` assert"). Pass the views to a `u64` lemma (R4).
- **Call the lemma before the writes.** After `a[0] = ct::xor(&a[0], &t)`, `a[0]@` is the new
  value, and the lemma would speak about it instead of the old limb.
- **Operand order of `wrapping_sub`.** `ct::wrapping_sub(swap, &ct::zero())` gives `mask@ ==
  swap@`, which is `1`, not all ones, for `swap@ == 1`: the two `swap@ == 1` ensures fail.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a mask from a secret bit `s@ <= 1` | `let m = ct::wrapping_sub(&ct::zero(), s);` | R1 |
| prove a bit fact | `assert((x ^ y) ^ y == x) by (bit_vector);` | R2 |
| a bit fact for one mask value | `assert(m == 0 ==> m & x == 0) by (bit_vector);` | R3 |
| use the bit facts on the current entries | `proof { lemma(m@, a[0]@, b[0]@); }` before the writes | R4 |
| write an array entry in place | `a[0] = ct::xor(&a[0], &t);` | R5 |
| select y (m all ones) or x (m == 0) | `(x & !m) \| (y & m)` | W1 |
| swap x and y (m all ones) or keep them (m == 0) | `t = m & (x ^ y);` then `x ^ t`, `y ^ t` | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

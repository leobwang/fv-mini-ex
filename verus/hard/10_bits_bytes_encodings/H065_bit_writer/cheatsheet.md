# H065 · LSB-first bit writer: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u32`/`u64`, `Vec`
and its view `v@`, `spec fn`, `proof fn`, struct methods with `&mut self` and `old`/`final`, and
`assert(F) by (bit_vector) requires A;` with a `forall` inside (M121). **New here:** a bit fact about
constants, bit_vector asserts inside struct methods (locals, a `bool` as a 0/1 word), a bit_vector
`forall` that proves an `==` between `Seq::new` sequences, unfolding a spec fn on `s.push(x)`,
induction on `s.drop_last()`, and a loop that calls a `&mut self` method under a struct invariant.

Words used below: a **bit stream** is a sequence of bits written into bytes. **LSB-first**
(DEFLATE, RFC 1951 §3.1.1) means the first bit goes into bit 0 (the least significant bit) of the
first byte, the next into bit 1, and so on. The writer's **pending** bits are those not yet in a
full byte; **flushing** moves a full byte to the output; **zero padding** fills the last byte's
unused top bits with 0.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H065` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the bit fact (R1, R3), lemma call (R4, R5) or invariant (R6) that supplies the missing fact |
| bitvector assertion not satisfied | the `by (bit_vector)` assert is false for some words, given only its own `requires` | add the `let` definitions and bounds it needs to its `requires` (R2) |
| requires not satisfied | a `requires` line of a bit_vector assert is not known where the assert stands | a stronger struct invariant, or a fact before the assert |
| possible bit shift underflow/overflow | an exec shift amount may reach the width (8 for `u8`, 32 for `u32`) | a bound from `wf` or a restated `requires` (R6) |
| precondition not satisfied (at a method call) | the caller does not know the callee's `requires`, often `wf` inside a loop | restate it in the invariant (R6) |
| could not prove termination | a recursive call whose argument is not shorter | recurse on `s.drop_last()` (R5) |
| unsupported for bit-vector: expression conversion UnaryOpr(Field(… | a bit_vector assert mentions a struct field such as `self.acc`; Verus stops before verifying | copy the field into a local first (R2) |
| Could not automatically infer triggers for this quantifier | a `forall` inside the bit_vector assert has no usable trigger; Verus stops before verifying | `#[trigger]` on a term the goal mentions (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `old(self)` as `mut_ref_current(old(self))`, `final(self)` as
`mut_ref_future(old(self))`, `v.len()` as `spec_vec_len(v)`, `x as u64` as `clip(u64, x)`, and a
`==` between sequences as `=~=`. `tmp%` is a value that was computed before a call.

---

## Part 1 · `wf`

Statement: you write the struct invariant. `new` must establish it, `write_bits` must keep it, and
`finish` may rely on it. The view is frozen: `bytes_bits(out@)` followed by `lsb_bits(acc, nacc)`,
so `wf` is only about what the view does not say.

It has two roles. **nacc stays below 8**: a full byte is flushed at once, and the exec shift
`bb << n` on a `u8` needs its amount below 8 (R2). **acc is clean above nacc**: every bit of `acc`
at position `nacc` or higher is 0. push_bit can then or the next bit in without clearing its
position first, and finish can push `acc` as the last byte, whose top bits are exactly the zero
padding (R3). Without the first role the shift in push_bit is "possible bit shift
underflow/overflow"; without the second the bit_vector asserts that need it get "requires not
satisfied". No entry of its own: the facts it holds are used by R1–R3.

## Part 2 · `new`

Statement: return an empty writer, with `wf` and an empty view.

### A bit fact about constants

**R1 · `assert(0u32 >> 5u32 == 0) by (bit_vector);`** changes the **context**. The ordinary solver
gives `>>`, `<<`, `&`, `|` no arithmetic meaning, not even on constants, so a struct invariant
stated with a shift is unknown for the literal values a constructor writes. A bit_vector assert
with no `requires` proves the fact, and afterwards it is known. Placeholders: the result `r: u32`,
the constant `0`.

| Experiment | Verifier |
|---|---|
| probe `assert(0u32 >> 5u32 == 0);` | ✗ unknown |
| off R1 `assert(0u32 >> 5u32 == 0) by (bit_vector);` | ✗ postcondition `r >> 5u32 == 0` |

The exercise needs it twice: in `new`, and after a flush, where `acc` and `nacc` are reset to 0.

## Part 3 · `write_bits` (with the milestone `push_bit`)

Statement: append the `k` lowest bits of `v` (`k <= 32`), bit 0 first, keeping `wf`. The milestone
`push_bit` appends one bit.

### Bit facts inside a struct method

**R2 · a bit_vector assert inside a `&mut self` method** changes the **goal list**: each `requires`
line is a goal where the assert stands, and the bit-vector solver then sees those lines only. It
cannot mention a field at all: `self.word` in it stops Verus with "unsupported for bit-vector".
So copy the fields into locals first and state everything about the locals, restating each `let`.
A `bool` enters as a 0/1 word: `let bb: u32 = if b { 1 } else { 0 };` with the requires line
`bb == (if b { 1u32 } else { 0u32 })`. After the assert, the ordinary solver links the locals to
the fields by itself. Placeholders: `self.word: u32`, the position `k < 32`, the bool `b`; the
operation puts `b` into bit `k` (clear, then or).

| Experiment | Verifier |
|---|---|
| off R2 `r == (w & !(1u32 << k)) \| (bb << k),` | ✗ assertion `assert(bit32(r, k) == b &&` |
| off R2 `bb == (if b { 1u32 } else { 0u32 }),` | ✗ assertion `assert(bit32(r, k) == b &&` |
| off R2 `k < 32,` | ✗ assertion `assert(bit32(r, k) == b &&` |

Without `k < 32` the bit-vector `1u32 << k` may be 0 (a shift by 32 or more), so bit `k` is not
`b`. The exercise's assert has four requires: the new byte, `bb`, `n < 8` and the clean-above fact.

### From per-bit facts to a sequence

**R3 · a bit_vector `forall` whose trigger the goal mentions** changes the **context** for an `==`
between `Seq::new` sequences. Such an `==` written in an `ensures` is proved entry by entry, and
each entry of `low32(r, …)` is a `bit32(r, i)` term, which fires the `forall` through its
`#[trigger]`. No `=~=` is needed. Put the `forall` in parentheses when other facts follow it with
`&&`. Placeholders: `x: u32`, `k < 32`, `r` is `x` with bit `k` cleared.

| Experiment | Verifier |
|---|---|
| probe `assert(!bit32(r, k));` | ✗ unknown |
| off R3 `assert((forall\|j: u32\| j < k ==> #[trigger] bit32(r, j) == bit32(x, j)) && !bit32(r, k)) by (bit_vector) requires r == x & !(1u32 << k);` | ✗ postcondition `low32(r, (k + 1) as nat) == low32(x, k as nat).push(false)` |

In the exercise the trigger goes on `bit(acc as u64, j)`, the new byte's bit, which the new view
mentions. With casts inside, Verus does not pick a trigger by itself ("Could not automatically
infer triggers").

### Unfolding a spec fn on a push

**R4 · `assert(s.push(x).drop_last() =~= s);`** changes the **context**. A recursive spec fn that
peels the last element (`twice` here, `bytes_bits` in the exercise) unfolds one level by itself on
`s.push(x)`, but to `twice(s.push(x).drop_last())`, and the verifier does not see that this is
`twice(s)` until `=~=` compares the two sequences element by element. Placeholders: `s: Seq<u8>`,
`x: u8`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `twice(s.push(x)) == twice(s) + seq![x, x]` |

That is the milestone `lemma_bytes_bits_push`, which push_bit calls when a byte is full.

### A loop over `&mut self`

**R6 · a loop in a `&mut self` method** changes the **goal list** like any loop, and inside it the
function's `requires` are not known. Restate the struct invariant, which each call requires, and
every bound. `old(self)` in an invariant is `self` at the start of the function, so "what the loop
added so far" is `old(self).v@` followed by the first `i` items. Placeholders: `Tally` with
`wf` = `n == v.len()`, a method `add(x)` that needs `v.len() < 1000`, the count `k: u32`.

| Experiment | Verifier |
|---|---|
| off R6 `old(self).v.len() + k <= 1000,` | ✗ precondition `self.add(x);` · ✘ `spec_vec_len((mut_ref_current(tmp%)).v) < 1000` |
| off R6 `self.wf(),` | ✗ precondition `self.add(x);` · ✗ postcondition `final(self).wf()` · ✘ `(mut_ref_current(tmp%)).wf()` |
| off R6 `self.v@ == old(self).v@ + Seq::new(i as nat, \|_i: int\| x),` | ✗ precondition `self.add(x);` · ✗ postcondition `final(self).v@ == old(self).v@ + Seq::new(k as nat, \|_i: int\| x)` · ✘ `spec_vec_len((mut_ref_current(tmp%)).v) < 1000` |

Without the third invariant the loop also loses the length of `v`, so the bound for `add` fails
too. In the exercise the bound is `k <= 32`, which keeps the shift `v >> i` safe.

### Worked combination

**W1 · R2 + R3:** a word whose low `n` bits form a sequence; append a false bit by **clearing**
bit `n`. The fields go into locals, and one bit_vector assert gives the bits below `n` and bit `n`.

| Experiment | Verifier |
|---|---|
| off W1 `assert((forall\|j: u32\| j < n ==> #[trigger] bit32(r, j) == bit32(w, j)) && !bit32(r, n)) by (bit_vector) requires r == w & !(1u32 << n);` | ✗ postcondition `final(self).bits() == old(self).bits().push(false)` · ✘ `(mut_ref_future(old(self))).bits() =~= (mut_ref_current(old(self))).bits().push(false)` |

The exercise's push_bit has the same shape, with three differences: it **ors** the bit in (which
needs `acc` clean above `n`, from `wf`), it must also show the new byte is clean above `n + 1`, and
at `n == 7` it flushes (R4's lemma, then R1's zero fact).

## Part 4 · `finish`

Statement: return the bytes whose bits are the view followed by zero bits up to the next multiple
of 8.

### Induction on a sequence

**R5 · a proof fn that calls itself on `s.drop_last()`** changes the **context**: the call puts its
`ensures` at the shorter sequence, the induction hypothesis, into the context. `decreases s.len()`
adds the goal that the argument is shorter, which a call on `s` itself fails. Placeholders:
`s: Seq<u8>`, the guide's `twice`.

| Experiment | Verifier |
|---|---|
| probe `r5_twice_len(s);` | ✗ termination `r5_twice_len(s);` |
| off R5 `r5_twice_len(s.drop_last());` | ✗ postcondition `twice(s).len() == 2 * s.len()` |

That is the milestone `lemma_bytes_bits_len` (8 bits per byte). With it, `self@.len() % 8` is
`nacc`: the verifier does that `%` by the literal 8 by itself.

### Worked combinations

**W2 · R4 + R5:** take ownership of a `Vec`, push one element, and state the result through
`twice`, with its length. The push needs R4's lemma, the length R5's.

| Experiment | Verifier |
|---|---|
| off W2 `r4_twice_push(v@, x);` | ✗ postcondition `twice(r@) == twice(v@) + seq![x, x]` · ✗ postcondition `twice(r@).len() == 2 * v.len() + 2` |
| off W2 `r5_twice_len(v@);` | ✗ postcondition `twice(r@).len() == 2 * v.len() + 2` · ✘ `twice(r.view()).len() == 2 * spec_vec_len(old(v)) + 2` |

**W3 · R3 with a mask:** keep the low `n` bits of `x`, so the 32-bit word reads as those bits
followed by zeros. The `forall` gives bit `j` of `r` below `n` and from `n` on; the `==` with a
`Seq::new` of falses follows entry by entry.

| Experiment | Verifier |
|---|---|
| off W3 `assert(forall\|j: u32\| j < 32 ==> #[trigger] bit32(r, j) == (j < n && bit32(x, j))) by (bit_vector) requires r == x & sub(1u32 << n, 1), n < 32;` | ✗ postcondition `low32(r, 32) == low32(x, n as nat) + Seq::new((32 - n) as nat, \|_i: int\| false)` |

The exercise does not mask: `wf` already keeps `acc` clean above `nacc`, so its padding fact is a
`forall` over `n <= j < 8` that bit `j` of `acc` is not set, with that clause as its only
`requires`. Then `lemma_bytes_bits_push` for the pushed byte, and W2's two calls.

## Traps

- **A bit_vector assert cannot mention a struct field.** `self.acc` inside it stops Verus with
  "unsupported for bit-vector: expression conversion UnaryOpr(Field(…". Copy fields into locals.
- **Shifts are unknown to the ordinary solver, even on constants.** `0u64 >> 0u64 == 0` needs
  `by (bit_vector)`, in `new` and again after a flush.
- **A `forall` with casts inside a bit_vector assert needs an explicit `#[trigger]`** ("Could not
  automatically infer triggers for this quantifier"). Put it on a term the goal mentions, such as
  `bit(acc as u64, j)`.
- **The bit-vector solver sees only its own `requires`** (R2): not `wf`, not the `let`s, not the
  branch condition. The `n < 8` and the clean-above fact come from `wf` and are restated.
- **`wf` must say that acc is clean above nacc.** The view does not mention those bits, so nothing
  else stops them from being 1, and finish pushes them as the padding.
- **`requires` are forgotten inside the loop** (R6): restate `k <= 32` (for `v >> i`) and `wf` (for
  push_bit).
- **`(v >> i) & 1 == 1` on a `u32` already is `bit(v as u64, i as u64)`** for the verifier: no
  bit_vector assert is needed to pass it to push_bit.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a shift fact about constants | `assert(0u64 >> 0u64 == 0) by (bit_vector);` | R1 |
| a bit fact about struct fields | `let a = self.acc;` then `assert(…a…) by (bit_vector) requires …;` | R2 |
| a `bool` as a bit | `let bb: u8 = if b { 1 } else { 0 };`, requires `bb == (if b { 1u8 } else { 0u8 })` | R2 |
| per-bit facts that prove a `Seq::new` `==` | `assert((forall\|j: u64\| j < n ==> #[trigger] bit(r as u64, j) == …) && …) by (bit_vector) requires …;` | R3 |
| unfold a last-element spec fn on a push | `assert(s.push(x).drop_last() =~= s);` | R4 |
| a length fact by induction | `if s.len() > 0 { lemma(s.drop_last()); }` with `decreases s.len()` | R5 |
| a loop of `&mut self` calls | `for i in 0..k invariant <bounds>, self.wf(), self@ == old(self)@ + …` | R6 |
| append a bit into a word with a count | locals, one bit_vector assert for the bits below and at `n` | W1 |
| own a `Vec`, push, state the result | `proof { push_lemma(v@, x); len_lemma(v@); } let mut r = v; r.push(x);` | W2 |
| a word as its bits followed by zeros | `forall\|j\| j < 32 ==> #[trigger] bit32(r, j) == (j < n && bit32(x, j))` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

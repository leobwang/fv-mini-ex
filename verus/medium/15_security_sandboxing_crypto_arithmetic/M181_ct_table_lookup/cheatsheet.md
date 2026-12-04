# M181 · Oblivious table lookup: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u64`,
`Vec` and its view `v@`, `proof fn` and `proof { }` blocks, `old(a)`/`final(a)` on a `&mut`
parameter, a struct with a `closed spec fn view` inside a `mod`.
**New here:** a secret index behind module privacy, so a secret-dependent load cannot be written;
a full scan with an equality mask and mask-and-OR; `assert … by (bit_vector)` on `|`, `&`, `!`;
case splits written as `==>` inside a bit_vector formula; a u64 bit lemma called on the views
before the accumulator is overwritten; a loop invariant split on a secret against the loop
counter.

**Words.** A *mask* is a `u64` that is either `0` (every bit clear) or `0xFFFF_FFFF_FFFF_FFFF`
(every bit set, `u64::MAX`): `m & x` is then `0` or `x`. *Constant time* means the instructions
run and the memory addresses touched do not depend on secret data. A table lookup `table[idx]`
with a secret `idx` loads an address that depends on `idx`; which cache line was loaded can be
measured by another process (cache-timing attacks on AES T-tables, on scalar-multiplication
tables), so it leaks `idx`. curve25519-dalek's `LookupTable::select` reads every entry instead and
keeps the right one with masks. That is the *oblivious* lookup of this problem.

**How the spec enforces constant time.** The index is a `ct::SecretU64`. Its `u64` is a private
field of `mod ct`, and its view `idx@` is a closed spec fn. Outside `mod ct`, exec code cannot read
it (`idx.v` is rustc error E0616), cannot use `idx@` (spec mode only, also not as `table[idx@ as
usize]`), and cannot build a secret (`ct::SecretU64 { v: 0 }` is rejected). So no `if`, loop bound,
early exit or array index can depend on `idx`: the only things exec code can do with it are the
`ct` fns, whose bodies are branch-free (the trusted constant-time instructions). The only exec
value that depends on `idx` is a secret, so the loop cannot stop at the entry: it reads every entry
of `table` for every `idx`, in an order that cannot depend on `idx` (ascending as in the solution,
but a descending scan verifies too; what matters is that the sequence of addresses is the same for
every `idx`). No `BANNED:` list is needed.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M181` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `r@ == table[idx@ as int]`) | after the loop the invariant does not pin `acc@` down for `i == table.len()` | the `idx@ < i` invariant clause (R4) |
| invariant not satisfied at end of loop body | one pass does not keep the marked clause; here usually because the new `acc@` is not known (the default solver does not know `\|` and `&`) | the lemma call before `acc` is overwritten (R3), the other clause of the case split (R4), or OR instead of overwrite |
| invariant not satisfied before loop | the clause is false at `i == 0` with the start value of `acc` | fix the start value, or prove a fact about it first (W1: `!0` is all ones, R1) |
| assertion failed (on a bit fact such as `!0u64 == 0xFFFF_FFFF_FFFF_FFFF`) | the default solver does not know what `^`, `&`, `\|`, `!` compute | `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the formula is false on 64-bit words **as written**: bit_vector sees only the formula (and its own `requires`), not the function's `requires` or earlier facts | put the case on the left of `==>` (R2) |
| unsupported for bit-vector: expression conversion Call(… view …) | a secret's view `m@` inside a bit_vector formula | state the fact in a lemma on plain `u64` words and pass `m@` to it (R3) |
| error[E0616]: field `v` of struct `ct::SecretU64` is private | exec code read a secret (`idx.v`) | work with the `ct` fns only |
| cannot call function `vstd::view::View::view` with mode spec | exec code used `idx@` (in an `if`, as an index `table[idx@ as usize]`, …) | `@` is for specs and proofs; scan with masks instead |
| disallowed: constructor for an opaque datatype | `ct::SecretU64 { v: … }` outside `mod ct` | `ct::zero()`, or a `ct` fn on existing secrets |
| error[E0308]: mismatched types (on `table[i]` in a `proof { }` call) | spec indexing takes an `int`, and `i` is a `usize` | `table[i as int]` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `r.view() == old(table).view().index(old(idx).view())` with no ✘ under it | the postcondition with `r@` and `table[idx@]` spelled out; the tree cannot split it further | find the missing fact in the loop (R3, R4) |
| `… =~= … ✘` followed by `datatype is opaque here` (only if you compare sequences, e.g. in an extra invariant on `table@`) | a failed `==` between two sequences, compared entry by entry; the note only says the tree cannot split it further. It is not about the closed view or the private field of `ct::SecretU64`, and it is not an extra error | find the entry whose value is not known: a missing lemma call (R3), the wrong mask, or a missing write |

In the trees Verus writes `final(acc)` as `mut_ref_future(old(acc))` and `old(acc)` as
`mut_ref_current(old(acc))` (R3); `r@` is `r.view()`, and a by-value parameter `n` is `old(n)`.

---

## Part 1 · `ct_lookup`

Statement: given a public `table: &Vec<u64>` and a secret position `idx` with `idx@ < table.len()`,
return a secret `r` with `r@ == table[idx@]`, using only the `ct` fns, so the memory addresses
touched do not depend on `idx` (see *How the spec enforces constant time*). The `ct` fns used:
`eq_mask(i, s)` with view `0xFFFF_FFFF_FFFF_FFFF` when `i == s@` and `0` otherwise (its `ensures` is
an `if`, which gives the verifier one fact per case), `and_pub(m, x)` with view `m@ & x` for a
public `x`, `or(x, y)` with view `x@ | y@`, and `zero()`.

### Bit facts

**R1 · `assert(F) by (bit_vector);`** changes the **goal**: `&`, `|`, `^` and `!` on machine words
mean nothing to the default solver, not even on constants: it does not know that `!0` has every bit
set, nor that `x | 0 == x`. `by (bit_vector)` proves `F` on the 64-bit words themselves; afterwards
`F` is known. Placeholders: the constant `!0u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(!0u64 == 0xFFFF_FFFF_FFFF_FFFF);` | ✗ unknown |
| off R1 `assert(!0u64 == 0xFFFF_FFFF_FFFF_FFFF) by (bit_vector);` | ✗ postcondition `!0u64 == 0xFFFF_FFFF_FFFF_FFFF` |

**R2 · the case inside the formula, `c ==> F`,** changes the **goal**: bit_vector proves `F` from
`F` alone. The function's `requires` and earlier facts are invisible to it, so `x & !m == x` fails
even where `m == 0` is known. Put the case on the left of `==>` (or in a `requires` attached to the
assert); the ordinary solver then combines `c ==> F` with what it knows. Placeholders: `m x: u64`
with `requires m == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x & !m == x) by (bit_vector);` | ✗ assertion `assert(x & !m == x) by (bit_vector);` |
| off R2 `assert(m == 0 ==> x & !m == x) by (bit_vector);` | ✗ postcondition `x & !m == x` |

### Using the facts on the accumulator

**R3 · `proof { lemma(m@, acc@); }` before `acc` is overwritten** changes the **context**: the
lemma's `ensures`, with its parameters replaced by those views at that point, become known.
bit_vector accepts plain `u64` variables only, not a secret's view, so the lemma takes `u64` words
and the caller passes the views (and, in the exercise, the public word `table[i as int]`). Called
before the assignment, `acc@` is the old value, the one the new value is computed from; called
after it, the lemma would speak about the new value. Placeholders: the lemma `r3_and_word(m, a)`
with `m == 0xFFFF_FFFF_FFFF_FFFF ==> a & m == a` and `m == 0 ==> a & m == 0`; a secret mask `m` and
an accumulator `acc: &mut toy::Word`.

| Experiment | Verifier |
|---|---|
| off R3 `proof { r3_and_word(m@, acc@); }` | ✗ postcondition `m@ == 0xFFFF_FFFF_FFFF_FFFF ==> final(acc)@ == old(acc)@,` · ✗ postcondition `m@ == 0 ==> final(acc)@ == 0,` · ✘ `(mut_ref_future(old(acc))).view() == (mut_ref_current(old(acc))).view()` · ✘ `(mut_ref_future(old(acc))).view() == 0` |

### The scan

**R4 · an invariant split on a secret, `s@ < i ==> …` and `i <= s@ ==> …`,** changes the **goal
list**. Exec code cannot test `s@`, but specs and proofs can, so the invariant may say what the
accumulator holds on each side of the secret: one implication per side. Each pass proves both for
`i + 1` from both for `i` plus the mask's `ensures` (an `if` on the comparison, so one fact per
case; the probe below). No single formula without the case works: `acc@ == i` is false once the
loop has passed `s@`. After the loop, `i` is the bound, and the side the `requires` (or the
`ensures` case) picks is the result. Placeholders: the secret bound `s: &toy::Word`, `n: usize`,
the mask `lt_mask(i, s)` (all ones when `i < s@`), and `min(s@, n)` computed by subtracting masks
(subtracting all ones wraps to `+ 1`).

| Experiment | Verifier |
|---|---|
| off R4 `s@ < i ==> acc@ == s@,` | ✗ postcondition `s@ < n ==> r@ == s@,` · ✘ `r.view() == old(s).view()` |
| off R4 `i <= s@ ==> acc@ == i,` | ✗ invariant maintained `s@ < i ==> acc@ == s@,` · ✗ postcondition `n <= s@ ==> r@ == n,` · ✘ `r.view() == old(n)` |
| probe `assert(i < s@ ==> m@ == 0xFFFF_FFFF_FFFF_FFFF);` | ✓ known |
| probe `assert(acc@ == i);` | ✗ unknown |

Without the `i <= s@` clause, the other one breaks at `s@`'s own turn: `acc@` is unknown there, so
`acc@ == s@` after it cannot be proved.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** is `s@ >= n`, as a mask, in constant time. `acc` starts all ones
(`not(zero())`, with R1's fact that `!0` is all ones) and is ANDed with `lt_mask(i, s)` for every
`i < n`. Invariant: all ones while `i <= s@`, `0` once `s@ < i`. The lemma `r3_and_word` is called
on `m@, acc@` before `acc` is overwritten.

| Experiment | Verifier |
|---|---|
| off W1 `proof { r1_all_ones(); }` | ✗ invariant on entry `i <= s@ ==> acc@ == 0xFFFF_FFFF_FFFF_FFFF,` |
| off W1 `i <= s@ ==> acc@ == 0xFFFF_FFFF_FFFF_FFFF,` | ✗ postcondition `n <= s@ ==> r@ == 0xFFFF_FFFF_FFFF_FFFF,` · ✘ `r.view() == 18446744073709551615` |
| off W1 `s@ < i ==> acc@ == 0,` | ✗ postcondition `s@ < n ==> r@ == 0,` · ✘ `r.view() == 0` |
| off W1 `proof { r3_and_word(m@, acc@); }` | ✗ invariant maintained `s@ < i ==> acc@ == 0,` · ✗ invariant maintained `i <= s@ ==> acc@ == 0xFFFF_FFFF_FFFF_FFFF,` |

In W1 the `s@ < i` clause keeps itself (AND with `0` gives `0` whatever `acc` was). The exercise
ORs instead, and there the clause after the secret's turn does depend on the clause before it.
The exercise follows the same plan with an equality mask, a public table word, and OR from zero:
`acc = or(acc, and_pub(eq_mask(i, idx), table[i]))`. Its lemma states, for each mask value, what
`a | (m & x)` is.

## Traps

- **There is no way to index by `idx`, and that is the point.** `table[idx@ as usize]` and
  `if idx@ == i { … }` are "cannot call function `vstd::view::View::view` with mode spec";
  `idx.v` is E0616. The scan over every index is forced.
- **The default solver knows nothing about `|` and `&`** (R1). Without the lemma call, both
  invariant clauses are "not satisfied at end of loop body", although the mask's value is known
  in each case.
- **OR needs a zero to OR into.** `acc | (m & x)` is `x` at the entry's turn only if `acc` is
  still `0`, so the invariant needs the clause for the turns before `idx@`, not just the one after.
- **Overwriting is not selecting.** `acc = ct::and_pub(&m, table[i])` (no OR) clears `acc` again
  at every later turn: "invariant not satisfied at end of loop body".
- **bit_vector does not see the case you are in** (R2). Write each lemma fact as
  `m == <value> ==> …`, or bit_vector reports "bitvector assertion not satisfied".
- **Never write a view inside a bit_vector formula.** `assert(m@ == 0 ==> …) by (bit_vector);` is
  "unsupported for bit-vector". Pass the views to a `u64` lemma (R3).
- **Call the lemma before `acc = …`.** After the assignment, `acc@` is the new value, and the
  lemma would speak about it instead of the old one.
- **Spec indexing takes an `int`.** In the proof block write `table[i as int]`; `table[i]` there is
  E0308. In exec code `table[i]` is right.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a bit fact | `assert(!0u64 == 0xFFFF_FFFF_FFFF_FFFF) by (bit_vector);` | R1 |
| a bit fact for one mask value | `assert(m == 0 ==> x & !m == x) by (bit_vector);` | R2 |
| use the bit facts on the accumulator | `proof { lemma(m@, acc@, table[i as int]); }` before `acc = …` | R3 |
| say what acc holds on each side of a secret | `invariant s@ < i ==> acc@ == …, i <= s@ ==> acc@ == …` | R4 |
| a mask from a public i and a secret s | `let m = ct::eq_mask(i as u64, idx);` (all ones iff `i == idx@`) | Part 1 |
| keep x when m is all ones, nothing when m is 0 | `ct::or(&acc, &ct::and_pub(&m, x))` | Part 1 |
| an AND scan from all ones | `toy::and(&acc, &m)` from `toy::not(&toy::zero())` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

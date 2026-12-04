# M064 · Chunked reduction over a monoid: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). The guide's trait **Merge** (`mix`, `blank`, the laws
`mix_assoc` and `mix_blank`, exec `mix_exec`/`blank_exec`) and its spec fns **rep** and
**xor_all** stand in for the exercise's objects. Entry **Rn** here is function **rn_…** there;
**R6** is the law bodies in **impl Merge for XorU8**, and **Wn** is **wn_…**. Toggle a step, save,
and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `Vec` and its view `v@`, recursive `spec fn`s on `Seq`; M037 (unfolding a
last-peeling spec fn with `=~=`, loop isolation); M061/M062 (a trait with spec fns and method
contracts, `impl Trait for S`, a generic client); M063 (a trait's laws as `proof fn` members,
called as lemmas in generic code and proved in an impl: R1 and R6 recall it). **New here:** a
generic induction over a trait's laws (a recursive proof fn); `=~=` about sequences glued with
`+`; your own lemma called from exec code; `by (bit_vector)` for the laws of a byte newtype.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M064` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on a generic lemma's `ensures` | the calls made so far (laws, the recursive call) and the facts asserted do not give the claim | the missing law call (R1), the recursive call (R2), or a `=~=` that lets a spec fn unfold (R3, R5) |
| postcondition not satisfied, pointing at a law's `ensures` **in the trait**, `at the end of the function body` of an impl's `proof fn` | that impl's law body does not prove the trait's law for its type | a `by (bit_vector)` assert about the bytes (R6) |
| postcondition not satisfied on an exec fn's own `ensures` | the exec results' ensures and the lemmas called do not give it | the missing lemma call in `proof { … }` (W3), or the missing invariant (R5) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | the `=~=` step that unfolds the spec fn one element (R5) |
| precondition not satisfied at `v[i]` | `i < v.len()` is not known in the loop | restate the bound from `requires` in the invariant (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it; for a bit fact, `by (bit_vector)` (R6) |
| recursive function must have a decreases clause | a proof fn calls itself with no `decreases` line; Verus stops before verifying | add `decreases` with the length that the recursive call shrinks (R2) |
| could not prove termination, at a recursive call | the `decreases` measure is not smaller at that call | measure the argument the call shrinks (`b.len()` for a call on `b.drop_last()`) |
| unsupported for bit-vector: expression conversion … Field … | a field access (`a.0`) inside `by (bit_vector)`; Verus stops before verifying | bind the fields to locals first: `let (x, y) = (a.0, b.0);` (R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

---

## Part 1 · `lemma_mconcat_split`

Statement: a `Monoid` has `op` and `id()` with the laws `assoc`, `id_l`, `id_r` (proof fns of the
trait). `mconcat(s)` folds `op` over `s` from the left, starting at `id()`, and peels off the last
element: `mconcat(s) == op(mconcat(s.drop_last()), s.last())`. Prove, for every `Monoid` `M`, that
`mconcat(a + b) == op(mconcat(a), mconcat(b))`: the fold of `a` followed by `b` is `op` of the two
partial folds. This is the fact that lets a reduction be split into chunks and the chunk results
combined.

### Laws as lemmas

**R1 · calling a law, `T::mix_assoc(a, b, c);`** changes the **context**. In generic code (`T` is
any `Merge`) nothing about `mix` is known: `mix` has no body. Calling a law adds its `ensures` for
exactly those arguments, and nothing for any other. Regrouping four values takes two calls, one
per regrouping step. Placeholders: trait `Merge` with `spec fn mix`, `spec fn blank` and the laws
`mix_assoc(p, q, s)` (regrouping) and `mix_blank(p)` (`mix(p, blank()) == p`).

| Experiment | Verifier |
|---|---|
| probe `assert(T::mix(T::mix(a, b), c) == T::mix(a, T::mix(b, c)));` | ✗ unknown |
| off R1 `T::mix_assoc(T::mix(a, b), c, d);` | ✗ postcondition `T::mix(T::mix(T::mix(a, b), c), d) == T::mix(a, T::mix(b, T::mix(c, d)))` |
| off R1 `T::mix_assoc(a, b, T::mix(c, d));` | ✗ postcondition `T::mix(T::mix(T::mix(a, b), c), d) == T::mix(a, T::mix(b, T::mix(c, d)))` |

The probe is the law itself at `(a, b, c)`, before any call: even a law of the trait is unknown
until it is called.

### Induction

**R2 · a recursive proof fn** is a proof by induction. The `decreases n` line (after the `ensures`)
names what gets smaller, and the recursive call on `n - 1` changes the **context**: it adds the
claim for `n - 1`. Verus unfolds `rep(blank(), n)` one level by itself; with the claim for `n - 1`
and one law (`mix_blank`), that gives the claim for `n`. Placeholders: `rep(x, n)`, `x` mixed in `n` times, peeling off the last
copy; the claim `rep(blank(), n) == blank()`.

| Experiment | Verifier |
|---|---|
| probe `assert(rep(T::blank(), (n - 1) as nat) == T::blank());` | ✗ unknown |
| off R2 `r2_blank_rep::<T>((n - 1) as nat);` | ✗ postcondition `rep(T::blank(), n) == T::blank()` |

In the exercise the `decreases` line goes between `// END SPEC` and the `{`. Measure the
sequence whose last element `mconcat` peels: in `a + b` that element is `b`'s.

### Gluing sequences

**R3 · `assert(s.subrange(0, k) + s.subrange(k, s.len() as int) =~= s);`** changes the
**context**: the two pieces, glued back with `+`, are `s`. The verifier compares two sequences
element by element only when asked with `=~=`; afterwards any spec fn of the glued sequence is
that spec fn of `s`. Placeholders: `xor_all(s)`, the xor of all bytes of `s: Seq<u8>`, peeling off
the last byte; `0 <= k <= s.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.subrange(0, k) + s.subrange(k, s.len() as int) =~= s);` | ✗ postcondition `xor_all(s.subrange(0, k) + s.subrange(k, s.len() as int)) == xor_all(s)` |

The lemma's inductive step needs another sequence equality about `+`: what `a + b` is without its
last element, when `b` is not empty. Without it `mconcat(a + b)` does not unfold to anything
useful. The base case needs none: when `b` is empty, the verifier sees by itself that `a + b` is
`a`.

### Worked combination

**W1 · R1 + R2:** `rep(x, m + n) == mix(rep(x, m), rep(x, n))`, by induction on `n`, the count
whose last copy `rep` peels. Base case `n == 0`: `rep(x, n)` is `blank()`, and `mix_blank` on
`rep(x, m)` closes it. Step: the claim for `n - 1`, then one regrouping by `mix_assoc` on
`rep(x, m)`, `rep(x, n - 1)` and `x`.

| Experiment | Verifier |
|---|---|
| off W1 `T::mix_blank(rep(x, m));` | ✗ postcondition `rep(x, m + n) == T::mix(rep(x, m), rep(x, n))` |
| off W1 `w1_rep_add(x, m, (n - 1) as nat);` | ✗ postcondition `rep(x, m + n) == T::mix(rep(x, m), rep(x, n))` |
| off W1 `T::mix_assoc(rep(x, m), rep(x, (n - 1) as nat), x);` | ✗ postcondition `rep(x, m + n) == T::mix(rep(x, m), rep(x, n))` |

`lemma_mconcat_split` has the same shape on sequences: `b` plays `n`, `b.drop_last()` plays
`n - 1`, `b.last()` plays `x`. On `nat` the unfolding of `rep(x, m + n)` is automatic; on sequences
it needs the `=~=` described under R3.

## Part 2 · `reduce_range`

Statement: for any `Monoid` `M`, return the fold of `v[lo..hi)`, that is
`mconcat(v@.subrange(lo, hi))`, computed by a loop with `M::identity()` and `M::combine`.

### Exec calls through the trait

**R4 · `T::mix_exec(a, b)` in generic exec code** changes the **context**: its `ensures` ties the
exec result to the spec value, `r == T::mix(a, b)`. Nothing else about the result is known.
Placeholders: `a b c: T`.

| Experiment | Verifier |
|---|---|
| probe `assert(r == T::mix(a, b));` | ✓ known |
| off R4 `r = T::mix_exec(r, c);` | ✗ postcondition `r == T::mix(T::mix(a, b), c)` |

### The fold of the part scanned so far

**R5 · a loop over `lo..hi` with `invariant c == F(v@.subrange(lo, i))`** changes the **goal
list**. At `i == lo` the part is empty and `c` is the start value. To keep the invariant one pass
must unfold `F` one element, and for that the verifier needs "the longer part without its last
element is the shorter part": the `=~=` step from M037, now from `lo` instead of `0`. The bound
`hi <= v.len()` is restated in the invariant, since the `requires` are not known inside the loop.
Placeholders: `v: &Vec<u8>`, the running xor `c: u8`, `F = xor_all`.

| Experiment | Verifier |
|---|---|
| off R5 `hi <= v.len(),` | ✗ assertion `assert(v@.subrange(lo as int, i + 1).drop_last() =~= v@.subrange(lo as int, i as int));` · ✗ precondition `c = c ^ v[i];` |
| off R5 `c == xor_all(v@.subrange(lo as int, i as int)),` | ✗ postcondition `c == xor_all(v@.subrange(lo as int, hi as int))` |
| off R5 `assert(v@.subrange(lo as int, i + 1).drop_last() =~= v@.subrange(lo as int, i as int));` | ✗ invariant maintained `c == xor_all(v@.subrange(lo as int, i as int))` |

Without the bound, `v[i]` is not known to be in range (the precondition), and neither is the
`=~=` step, which talks about `v@` at `i`.

### Worked combination

**W2 · R4 + R5's loop:** compute `rep(x, n)` in exec code. `acc` starts at `blank_exec()` and keeps
`acc == rep(x, i)`; each pass is `acc = mix_exec(acc, x)`.

| Experiment | Verifier |
|---|---|
| off W2 `acc == rep(x, i as nat),` | ✗ postcondition `r == rep(x, n as nat)` |

`reduce_range` is the same loop with R5's invariants: the start value is `M::identity()`, and each
pass combines `acc` with `v[i]`.

## Part 3 · `reduce_two_chunks`

Statement: `reduce_two_chunks` returns `mconcat(v@)` by folding `v[0..k)` and `v[k..v.len())`
separately (as two workers would, each on its chunk) into `x` and `y`, and returning
`M::combine(x, y)`. That code is frozen; the hole is the `proof { … }` block between the folds and
the combine, which must show `op(x, y) == mconcat(v@)`.

### Worked combination

**W3 · W1 + W2 + R4: a lemma called from exec code**, inside `proof { … }`, changes the
**context** there: its `ensures` is known for the rest of the function. Compute the two parts
separately (W2), state how they glue (W1), then mix them (R4).

| Experiment | Verifier |
|---|---|
| off W3 `w1_rep_add(x, m as nat, n as nat);` | ✗ postcondition `r == rep(x, (m + n) as nat)` |

In the exercise the lemma speaks of `v@.subrange(0, k) + v@.subrange(k, v.len())`, and the
`ensures` speaks of `v@`: R3's `=~=` connects the two.

## Part 4 · `AndU8`'s laws

Statement: `AndU8(u8)` is a byte with `op(a, b) == AndU8(a.0 & b.0)` (bitwise and) and
`id() == AndU8(0xFF)` (all bits set), both frozen, as are `combine` and `identity`. Prove the
three laws `assoc`, `id_l` and `id_r`.

### A law in an impl

**R6 · a law in an impl** is a `proof fn` whose **goal** is the trait's `ensures`, with the impl's
spec fn bodies unfolded. For `XorU8` (`mix` is xor of the bytes, `blank()` is `XorU8(0)`) the goal of
`mix_assoc` is `XorU8((p.0 ^ q.0) ^ s.0) == XorU8(p.0 ^ (q.0 ^ s.0))`: a bit-vector fact. The plain
solver does not know it. `assert(F) by (bit_vector);` proves `F` by bit-blasting, from nothing else
in the context, and `F` may mention only plain integer variables: bind the fields to locals first.
Placeholders: `XorU8(u8)`, `let (x, y, z) = (p.0, q.0, s.0);`.

| Experiment | Verifier |
|---|---|
| probe `assert((x ^ y) ^ z == x ^ (y ^ z));` | ✗ unknown |
| off R6 `assert((x ^ y) ^ z == x ^ (y ^ z)) by (bit_vector);` | ✗ postcondition `Self::mix(Self::mix(p, q), s) == Self::mix(p, Self::mix(q, s))` |
| off R6 `assert(x ^ 0u8 == x) by (bit_vector);` | ✗ postcondition `Self::mix(p, Self::blank()) == p` |

The two postcondition failures point at the laws' `ensures` in the trait, as for any impl fn
(M061). Writing the fields directly, `assert((p.0 ^ q.0) ^ s.0 == …) by (bit_vector);`, stops Verus
with "unsupported for bit-vector: expression conversion … Field". `AndU8` needs one such assert per
law, with `&` and the literal `0xFFu8`.

## Traps

- **Induct on `b`, not `a`.** `mconcat` peels off the last element, and the last element of
  `a + b` is `b`'s. `decreases b.len()` with the call on `b.drop_last()`; with `decreases a.len()`
  the recursive call gives "could not prove termination".
- **The `decreases` line is yours.** The spec region ends after the `ensures`; put `decreases …` on
  its own line before the `{`. Without it: "recursive function must have a decreases clause".
- **`(a + b).drop_last()` is not known to be `a + b.drop_last()`** until a `=~=` says so (R3's kind
  of step). Without it the inductive step's postcondition fails, even with the recursive call and
  `assoc`.
- **Laws are not facts until called** (R1). In generic code `M::assoc` and `M::id_r` are lemmas:
  call them with the exact arguments the step needs.
- **`requires` are forgotten inside loops**: restate `hi <= v.len()` in `reduce_range`'s invariant,
  or `v[i]` fails its precondition (R5).
- **`subrange` takes `int`**: `v@.subrange(lo as int, i as int)`; `i + 1` on a `usize` is already an
  `int` in spec code.
- **`by (bit_vector)` sees only its own formula**, over plain integer variables: no fields
  (`a.0`), no facts from the context. Bind `let x = a.0;` first (R6).
- **`reduce_two_chunks`'s proof block must glue the chunks back**: the lemma gives the fold of
  `v@.subrange(0, k) + v@.subrange(k, v.len())`, which is `v@` only after a `=~=` (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a trait's law in generic code | `T::law(x, y, z);` in proof code: its `ensures` at those arguments | R1 |
| a proof by induction | a recursive `proof fn` with `decreases n`; call it on the smaller case | R2 |
| glue two pieces back | `assert(s.subrange(0, k) + s.subrange(k, s.len() as int) =~= s);` | R3 |
| the spec value of an exec trait call | `let r = T::op_exec(a, b);` gives `r == T::op(a, b)` | R4 |
| fold of the part scanned so far | `for i in lo..hi invariant hi <= v.len(), acc == F(v@.subrange(lo as int, i as int))` | R5 |
| unfold a last-peeling fold one element | `assert(v@.subrange(lo as int, i + 1).drop_last() =~= v@.subrange(lo as int, i as int));` | R5 |
| prove a bit law on a byte newtype | `let (x, y, z) = (a.0, b.0, c.0); assert(F(x, y, z)) by (bit_vector);` | R6 |
| a lemma's fact in exec code | `proof { lemma(args); }` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

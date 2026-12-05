# H117 · SECDED (72,64) decoder: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants and loop isolation, `Vec` and its view `v@`, recursive spec fns with `decreases`,
`assert`, `proof { }` blocks in exec code, enums. M037 (*Prefix sums*) met the prefix unfolding
with `=~=`; M212 (*SECDED Hamming(8,4)*) met the code itself on one byte, and `by (bit_vector)`
with its own `requires`.
**New here:** a bit-level fact proved once over `u64` parameters and used on the values of a
recursive spec fn; induction over `Seq::update`; an exec XOR fold with a prefix invariant; a
`&mut Vec` corrected in place with `set`, `old` and `final`.

Symbols: `^` is XOR (exclusive or), never a power. On `u64` it works bit by bit; on `bool`,
`a ^ b` is true when exactly one of `a`, `b` is. The *parity* of some bits is their XOR. A
*SECDED* code (single error correction, double error detection) stores data so that one flipped
bit can be located and undone, and two flipped bits are reported instead of being "corrected"
into a wrong word. The *syndrome* `syn(c)` of a received word is the XOR of the positions of its
set bits. In the textbook extended Hamming (72,64) layout used here (real memory controllers
often use an equivalent Hsiao code, where the syndrome is not a position) a codeword has
syndrome 0, so one flip at position `p` makes the syndrome `p`. A codeword also has even overall
parity, so one flip makes `par` true and two flips make it false again.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H117` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | no fact gives that clause. In a flip lemma: a `=~=` assert (R4), the recursive call (R5) or an XOR fact (R6) is missing. In `secded`: one of the lemma calls is missing | the missing step |
| invariant not satisfied at end of loop body | the prefix one bit longer is not unfolded | `lemma_prefix_step(c@, i as int)` in a `proof { }` block (R1, R2) |
| precondition not satisfied (at a lemma call, or at `c[i]`) | the call's `requires` (or the index bound) is not known there. Inside a loop: the length was not restated (R2) | restate `c.len() == 72` in the invariant |
| assertion failed (a plain `assert` about `^`) | the ordinary solver does not know what `^` computes on integers | call an XOR lemma proved by (bit_vector) (R6) |
| bitvector assertion not satisfied | the bit-vector solver found a counterexample from its own `requires`: a hypothesis such as `x != y` is missing there (R7) | add it to the assert's `requires`, or write the fact as an implication |
| note: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus stops at two errors per function | fix those two, then look again |
| note: recommendation not met: value may be out of range of the target type (use `#[verifier::truncate]` …), at a cast such as `p as u64` | printed next to a real error in a lemma whose `requires` puts no bound on `c.len()`; it is not itself an error | ignore it and fix the error above it (the missing step); no cast change is needed |
| Verus does not come back (no result after a minute) | a `by (bit_vector)` assert mentions a recursive spec fn such as `syn` (measured: still running after 90 s) | stop it; prove the fact over plain `u64` parameters and call that lemma (R6) |

In the trees Verus writes a parameter `x` as `old(x)`, and for a `&mut` parameter `final(c)` as
`mut_ref_future(old(c))` and `old(c)` as `mut_ref_current(old(c))`.

---

## Part 1 · `decode`

Statement: for a received word `c` of length 72, return `dec_spec(old(c)@)`, and leave `c` as
`correct(old(c)@)`: on `Corrected(k)` bit `k` is flipped back, otherwise `c` is unchanged. One
pass over the bits computes `syn` and `par`. The pass needs milestone 2, `lemma_prefix_step`.

### Unfolding a spec fn on a prefix

**R1 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
`syn`, `par` and the guide's `xsum` peel off the last element. Unfolding `xsum` of the prefix one
element longer needs "that prefix without its last element is the shorter prefix", which the
verifier does not see alone. `=~=` makes it compare the two sequences element by element
(extensionality). The last element of the longer prefix, `s[k]`, it knows already. Placeholders:
the stripe parity `xsum(s)` of `s: Seq<u8>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(0, k + 1).last() == s[k]);` | ✓ known |
| off R1 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `xsum(s.subrange(0, k + 1)) == xsum(s.subrange(0, k)) ^ s[k],` |

### The XOR fold loop

**R2 · an exec fold with a prefix invariant** changes the **goal list**. The loop keeps "the
accumulator is the spec fn of the scanned prefix", `x == xsum(v@.subrange(0, i as int))`, plus the
length from `requires`, restated because a loop does not see the `requires`. The body unfolds the
prefix one element (R1, here by calling `r1_prefix`). After the loop, one more `=~=` turns the full
prefix into `v@`. Placeholders: `v: &Vec<u8>` of length 16, the parity byte `x: u8`.

| Experiment | Verifier |
|---|---|
| off R2 `v.len() == 16,` | ✗ precondition `r1_prefix(v@, i as int);` · ✗ precondition `x = x ^ v[i];` |
| off R2 `x == xsum(v@.subrange(0, i as int)),` | ✗ postcondition `x == xsum(v@),` |
| off R2 `r1_prefix(v@, i as int);` | ✗ invariant maintained `x == xsum(v@.subrange(0, i as int)),` |
| off R2 `assert(v@.subrange(0, 16) =~= v@);` | ✗ postcondition `x == xsum(v@),` |

In `decode` the fold keeps two accumulators, `s` for `syn` and `b` for `par`. The exec update
`s = s ^ (i as u64)` has the same XOR order as `syn`'s body (`syn(drop_last) ^ position`), so the
unfolded spec and the exec value match with no swap.

### Correcting in place

**R3 · `c: &mut Vec<bool>` with `c.set(j, b)`** changes the **context**: afterwards `c@` is the old
`c@` updated at `j`, with the same length. In the `ensures`, `old(c)` is `c` at the call and
`final(c)` is `c` at the return. A `u64` used as an index is cast to `usize`. That cast is
narrowing, so its value is known only where the `u64` is known to fit: inside `if k < 16` the cast
keeps the value and the read `c[j]` is in bounds. Placeholders: a 16-bit map `c`, a requested
position `k: u64`.

| Experiment | Verifier |
|---|---|
| probe `let bad = c[k as usize];` | ✗ precondition `let bad = c[k as usize];` |
| off R3 `c.set(j, !b);` | ✗ postcondition `k < 16 ==> final(c)@ == old(c)@.update(k as int, !old(c)@[k as int]),` · ✘ `(mut_ref_future(old(c))).view() =~= (mut_ref_current(old(c))).view().update(old(k), !((mut_ref_current(old(c))).view().index(old(k))))` |

`decode`'s last step is the same shape: in the branch `b && s < 72`, `let k = s as usize;`, read
`c[k]`, `c.set(k, !v)`. `correct(old(c)@)` then unfolds to the same `update`.

## Part 2 · `secded` and the milestones

Statement: for a codeword `w` and positions `p != q` below 72, `w` decodes `Clean`, `flip(w, p)`
decodes `Corrected(p)` and `correct` gives back `w`, and `flip(flip(w, p), q)` decodes
`DoubleError`. The work is in milestones 1, 3 and 4: the XOR algebra, and what one flip does to
`syn` and `par`.

### Update meets drop_last

**R4 · `s.update(p, v)` against a last-element spec fn** changes the **context**, in two cases. If
`p` is the last index, dropping the last element removes the change:
`s.update(p, v).drop_last() =~= s.drop_last()`. Otherwise the change survives in the shorter
sequence: `s.update(p, v).drop_last() =~= s.drop_last().update(p, v)`. Each is an extensionality
assert. The last element after the update is known without one. `flip(c, p)` is
`c.update(p, !c[p])`, so this is the case split of both flip lemmas. Placeholders: the popcount
`ones(s)` of a dirty-bit map `s: Seq<bool>`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.update(p, v).drop_last() =~= s.drop_last());` | ✗ postcondition `ones(s.update(p, v)) == if p == s.len() - 1 {` |
| probe `assert(s.update(p, v).last() == s.last());` | ✓ known |
| off R4 `assert(s.update(p, v).drop_last() =~= s.drop_last().update(p, v));` | ✗ postcondition `ones(s.update(p, v)) == if p == s.len() - 1 {` |

### Induction on the sequence

**R5 · a recursive call on `s.drop_last()`** changes the **context**: it is the induction
hypothesis, the lemma's own `ensures` for the shorter sequence. `decreases s.len()` makes the call
legal. The empty case unfolds by itself. In the flip lemmas the call is
`lemma_flip_syn(d, p)` with `d = c.drop_last()`, only in the case `p < c.len() - 1`, where the
flip survives in `d` (R4). Placeholders: `ones(s) <= s.len()`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_bound(s.drop_last());` | ✗ postcondition `ones(s) <= s.len(),` |

### XOR algebra on spec values

**R6 · a bit_vector lemma over plain parameters** changes the **context** where it is called.
The ordinary solver does not know what `^` computes. The bit-vector solver does, but it cannot
take a recursive spec fn: `assert((xsum(s) ^ x) ^ x == xsum(s)) by (bit_vector)` does not come back
(measured: still running after 90 s). So prove the fact once, by (bit_vector), in a `proof fn`
over `u8` (or `u64`) parameters, and call it with the spec values, `xor_cancel(xsum(s), x)`.
Choose the arguments so that the lemma's clause, with them substituted, is exactly the goal:
write the goal's two sides down first, then match them against the clause. Here `a := xsum(s)`
turns `(a ^ x) ^ x == a` into `(xsum(s) ^ x) ^ x == xsum(s)`. Placeholders: `xor_cancel(a, x)`,
the stripe parity `xsum(s)`.

| Experiment | Verifier |
|---|---|
| off R6 `assert((a ^ x) ^ x == a) by (bit_vector);` | ✗ postcondition `(a ^ x) ^ x == a,` |
| probe `assert((xsum(s) ^ x) ^ x == xsum(s));` | ✗ unknown |
| off R6 `xor_cancel(xsum(s), x);` | ✗ postcondition `(xsum(s) ^ x) ^ x == xsum(s),` |

### Two different positions

**R7 · `by (bit_vector) requires A`** changes the **goal list**: `A` is proved first, then the
bit-vector solver proves the fact from `A` alone. It does not see the fn's `requires`. "Two
different values XOR to a nonzero value" needs `x != y` there (or written as the implication
`x != y ==> x ^ y != 0`, which needs no `requires`). An `int` in range cast to a machine type keeps
its value, so distinct `int`s in range give distinct casts with no step. In `secded`,
`p as u64 != q as u64` follows from `0 <= p, q < 72` and `p != q`. Placeholders: `xor_ne(x, y)` on
`u8`, positions `i, j < 200`.

| Experiment | Verifier |
|---|---|
| probe `assert(x ^ y != 0) by (bit_vector);` | ✗ assertion `assert(x ^ y != 0) by (bit_vector);` |
| off R7 `assert(x ^ y != 0) by (bit_vector) requires x != y;` | ✗ postcondition `x ^ y != 0,` |
| probe `assert((i as u8) != (j as u8));` | ✓ known |
| off R7 `xor_ne(i as u8, j as u8);` | ✗ postcondition `(i as u8) ^ (j as u8) != 0,` |

### Worked combination

**W1 · R4 + R5 + R6:** the RAID-5 small write. Writing `v` over the byte at `p` changes the parity
by the old byte and the new one: `xsum(s.update(p, v)) == xsum(s) ^ s[p] ^ v`. Name
`d = s.drop_last()`. At the last index: the `=~=` assert, then `xor_cancel` (the old byte cancels).
Elsewhere: the `=~=` assert, the recursive call, then `xor_swap` (the last byte moves past `s[p]`
and `v`). Every step is needed.

| Experiment | Verifier |
|---|---|
| off W1 `assert(s.update(p, v).drop_last() =~= d);` | ✗ postcondition `xsum(s.update(p, v)) == xsum(s) ^ s[p] ^ v,` |
| off W1 `xor_cancel(xsum(d), s[p]);` | ✗ postcondition `xsum(s.update(p, v)) == xsum(s) ^ s[p] ^ v,` |
| off W1 `assert(s.update(p, v).drop_last() =~= d.update(p, v));` | ✗ postcondition `xsum(s.update(p, v)) == xsum(s) ^ s[p] ^ v,` |
| off W1 `w1_raid_update(d, p, v);` | ✗ postcondition `xsum(s.update(p, v)) == xsum(s) ^ s[p] ^ v,` |
| off W1 `xor_swap(xsum(d), s[p], v, s.last());` | ✗ postcondition `xsum(s.update(p, v)) == xsum(s) ^ s[p] ^ v,` |

`lemma_flip_syn` has this shape with positions in place of bytes. `syn` adds a position only when
the bit is set, so each case splits once more on that bit, and two of the four sub-cases need no
XOR fact at all. `lemma_flip_par` has the same shape with no XOR lemma, because the ordinary
solver knows `^` on `bool`.

## Traps

- **No recursive spec fn inside `by (bit_vector)`** (R6). Verus does not come back (measured:
  still running after 90 s on `xsum`). Prove XOR facts over `u64` parameters in milestone 1 and
  call it with `syn(d)`.
- **The bit-vector solver sees only its own formula**: no `requires` of the fn, no `let`s (R7).
  An implication `x != y ==> x ^ y != 0` in the formula works as well as a `requires`.
- **`syn` adds a position only when the bit is set.** In `lemma_flip_syn` split on `c[p]` (the
  last bit) or `c.last()`. One branch of each case needs no XOR fact. The swap clause
  `(a ^ x) ^ y == (a ^ y) ^ x` reads the same with `x` and `y` exchanged, so either argument
  order works.
- **`flip(c, p).drop_last()` is not `flip(c.drop_last(), p)` when `p` is the last index.** There
  it is `c.drop_last()` itself (R4). Use two cases.
- **Loop isolation forgets the length** (R2). Without `c.len() == 72` in the invariant, both the
  `lemma_prefix_step` call and `c[i]` fail their preconditions (measured).
- **`s as usize` is narrowing.** Cast only inside `s < 72`, where the value is kept (R3).
- **`correct(flip(w, p)) == w` needs no `=~=`.** An `==` between two `Seq`s written in an
  `ensures` is proved element by element. What it does need is the `Corrected(p)` payload, from
  `lemma_xor`'s `0 ^ x == x` (measured: without the call, both the Corrected and the correct
  clauses fail).
- **Two errors are reported per function at most.** After fixing them, re-run to see the rest.
- **`^` is XOR, not a power.** `2 ^ 3` is 1.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element spec fn on a prefix | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R1 |
| fold a Vec in one pass | `invariant v.len() == 16, x == xsum(v@.subrange(0, i as int)),` then `assert(v@.subrange(0, 16) =~= v@);` after the loop | R2 |
| flip one bit of a `&mut Vec<bool>` | `let j = k as usize; let b = c[j]; c.set(j, !b);` under `k < 16` | R3 |
| update meets `drop_last`, last index | `assert(s.update(p, v).drop_last() =~= s.drop_last());` | R4 |
| update meets `drop_last`, other index | `assert(s.update(p, v).drop_last() =~= s.drop_last().update(p, v));` | R4 |
| induction hypothesis | `r5_bound(s.drop_last());` with `decreases s.len()` | R5 |
| XOR algebra on a spec value | `proof fn xor_cancel(a: u8, x: u8) ensures (a ^ x) ^ x == a { assert(…) by (bit_vector); }`, then `xor_cancel(xsum(s), x);` | R6 |
| `x ^ y != 0` for different `x`, `y` | `assert(x != y ==> x ^ y != 0) by (bit_vector);` | R7 |
| a spec fn of an updated sequence, by induction | per case: the `=~=` assert, (other index) the recursive call, an XOR lemma where the two sides differ | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

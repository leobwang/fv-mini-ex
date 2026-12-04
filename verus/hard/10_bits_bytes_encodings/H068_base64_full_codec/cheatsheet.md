# H068 · Base64 with padding: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and `v@`, `Seq`, `spec fn`, `proof fn`, recursive spec fns with `decreases`,
lemma calls, `proof { … }` blocks. From earlier problems: `=~=` (M037), `assert(…) by (bit_vector)
requires …;` (M121), the Base64 group codec and an Option helper with `?` (M128).
**New here:** induction from the front of a sequence (a recursive call on `s.subrange(k, ..)`),
`=~=` at the induction step of a lemma about `u + w`, `hide(f)`, completeness at a `None` exit
(`assert forall … implies false by { … }`), injectivity of a recursive encoder by induction on two
sequences, completeness at a `Some` exit from injectivity, Option tests in exec code,
`Vec::append`, a ghost counter.

Words used below. A **sextet** is a 6-bit value, one Base64 character. A decoder is **sound** when
every `Some(v)` it returns satisfies `b64(v) == t`, and **complete** when it returns `Some(v)` for
every `v` with `b64(v) == t` (such a `v` is a **preimage** of `t`). The **pad bits** are the low
bits of the last sextet before `=` that no byte fills: 4 bits in `xy==`, 2 bits in `xyz=`.
Canonical text has them 0. **Base16** (hex, RFC 4648 §8) writes each byte as two digits, and
**Base32** (RFC 4648 §6) writes 5 bytes as 8 characters of 5 bits; the guide uses both.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H068` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply the clause | the lemma call or `=~=` that supplies the missing fact |
| assertion failed, pointing at `assert forall … by {` | for an arbitrary value of the bound variable, the block did not prove the conclusion | a lemma call at that value inside the block (R4, R6) |
| precondition not satisfied (at a lemma call, or at `d.unwrap()`) | the callee's `requires` is not known there | prove it first: often an `=~=` (R5), or a test such as `d.is_none() \|\|` (R7) |
| invariant not satisfied at end of loop body | invariant + guard, then the body, do not give the invariant again | the lemma call in the body, or the ghost update (R9) |
| while loop: Resource limit (rlimit) exceeded / function body check: Resource limit (rlimit) exceeded | the solver gave up on that loop or function: it spent its budget elsewhere | `hide(enc_group);` (R3); invariants without `/` and `%` (R9) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the assert from its own `requires` | add the missing hypothesis to its `requires` |
| cannot test variant in exec mode | `d is None` in exec code | `d.is_none()` (R7) |
| matches with && is currently not allowed on the right-hand-side of most binary operators | `P ==> r matches Some(w) && …` | parenthesise: `P ==> (r matches Some(w) && …)` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `v` as `old(v)` and `e as nat` as `clip(nat, e)`.

---

## Part 1 · `decode_last_group` (milestones `lemma_b64_rest`, `lemma_enc_group_injective`, `lemma_b64_injective`)

Statement: for the 4 characters of a last group, `Some(w)` only when `b64(w@)` is exactly those 4
characters, and `Some(w)` for every `w` of 1 to 3 bytes whose `b64` they are. The canonical rules
live here: `=` only in the last one or two positions, and zero pad bits. Decode with `A` (sextet 0)
in place of each `=`, then the bytes the padding drops must be 0: `QR==` decodes to `0x41, 0x10,
0x00`, whose second byte is not 0. Completeness needs injectivity of `b64` (`lemma_b64_injective`),
which needs the lengths of encodings (`lemma_b64_rest`) and injectivity of one group
(`lemma_enc_group_injective`). The milestone `lemma_b64_rest(v, k)` gives the length of `b64(v)`,
`4 * ((v.len() + 2) / 3)`, and says that after the first `4 * k` characters comes exactly
`b64(v.subrange(3 * k, ..))`; `b64_decode` (Part 2) uses its second half.

### Induction from the front

**R1 · a proof fn that calls itself on `s.subrange(1, s.len() as int)`** changes the **context**:
the call puts its `ensures` for the shorter sequence, the induction hypothesis, into the context.
`decreases s.len()` accepts the call. A recursive spec fn such as `hex(s)` unfolds one level by
itself (two digits, then `hex` of the rest) and no further, so without the hypothesis the length of
the rest is unknown. Placeholders: `s: Seq<u8>`, Base16 `hex`.

| Experiment | Verifier |
|---|---|
| off R1 `r1_hex_len(s.subrange(1, s.len() as int));` | ✗ postcondition `hex(s).len() == 2 * s.len()` |

**R2 · a lemma about `u + w` by induction on `u`** changes the **context** twice. `b32(u + w)`
unfolds to the first group of `u`, then `b32` of `(u + w)` without its first 5 bytes. The
hypothesis (the recursive call) is about `u.subrange(5, ..) + w`, a different-looking sequence.
`assert((u + w).subrange(5, (u + w).len() as int) =~= u.subrange(5, u.len() as int) + w);` proves
them equal element by element, and the hypothesis then applies to the unfolded term. The exercise's
`lemma_b64_concat` (Part 2) is this lemma with 3 for 5, and `lemma_b64_rest` needs the same kind of
`=~=` for its subrange of a subrange. Placeholders: `u w: Seq<u8>` with `u.len() % 5 == 0`,
Base32 `b32`.

| Experiment | Verifier |
|---|---|
| probe `assert(b32(u + w) == b32(u) + b32(w));` | ✗ unknown |
| off R2 `assert((u + w).subrange(5, (u + w).len() as int) =~= u.subrange(5, u.len() as int) + w);` | ✗ postcondition `b32(u + w) == b32(u) + b32(w)` |
| off R2 `r2_b32_concat(u.subrange(5, u.len() as int), w);` | ✗ postcondition `b32(u + w) == b32(u) + b32(w)` |

### Keeping a definition out of the way

**R3 · `hide(f);`** changes the **context**: from that line to the end of the function, the body of
the non-recursive spec fn `f` is unknown, and `f` is only a name. Without it the solver unfolds `f`
at every call it meets. `b32_group`'s (and `enc_group`'s) `/` and `%` on a large number then make
it lose its way on arithmetic the proof does need, here the loop invariant `i % 5 == 0`, and it
reports "rlimit exceeded". The loop never needs the characters: the helper's `ensures` and R2 speak
of `b32_group(…)` as a whole. A fact about the body that a hidden function needs comes in through
a lemma that does not hide it (the exercise's given `lemma_group_chars`). Placeholders: `data:
&[u8]`, a loop over whole 5-byte groups, invariant `out@ == b32(data@.subrange(0, i as int))`.

| Experiment | Verifier |
|---|---|
| off R3 `hide(b32_group);` | ✗ out of resource `while n - i >= 5` |

In the exercise the proofs the SKELETON plans for `lemma_b64_rest`, `lemma_b64_injective` and
`b64_decode` need `hide(enc_group)` (measured: without it each gives "function body check:
Resource limit (rlimit) exceeded"). That is a fact about those proofs, not about every proof: a
`lemma_b64_rest` with one more `=~=` (on `b64(v).subrange(4 * k, ..)` against the same subrange
of the shorter sequence's text) went through without the hide. Keep it as a margin. R2's example
verifies without its hide.
`lemma_b64_concat` verifies without it where it sits in the file, but ran out of resources when
placed with the other milestones at the top: write the hide there too. In `decode_last_group` it is
optional; with it a missing step shows as a failed assertion rather than "rlimit exceeded".

### Completeness at a `None` exit

**R4 · `assert forall|v| … implies false by { … }` before `return None;`** changes the **goal
list**. At that return the completeness `ensures`, `forall|v| hex(v) == t@ ==> r is Some`, becomes
the goal "no `v` has `hex(v) == t@`". The `assert forall` proves it for an arbitrary `v`, and the
block may call lemmas at that `v`; here the length lemma R1 says `hex(v)` has even length.
Placeholders: `t: &[u8]` of odd length.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|v: Seq<u8>\| #[trigger] hex(v) == t@ ==> false);` | ✗ unknown |
| off R4 `r1_hex_len(v);` | ✗ assertion `hex(v) == t@ implies false` |

The plain `assert(forall …)` has no place to call a lemma at `v`, so it fails.

### Injectivity

**R5 · injectivity by induction on both sequences** changes the **context**: one recursive call on
both tails. Its `requires` asks that the encodings of the tails be equal: each is the text after the
first two digits, which takes one `=~=` per side against the subrange of the common text. The first
bytes agree because their digits agree, once the digits of both are named (the `t[0]`, `t[1]`
assert). Placeholders: `u v: Seq<u8>` with `hex(u) == hex(v)`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(hex(u.subrange(1, u.len() as int)) =~= t.subrange(2, t.len() as int));` | ✗ precondition `hex(u) == hex(v)` |
| off R5 `assert(hex(v.subrange(1, v.len() as int)) =~= t.subrange(2, t.len() as int));` | ✗ precondition `hex(u) == hex(v)` |
| off R5 `r5_hex_injective(u.subrange(1, u.len() as int), v.subrange(1, v.len() as int));` | ✗ postcondition `u == v` |
| off R5 `assert(t[0] == hex_char(v[0] / 16) && t[1] == hex_char(v[0] % 16));` | ✗ assertion `assert(u.subrange(0, 1) =~= v.subrange(0, 1));` |

`lemma_b64_injective` is R5 with groups of 3 bytes, plus the cases where the two lengths end
differently: a `=` on one side against an alphabet character on the other, which the given
`lemma_group_chars` supplies. The first group is `lemma_enc_group_injective`: one bit_vector assert
whose 4 `requires` are the 4 sextet equalities in `enc_group`'s own `/` and `%` form, written
on the `u8` parameters. It needs no helper lemma about `b64_char`: the ordinary solver proves the
4 lines from the lemma's `requires` by itself.

### Completeness at the `Some` exit

**R6 · soundness plus injectivity** changes the **goal**: at a `Some(w)` exit the completeness
`ensures` asks that `w@` equal every `v` with `hex(v) == t@`. For an arbitrary such `v`,
`hex(v) == hex(w@)`, and the injectivity lemma gives `v == w@`. Placeholders: `w: Vec<u8>` with
`hex(w@) == t@`.

| Experiment | Verifier |
|---|---|
| off R6 `r5_hex_injective(v, w@);` | ✗ assertion `implies w@ == v by {` |

### Option in exec code

**R7 · `d.is_none()`, `d.unwrap()` and `||`** change the **goal list**. In exec code an `Option`
is tested with `d.is_none()` (`d is None` is spec only). `d.unwrap()` has the precondition
`d is Some`. In `A || B`, `B` is checked knowing `!A`, so `d.is_none() || d.unwrap() == 0` is safe,
and so is the exercise's `d.is_none() || d.unwrap().2 != 0`. Inside a `proof { … }` block
`d.unwrap()` is the spec form, with no precondition, so it reads the value even where `d` is not
known to be `Some` (`d->0` is the same); the exercise's `None` exits use it for the decoded bytes.
Placeholders: `d = hex_byte(c0, c1)`.

| Experiment | Verifier |
|---|---|
| probe `let bad = d.unwrap();` | ✗ precondition `let bad = d.unwrap();` |
| probe `proof { let x = d.unwrap(); }` | ✓ known |
| off R7 `return None;` | ✗ postcondition `r matches Some(b) ==> b != 0 && hex_char(b / 16) == c0` · ✘ `!(b == 0)` |

### Worked combination

**W1 · R6 + R7:** decode exactly two hex characters, sound and complete. With a text this short the
`None` exit needs no proof: the solver unfolds `hex(v)` for a one-byte `v` and sees two hex digits,
so `hex_byte` would have been `Some`. A longer text needs R4. Soundness needs `hex(w@)` unfolded
down to the empty rest, and completeness is R6.

| Experiment | Verifier |
|---|---|
| off W1 `assert(hex(w@.subrange(1, 1)).len() == 0);` | ✗ precondition `r5_hex_injective(v, w@);` · ✗ postcondition `res matches Some(w) ==> hex(w@) == t@` |
| off W1 `r5_hex_injective(v, w@);` | ✗ assertion `implies w@ == v by {` |

`decode_last_group` has three such cases (`xyzw`, `xyz=`, `xy==`). In each `None` exit, split on
`w.len()`: the lengths that do not match the case meet an alphabet character where the case has
`=`; the matching length meets `A` at the pad positions (given `lemma_group_chars`), so
`decode_group` saw the characters of `enc_group(w[0], …, 0)` and `lemma_enc_group_injective` makes
the dropped bytes 0.

## Part 2 · `b64_decode` (milestone `lemma_b64_concat`)

Statement: sound and complete for any bytes `t`. The milestone `lemma_b64_concat(u, w)` says that
cutting the bytes at a group boundary (`u.len() % 3 == 0`) cuts the text there too:
`b64(u + w) == b64(u) + b64(w)`; it is R2 with 3 for 5. Every `None` exit needs
`lemma_b64_rest`: for a preimage `v`, the text not decoded yet is the encoding of the bytes not
decoded yet. The loop's soundness step has the shape of R3's loop: per group, mention
`b64(s.subrange(3, 3))` so that `b64(s)` unfolds down to its empty rest, call the concatenation
lemma on the prefix and the group, and `=~=` the two pieces against the longer prefix.

### Building the result

**R8 · `a.append(&mut b)`** changes the **context**: afterwards `a@` is the old `a@` followed by the
old `b@`, and `b` is empty. A later proof that needs the old values must save them first, in
`let ghost` names. Placeholders: `a b: Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R8 `r.append(&mut b);` | ✗ postcondition `r@ == a@ + b@` |
| probe `assert(b@.len() == 0);` | ✓ known |

### A ghost counter

**R9 · `let ghost mut g: int = 0;` and `proof { g = g + 1; }`** change the **context**: a counter
that exists only for the proof. Invariants written with it (`i == 4 * g`, `out.len() == 3 * g`) are
linear: no `/` or `%`, and no `i % 4 == 0` to maintain. In the exercise such invariants are what
keeps the loop inside the resource limit. Placeholders: `t: &[u8]` with `t.len() % 4 == 0`, 3 bytes
out per 4 characters in.

| Experiment | Verifier |
|---|---|
| off R9 `proof { g = g + 1; }` | ✗ invariant maintained `i == 4 * g` · ✗ invariant maintained `out.len() == 3 * g` |

The decoder combines the parts: `hide(enc_group)` (R3), a length check whose `None` exit is R4 with
`lemma_b64_rest(v, 0)`, a loop over the groups before the last with the counter (R9), soundness by
`lemma_b64_concat` (R2), a `None` exit per group (R4, with `lemma_b64_rest(v, g)` and the given
`lemma_group_chars`), the last group by `decode_last_group`, `out.append` (R8), and R6 at the end.

## Traps

- **The solver runs out of resources, not out of facts.** `enc_group`'s body has `/` and `%` on a
  24-bit number, and every unfolding brings them back. `hide(enc_group)` where its characters are
  not needed (R3), and write loop invariants with a ghost counter instead of `/` and `%` (R9).
  Measured: without the hide the planned proofs of `lemma_b64_rest`, `lemma_b64_injective` and
  `b64_decode` each exceed the limit, and so does `lemma_b64_concat` when it sits at the top of
  the file (a proof with other steps may not; keep the hide anyway). Their
  empty stubs can too: `lemma_b64_rest` and `lemma_enc_group_injective` report "rlimit exceeded"
  on the first run, before you have written anything.
- **After `hide`, facts about `enc_group` come only from lemma calls**, and only at the arguments
  named: call `lemma_group_chars(w[0], w[1], 0)` for a 2-byte tail, not `(w[0], w[1], w[2])`.
- **A recursive spec fn unfolds one level per mention.** `b64(s)` for 3 bytes unfolds to 4
  characters plus `b64(s.subrange(3, 3))`, which stays folded until a line mentions it:
  `assert(b64(s.subrange(3, 3)).len() == 0);`.
- **A subrange of a subrange is not the same term** as the direct subrange; `=~=` makes them equal
  (R2, R5).
- **`'='` (0x3D) is not in the alphabet**, so `decode_group` rejects a misplaced `=` by itself. The
  decoder only decides where `=` may stand: the last one or two positions.
- **Pad bits:** decoding `xy==` as `xyAA` gives three bytes; the last two must be 0, or the text
  is not canonical (`QR==`). For `xyz=` the third byte must be 0.
- **`n - i > 4`, not `i + 4 < n`**: the subtraction cannot overflow once `i < n` is an
  invariant.
- **`d is None` does not compile in exec code**: use `d.is_none()` (R7).
- **`P ==> r matches Some(w) && w@ == v`** needs parentheses around the right side.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `f(s)` for all `s`, `f` recursive from the front | `proof fn l(s) ensures … decreases s.len() { if s.len() > 0 { l(s.subrange(1, s.len() as int)); } }` | R1 |
| `f(u + w) == f(u) + f(w)` at a group boundary | `assert((u + w).subrange(k, (u + w).len() as int) =~= u.subrange(k, u.len() as int) + w); l(u.subrange(k, u.len() as int), w);` | R2 |
| keep a heavy spec fn's body out of the solver | `hide(enc_group);` as the first line | R3 |
| completeness at `return None;` | `assert forall\|v: Seq<u8>\| #[trigger] b64(v) == t@ implies false by { lemma(v); }` | R4 |
| injectivity of a recursive encoder | one recursive call on both tails, after `=~=` on the text after the first group | R5 |
| completeness at `Some(out)` | `assert forall\|v: Seq<u8>\| #[trigger] b64(v) == t@ implies out@ == v by { lemma_b64_injective(v, out@); }` | R6 |
| test and read an Option in exec code | `if d.is_none() \|\| d.unwrap().2 != 0 { … }` | R7 |
| read an Option's value in a proof block | `proof { let b = d.unwrap(); }` or `d->0` (no precondition there) | R7 |
| join two Vecs | `a.append(&mut b);` (save `a@`, `b@` in `let ghost` first if needed) | R8 |
| a group counter for invariants | `let ghost mut g: int = 0;` … `proof { g = g + 1; }`, invariant `i == 4 * g` | R9 |
| unfold a recursive spec fn one more level | mention the folded call: `assert(b64(s.subrange(3, 3)).len() == 0);` | W1 |
| two equal groups have equal bytes | `assert(a == x && b == y && c == z) by (bit_vector) requires <4 sextet equalities>, ;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

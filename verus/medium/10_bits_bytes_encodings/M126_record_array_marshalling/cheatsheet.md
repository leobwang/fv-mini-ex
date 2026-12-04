# M126 · Marshal an array of records: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u8`/`u16`/`u32`/`usize`, `Vec` and its view `v@`, slices `&[u8]` and `s@`, `spec fn`, `proof fn`,
`Option`. From earlier problems: sequence extensionality `=~=` and unfolding a recursive spec fn on a
prefix with `drop_last` (M037), and `assert(F) by (bit_vector) requires …;` (M121).
**New here:** a spec fn that flattens a sequence of records into bytes, a loop invariant "the
output so far is the encoding of the prefix", unfolding after `push` with a `let ghost` copy of
the old view, and naming the witness of an `exists` postcondition. To read: the given
`parse_header`, whose one `bit_vector` assert connects bytes joined with `<<`/`|` to a spec written
with `/` and `%` (R4).

**Symbols.** `ser(h)` is the 7-byte encoding of one record in network byte order (big-endian: the
most significant byte of a number comes first): `[tag, len / 256, len % 256, seq / 2^24,
(seq / 2^16) % 256, (seq / 256) % 256, seq % 256]`, with tag 0, 1, 2 for `Data`, `Ack`, `Reset`.
`ser_all(v)` is the encodings of the records of `v` back to back; it peels off the LAST record:
`ser_all(v) == ser_all(v.drop_last()) + ser(v.last())`. `bad_tag_at(s, i)` says that the tag byte
of record `i` of the buffer `s`, `s[7 * i]`, is above 2. In the guide, `le16(x)` is the 2-byte
little-endian encoding of a `u16` (low byte first), `le16_all(v)` the words of `v` back to back,
and `high_at(buf, k)` says that byte `2k + 1` of `buf` is at least `0x80`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M126` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r@ == ser_all(v@)` | after the loop, nothing ties `r` to all of `v` | the invariant (W1), and R3 after the loop |
| invariant not satisfied at end of loop body, on an invariant with `ser_all` | `ser_all` of the longer prefix (or of the pushed `v@`) did not unfold | R2 in `serialize_all`, R7 in `parse_all` |
| postcondition not satisfied, with `(exists \|i\| … bad_tag_at(…)) ✘` | the verifier does not search for a witness of an `exists` | `assert(bad_tag_at(s@, i as int));` before `return None` (R6) |
| postcondition not satisfied, on `le16(x) == seq![lo, hi]` in the guide's `r4_join` | the ordinary solver knows nothing about `<<` and `\|`, so it cannot match `x` with `le16`'s `/` and `%` | one `bit_vector` assert (R4), as in the given `parse_header` |
| bitvector assertion not satisfied | the bit-vector solver did not get a `let` definition in the assert's own `requires` | add it to the `requires` (R4) |
| possible bit shift underflow/overflow (tree: `8 < 8 ✘`) | a `u8` shifted by 8 or more | widen first: `(b as u16) << 8` (R4) |
| precondition not satisfied, on the `parse_header` call; possible arithmetic underflow/overflow on `7 * i` | inside the loop `n == s.len() / 7` is not known (loop isolation) | restate it in the invariant (R5) |
| precondition not met: index in bounds for this access | a slice index not known to be below `s.len()` | the same (R5) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v@` as `v.view()`, a slice length `s.len()` as `length(s)` or
`s.len%returns_clause_autospec()`, a parameter `s` as `old(s)`, and `0 <= i < k` as a chain of
`let tmp%% = … in` bindings.

---

## Part 1 · `serialize_all`

Statement: return the bytes `r` with `r@ == ser_all(v@)`: every record of `v`, in order, as its 7
bytes.

### Pushing one record's bytes

**R1 · `r.push(a); r.push(b);`** changes the **context**: afterwards `r@` is the old `r@` followed by
`a, b`, so `r@ == old(r)@ + seq![a, b]`. An `ensures` with `==` between sequences is checked element
by element. When each byte is written with the same `/`, `%` and `as u8` as the spec, the two sides
are the same terms and need no proof. Written another way (`x >> 8` for `x / 256`) they are not
known to be equal: `>>` means nothing to the ordinary solver. Placeholders: `r: &mut Vec<u8>`,
`x: u16`, the spec `le16`.

| Experiment | Verifier |
|---|---|
| off R1 `r.push((x / 256) as u8);` | ✗ postcondition `final(r)@ == old(r)@ + le16(x)` |
| probe `assert(r@.len() == old(r)@.len() + 2);` | ✓ known |
| probe `assert((x / 256) as u8 == (x >> 8) as u8);` | ✗ unknown |

In the exercise the tag comes from a `match` on the kind (`Kind::Data => 0`, …), and the six other
bytes copy `ser`'s expressions on `h.len` and `h.seq`.

### Unfolding `ser_all`

**R2 · `assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k));`** changes the **context**.
`le16_all` (like `ser_all`) peels off the last element, so unfolding it on the prefix of length
`k + 1` needs "that prefix without its last element is the prefix of length `k`". The verifier does
not see that by itself; `=~=` makes it compare the two element by element, and then
`le16_all(v.subrange(0, k + 1)) == le16_all(v.subrange(0, k)) + le16(v[k])` follows.
Placeholders: `v: Seq<u16>`, `0 <= k < v.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k));` | ✗ postcondition `le16_all(v.subrange(0, k + 1)) == le16_all(v.subrange(0, k)) + le16(v[k])` |

**R3 · `assert(v.subrange(0, v.len() as int) =~= v);`** changes the **context**: afterwards the whole
prefix is `v`, so a fact about `le16_all(v.subrange(0, v.len()))` (the loop invariant at the end)
is a fact about `le16_all(v)`. An `==` written directly in an `assert` is checked element by element
too, but inside a function argument it is not: the postcondition `le16_all(…) == le16_all(v)` needs
the assert first. Placeholders: `v: Seq<u16>`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.subrange(0, v.len() as int) == v);` | ✓ known |
| off R3 `assert(v.subrange(0, v.len() as int) =~= v);` | ✗ postcondition `le16_all(v.subrange(0, v.len() as int)) == le16_all(v)` |

### Worked combination

**W1 · R1 + R2 + R3:** encode a `Vec<u16>` little-endian, back to back. Invariant: `r` is the
encoding of the words done so far. Body: push one word's two bytes (R1), then unfold on the longer
prefix (R2). After the loop: the prefix is `v` (R3).

| Experiment | Verifier |
|---|---|
| off W1 `r@ == le16_all(v@.subrange(0, i as int)),` | ✗ postcondition `r@ == le16_all(v@)` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `r@ == le16_all(v@.subrange(0, i as int))` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `r@ == le16_all(v@)` |

`serialize_all` is W1 with 7 bytes per record instead of 2.

## Part 2 · the given `parse_header`

`parse_header` is given, frozen and proved: you read it, you do not write it. Its contract: read
the record that starts at byte `b` of `s` (`b + 7 <= s.len()`); return `Some(h)` only when `ser(h)`
is exactly those 7 bytes, and `None` only when the tag byte `s[b]` is above 2. Since `ser(h)`
always starts with 0, 1 or 2, this fixes the answer for every input. `parse_all` uses only this
contract. Its body joins the bytes with shifts and ors, and its proof is one R4 assert.

### Bytes to numbers

**R4 · one `bit_vector` assert relating `<<`/`|` to `/`/`%`** changes the **context**. A decoder joins
bytes with shifts and ors: `x = (lo as u16) | ((hi as u16) << 8)`. The spec reads the bytes back with
`/` and `%`. The ordinary solver knows nothing about `<<` and `|`, so `x % 256 == lo` is unknown.
`assert(x % 256 == lo as u16 && x / 256 == hi as u16) by (bit_vector) requires x == …;` proves
both at once; its `requires` restates the `let`, because the bit-vector solver sees nothing else
(without it: "bitvector assertion not satisfied"). Afterwards `(x % 256) as u8` is `(lo as u16) as u8`,
which is `lo`: two casts of equal values are equal, with no bound needed. Widen each byte before
shifting it: a `u8` shifted by 8 is a shift-amount error. Placeholders: `lo hi: u8`, `x: u16`, the
spec `le16`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = (hi << 8) as u16;` | ✗ overflow `let bad: u16 = (hi << 8) as u16;` · ✘ `8 < 8` |
| probe `assert(x % 256 == lo as u16);` | ✗ unknown |
| probe `assert(x % 256 == lo as u16 && x / 256 == hi as u16) by (bit_vector);` | ✗ unknown |
| off R4 `assert(x % 256 == lo as u16 && x / 256 == hi as u16) by (bit_vector) requires x == (lo as u16) \| ((hi as u16) << 8);` | ✗ postcondition `le16(x) == seq![lo, hi]` |

The third probe fails with "bitvector assertion not satisfied": without `requires`, `x` is any
`u16` to the bit-vector solver. The given `parse_header` proves six facts this way (two for `len`,
four for `seq`, with shifts 24, 16, 8 on `u32`) in one assert with two `requires`, one per `let`.

## Part 3 · `parse_all`

Statement: read a whole buffer. `Some(v)` only when `ser_all(v@) == s@`; `None` only when
`s.len() % 7 != 0` or some record `i < s.len() / 7` has `bad_tag_at(s@, i)`. With both clauses the
answer is fixed: a parser that always returns `None` fails on a valid buffer, and one that returns
`Some` on a bad buffer cannot meet the `Some` clause.

### A loop over records of a flat buffer

**R5 · loop isolation for a `let` before the loop** changes the **context** inside a `while` loop:
facts from before the loop are not known there, also `n == s.len() / 2` from `let n = s.len() / 2;`.
Restated in the invariant, it gives `2 * i + 1 < s.len()` from `i < n`: division by a literal is
understood (`s.len() == 2 * (s.len() / 2) + s.len() % 2`), so the read is in bounds and `2 * i`
cannot overflow. Placeholders: `s: &[u8]`, `n`, `i`, a count `c`.

| Experiment | Verifier |
|---|---|
| off R5 `n == s.len() / 2,` | ✗ precondition `s[2 * i + 1]` · ✗ overflow `2 * i` · ✘ `tmp% < (length(s))` |

In the exercise the stride is 7, and the call `parse_header(s, 7 * i)` needs `7 * i + 7 <= s.len()`,
which the restated `n == s.len() / 7` gives in the same way.

### Rejecting with a witness

**R6 · `assert(P(w));` for a goal `exists|j| … P(j)`** changes the **goal**: the verifier does not
search for a witness. It proves the `exists` only when a term matching its trigger, here
`high_at(buf, j)` (`#[trigger]` in the statement), is known for some `j`. The `requires` speak about
`s[2 * i + 1]`, not about `high_at(s, i)`, so nothing matches. `assert(high_at(s, i));` holds
(`high_at`'s body is known) and names `i` as the witness. Placeholders: `s: Seq<u8>`, `i: int`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(high_at(s, i));` | ✗ postcondition `exists\|j: int\| 0 <= j < s.len() / 2 && #[trigger] high_at(s, j)` |

In the exercise the witness is the current record `i`, when `parse_header(s, 7 * i)` returns `None`
(its `ensures` gives `s[7 * i] > 2`).

### Unfolding after a push

**R7 · `let ghost old_v = v@; v.push(x); assert(v@.drop_last() =~= old_v);`** changes the
**context**. `push` gives `v@ == old_v.push(x)`, but to unfold `le16_all(v@)` the verifier needs
`v@.drop_last()` to be `old_v`, and it does not see that by itself. The `let ghost` keeps the old
view for proof code; the `=~=` compares element by element. Then
`le16_all(v@) == le16_all(old_v) + le16(x)`. Placeholders: `v: &mut Vec<u16>`, `x: u16`.

| Experiment | Verifier |
|---|---|
| probe `assert(v@.last() == x);` | ✓ known |
| off R7 `assert(v@.drop_last() =~= old_v);` | ✗ postcondition `le16_all(final(v)@) == le16_all(old(v)@) + le16(x)` |

### Worked combination

**W2 · R4 + R5 + R7:** decode a buffer into `u16` words, `None` only for an odd length. An early
return handles the bad length. Invariants: `n` restated (R5), `i <= n` (so `i == n` after the loop),
and `le16_all(v@) == s@.subrange(0, 2 * i)`. Body: one word by `r4_join` (R4), push it, unfold on
the pushed `v` (R7). After the loop `2 * n == s.len()`, and the invariant is the `Some` clause.

| Experiment | Verifier |
|---|---|
| off W2 `i <= n,` | ✗ postcondition `r matches Some(v) ==> le16_all(v@) == s@` · ✘ `le16_all(v.view()) =~= old(s).view()` |
| off W2 `le16_all(v@) == s@.subrange(0, 2 * i),` | ✗ postcondition `r matches Some(v) ==> le16_all(v@) == s@` · ✘ `le16_all(v.view()) =~= old(s).view()` |
| off W2 `assert(v@.drop_last() =~= old_v);` | ✗ invariant maintained `le16_all(v@) == s@.subrange(0, 2 * i)` |

`parse_all` is W2 with a stride of 7, `parse_header` in place of `r4_join`, and one more exit:
`parse_header` returning `None`, which needs R6.

## Traps

- **`ser_all` and `le16_all` peel off the last element.** Without R2 (in `serialize_all`) or R7 (in
  `parse_all`) the invariant is "not satisfied at end of loop body", although it is true.
- **The loop ends on a prefix.** In `serialize_all` the invariant at `i == v.len()` is about
  `v@.subrange(0, v.len())`: R3 turns it into `v@`.
- **An `exists` needs its witness named** (R6). The `None` exit of `parse_all` fails until
  `assert(bad_tag_at(s@, i as int));` stands before `return None`.
- **A `let` before a `while` loop is forgotten inside it** (R5). Restate `n == s.len() / 7`, or the
  call `parse_header(s, 7 * i)` and the product `7 * i` fail.
- **`i <= n` is not automatic in a `while` loop.** Without it, after the loop `i == n` is not
  known, and the `Some` clause fails.
- **Shifts and ors mean nothing to the ordinary solver** (R4). That is why the given `parse_header`
  has one `bit_vector` assert with the two `let` definitions as `requires`: it connects them to
  `ser`'s `/` and `%`. Widen before shifting: `(b1 as u16) << 8`, not `(b1 << 8) as u16`.
- **In `serialize_all`, copy `ser`'s byte expressions.** The same `/`, `%` and `as u8` need no proof
  (R1); shifts would need a `bit_vector` assert there too.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append a record's bytes | `r.push(a); r.push(b); …` with `ser`'s own `/`, `%`, `as u8` | R1 |
| unfold a last-element spec fn on a longer prefix | `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | R2 |
| turn the whole prefix into the sequence | `assert(v@.subrange(0, v.len() as int) =~= v@);` | R3 |
| join bytes into a number | `((b1 as u16) << 8) \| (b2 as u16)` (widen, then shift) | R4 |
| relate it to `/` and `%` | `assert(len / 256 == b1 as u16 && …) by (bit_vector) requires len == …, ;` | R4 |
| a `let` the loop needs | restate it: `invariant n == s.len() / 7,` | R5 |
| prove an `exists` | `assert(P(w));` for the witness `w`, then the goal | R6 |
| unfold after a push | `let ghost old_v = v@; v.push(h); assert(v@.drop_last() =~= old_v);` | R7 |
| "the output so far encodes the prefix" | `invariant r@ == ser_all(v@.subrange(0, i as int)),` | W1 |
| "v decodes the first i records" | `invariant i <= n, ser_all(v@) == s@.subrange(0, 7 * i),` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# H094 · DHCP options encode/decode round trip: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants,
`decreases` and loop isolation, `u8`/`usize`, slices and their view `b@`, `Vec`, `push` and `v@`,
`Seq`, `seq![..]` and `subrange`, `spec fn`, `proof fn`, `Option` and `match`, structs. From M170:
the suffix `s.subrange(i, s.len())`, the start step `assert(v@.subrange(0, n as int) =~= v@);`, the
suffix-of-a-suffix `=~=`, the invariant "the whole answer is the answer for the unread suffix", and a
cursor that jumps by a length read from the data with the overflow-safe test `len > n - i`.
**New here:** spec fns that recurse on the **front** (`s.drop_first()`) and return a sequence or an
`Option`, the loop invariants "written so far, then the rest" and "decoded so far, then the decoding
of the rest" (a `match` on an `Option`), `=~=` on a part of a concatenation, the view of a `Vec` of
structs that hold a `Vec`, and induction proofs in both round-trip directions.

**Terms.** *DHCP* (RFC 2131) configures hosts on an IP network; its messages end with an *options*
field whose format, RFC 2132 §2, comes from *BOOTP* vendor extensions. The field opens with a
4-byte *magic cookie* (99.130.83.99); the exercise's buffer starts after it. An *option* is a *code*
byte, then (for most codes) a *length byte* `L` and `L` *data* bytes. Code 0 (*Pad*) is a single
byte used for alignment, and code 255 (*End*) marks the end of the field. Here `L` counts the data
only (in TCP options, M170, it counts the whole option). A spec fn is *front-recursive* when it
looks at `s[0]` and recurses on `s.drop_first()`, the sequence without its first element. A
*round trip* is "decode after encode gives the input back" (and the other way round, for buffers in
the one form the encoder writes, here called *canonical*).

| Value | Meaning |
|---|---|
| `x: Seq<(u8, Seq<u8>)>` | a list of options, each a pair (code, data) |
| `wf(x)` | every code in `1..=254`, every data at most 255 bytes |
| `enc_one(o)` | `seq![code, len as u8] + data` |
| `enc(x)` | `enc_one(x[0]) + enc_one(x[1]) + …` then `seq![255]` |
| `dec(b)` | skip a Pad; at End, `Some(empty list)`; otherwise read one option and recurse on the rest of `b`; `None` if an option runs past the end of `b` or `b` ends before an End |
| `canonical(b)` | no Pad where an option starts, and the End that `dec` stops at is `b`'s last byte |
| `opts_view(v)` | `v.map_values(\|o: Opt\| (o.code, o.data@))`: the exec `Vec<Opt>` as pairs |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H094` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied before loop | the invariant is false at the start: here, the suffix at 0 is not known to be the whole sequence | `assert(x.subrange(0, n as int) =~= x);` before the loop |
| invariant not satisfied at end of loop body | one pass does not give the invariant again: here, a `drop_first` or a subrange of the suffix is not connected to the suffix at the new cursor | the `=~=` step of R1, or M170's suffix-of-a-suffix step |
| postcondition not satisfied … failed this postcondition | at that return the context does not give the `ensures`. In a proof fn: a recursive call (R6) or a helper lemma call is missing, or a spec fn does not unfold at a concatenation (R5, R7) | the call, or the `=~=` |
| precondition not satisfied / precondition not met: index in bounds for this access | `opts[i]` (a `Vec`) or `b[i]` (a slice) is not known to be in range | restate `n == opts.len()` / `n == b.len()` in the invariant |
| assertion failed | an `assert(… =~= …)` whose lengths are not known to agree, because a restated fact is missing | the restated length or ghost name |
| note: while loop: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus stopped listing failures after a loop failure (also printed for a `for` loop) | fix the listed ones and rerun |
| note: recommendation not met: value may be out of range of the target type | the `as u8` cast of a length in `encode` may not fit. It is printed beside any failure in `encode` and is not itself the error | look at the real error above it |
| note: recommendation not met (bare, pointing at a `subrange` and at `seq.rs`) | the bounds of that `subrange` are not known to be in range, because a restated length (`n == b.len()`, or `x.len() == n` through `x == opts_view(opts@)`) is missing. Printed beside the real errors, not itself one | restate the length or the ghost name in the invariant |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `w` as `old(w)`, `b@` as `b.view()`, the payload of an
`Option` as `.0` (`word(…).0` is `word(…)->0`), and `e is Some` as `!(e is None)`.

---

## Part 1 · `encode`

Statement: for a well-formed list, return `enc(opts_view(opts@))`: each option as code, length,
data, then End (255). The milestone `append(out, d)` pushes `d`'s bytes onto `out`; its loop keeps
`out@ == base + d@.subrange(0, j)` with a ghost `base`, and needs no other step.

### Unfolding at the front

**R1 · `assert(s.subrange(i, n).drop_first() =~= s.subrange(i + 1, n));`** changes the
**context**. Unfolding a front-recursive spec fn at the suffix `s.subrange(i, n)` produces the
same fn of `s.subrange(i, n).drop_first()`. That this is the suffix at `i + 1` is true, but inside a
spec fn argument the verifier does not compare the two sequences by itself; `=~=` makes it compare
them element by element. It is M170's suffix-of-a-suffix step with `drop_first` in place of
`subrange(1, …)`. In the exercise it is the step of `encode` (on `x`, the options) and of the Pad
case of `decode` (on `b@`). Placeholders: the guide's `dbl(s)` (every byte written twice),
`s: Seq<u8>`, `0 <= i < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(i, s.len() as int)[0] == s[i]);` | ✓ known |
| off R1 `assert(s.subrange(i, s.len() as int).drop_first() =~= s.subrange(i + 1, s.len() as int));` | ✗ postcondition `dbl(s.subrange(i, s.len() as int)) == seq![s[i], s[i]] + dbl(s.subrange(i + 1, s.len() as int))` |

The first element of a suffix needs no step (the probe).

### Writing left to right

**R2 · the invariant `f(v@) == out@ + f(v@.subrange(i, n))`** changes the **goal list** of a loop
that writes the output of a front-recursive spec fn `f`: the whole output is what is written so
far, followed by what the unread part will write. One pass pushes `f`'s first piece of the suffix,
and R1 moves the suffix on; `(a + b) + c == a + (b + c)` is known with no step. At `i == n` the
suffix is empty and `f` of it is its base case. In the exercise `f` is `enc` on `x`, the base case
is `seq![255]`, so the End is pushed after the loop. Placeholders: `dbl`, `v: &[u8]`, `n = v.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `dbl(v@) == out@ + dbl(v@.subrange(i as int, n as int)),` | ✗ postcondition `r@ == dbl(v@)` |
| probe `assert(dbl(v@.subrange(n as int, n as int)) == Seq::<u8>::empty());` | ✓ known |

The exercise loop needs two more invariants than R2's: the ghost name `x == opts_view(opts@)` (loop
isolation forgets ghost facts too) and the restated `n == opts.len()`. Without either, the
exercise shows two errors where the guide would show one: "assertion failed" on the R1 step joins
the bounds or invariant error, because `x.len() == n` is no longer known. The same loss prints a
bare note "recommendation not met" on `x.subrange(i as int, n as int)`: the subrange's bounds are
not known. It is not an error of its own.

## Part 2 · `decode`

Statement: return `None` exactly when `dec(b@)` is `None`, and otherwise options whose
`opts_view` is `dec(b@)`. The milestone `read_range(b, start, len)` copies `len` bytes of `b` into
a new `Vec`; its loop keeps `d@ == b@.subrange(start, start + j)` with the two `requires`
restated.

### Decoded so far, then the rest

**R3 · a `match` on an `Option` in an invariant,
`g(v@) == match g(v@.subrange(i, n)) { Some(t) => Some(acc + t), None => None }`,** changes the
**goal list** of a decoder loop: the whole answer is "what is decoded so far, then the decoding of
the rest" when the rest decodes, and `None` when it does not. Each early `return` reads its answer
off one unfolding of `g` at the suffix: at the end marker the rest decodes to the empty list, so the
answer is `acc` itself; after the loop the suffix is empty and `g` of it is `None`. A skipped byte
(space in the guide, Pad in the exercise) keeps `acc` and moves the suffix on with R1. In the
exercise `g` is `dec` and `acc` is `opts_view(out@)`. Placeholders: the guide's `word(s)` (skip
spaces, stop at a newline), `v: &[u8]`, `out: Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R3 `word(v@) == match word(v@.subrange(i as int, n as int)) { Some(t) => Some(out@ + t), None => None },` | ✗ postcondition `Some(w) => r matches Some(u) && u@ == w,` · ✘ `r is None` · ✘ `u.view() =~= w` |

Both returns fail without it: `return Some(out)` (✘ on `u.view() =~= w`) and the final `None`
(✘ on `r is None`).

### A Vec of structs that hold a Vec

**R4 · `v.map_values(|f: Frame| (f.port, f.payload@))`** changes the **context**: it is the view
of a `Vec` of structs whose field is itself a `Vec`, as pairs of plain values. Entry `k` of the
view is `(v[k].port, v[k].payload@)`, and pushing a struct pushes its pair onto the view. Both are
known with no step, also when the payload `Vec` was moved into the struct. In the exercise the view
is `opts_view`, and the push is `out.push(Opt { code: c, data })` after `read_range`. Placeholders:
`Frame { port: u16, payload: Vec<u8> }`, `w: &mut Vec<Frame>`.

| Experiment | Verifier |
|---|---|
| probe `assert(frames_view(w@)[w.len() - 1] == (p, w@[w.len() - 1].payload@));` | ✓ known |
| probe `assert(frames_view(w@).subrange(0, before.len() as int) == before);` | ✓ known |

In the exercise one option is several steps: test that two bytes remain, read `L`, test
`n - i - 2 < len` (M170's overflow-safe form), copy, push, then two of M170's suffix-of-a-suffix
`=~=` on the ghost suffix `s`: `s.subrange(2, 2 + len)` against the copied data's view, and
`s.subrange(2 + len, s.len())` against the suffix at `i + 2 + len`. Dropping the restated
`n == b.len()` gives two errors there: the bounds check of `b[i]` and "assertion failed" on the
Pad's `=~=`, plus two bare notes "recommendation not met" on `b@.subrange(i as int, n as int)`
(unknown bounds, not errors of their own).

## Part 3 · `lemma_dec_enc`

Statement: for a well-formed list `x`, `dec(enc(x)) == Some(x)`. The milestone
`lemma_dec_prefix(o, rest)` says what `dec` does to one encoded option in front of any bytes.

### A part of a concatenation

**R5 · `assert((a + b).subrange(a.len() as int, (a + b).len() as int) =~= b);`** changes the
**context**. A subrange of a concatenation that covers exactly one side is that side, but as a spec
fn argument the verifier needs `=~=` to see it (its length is known without the step, the probe).
In `lemma_dec_prefix`, with `s = enc_one(o) + rest` and `l` the data length, `dec(s)` reads two
subranges of `s`: `s.subrange(2, 2 + l)` is the data `o.1` and `s.subrange(2 + l, s.len())` is
`rest`. Each needs this step. Placeholders: `dbl`, `a, b: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| probe `assert((a + b).subrange(a.len() as int, (a + b).len() as int).len() == b.len());` | ✓ known |
| off R5 `assert((a + b).subrange(a.len() as int, (a + b).len() as int) =~= b);` | ✗ postcondition `dbl((a + b).subrange(a.len() as int, (a + b).len() as int)) == dbl(b)` |

`s[0] == o.0` and `s[1] == l as u8` are known with no step.

### Induction

**R6 · a recursive proof fn** changes the **context**: the call on a shorter argument gives the
lemma's `ensures` for that argument, the induction hypothesis. `decreases s.len()` makes the call
legal. A spec fn unfolds one level by itself, so the lemma body only has to connect that one level
to the hypothesis. In the exercise both round-trip lemmas are inductions: on `x` (call on
`x.drop_first()`) and on `b` (call on the suffix after the first option). Placeholders: `dbl`,
`s: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| off R6 `r6_dbl_len(s.drop_first());` | ✗ postcondition `dbl(s).len() == 2 * s.len()` |

In the exercise `lemma_dec_enc` is R6 with one option in front: the recursive call on
`x.drop_first()`, then `lemma_dec_prefix(x[0], enc(x.drop_first()))`, whose two `=~=` are R5's.
`enc(x)` unfolds to `enc_one(x[0]) + enc(x.drop_first())` with no step, and the `requires` of
`lemma_dec_prefix` come from `wf(x)` at index 0 with no step. W1, after R7 in Part 4, shows the same
induction on a word of text.

## Part 4 · `lemma_enc_dec`

Statement: a canonical buffer `b` decodes to some list `x` (`dec(b) matches Some(x)`), and
`enc(x) == b`. `matches` binds `x` to the payload for the rest of the clause; in the proof,
`dec(rest)->0` names the payload of a `dec` that is known to be `Some`.

### Unfolding at a list built in front

**R7 · `assert((seq![c] + t).drop_first() =~= t);`** changes the **context**: to unfold a
front-recursive spec fn at a list built as "one element, then `t`", the verifier must see that
dropping the first element gives `t` back. In the exercise the list is `seq![o] + t`, where `o` is
the first option of `b` and `t = dec(rest)->0` comes from the recursive call on the suffix `rest`
after it. Unfolding `enc` there gives `enc_one(o) + enc(t)`, and `enc(t) == rest` by the call;
`enc_one(o) + rest == b` then needs no step, because the `ensures` compares with `==` directly.
Placeholders: `dbl`, `c: u8`, `t: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| off R7 `assert((seq![c] + t).drop_first() =~= t);` | ✗ postcondition `dbl(seq![c] + t) == seq![c, c] + dbl(t)` |

`canonical(b)` and `dec(b)` unfold one level by themselves, and the End case (`b == seq![255]`)
needs nothing.

### Worked combination

**W1 · R6 + R7:** `word(put_word(w)) == Some(w)` for a word with no space and no newline, by
induction on `w`. `put_word(w)` is `seq![w[0]] + put_word(t)` with `t = w.drop_first()`. `word`
unfolds at it once `=~=` shows that dropping its first byte gives `put_word(t)` (R7), and the
recursive call is the hypothesis for `t` (R6). The last equality `seq![w[0]] + t == w` needs no step,
because the `ensures` compares with `==` directly (the probe).

| Experiment | Verifier |
|---|---|
| off W1 `w1_word_round_trip(t);` | ✗ postcondition `word(put_word(w)) == Some(w)` · ✘ `!(word(put_word(old(w))) is None)` · ✘ `word(put_word(old(w))).0 =~= old(w)` |
| off W1 `assert((seq![w[0]] + put_word(t)).drop_first() =~= put_word(t));` | ✗ postcondition `word(put_word(w)) == Some(w)` · ✘ `!(word(put_word(old(w))) is None)` · ✘ `word(put_word(old(w))).0 =~= old(w)` |
| probe `assert(seq![w[0]] + t =~= w);` | ✓ known |

W1 is the shape of both round-trip lemmas. In `lemma_dec_enc` the first part of `enc(x)` is one
option, `enc_one(x[0])`, three pieces long where W1 has one byte, so its `=~=` work is R5's, inside
`lemma_dec_prefix`. In `lemma_enc_dec` the R7 step is the one of W1, on `seq![o] + t`.

## Traps

- **`enc` and `dec` recurse on the front**, so the step is `drop_first` (R1, R7), not M037's
  `drop_last`, and an exec loop writes `enc` left to right with "written so far, then the rest"
  (R2), not with a fold of the prefix.
- **The End goes after the loop.** `enc` of the empty list is `seq![255]`, not empty. Inside the
  loop `out` holds options only.
- **`dec` ignores the bytes after End, but `canonical` does not.** `decode` returns at the first
  End; `lemma_enc_dec` needs `canonical` so that `enc(x)` (which stops at End) gives all of `b`.
- **A Pad is skipped, not decoded.** It changes the cursor, never `out`.
- **`i + 2 + len > n` is the CVE overflow pattern.** Test `n - i < 2` first, then `n - i - 2 < len`.
- **The length byte may not exist.** For a code at the last byte, `b[i + 1]` is out of bounds:
  test that two bytes remain before reading it.
- **`L` counts the data only.** The next option starts at `i + 2 + L`, not `i + L` (M170's TCP
  length counts the whole option).
- **Restate the ghost name.** `x == opts_view(opts@)` is a fact from before the loop; loop
  isolation forgets it like any other.
- **`o.data.len() as u8` needs no bound in `encode`.** `enc_one` uses the same cast, and the two
  truncate the same value the same way. `wf` matters in `lemma_dec_enc`, where `dec` must read the
  length back exactly.
- **`opts_view(out@) + seq![]` is already `opts_view(out@)`** where the `==` is written directly;
  the End case needs no step.
- **A subrange or `drop_first` of a concatenation is not the same term as the part** (R5, R7).
  Without `=~=` the lemma's postcondition fails, although it is true.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a front-recursive fn at a suffix | `assert(s.subrange(i, n).drop_first() =~= s.subrange(i + 1, n));` | R1 |
| start a suffix invariant at `i == 0` | `assert(x.subrange(0, n as int) =~= x);` before the loop | M170 |
| "written so far, then the rest" | `invariant f(v@) == out@ + f(v@.subrange(i as int, n as int))` | R2 |
| "decoded so far, then the rest" | `invariant g(v@) == match g(v@.subrange(i as int, n as int)) { Some(t) => Some(acc + t), None => None }` | R3 |
| the view of a Vec of structs with a Vec field | `v.map_values(\|o: Opt\| (o.code, o.data@))` | R4 |
| one side of a concatenation | `assert((a + b).subrange(a.len() as int, (a + b).len() as int) =~= b);` | R5 |
| induction on a sequence or buffer | `decreases s.len()`, then the call on a shorter argument | R6 |
| unfold at "one element, then t" | `assert((seq![c] + t).drop_first() =~= t);` | R7 |
| a jump that stays inside | `if n - i < 2 { return None; }` then `if n - i - 2 < len { return None; }` | M170 |
| name the payload of a known `Some` | `let t = dec(rest)->0;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

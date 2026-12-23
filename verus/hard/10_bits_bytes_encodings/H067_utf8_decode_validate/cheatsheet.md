# H067 · UTF-8 decode with validation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `spec fn`, `proof fn`, `proof { }`
blocks in exec code, `Option` results, `assert forall|x| … implies … by { … }`. E108 (the frozen
`is_scalar` and `utf8`; shifts and masks bridged to `/` and `%` by `by (bit_vector)`), M121
(`by (bit_vector)` with its `requires` one per line). **New here:** a decoder specified by
soundness plus completeness against a frozen encoder; reverse bridges (bytes back to the encoding)
as bit_vector lemmas; a lemma whose `ensures` is a `forall` over every code point, proved with the
prefix's element facts and called once for every return of the decoder.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H067` checks that.
From a terminal, run experiments on the exercise with `./check -v verus H067` (or
`tools/check-file` on `problem.rs`, which adds `-v`): plain `./check` hides trigger notes and
prints the last 25 lines of the rest, with only the message and location of each earlier error.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on the `forall\|c: u32\| …` (completeness) clause, `at this exit` a `return None` or a `Some` | at that return the verifier cannot rule out, or match, every scalar whose encoding starts `s` | call the forall lemma once at the top (R3) |
| postcondition not satisfied on the `r matches Some((c, n)) ==> …` (soundness) clause, ✘ `is_scalar(c)`, ✘ `n == utf8(c).len()` | at a `Some`, `utf8(c)` is not known to be the bytes read: a bridge call is missing, or a value test (overlong, surrogate, past `0x10FFFF`) | call the reverse bridge before the `Some` (R4); test the value |
| bitvector assertion not satisfied | the bit-vector solver could not prove the equation from the assert's own `requires`: a byte's band or the definition of the value is missing | restate it as a `requires` line (R1) |
| assertion failed on an `assert forall\|c: u32\| … implies … by { … }` | for an arbitrary `c` the block did not prove the conclusion; here the prefix's units/bytes were never stated | state them with an element-wise forall (R2) |
| precondition not satisfied on a bridge call | the branch does not know the lead byte's band, or a continuation band | test the band before the call |
| possible arithmetic underflow/overflow on `0x1_0000 + v` | the masked `v` has no known bound until the bridge says what it equals | the bridge call first (R4) |
| function body check: Resource limit (rlimit) exceeded | the solver gave up on the function as a whole: here, inside lemma_dec4 with `c == <sum>` as its only goal, or in a decoder (with if / else if / else branches) that has no lemma_dec4 call and so works out the 4-byte `utf8` arm itself | in lemma_dec4, also state the four digits `utf8` reads in the same bit_vector assert; in the decoder, call the lemma (R4) |
| note: automatically chose triggers for this expression … low confidence | not an error: Verus picked a trigger for a `forall` itself and shows which | accept it, or write the `#[trigger]` it chose (R2: `#[trigger] s[i]`) to silence it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `clip(usize, e)` is `e as usize`, `r.0.0` is the first component of `r`'s payload,
`old(s).view()` is `s@`, `s.index(0)` is `s[0]`, and `tmp%%` is an operand of a chained comparison
such as `0xC2 <= s[0] <= 0xDF`.

---

## Part 1 · `utf8_decode`

Statement: a **Unicode scalar value** is a code point `c <= 0x10FFFF` that is not a **surrogate**
(`0xD800..=0xDFFF`): `is_scalar(c)`. `utf8(c)` is its RFC 3629 shortest-form encoding, frozen as in
E108. A **continuation byte** is one in `0x80..=0xBF` (`10xxxxxx`: 6 payload bits). Read back, the
encodings are exactly these forms:

| bytes | lead byte | then | value `c` | not covered by the bytes alone |
|---|---|---|---|---|
| 1 | `0x00..=0x7F` | | `b0` | |
| 2 | `0xC2..=0xDF` | 1 continuation | `(b0 - 0xC0) * 64 + (b1 - 0x80)`, `0x80..=0x7FF` | |
| 3 | `0xE0..=0xEF` | 2 continuations | `(b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)` | `c < 0x800` (overlong), surrogates |
| 4 | `0xF0..=0xF4` | 3 continuations | `(b0 - 0xF0) * 262144 + … + (b3 - 0x80)` | `c < 0x1_0000` (overlong), `c > 0x10FFFF` |

No encoding starts with `0x80..=0xBF` (a continuation byte), `0xC0` or `0xC1` (their 2-byte forms
hold values below `0x80`: always overlong) or `0xF5..=0xFF` (past `0x10FFFF`). `utf8_decode(s)`
reads one character from arbitrary bytes `s`. **Sound:** `Some((c, n))` means `is_scalar(c)` and
`s[0..n] == utf8(c)`. **Complete:** if `s` starts with `utf8(c)` for a scalar `c`, the result is
`Some((c, utf8(c).len()))`. Together they force `None` exactly when no scalar's encoding starts `s`.
The milestones split the proof: `lemma_dec2/3/4` are the reverse bridges for soundness,
`decodes_to` and `lemma_complete` the completeness bridge.

### Reverse bridges

**R1 · `assert(F) by (bit_vector) requires A1, A2, …;`** changes the **goal**. A decoder assembles
a value with masks, widening casts and shifts (`((hi & 0x3FF) as u32) << 10 | (lo & 0x3FF) as u32`),
while the spec speaks of `-`, `*` and `+`. Outside bit_vector the two have no relation. The
bit-vector solver proves `F` from the `A`s alone, and they are needed: `hi & 0x3FF == hi - 0xD800`
holds only for `hi` in `0xD800..=0xDBFF`, so each unit's band is a hypothesis, and so is the
definition of the value. In spec code `-`, `*` and `+` are on `int` while `&`, `|`, `<<` and
`as u32` stay machine integers; one bit_vector assert takes both. Placeholders: UTF-16 units
`hi lo: u16`, the payload `v: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(v == (hi - 0xD800) * 1024 + (lo - 0xDC00));` | ✗ assertion `assert(v == (hi - 0xD800) * 1024 + (lo - 0xDC00));` |
| off R1 `0xD800 <= hi <= 0xDBFF,` | ✗ assertion `by (bit_vector)` |
| off R1 `0xDC00 <= lo <= 0xDFFF,` | ✗ assertion `by (bit_vector)` |
| off R1 `v == ((hi & 0x3FF) as u32) << 10 \| (lo & 0x3FF) as u32,` | ✗ assertion `by (bit_vector)` |

Each `off R1` failure reads "bitvector assertion not satisfied". In the exercise each lemma_dec_k
has `k + 1` such lines: the lead byte's band, each continuation byte's band, and `c`'s definition.

### The completeness bridge

**R2 · `assert forall|i: int| 0 <= i < t.len() implies #[trigger] s[i] == t[i] by {}`** changes the
**context**. Known: `s.subrange(0, t.len()) == t`, with `t` the encoding `utf16(c)`. A goal about
`s[0]` needs `s[0] == t[0]`, and the library fact that would give it fires only on a term `t[i]`
(or `s.subrange(0, n)[i]`). Nothing mentions one, so the equality gives no element at all. This
forall creates the terms: its trigger is `s[i]`, so every `s[i]` the goal mentions is matched with
`utf16(c)[i]` (without the `#[trigger]`, Verus picks `s[i]` itself and prints a low-confidence
trigger note; the proof is the same). In the
guide it sits inside an `assert forall|c: u32| … implies … by { … }` over every code point: no
encoding starts with a low surrogate. Placeholders: `s: Seq<u16>`, the guide's `is_cp` and
`utf16`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[0] == utf16(c)[0]);` | ✓ known |
| off R2 `assert forall\|i: int\| 0 <= i < utf16(c).len() implies #[trigger] s[i] == utf16(c)[i] by {}` | ✗ assertion `implies !(0xDC00 <= s[0] <= 0xDFFF) by {` |

The probe verifies: asked about `utf16(c)[0]`, the verifier proves it, because the question itself
is the missing term. Nobody asked before. In the exercise the same line, with `utf8`, is the body of
the `assert forall` in lemma_complete; `decodes_to` is then plain arithmetic.

### One call for every return

**R3 · `proof { lemma(s@); }` on a lemma whose `ensures` is a `forall`** changes the **context** for
the rest of the function: the forall is known at every later return. A `forall` in the function's
own `ensures` is proved by taking an arbitrary `c`; its term `utf16(c).len()` matches the lemma's
trigger, so the lemma's fact is used for that `c`. One call at the top serves every exit.
Placeholders: `s: &[u16]`, the answer `b: bool` ("no encoding starts `s`").

| Experiment | Verifier |
|---|---|
| off R3 `proof { r2_no_low_first(s@); }` | ✗ postcondition `b ==> forall\|c: u32\| is_cp(c)` |

### Calling the bridge before `Some`

**R4 · `proof { r1_pair(hi, lo, v); }` in exec code** changes the **context**: after the call the
masked `v` is the spec's sum, so `v < 2^20` is known (the `+` below cannot overflow) and the arm of
`utf16` evaluates to exactly the units read. Placeholders: `hi lo: u16` in their bands, the result
`c: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r1_pair(hi, lo, v); }` | ✗ postcondition `is_cp(c),` · ✗ postcondition `utf16(c) == seq![hi, lo],` · ✗ overflow `0x1_0000 + v` · ✘ `c < 1114112` |

In the exercise the bridges are lemma_dec2, lemma_dec3 and lemma_dec4, called before each `Some`.
Without the lemma_dec4 call, what fails depends on how the decoder is written. With early returns
and the 4-byte case last: "postcondition not satisfied" on the soundness clause at `Some((c, 4))`,
and on the completeness clause at the 4-byte value test's `return None`. With the multi-byte cases
as one `if / else if / else`: "Resource limit (rlimit) exceeded" on the decoder (the solver tries
the 4-byte `utf8` arm itself and gives up), plus the completeness clause.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a UTF-16 decoder, sound and complete. `w1_lead` says what the units of
`s` tell about any code point whose encoding starts `s` (R2 inside an `assert forall`); one call at
the top serves the completeness clause at every return (R3); the pair branch calls the reverse
bridge `r1_pair` before its `Some` (R4, with R1 inside).

| Experiment | Verifier |
|---|---|
| off W1 `assert forall\|i: int\| 0 <= i < utf16(c).len() implies #[trigger] s[i] == utf16(c)[i] by {}` | ✗ assertion `implies {` · ✘ `c == s.index(0)` |
| off W1 `proof { w1_lead(s@); }` | ✗ postcondition `return Some((hi as u32, 1));` · ✗ postcondition `return None;` · ✘ `r.0.0 =~= c` |
| off W1 `proof { r1_pair(hi, lo, v); }` | ✗ overflow `Some((0x1_0000 + v, 2))` · ✗ postcondition `r matches Some((c, n))` · ✘ `65536 + v < 4294967296` |

The exercise is this shape with four forms instead of two. What UTF-16 does not have: lead bytes
that start no encoding (`0x80..=0xC1`, `0xF5..=0xFF`), and 3- and 4-byte forms whose bytes are well
shaped but whose value is not allowed (overlong, surrogate, past `0x10FFFF`). Those are tested on
`c` after the bridge call.

## Traps

- **The bytes alone do not decide validity.** `E0 80 80` has a good lead and two good
  continuation bytes but assembles to `0`, whose encoding is one byte; `ED A0 80` assembles to the
  surrogate `0xD800`. Without the value test after assembling: "postcondition not satisfied" on
  the soundness clause.
- **Completeness is a goal at every `return None`.** There it means "no scalar's encoding starts
  `s`". One forall lemma called first serves all of them (R3); without it, the first failing exit
  may be `return Some((b0 as u32, 1))`, the easiest case.
- **A prefix equality gives no element by itself** (R2). `s.subrange(0, n) == utf8(c)` and a goal
  about `s[0]` do not meet until something mentions `utf8(c)[0]`.
- **The forall lemma must trigger on a term the goal mentions.** With `#[trigger]` on
  `decodes_to(s, c)` instead of `utf8(c).len()`, lemma_complete still verifies, but its forall never
  fires in utf8_decode: "postcondition not satisfied" at `return Some((b0 as u32, 1))` and at a
  `return None`.
- **The bit-vector solver sees only its own `requires`,** not the function's or the branch's.
  Restate each byte's band and the definition of `c` (R1).
- **One function cannot hold all four arms' arithmetic.** Even a decoder that assembles `c` with
  `-` and `*` (no masks, so no bit_vector) exceeds the resource limit on soundness until the 3- and
  4-byte bridges are separate lemmas.
- **lemma_dec4 needs the digits, not just the sum.** With `c == <sum>` as the only goal of its
  bit_vector assert, lemma_dec4 gives "function body check: Resource limit (rlimit) exceeded" at
  the learner's rlimit 10 (in the finished file it verifies only from about rlimit 40): after the assert the verifier still has to
  work out `utf8`'s four `/` and `%` digits from the sum. Put them into the same assert, joined
  with `&&`: `c / 262144 == b0 - 0xF0 && (c / 4096) % 64 == b1 - 0x80 && (c / 64) % 64 == b2 - 0x80
  && c % 64 == b3 - 0x80`. Then it verifies even at the solutions' rlimit 5. lemma_dec2 and
  lemma_dec3 need the sum only.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| masks and shifts equal the spec's sum | `assert(c == (b0 - 0xC0) * 64 + (b1 - 0x80)) by (bit_vector) requires <band of b0>, <band of b1>, c == <c's definition>, ;` | R1 |
| the 4-byte bridge within the limit | the same, goal `c == <sum> && c / 262144 == b0 - 0xF0 && (c / 4096) % 64 == b1 - 0x80 && (c / 64) % 64 == b2 - 0x80 && c % 64 == b3 - 0x80` | R1 |
| bytes of a known prefix | `assert forall\|i: int\| 0 <= i < t.len() implies #[trigger] s[i] == t[i] by {}` | R2 |
| a fact about every code point | `assert forall\|c: u32\| P(c) implies Q(c) by { … }` in a lemma with `ensures forall\|c\| P(c) ==> Q(c)` | R2 |
| that fact at every return | `proof { lemma(s@); }` first; trigger on a term of the `ensures` (`#[trigger] utf8(c).len()`) | R3 |
| soundness at a `Some` | `proof { lemma_dec_k(b0, …, c); }` before it | R4 |
| UTF-8 lead bands | `0x00..=0x7F` 1, `0xC2..=0xDF` 2, `0xE0..=0xEF` 3, `0xF0..=0xF4` 4; continuation `0x80..=0xBF` | |
| lead payload masks | `0x1F` (2 bytes), `0x0F` (3), `0x07` (4); continuation `0x3F`; shifts 6, 12, 18 | |
| value tests after assembling | 3 bytes: `c < 0x800` or `0xD800..=0xDFFF`; 4 bytes: `c < 0x1_0000` or `c > 0x10FFFF` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
| see every error of the exercise in full | `./check -v verus H067` (plain `./check` shows the last 25 lines, and the message and location of each earlier error) | |

# M185 · Canonical DER length: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` and early `return`,
`u8`/`usize`, slices `&[u8]` and their view `s@`, `Seq` and `subrange`, `spec fn`, `proof fn`.
**New here:** a room test that cannot overflow on an attacker-controlled offset, the order of an
`&&` chain as an index guard, `ensures r matches Some((n, k)) ==> …` on an `Option` of a pair,
refuting a sequence equality by naming one entry, `assert forall … implies … by { }` for a
"no value works" (None) postcondition.

**Words.** *DER* (Distinguished Encoding Rules, ITU-T X.690) is the strict subset of BER (Basic
Encoding Rules) used for X.509 certificates and ECDSA signatures. A DER value is
tag, length, contents; this problem is about the **length** field only. The subset here:
definite lengths `n < 65536`. The *short form* is one byte `n` (bit 7 clear) for `n < 128`. The
*long form* is `0x80 + m` followed by `m` big-endian bytes; DER requires the shortest one, so
`0x81 n` only for `128 <= n < 256` and `0x82 hi lo` only for `256 <= n` (that is, `hi != 0`).
`der_len(n)` is that unique encoding; `der_len_at(buf, off, n)` says that the bytes of `buf` from
`off` on start with `der_len(n)`. BER also accepts the indefinite form `0x80` and padded long
forms (`0x81 0x05`, `0x82 0x00 0xC8`). A parser that accepts them lets one value have several
encodings, and then two parsers can disagree on what the same bytes say. That is why Bitcoin's
BIP66 made strict DER signatures a consensus rule: OpenSSL versions disagreed on lax
encodings, which made some nodes reject the chain. Less *signature malleability* (re-encoding a
signature into a second byte string that still verifies, BIP62) was an added benefit. Bitcoin
signatures are at most 73 bytes, so they only use the short form; the long forms matter for
larger DER values such as X.509 certificates. First bytes `0x83` to `0xFE` are valid DER too, but only for `n >= 65536`, outside
this subset (`0xFF` is reserved).

**Both directions.** `Some((n, k))` must be right (the `k` bytes at `off` are `der_len(n)`), and
`None` must be right too: no `n < 65536` has `der_len_at(buf, off, n)`. The second half is what
rules out `None // always`, and it is the only part that needs a proof.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M185` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (tree `off + 2 < 18446744073709551616 ✘`) | an exec `off + 2` on an offset that may be any `usize` | test the room as `buf.len() - off >= 2`, once `off < buf.len()` is known (R1) |
| possible arithmetic underflow/overflow (tree `0 <= tmp% - p ✘`) | `s.len() - p` where `p <= s.len()` is not known | the bounds test first (R1) |
| precondition not met: index in bounds for this access (tree `tmp% < (length(buf)) ✘`) | a read `buf[i]` where `i < buf.len()` is not known; often an `&&` chain with the read left of its room test | move the room test left of the read (R2) |
| postcondition not satisfied, on the `subrange(…) == der_len(n as nat)` ensures, at a `return Some(…)` (tree `… subrange(old(off), old(off) + k) =~= der_len(n) ✘`) | the bytes at `off` are not `der_len(n)` for the returned `n` and `k`: a wrong length `k`, or a non-minimal form that the tests let through | the minimality test of that form (R3) |
| postcondition not satisfied, on the `r is None ==> forall …` ensures, at `None` (tree `!(der_len_at(…)) ✘`) | the verifier does not know that no `n` fits; it does not look inside the subrange equality by itself | an `assert forall` (R5) whose body names `der_len(n)[0]` (R4) |
| assertion failed, on the `assert forall` line | the body did not prove `!der_len_at(…)` for an arbitrary `n` | the R4 mention in the body (R4); `implies` if the body needs the bound (R5) |
| warning: using ==> in `assert forall` does not currently assume the antecedent | inside the block `n < 65536` is not known; only a warning. The exercise's body needs no bound, so it still verifies; R5's body needs one and fails | write `implies`, the idiom |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `r matches Some((n, k)) ==> P` is printed as
`r is Some && (r.0 is tuple%2 …) ==> let n = r.0.0; let k = r.0.1; P`, `buf.len()` as
`buf.len%returns_clause_autospec()` or `length(buf)`, `seq![x]` as `empty().push(x)`, and `old(buf)`,
`old(off)` are the arguments as passed in. `tmp%` is an operand already computed (`buf.len()`, an
index).

---

## Part 1 · `parse_der_len`

Statement: given an attacker-controlled slice `buf` and offset `off`, return `Some((n, k))` when the
`k` bytes at `off` are exactly `der_len(n)` with `n < 65536`, and `None` when no such `n` exists
(including `off >= buf.len()`, a too-short `buf`, `0x80`, `0x83` and up, and the non-minimal
`0x81 b` with `b < 0x80` or `0x82 0x00 lo`).

### Reading attacker-controlled positions

**R1 · a room test by subtraction, `s.len() - p >= 4`,** changes the **goal list**. Exec `p + 4`
adds an overflow goal that nothing can prove, because `p` may be any `usize` (also one next to
`usize::MAX`). `s.len() - p` adds only the underflow goal `p <= s.len()`, which a test before it
supplies. In the exercise, `off < buf.len()` is known inside the outer `if`, so `buf.len() - off`
is safe there. Spec code (the `ensures`) may write `p + 4`: it is an `int` there. Placeholders:
`s: &[u8]`, the position `p: usize`, a 4-byte field.

| Experiment | Verifier |
|---|---|
| off R1 `if p > s.len() { return false; }` | ✗ overflow `s.len() - p >= 4` · ✘ `0 <= tmp% - p` |
| probe `let bad = p + 4 <= s.len();` | ✗ overflow `let bad = p + 4 <= s.len();` · ✘ `p + 4 < 18446744073709551616` |

The tree prints the `p + 4` goal twice, once for each possible size of `usize` (32 and 64 bits).

**R2 · `A && B` in exec code** changes the **context** of `B`: `B` is evaluated, and its goals
checked, knowing `A`. So a room test goes left of the read it protects. The other order means the
same thing but fails on the index. Placeholders: `s: &[u8]`, `p < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `let bad = s[p + 1] == 0 && s.len() - p >= 2;` | ✗ precondition `let bad = s[p + 1] == 0 && s.len() - p >= 2;` · ✘ `tmp% < (length(s))` |

### The Some side

**R3 · `ensures r matches Some((x, k)) ==> P(x, k)`** on an `Option<(A, B)>` result changes the
**goal list**: each `return Some((e1, e2))` must prove `P(e1, e2)`, and a `None` proves nothing
there. An equality between a subrange and a sequence that unfolds to a literal (`seq![x]`, or
`der_len(n)` once its case is known) is proved entry by entry with no step. So in the exercise
every correct `Some` verifies by itself, and a wrong one fails: a wrong length `k`, or a byte
pattern that is not `der_len(n)` (a non-minimal form). Placeholders: `s: &[u8]`, `p: usize`, the
result `r: Option<(u8, usize)>`.

| Experiment | Verifier |
|---|---|
| probe `return Some((s[p], 2));` | ✗ postcondition `s@.subrange(p as int, p + k) == seq![x]` · ✘ `old(p) + k <= old(s).len%returns_clause_autospec()` |
| probe `return Some((0, 1));` | ✗ postcondition `return Some((0, 1));` · ✘ `old(s).view().subrange(old(p), old(p) + k) =~= empty().push(x)` |

### The None side

**R4 · refuting a sequence equality by naming one entry** changes the **context**. Equal
sequences have equal entries, but the verifier compares entries only at indices some line names.
So `!(s.subrange(p, p + 1) == q(7))` is not known from `s[p] == 0` alone. After a line mentions
`q(7)[0]`, the verifier compares it with `s.subrange(p, p + 1)[0]`, which is `s[p]`, and finds
`0 != 7`. In the exercise the entry to name is `der_len(n)[0]`, the first byte: it already tells
the three forms apart, and once the form is known, the second byte comes with the literal.
Placeholders: `s: Seq<u8>`, `p: int`, the guide's escape code `q(c)` and `q_at(s, p, c)`.

| Experiment | Verifier |
|---|---|
| probe `assert(!q_at(s, p, 7));` | ✗ assertion `assert(!q_at(s, p, 7));` |
| off R4 `assert(q(7)[0] == 7);` | ✗ postcondition `!q_at(s, p, 7),` |

**R5 · `assert forall|c: nat| R(c) implies Q(c) by { … }`** changes the **context**: the block
proves `Q(c)` for an arbitrary `c`, with `R(c)` known, and afterwards
`forall|c| R(c) ==> Q(c)` is known, which is exactly the shape of the None ensures. The body is
where R4's mention goes, now for an arbitrary value instead of `7`. With `==>` instead of
`implies`, `R(c)` is not known inside (Verus only warns), so a body that needs `c < 256` fails.
The exercise's body does not need `n < 65536` (if `der_len(n)` is at `off`, `buf[off]` is its
first byte for every `n`), so there `==>` happens to verify, with the warning. Write `implies`
anyway: it is the idiom, and it costs nothing.
Placeholders: `s: Seq<u8>`, `p: int` with `s[p] == 0`, values `c < 256`.

| Experiment | Verifier |
|---|---|
| probe `assert forall\|c: nat\| c < 256 ==> !q_at(s, p, c) by { assert(q(c)[0] != 0); }` | ✗ assertion `assert forall\|c: nat\| c < 256 ==> !q_at(s, p, c)` |
| off R5 `assert(q(c)[0] != 0);` | ✗ assertion `assert forall\|c: nat\| c < 256 implies !q_at(s, p, c) by {` |
| probe `assert(!q_at(s, p, 3));` | ✓ known |

The last probe sits after the `assert forall`: one instance of the proved `forall`.

### Worked combination

**W1 · R1 + R2 + R3 + R4 + R5:** parse one `q`-coded value at an attacker-controlled `p`. The
accepted spellings return `Some` early, each test chain with its room test left of its reads; every
rejection falls through to one `None`. Just before it, one `assert forall` proves the None ensures.
Its body says "if `q(c)` were at `p`, `s[p]` would be its first byte", here as an `if` around R4's
mention. From that the verifier splits `q`'s two cases against the tests that failed on the way to
the `None`.

| Experiment | Verifier |
|---|---|
| off W1 `&& (s[p + 1] == 0x30 \|\| s[p + 1] == 0x8C)` | ✗ overflow `return Some((s[p + 1] as usize - 0x30, 2));` · ✗ postcondition `s@.subrange(p as int, p + k) == q(c as nat)` |
| off W1 `assert(s@[p as int] == q(c)[0]);` | ✗ assertion `assert forall\|c: nat\| c < 256 implies !q_at(s@, p as int, c) by {` |

Without the escape test the code accepts a backslash before any byte: the value can underflow, and
the two bytes need not be `q(c)` for any `c`. That is the guide's version of accepting a
non-minimal DER length.

The exercise has three forms instead of two, a value of two bytes in the `0x82` form, and a
minimality test in each long form, but the same plan: a `Some` per accepted form, one `None`, one
`assert forall` over `n < 65536`.

## Traps

- **`off + 2 <= buf.len()` overflows** for an offset next to `usize::MAX` (R1). The attacker
  chooses `off`. Subtract from `buf.len()` once `off < buf.len()` is known.
- **The order inside an `&&` chain matters** (R2): `buf[off + 1] >= 0x80 && buf.len() - off >= 2`
  fails on the index, though it means the same.
- **Minimality is part of the spec, not an extra.** `0x81 0x05` and `0x82 0x00 0xC8` are not
  `der_len(5)` and `der_len(200)`, so returning `Some` for them fails the subrange ensures (R3).
  The value tests are `>= 0x80` after `0x81` and a nonzero high byte after `0x82`.
- **`0x80` and `0x83`…`0xFF` as the first byte, and `off >= buf.len()`,** are all None cases
  here (`0x83`…`0xFE` are DER only for `n >= 65536`, outside the subset; `0xFF` is reserved). They need no code of
  their own when every rejection falls through to the final `None`.
- **One `None` at the end, one proof.** With an early `return None` per rejection, each one
  after the first byte has been read needs its own `assert forall` (only the `off >= buf.len()`
  return verifies without one).
- **The None ensures needs a mention, not a long case analysis** (R4). Without a line naming
  `der_len(n)[0]` the verifier never looks inside the subrange equality; with it, it splits
  `der_len`'s cases itself.
- **Write `implies` in `assert forall`** (R5). With `==>` the left side is not known in the
  block, and Verus only warns. The exercise's body needs no bound, so `==>` happens to verify
  there; R5's body needs `c < 256` and fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| room for `w` more bytes at an attacker offset | `if off < buf.len() { … buf.len() - off >= w … }` | R1 |
| read a byte only after its room test | `room && buf[off + 1] … ` (room on the left) | R2 |
| a contract on an `Option` of a pair | `ensures r matches Some((n, k)) ==> P(n, k)` | R3 |
| return a pair | `return Some((x as usize, 2));` | R3 |
| refute `s.subrange(a, b) == t` | a line that names an entry of `t`: `assert(P ==> s[a] == t[0]);` | R4 |
| prove "no value works" | `assert forall\|n: nat\| n < N implies !F(n) by { … }` | R5 |
| prove the None ensures once | let every rejection fall through to one `None` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

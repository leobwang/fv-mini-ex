# M170 · TCP options are well formed: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u8`/`usize`, slices and their view `b@`, `spec fn`, `proof fn`, `Seq::subrange`, and
the restated length and overflow-safe bounds test of M167 and E122. **New here:** a recursive spec
fn that recurses on a **suffix** (`s.subrange(k, s.len())`), the suffix-of-a-suffix `=~=` step, the
loop invariant "the whole answer equals the answer for the unread suffix", and a cursor that jumps
by a length read from the data.

**Terms.** The TCP *options* area is the part of a TCP header after the fixed 20 bytes, at most 40
bytes. An *option* starts with a *kind* byte. Kinds 0 (*EOL*, End of Option List) and 1 (*NOP*,
No-Operation) are one byte long. Every other kind is followed by a *length byte* `L` that counts the
whole option, kind and length bytes included, so `L >= 2`. Kind 2 (*MSS*, Maximum Segment Size) has
`L == 4`. A *suffix* of `s` is `s.subrange(k, s.len())`: `s` without its first `k` elements.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M170` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied before loop | the invariant is false at `i == 0`: here, the suffix at 0 is not known to be `o@` | `assert(o@.subrange(0, n as int) =~= o@);` before the loop (R2) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again. In this exercise: the suffix-of-a-suffix step is missing (R1), or the code goes on past an option that the spec rejects | the `=~=` step before `i = i + step` (R1); compare each test with `wf_opts`'s case |
| postcondition not satisfied … at this exit | at that `return`, the context does not imply the `ensures`. At a `return false`: the code rejects a list the spec accepts. At the final `true`: the loop exit does not pin `i == n` | fix the test before that return; keep `i <= n` in the invariant (R3) |
| precondition not met: index in bounds for this access | a slice read `o[i]` or `o[i + 1]` is not known to be inside `o` | restate `n == o.len()` in the invariant; test that two bytes remain before reading the length byte |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave `usize` | test `len > n - i`, not `i + len > n` (R3) |
| decreases not satisfied at end of loop | a pass went round again without moving `i` forward | reject a length below 2 before jumping (R3) |
| note: while loop: not all errors may have been reported | Verus stopped listing failures in that function after a loop failure | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | for a failed `r == wf_opts(…)` the ✘ marks are not a pointer to the bug: they expand every case of `wf_opts` |

In the trees Verus writes `b@` as `b.view()`, `s[k]` as `s.index(k)`, and a parameter `b` as
`old(b)`. `reached fuel limit for recursion` under a recursive call means the verifier
unfolded the spec fn only one level there, which is normal.

---

## Part 1 · `options_ok`

Statement: return exactly `wf_opts(o@)` for a TCP options area `o` of at most 40 bytes, without
panicking. `wf_opts` reads the first option and recurses on the suffix after it: empty and EOL are
well formed, NOP steps one byte, a kind `>= 2` needs a length byte `L` with `2 <= L <=` the bytes
that remain (and `L == 4` for MSS) and then steps `L` bytes.

### A spec fn on a suffix

**R1 · a recursive spec fn on a suffix, applied to a suffix** changes the **context** only through
`=~=`. Unfolding `nz(s.subrange(i, n))` one level produces `nz(s.subrange(i, n).subrange(1, n - i))`,
a suffix of a suffix. That this is `s.subrange(i + 1, n)` is true, but inside a function argument the
verifier does not compare the two sequences by itself. `assert(… =~= …);` makes it compare them
element by element, and afterwards the two `nz` terms are one. The first element of a suffix needs no
step. In the exercise the step is `step` elements instead of 1: `o@.subrange(i, n).subrange(step, n - i)`
against `o@.subrange(i + step, n)`. Placeholders: the guide's `nz(s)` (every byte nonzero),
`s: Seq<u8>`, `0 <= i < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(i, s.len() as int)[0] == s[i]);` | ✓ known |
| off R1 `assert(s.subrange(i, s.len() as int).subrange(1, s.len() - i) =~= s.subrange(i + 1, s.len() as int));` | ✗ postcondition `nz(s.subrange(i, s.len() as int)) == (s[i] != 0 && nz(s.subrange(i + 1, s.len() as int)))` · ✘ `nz(old(s).subrange(old(i) + 1, old(s).len()))` |

### The loop

**R2 · the invariant `p(v@) == p(v@.subrange(i, n))`** changes the **goal list** of a loop that
checks a recursive predicate left to right: the answer for the whole buffer is the answer for the
part not yet read. Three goals come with it. At `i == 0` the suffix must be known to be `v@` itself,
which again needs `=~=`. At an early `return false`, one unfolding of `p` on the suffix decides the
answer, with no step. After the loop the suffix is empty, and `p` of an empty sequence unfolds by
itself. In the exercise `p` is `wf_opts`, and the early returns are `return true` for EOL and
`return false` for each reject. Placeholders: the guide's `nz`, `v: &[u8]`, `n = v.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(v@.subrange(0, n as int) =~= v@);` | ✗ invariant on entry `nz(v@) == nz(v@.subrange(i as int, n as int))` |
| off R2 `nz(v@) == nz(v@.subrange(i as int, n as int)),` | ✗ postcondition `r == nz(v@)` (at `return false;` and at the final `true`) |
| probe `assert(!nz(v@.subrange(i as int, n as int)));` | ✓ known |
| probe `assert(nz(v@.subrange(i as int, n as int)));` | ✓ known |

The first probe sits at `return false` (`v[i] == 0`), the second after the loop.

### The jump

**R3 · a cursor that jumps by a length read from the data, `i = i + l`,** changes the **goal list**.
`decreases n - i` needs `l >= 1` on every pass that goes round again, so a zero length must leave
the loop first. The invariant `i <= n` needs `l <= n - i`. Write that test as `l > n - i`: the guard
and `i <= n` make the subtraction safe, while `i + l` can overflow when `i` is near `usize::MAX`. In
the exercise the length must be at least 2, and the rejects are `return false`. Placeholders:
`v: &[u8]`, `l = v[i] as usize`.

| Experiment | Verifier |
|---|---|
| off R3 `if l == 0 { return i; }` | ✗ termination `while i < n` |
| probe `if i + l > n { return i; }` | ✗ overflow `if i + l > n { return i; }` · ✘ `i + l < 18446744073709551616` |
| off R3 `if l > n - i { return i; }` | ✗ overflow `i = i + l;` · ✗ invariant maintained `i <= n,` |

The overflow is reported twice in the tree, once for a 32-bit and once for a 64-bit `usize`.

Dropping the `len < 2` reject in the exercise gives more errors than `off R3` here: besides
"decreases not satisfied at end of loop" (for `L = 0`), the `wf_opts` invariant is "not satisfied
at end of loop body", because the code goes on past an option (`L = 0` or `L = 1`) that the spec
rejects.

### Worked combination

**W1 · R1 + R2 + R3:** the guide's `recs` (length-prefixed records: a length byte `l`, then `l` data
bytes, ending exactly at the end) over all of `v`. Before the loop the suffix at 0 is `v@` (R2). The
invariants are `n == v.len()`, `i <= n` and `recs(v@) == recs(suffix at i)` (R2). The body rejects a
record that runs past the end with the overflow-safe test (R3), connects the suffix of the suffix to
the suffix at `i + l` (R1), and jumps. A record is `v[i] + 1 >= 1` bytes, so no zero test is needed.

| Experiment | Verifier |
|---|---|
| off W1 `assert(v@.subrange(0, n as int) =~= v@);` | ✗ invariant on entry `recs(v@) == recs(v@.subrange(i as int, n as int))` |
| off W1 `i <= n,` | ✗ postcondition `r == recs(v@)` |
| off W1 `recs(v@) == recs(v@.subrange(i as int, n as int)),` | ✗ postcondition `r == recs(v@)` (at `return false;` and at the final `true`) |
| probe `if v[i] == 7 { return false; }` | ✗ postcondition `if v[i] == 7 { return false; }` · ✘ `recs(old(v).view())` |
| off W1 `assert(v@.subrange(i as int, n as int).subrange(l as int, n - i) =~= v@.subrange(i + l, n as int));` | ✗ invariant maintained `recs(v@) == recs(v@.subrange(i as int, n as int))` |

The probe is a reject that the spec does not make: it shows up as a postcondition failure at that
`return`. The opposite mistake, going on past a record that the spec rejects, shows up as the
`recs` invariant "not satisfied at end of loop body".

The exercise has four cases where W1 has one: EOL returns `true` before the loop ends, NOP steps
one byte, and a kind `>= 2` reads a second byte (the length) that must exist first. Dropping the
restated `n == o.len()` in the exercise gives more errors than here: both reads fail their bounds
check and the `return true` exit fails the postcondition.

## Traps

- **The length byte may not exist.** For a kind `>= 2` at the last byte, `o[i + 1]` is out of bounds.
  Test that two bytes remain (`n - i < 2` means reject) before reading it.
- **`i + len > n` is the classic integer-overflow bounds-check bug** (R3): the sum can wrap past
  `usize::MAX` and pass the test. Write `len > n - i`.
- **`L = 0` or `L = 1` never moves past the option header.** `L = 0` leaves `i` where it is
  ("decreases not satisfied at end of loop"), `L = 1` lands on the length byte. The spec rejects both:
  test `len < 2` first.
- **The boundary is part of the spec:** `L <= remaining` (an option may end exactly at the end), and
  "fewer than 2 bytes remain" rejects, not "at most 2".
- **EOL answers `true` at once.** The bytes after it are padding, not options.
- **A suffix of a suffix is not the same term as the suffix** (R1). Without `=~=` the invariant is
  "not satisfied at end of loop body", although it is true.
- **`o@.subrange(i, n)` with `i: usize` is a type error** (E0308, "expected `int`, found `usize`").
  Write `o@.subrange(i as int, n as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the suffix of `s` after `k` elements | `s.subrange(k, s.len() as int)` | R1 |
| a suffix of a suffix is a suffix | `assert(s.subrange(i, n).subrange(k, n - i) =~= s.subrange(i + k, n));` | R1 |
| "whole answer == answer for the unread part" | `invariant p(v@) == p(v@.subrange(i as int, n as int))` | R2 |
| start that invariant at `i == 0` | `assert(v@.subrange(0, n as int) =~= v@);` before the loop | R2 |
| a jump that terminates | reject `l < 1` (here `L < 2`) before `i = i + l`; `decreases n - i` | R3 |
| a jump that stays inside | `if l > n - i { return …; }` (not `i + l > n`) | R3 |
| read a second byte safely | `if n - i < 2 { return false; } let l = o[i + 1];` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

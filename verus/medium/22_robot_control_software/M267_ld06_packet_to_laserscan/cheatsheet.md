# M267 · LD06 LiDAR packet into LaserScan bins: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u8`/`u16`/`u32`,
`Vec` and its view `v@`, recursive `spec fn`, arithmetic in spec code on `int`. **New here:** reading
fields of an untrusted byte slice behind a length test; a helper `fn` for a two-byte field; the unsigned
circular difference; the overflow bound of a product of two variables; a `Vec` updated in place, one
entry per pass, against a recursive spec for each entry.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M267` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not met: index in bounds for this access | a slice index is not known to be below the length | test the length first (R1) |
| precondition not satisfied | a `requires` of the called `fn` is not known at the call. For `v[i]` on a `Vec`, read or written, it is `i < v.len()` | restate the length in the invariant (R5, R6), or bound the index |
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | add before subtracting, in a wider type (R3); a `nonlinear_arith` bound for a product (R4) |
| requires not satisfied | a fact listed after `by (nonlinear_arith) requires` is not known there | restate the definition it comes from in the invariant (R5) |
| assertion failed, on an assert `by (nonlinear_arith)` | the listed `requires` do not imply the bound; nothing else is visible to it | list the bound of each factor (R4) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | on the `forall`: the entry written is not what the spec says (R7), or the meaning of a pre-loop variable is missing (R5) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply the clause | on `ok <==> …`: a missing test, or a helper without `ensures` (R1, R2). On the length or the `forall`: the loop's invariant (R6, R7) |
| note: … not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that loop or function body | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(s).view()` is `s@`, `spec_vec_len(v)` is `v.len()`, `v.view().index(k)` is `v[k]`,
`tmp%` is a value without a name, and `clip(u16, e)` is the cast `e as u16`. `mut_ref_current(old(v))`
is `old(v)` and `mut_ref_future(old(v))` is `final(v)`. `s.len%returns_clause_autospec()` is `s.len()`.
Hex literals print in decimal: `84` is `0x54`, `44` is `0x2C`.

---

## Part 1 · `add_packet`

Statement: `b` holds the bytes of one LD06 packet, or anything else, since nothing is assumed about it.
Return whether it is a valid packet (`packet_ok`: at least 47 bytes, header `0x54 0x2C`, start and end
angle below 36000 hundredths of a degree). If it is, each of the 360 entries of `scan` becomes the
minimum of its old value and the nonzero distances of the packet's points that fall in its 1-degree bin
(`bin_min` over the 12 points). If it is not, `scan` is unchanged. Point `i` has the angle
`start + (circular difference from start to end) * i / 11`, modulo 36000.

### Checking and reading the bytes

**R1 · a length test before the reads, and an early `return false`** changes the **goal list** and the
**context**. Each `s[i]` on a slice adds the goal `i < s.len()`. In exec code `A || B`, the right side is
checked knowing `!A`, so a length test on the left protects the reads after it. After
`if bad { return false; }` the verifier knows `!bad`. For the contract `ok <==> tagged(s@)`, the
`return false` needs one part of `tagged` to be false, and the `true` at the end needs all of them.
Placeholders: `s: &[u8]`; `tagged(s@)` says that `s` has at least 3 bytes and starts with 7, 9.

| Experiment | Verifier |
|---|---|
| probe `if s[0] != 7 \|\| s.len() < 3 { return false; }` | ✗ precondition `if s[0] != 7 \|\| s.len() < 3 { return false; }` · ✘ `tmp% < (length(s))` |
| off R1 `return false;` | ✗ postcondition `ok <==> tagged(s@)` · ✘ `old(s).view().index(0) == 7` |
| probe `assert(tagged(s@));` | ✓ known |

**R2 · a helper `fn` for a two-byte field** changes the **goal list**, then the **context**. At each
call, the helper's `requires` (both bytes in the slice) is a goal. Afterwards its `ensures` is known, and
nothing else from its body. The `ensures` ties the exec result to the spec function on `s@`, so the
caller never reasons about single bytes. Widen each byte before multiplying: `100 * s[i]` is computed in
`u8` and overflows. Placeholders: `s: &[u8]`, the offset `i: usize`, and
`centi(s@, at) = 100 * s[at] + s[at + 1]`, a number in hundredths.

| Experiment | Verifier |
|---|---|
| off R2 `i + 1 < s.len(),` | ✗ precondition `100 * (s[i] as u16) + s[i + 1] as u16` · ✗ precondition `100 * (s[i] as u16) + s[i + 1] as u16` |
| off R2 `ensures r == centi(s@, i as int),` | ✗ postcondition `r == centi(s@, 2)` |
| probe `let bad: u8 = 100 * s[i] + s[i + 1];` | ✗ overflow `let bad: u8 = 100 * s[i] + s[i + 1];` · ✗ overflow `let bad: u8 = 100 * s[i] + s[i + 1];` |
| probe `let bad = r2_centi(s, 3);` | ✗ precondition `i + 1 < s.len()` |

The failure for `off R2` `ensures` is in the caller `r2_call`, not in the helper.

### Angles

**R3 · the unsigned circular difference** changes the **goal list**: every partial result of an exec
expression must stay in its type's range, although the spec's `(to - from + 200) % 200` is on `int` and
has no such goal. Add 200 before subtracting, so nothing goes below 0, and compute in a type that holds
the largest sum (`199 + 200 = 399` does not fit `u8`). The result is `to - from` going up directly, or
`to + 200 - from` going up through 0. Placeholders: positions `from, to: u8` on a dial of 200.

| Experiment | Verifier |
|---|---|
| off R3 `from < 200,` | ✗ overflow `let d = (to as u16 + 200 - from as u16) % 200;` |
| probe `let bad: u8 = to - from;` | ✗ overflow `let bad: u8 = to - from;` · ✘ `0 <= to - from` |
| probe `let bad: u8 = to + 200 - from;` | ✗ overflow `let bad: u8 = to + 200 - from;` · ✘ `to + 200 < 256` |
| probe `assert(from <= to ==> d == to - from);` | ✓ known |
| probe `assert(from > to ==> d == to + 200 - from);` | ✓ known |

**R4 · `assert(x * y < K) by (nonlinear_arith) requires …;`** changes the **context**: it proves a bound on a
product, and the overflow goal of the exec `x * y` after it then holds. Without it the verifier knows the
bounds of both factors but does not multiply them. The proof sees only the listed `requires`, not the
function's, so both factors' bounds must be listed. The lower bound 0 comes with the unsigned types. A
variable times a literal (`3 * i`) needs none of this. Placeholders: `rate: u32` below 5000,
`minutes: u32` up to 60.

| Experiment | Verifier |
|---|---|
| probe `assert(rate * minutes < 5000 * 61) by (nonlinear_arith);` | ✗ unknown |
| probe `assert(rate * minutes < 5000 * 61) by (nonlinear_arith) requires rate < 5000;` | ✗ unknown |
| off R4 `assert(rate * minutes < 5000 * 61) by (nonlinear_arith) requires rate < 5000, minutes <= 60;` | ✗ overflow `rate * minutes / 7` · ✘ `rate * minutes < 4294967296` |

### The loop over the points

**R5 · facts from before the loop, restated** change the **context** inside the loop. There the verifier
knows only the invariant and the loop's range (loop isolation). It forgets a test made before the loop
(`s.len() >= 8`) and the meaning of a variable computed before it (`q == x / 3`), even though neither can
change. As invariants they are kept with no work. To find the ones you need, take each variable the body
reads and ask what the body, or the other invariants, rely on. Placeholders: `s: &[u8]`, `x: u32`,
`q = x / 3`.

| Experiment | Verifier |
|---|---|
| off R5 `s.len() >= 8,` | ✗ precondition `let y = s[i];` |
| off R5 `q == x / 3,` | ✗ assertion `assert(3 * q <= x);` |

**R6 · a write `v[i] = x`** changes the **context**: `v@` becomes the old `v@` with entry `i` replaced, so
the length and every other entry are known to be the same. That holds for one write. A loop that writes
`v` forgets all of `v`, even its length, except what the invariant says. Placeholders: `v: &mut Vec<u8>`
of length 10; the loop zeroes entries 0 to 3.

| Experiment | Verifier |
|---|---|
| off R6 `v.len() == 10,` | ✗ precondition `v[i] = 0;` · ✗ postcondition `final(v).len() == 10` |
| off R6 `forall\|k: int\| 4 <= k < 10 ==> v[k] == old(v)[k],` | ✗ postcondition `forall\|k: int\| 4 <= k < 10 ==> final(v)[k] == old(v)[k]` |
| probe `assert(v[i as int] == 0);` | ✓ known |
| probe `assert(v[9] == old(v)[9]);` | ✓ known |

**R7 · a recursive spec for each entry, one item per pass** changes the **goal list**. The spec function
says what entry `k` holds after the first `n` items, given what it held at first. The invariant claims it
for **every** `k` with `n = i`, and one pass must give it for `i + 1`. The pass writes at most one entry.
For that one and for all the others, the verifier unfolds the spec function by one item itself, so no
`assert` is needed. `old(v)` is `v` at the start of the function, not of the pass. Placeholders:
`s: &[u8]` the items, `v: &mut Vec<u8>` ten shelves. `shelf(s@, init, k, n)` is what shelf `k` holds after
`n` items, when item `s[j]` goes to shelf `s[j] % 10` and replaces what was there.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|k: int\| 0 <= k < 10 ==> v[k] == shelf(s@, old(v)[k], k, i as int),` | ✗ postcondition `forall\|k: int\| 0 <= k < 10 ==> final(v)[k] == shelf(s@, old(v)[k], k, s.len() as int)` |
| off R7 `v[k] = s[i];` | ✗ invariant maintained `forall\|k: int\| 0 <= k < 10 ==> v[k] == shelf(s@, old(v)[k], k, i as int)` |
| probe `assert(v[k as int] == shelf(s@, old(v)[k as int], k as int, i + 1));` | ✓ known |
| probe `assert(forall\|j: int\| 0 <= j < 10 && j != k ==> v[j] == shelf(s@, old(v)[j], j, i as int));` | ✓ known |

### Worked combination

**W1 · R1 + R6:** check a message, then apply it to `v`, or leave `v` alone. `!ok ==> final(v)@ == old(v)@`
is a goal at every `return false`. It holds with no proof as long as nothing was written before that
return. Placeholders: `s: &[u8]`, `v: &mut Vec<u8>` of length 10.

| Experiment | Verifier |
|---|---|
| probe `v[0] = 0;` | ✗ postcondition `!ok ==> final(v)@ == old(v)@` · ✗ postcondition `ok ==> final(v)@ == old(v)@.update((s[2] % 10) as int, s[2])` |
| off W1 `return false;` | ✗ postcondition `ok <==> tagged(s@)` · ✗ precondition `let k = (s[2] % 10) as usize;` |
| off W1 `v[k] = s[2];` | ✗ postcondition `ok ==> final(v)@ == old(v)@.update((s[2] % 10) as int, s[2])` |

The exercise is W1 with R7's loop in place of the single write. The angle inside that loop puts R3's
difference into R4's kind of product. Which facts the loop must be told (R5) is for you to work out.

## Traps

- **Test the length first.** `b[0] != 0x54 || … || b.len() < 47` reads `b[0]` before the length is known.
- **`end - start` underflows** when the packet crosses the seam (start 35900, end 100). Nearly every
  revolution has such a packet.
- **`u16` is too small for the difference:** `end + 36000` can reach 71999, above 65535. Convert the
  angles to `u32` first (R3).
- **The two angles are checked too.** Without the test `start < 36000`, `end + 36000 - start` may
  underflow, and `ok <==> packet_ok(b@)` fails.
- **`span * i / 11` is not `span / 11 * i`.** Integer division rounds down, so the second is up to 10
  units short at the last point, and the bins invariant fails. (The real driver does round the step
  first; the spec here does not.)
- **The sum passes 36000 again.** `start + span * i / 11` can be nearly 72000, so without the last
  `% 36000` the bin can be past the end of `scan`. `if a >= 36000 { a = a - 36000; }` works too, but
  needs two more facts, or you see "precondition not satisfied" at `scan[k]`: `start < 36000` as an
  invariant, and a product bound with the factor 11 (`< 36000 * 11`), not 12.
- **Distance 0 means "invalid".** As a number it would be the smallest and would clear the bin to 0.
- **`old(scan)` in the invariant, not `scan`,** as the starting value given to `bin_min`. With `scan[k]`
  in that place the invariant fails, and so does the postcondition.
- **A `Vec` or slice index is a `usize`,** and an index in spec code is an `int`: `scan[k as usize]` in
  exec code, `i as int` in the invariant.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| reads protected by a length test | `if s.len() < 3 \|\| s[0] != 7 { return false; }` | R1 |
| a two-byte field as a number | a helper `fn` with `requires i + 1 < s.len()`, `ensures r == f(s@, i as int)` | R2 |
| a byte times 100 without overflow | `100 * (s[i] as u16)` | R2 |
| the way up from `x` to `y` on a circle of `m` | `(y + m - x) % m`, in a type that holds `2 * m` | R3 |
| a product of two variables cannot overflow | `assert(x * y < A * B) by (nonlinear_arith) requires x < A, y < B;` | R4 |
| a test or a definition from before the loop | restate it in the invariant: `s.len() >= 8, q == x / 3` | R5 |
| replace one entry of a `Vec` | `v[i] = x;`, with `v.len() == n` in the loop's invariant | R6 |
| every entry is right for the first `i` items | `invariant forall\|k: int\| 0 <= k < n ==> v[k] == f(s@, old(v)[k], k, i as int)` | R7 |
| "unchanged when rejected" | return before the first write | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

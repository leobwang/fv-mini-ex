# M260 · ELF PT_LOAD header checks: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037 R3), `u32`/`u64`, `Vec` and its view `v@`, `spec fn`, `Option`; the overflow-safe
range check `if len > LIMIT || lo > LIMIT - len` (M250 R1) and an early `return` inside a loop
(M250 R4). **New here:** reading a `Copy` struct out of a `Vec`, an ordering over all pairs proved
from adjacent checks, a previous-value variable whose invariant has a first-pass case, a
`by (bit_vector)` bridge between two forms of a flag test, rounding up only after a bound, and what
`/` and `%` by a literal give for free.

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| `Phdr` | one ELF64 program header, PT_LOAD only: `p_offset`, `p_vaddr`, `p_filesz`, `p_memsz` (`u64`) and `p_flags` (`u32`). Every field is chosen by the file, so it is arbitrary |
| segment | file bytes `[p_offset, p_offset + p_filesz)` go to user addresses `[p_vaddr, p_vaddr + p_filesz)`; the rest of `[p_vaddr, p_vaddr + p_memsz)` is zero-filled (bss) |
| `PF_X`, `PF_W`, `PF_R` | the flag bits 1 (execute), 2 (write), 4 (read) of `p_flags` |
| `TASK_SIZE` | `0x7fff_ffff_f000`, the top of user space on x86-64 with 4-level paging (`TASK_SIZE_MAX` = 2^47 − 4096; 2^56 − 4096 with 5-level paging) |
| `file_len` | the length of the ELF file in bytes |
| `round_down(x)`, `round_up(x)` | `x` rounded down or up to a multiple of the page size 4096, over `int` |
| `page_start(p)`, `page_end(p)` | `round_down(p_vaddr)` and `round_up(p_vaddr + p_memsz)`: the pages the segment touches are `[page_start, page_end)` |
| `seg_ok(p, file_len)` | `0 < p_memsz`, `p_filesz <= p_memsz`, `p_offset + p_filesz <= file_len`, `p_vaddr + p_memsz <= TASK_SIZE`, `p_vaddr % 4096 == p_offset % 4096`, and not both `PF_W` and `PF_X`; sums over `int` |
| `valid(ph, file_len)` | every segment is `seg_ok`, and `page_end(ph[i]) <= page_start(ph[j])` for every `i < j`: ascending, no shared page |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M260` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (tree `x + 59 < 4294967296 ✘`, or `0 <= c - y` for a `-`) | an exec `+` may pass the type's maximum, or an exec `-` may go below 0 | test without adding (M250 R1), and do the bound test before the round-up (R5) |
| postcondition not satisfied, `at this exit` at a `return false` | the context there does not show the spec fails: no witness pair or element is known | an invariant that pins down the variable the test used (R3) |
| postcondition not satisfied at the final `true` | the invariants at `i = len` do not give the spec | the missing invariant: per-element (`seg_ok`) or pairwise (R2) |
| invariant not satisfied at end of loop body | one pass from `i` to `i + 1` breaks it | a missing test in the body, a missing companion invariant (R3), or an unrounded value |
| assertion failed | the asserted fact is not known there | the step that would supply it (R4's bridge) |
| note: while loop: not all errors may have been reported | Verus stopped after the first errors in this loop | fix those; the rest show up on the next run |
| `TASK_SIZE()`, `old(p)` in a tree | a named constant; a parameter at the start of the function | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and a
`!=` test as `!(… == …)`. For an `ok <==> valid(…)` postcondition the ✔/✘ marks in the tree are not
reliable at a particular return (ANNOTATION_EFFECTS.md, `ensures b <==> P`): look at which return
the error points to.

---

## Part 1 · `validate_phdrs`

Statement: return `true` exactly when every program header is `seg_ok` and the segments are
ascending at page granularity, `page_end(ph[i]) <= page_start(ph[j])` for every `i < j`. All the
fields are arbitrary `u64`s, so no exec sum may be computed before it is known to fit.

### Reading a header

**R1 · `let b = v[i];` on a `#[derive(Clone, Copy)]` struct** changes the **context**: `b` is a
copy of the element, so `b == v@[i]` is known, and every field of `b` is that field of `v@[i]`.
Read the header once and test its fields. The index needs `i < v.len()`, which a `for` loop over
`0..v.len()` gives by itself. Placeholders: `v: &Vec<Booking>`, a booking `b` with fields `start`,
`len`, `tags`.

| Experiment | Verifier |
|---|---|
| probe `assert(b == v@[i as int]);` | ✓ known |
| probe `assert(b.len == v[i as int].len);` | ✓ known |

### All pairs from adjacent checks

**R2 · `invariant forall|a: int, b: int| 0 <= a < b < i ==> v[a] <= v[b]`** changes the **goal
list**: one pass must add the pairs `(a, i)` for every `a < i`, while the body checks only the
adjacent pair `(i - 1, i)`. That is enough, and needs no lemma: for `a < i - 1` the verifier takes
the pair `(a, i - 1)` from the invariant and chains it with the adjacent check. The `return false`
needs no step either: its `!forall` goal finds the pair `(i - 1, i)`, whose terms the test just
mentioned. In the exercise the chain has one more link, `page_start(p) <= page_end(p)` inside one
segment, and the verifier finds that by itself too (R6). Placeholders: `v: &Vec<u32>`, the result
`ok`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|a: int, b: int\| 0 <= a < b < i ==> v[a] <= v[b],` | ✗ postcondition `ok <==> forall\|a: int, b: int\| 0 <= a < b < v.len() ==> v[a] <= v[b]` · ✘ `old(v).view().index(a) <= old(v).view().index(b)` |
| probe `assert(forall\|a: int\| 0 <= a < i ==> v[a] <= v[i as int]);` | ✓ known |

The failure is at the final `true`: the invariant is what carries the pairs there.

### The value checked last

**R3 · a previous-value variable `prev`** changes the **context** only through its invariant: the
loop forgets what `prev` was set to (loop isolation). It needs two cases: `i > 0` says `prev` is
what the last pass computed, and `i == 0` says what it was before the first pass. Without the
`i == 0` case, `prev` is an unknown value in the first pass, so a `return false` taken there has no
witness. The two lines can be one invariant, `prev == if i == 0 { 0 } else { … }`. Placeholders:
`v: &Vec<u32>`, `prev: u32` starting at 0.

| Experiment | Verifier |
|---|---|
| off R3 `i == 0 ==> prev == 0,` | ✗ postcondition `ok <==> forall\|a: int, b: int\| 0 <= a < b < v.len() ==> v[a] <= v[b]` |
| off R3 `i > 0 ==> prev == v[i - 1],` | ✗ postcondition `ok <==> forall\|a: int, b: int\| 0 <= a < b < v.len() ==> v[a] <= v[b]` · ✗ invariant maintained `forall\|a: int, b: int\| 0 <= a < b < i ==> v[a] <= v[b],` |

Both postcondition failures are at the `return false` inside the loop. Without the `i > 0` case the
check `v[i] < prev` says nothing about `v[i - 1]`, so the pairwise invariant breaks too.

### Flag bits

**R4 · `assert(c == F) by (bit_vector) requires c == G;`** changes the **context**: it bridges two
forms of a flag test. The ordinary solver treats `&` as an unknown function, so the mask test
`f & 3 == 3` and the two-bit test `f & LOUD != 0 && f & QUIET != 0` are unrelated to it. The
bit-vector solver sees only the assert and its `requires`, so restate what `c` is there. It cannot
read a struct field ("unsupported for bit-vector: expression conversion … Field"): copy the field
into a local, `let f = b.tags;`, first. Writing the test exactly as the spec writes it needs no
bridge. Placeholders: `b: Booking`, its `tags` bits `QUIET = 1` and `LOUD = 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(c == (f & LOUD != 0 && f & QUIET != 0));` | ✗ unknown |
| off R4 `assert(c == (f & LOUD != 0 && f & QUIET != 0)) by (bit_vector) requires c == (f & 3 == 3);` | ✗ postcondition `c == (b.tags & LOUD != 0 && b.tags & QUIET != 0)` · ✘ `!(old(b).tags & LOUD() == 0)` |

### Rounding up

**R5 · a bound tested before a round-up** changes the **goal list**: exec `(x + 59) / 60 * 60`
adds an overflow goal for `x + 59`, which fails for an arbitrary `u32`. After
`if x > DAY { return …; }` the verifier knows `x <= DAY`, so the sum fits, and the exec value equals
`hour_up(x)`: exec `/` and `*` by literals mean what they mean in spec code. In the exercise the
TASK_SIZE test plays this part for `p_vaddr + p_memsz + 4095`. Placeholders: `x: u32`, `DAY = 1440`
minutes, `hour_up(x)` rounding up to a multiple of 60.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = (x + 59) / 60 * 60;` | ✗ overflow `let bad: u32 = (x + 59) / 60 * 60;` · ✘ `x + 59 < 4294967296` |
| off R5 `if x > DAY { return None; }` | ✗ overflow `Some((x + 59) / 60 * 60)` · ✘ `x + 59 < 4294967296` |

**R6 · `/` and `%` by a literal** add facts to the **context** by themselves: for the literal 60
the verifier knows `x == 60 * (x / 60) + x % 60` and `0 <= x % 60 < 60`. So rounding down never
goes up, rounding up lands on a multiple of 60, and comparing `x` with a multiple of 60 is the same
as comparing `hour_down(x)`. In the exercise that means `p.p_vaddr < prev_end` and
`p.p_vaddr / 4096 * 4096 < prev_end` both work, and the congruence test
`p.p_vaddr % 4096 != p.p_offset % 4096` is the spec's own term. By a variable divisor none of this
is known without a `vstd::arithmetic::div_mod` lemma. Placeholders: `x e: int` with `x, e >= 0`, a
variable `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(hour_down(x) <= x);` | ✓ known |
| probe `assert(x <= hour_up(x));` | ✓ known |
| probe `assert(hour_up(e) % 60 == 0);` | ✓ known |
| probe `assert(x >= hour_up(e) <==> hour_down(x) >= hour_up(e));` | ✓ known |
| probe `assert(x / d * d <= x);` | ✗ unknown |

### Worked combination

**W1 · M250 R1 + R1 + R5:** the hour-rounded end of booking `i`, or `None` when it runs past the
day. Read the booking once (R1), test `start + len > DAY` without adding (M250 R1), and only then
compute the rounded end (R5).

| Experiment | Verifier |
|---|---|
| off W1 `if b.len > DAY \|\| b.start > DAY - b.len { return None; }` | ✗ overflow `Some((b.start + b.len + 59) / 60 * 60)` · ✘ `b.start + b.len < 4294967296` |

That line gives two overflow errors: one for `b.start + b.len` and one for `+ 59`.

The exercise is R3's loop with R2's pairwise invariant, where each element is a header checked by
`seg_ok` first (W1's tests, twice), the adjacent check compares a page start with `prev_end`, and
`prev_end` is updated to the rounded end.

## Traps

- **Round up only after the TASK_SIZE test** (R5). `p_vaddr + p_memsz + 4095` overflows for a huge
  `p_memsz`; the test `p_memsz > TASK_SIZE || p_vaddr > TASK_SIZE - p_memsz` is what makes it fit.
  Computing the round-up earlier, even into an unused variable, is an overflow error.
- **Both sums need the safe form** (M250 R1): `p_offset + p_filesz <= file_len` as
  `p_filesz > file_len || p_offset > file_len - p_filesz`, in that order, or the subtraction
  underflows.
- **`prev_end` needs its `i == 0` case** (R3). With only `i > 0 ==> prev_end == page_end(…)`, the
  first pass knows nothing about `prev_end`, and the `return false` of the order test fails there.
- **`prev_end` is the rounded end.** Storing the unrounded `p_vaddr + p_memsz` lets two segments
  share a page, and the prev_end invariant fails at the end of the body.
- **No running-maximum invariant is needed** (R2). Keeping only the last segment's end is enough:
  the verifier chains the adjacent checks through `page_start(p) <= page_end(p)`.
- **A flag test in another form needs a bridge** (R4). `p_flags & 3 == 3` is not known to equal
  `p_flags & PF_W != 0 && p_flags & PF_X != 0`; either write seg_ok's form or add a `bit_vector`
  assert on a local copy of the field.
- **The order of the `seg_ok` tests does not matter, except** that each sum's guard comes first and
  the round-up comes after the TASK_SIZE test.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a header once | `let p = ph[i];` (the struct is `Copy`) | R1 |
| "ascending for all pairs so far" | `invariant forall\|a: int, b: int\| 0 <= a < b < i ==> end(v[a]) <= start(v[b])` | R2 |
| the value checked last | `invariant prev == if i == 0 { init } else { f(v[i - 1]) }` | R3 |
| a flag test in a different form | `let f = p.p_flags; assert(c == F) by (bit_vector) requires c == G;` | R4 |
| round up without overflow | bound `x` first, then `(x + 4095) / 4096 * 4096` | R5 |
| page facts by a literal | nothing to add: `x / 4096 * 4096 <= x`, `round_up(e) % 4096 == 0` are known | R6 |
| `a + b <= LIMIT` without overflow | `if b > LIMIT \|\| a > LIMIT - b { return false; }` | M250 R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

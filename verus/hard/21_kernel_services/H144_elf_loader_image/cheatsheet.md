# H144 · ELF loader: copy segments and zero bss: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u32`/`u64`, `Vec`
and its view `v@`, `spec fn`, `proof fn`; `for` loops and loop isolation, and `=~=` to unfold a
last-element spec fn on a prefix (M037); `&mut` parameters with `old(v)`/`final(v)`; `proof { }`
blocks; `assert forall`. **New here:** `vec![x; n]` and `Vec::set`, a two-zone frame invariant,
a recursive spec fn over a `Seq` of structs, induction over a prefix length of the lemma's own,
a pairwise fact that fires by itself, and milestones.

## The model

| Name | Meaning |
|---|---|
| `Phdr` | one ELF64 program header of type PT_LOAD (a loadable segment; the model has no `p_type` field): the five fields below |
| `p_offset` | where the segment's bytes start in the file |
| `p_vaddr` | the segment's first address in the image |
| `p_filesz` | how many of its bytes come from the file |
| `p_memsz` | its size in memory; the bytes past `p_filesz` are the bss (zero) |
| `p_flags` | permission bits: `PF_X = 1`, `PF_W = 2`, `PF_R = 4` |
| `in_file(p, a)` | `p_vaddr <= a < p_vaddr + p_filesz`: `a` is in the file part |
| `in_mem(p, a)` | `p_vaddr <= a < p_vaddr + p_memsz`: `a` is in the segment's memory range |
| `round_down(x)`, `round_up(x)` | `x` rounded down / up to a multiple of the page size 4096 |
| `valid(ph, file_len)` | every segment is `seg_ok` (sizes, file bounds, `TASK_SIZE`, page congruence, not W and X), and for `i < j` segment `i` ends, page-rounded up, at or before segment `j` starts, page-rounded down. M260's check, restated; stricter than Linux, which accepts W+X segments and shared pages |
| `TASK_SIZE` | `0x7fff_ffff_f000`, the top of x86-64 user space (2^47 - 4096) |
| `IMG_LEN`, `fits_image(p)` | the image covers addresses `[0, 65536)`; `p_vaddr + p_memsz <= IMG_LEN` |
| `image_byte(ph, file, a)` | the byte at `a`: the **last** segment with `in_mem(p, a)` decides, giving `file[p_offset + (a - p_vaddr)]` in its file part and 0 in its bss; no such segment gives 0 |

Under `valid`, at most one segment holds an address, so "last" is never a real choice. It is in
the definition so that `image_byte` unfolds by peeling the last segment (like `sum` in M037).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H144` checks that.
To try a SKELETON checkpoint, edit a copy of your file and run `tools/check-file <copy>`: it prints
every error in full, where plain `./check` cuts a long output to its last lines and keeps only the
message and location of each earlier error.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return the context does not imply that clause; each clause fails once per return | an invariant, `assert` or lemma call that supplies the missing fact |
| precondition not satisfied (`failed precondition` in a callee, or pointing into `std_specs/vec.rs`) | a call's `requires`, or an index bound of `v[i]` / `v.set(i, x)`, is not known at the call | restate the fact in the loop invariant (R2), or test before the call |
| invariant not satisfied at end of loop body | invariant + guard at the start of a pass, then the body, do not give the invariant again | a missing clause (often the length, R3), or a step in the body |
| possible arithmetic underflow/overflow | an exec `+` may leave `u64`; the tree shows `x + y < 18446744073709551616` | a bound restated in the invariant (R2) |
| assertion failed on an `assert forall … by { … }` | for an arbitrary point, the block does not prove the body | the lemma call for one point (R7) |
| note: recommendation not met: value may be out of range of the target type | a cast `x as usize` whose value is not known to fit | not an error by itself; the same missing bound causes a real error nearby |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and a
constant as `IMG_LEN()`; `old(v)` is `v` at the start of the function, and a `&mut` parameter
appears as `mut_ref_current(v)` (now) and `mut_ref_future(v)` (at the return).

---

## Part 1 · `copy_segment` (milestone)

Statement: copy the file part of one segment, `file[p_offset .. p_offset + p_filesz)`, to
`mem[p_vaddr .. p_vaddr + p_filesz)`, and leave every other byte of `mem` as it was. `mem` keeps
its length.

### Writing one entry of a Vec

**R1 · `vec![x; n]` and `w.set(i, y)`** change the **context**: `vec![x; n]` has length `n` and every
entry `x`; after `set`, entry `i` is `y`, and the length and every other entry are unchanged.
Placeholders: `w: Vec<u32>` of length 10.

| Experiment | Verifier |
|---|---|
| off R1 `w.set(3, 7);` | ✗ postcondition `w[3] == 7` · ✘ `w.view().index(3) == 7` |
| probe `assert(w[5] == 0);` | ✓ known |

### Index arithmetic inside the loop

**R2 · a bound restated in the invariant** changes the **context** inside the loop. Loop isolation
hides the `requires` there, so `lo + n <= BAYS` is not known: the exec sum `lo + j` may overflow, and
`(lo + j) as usize` may be past the end, so `set`'s index bound fails too. Restating the bound gives
both, since `j < n`. Placeholders: `v: &mut Vec<u32>` of length `BAYS = 100`, `lo n: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `lo + n <= BAYS,` | ✗ overflow `v.set((lo + j) as usize, 1);` · ✗ precondition `v.set((lo + j) as usize, 1);` · ✘ `lo + j < 4294967296` |

### The frame: the rest is unchanged

**R3 · `old(v)` in a two-zone invariant** changes the **goal list**: `old(v)` is `v` at the start of
the function, not of the loop. So "the part done so far has the new value, everything else is still
`old(v)`'s" is kept by each `set`, and at the end it is the `ensures` about `final(v)`. The length
needs its own clause: the loop changes `v`, and only the invariant describes it. Placeholders: fill
the bays `[lo, lo + n)` with `x`.

| Experiment | Verifier |
|---|---|
| off R3 `v.len() == BAYS,` | ✗ precondition `v.set((lo + j) as usize, x);` · ✗ invariant maintained `forall\|b: int\| 0 <= b < BAYS ==> #[trigger] v[b] == if lo <= b < lo + j { x } else { old(v)[b] },` · ✗ postcondition `final(v).len() == BAYS,` |
| off R3 `forall\|b: int\| 0 <= b < BAYS ==> #[trigger] v[b] == if lo <= b < lo + j { x } else { old(v)[b] },` | ✗ postcondition `forall\|b: int\| 0 <= b < BAYS ==> #[trigger] final(v)[b] == if lo <= b < lo + n {` |

### Worked combination

**W1 · R2 + R3:** copy `n` plates from a waiting list `q`, from `q[from]` on, into the bays
`[lo, lo + n)`. Two restated bounds, one per sum, and the two-zone frame. The waiting list's bound
is restated whole, `from + n <= q.len() <= BAYS`: `q.len()` is a `usize`, whose range does not keep a
`u32` sum `from + j` from overflowing.

| Experiment | Verifier |
|---|---|
| off W1 `from + n <= q.len() <= BAYS,` | ✗ overflow `v.set((lo + j) as usize, q[(from + j) as usize]);` · ✗ precondition `v.set((lo + j) as usize, q[(from + j) as usize]);` · ✘ `from + j < 4294967296` |

The milestone is W1 on the image, in `u64`: the file is a `Vec<u8>`, so `p_offset + p_filesz <=
file.len()` already keeps `p_offset + j` below `2^64`, and both bounds come from `copy_segment`'s
`requires`.

## Part 2 · `lemma_prefix_step` (milestone)

Statement: the image of the first `i + 1` segments, at address `a`, unfolded at segment `i`: its
file byte or 0 when `in_mem(ph[i], a)`, else the image of the first `i` segments.

**R4 · `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));`** changes the **context**:
unfolding the last-element spec fn on the longer prefix needs "the longer prefix without its last
element is the shorter prefix", which the verifier sees only element by element. M037's step, here
over a `Seq` of structs. Placeholders: `owner(rs, b)`, the plate of the last reservation covering bay
`b` (0 if none).

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | ✗ postcondition `owner(s.subrange(0, i + 1), b) == if covers(s[i], b) { s[i].plate } else { owner(s.subrange(0, i), b) },` |

## Part 3 · `lemma_bss_zero` (milestone)

Statement: under `valid`, an address `a` in segment `i`'s memory range has image 0 in the first `i`
segments. So a bss byte of segment `i` is still 0 after the earlier segments are copied.

### Induction over a prefix length

**R5 · a recursive proof fn (`decreases m`, a call on `m - 1`)** changes the **context**: the call's
`ensures` at `m - 1` is the induction hypothesis, and the `=~=` step (R4) unfolds the prefix of
length `m`. The induction runs over a prefix length `m` that is the lemma's **own** parameter, and its
`requires` quantifies over that prefix, so the call at `m - 1` gets its `requires` for free.
Placeholders: every plate among the first `m` is at most `cap`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.subrange(0, m).drop_last() =~= s.subrange(0, m - 1));` | ✗ postcondition `owner(s.subrange(0, m), b) <= cap,` |
| off R5 `r5_induct(s, m - 1, b, cap);` | ✗ postcondition `owner(s.subrange(0, m), b) <= cap,` |

`lemma_bss_zero` itself cannot be the induction: its `requires` says `a` is in segment `i`, and at
`i - 1` it is in no segment at all. With `decreases i` added, its call to itself fails with "precondition not satisfied" on
the `in_mem` clause. Write the helper R5 describes and call it at `m = i`.

### Earlier segments do not hold the address

**R6 · a pairwise fact `forall|i, j| #![trigger rs[i], rs[j]] …`** in the **context** fires by
itself once both `rs[k]` and `rs[j]` are mentioned. So "reservation `j` covers `b` and `k < j`"
gives "`k` does not cover `b`" with no step: `b` would be below `rs[k].start + rs[k].len <=
rs[j].start`. For an index that is not known to be below `j` it gives nothing. Placeholders:
`in_order(rs)`, each reservation ending before any later one starts.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= k < j ==> !covers(rs[k], b));` | ✓ known |
| probe `assert(0 <= k < rs.len() ==> !covers(rs[k], b));` | ✗ assertion `assert(0 <= k < rs.len() ==> !covers(rs[k], b));` |

`valid`'s page-rounded order works the same way: `round_up(x) >= x` and `round_down(y) <= y` are
linear facts about division by the literal 4096, which the verifier knows. So the helper's
`requires`, "no segment among the first `i` holds `a`", holds at the call with no step.

## Part 4 · `load`

Statement: return the image, `mem.len() == IMG_LEN` and `mem[a] == image_byte(ph@, file@, a)` at
every `a < IMG_LEN`, for headers that are `valid` and fit in the image.

### From one point to every point

**R7 · `assert forall|b| R(b) implies Q(b) by { lemma(b); }`** changes the **context**: a lemma
about one point becomes a fact about every point. Inside the block `b` is arbitrary with `R(b)`
known, and the lemma call proves `Q(b)` there. Placeholders: R5's lemma at every bay.

| Experiment | Verifier |
|---|---|
| off R7 `r5_induct(s, s.len() as int, b, cap);` | ✗ assertion `assert forall\|b: int\| 0 <= b < BAYS implies #[trigger] owner(s.subrange(0, s.len() as int), b) <= cap by {` |

### Worked combination

**W2 · R4 + R7:** one more reservation applied. If `v` holds the owner of the first `i`
reservations at every bay, and `w` is `v` with reservation `i`'s bays set to its plate, then `w`
holds the owner of the first `i + 1`. One `assert forall` whose body unfolds `owner` at bay `b`.

| Experiment | Verifier |
|---|---|
| off W2 `r4_unfold(rs, i, b);` | ✗ assertion `assert forall\|b: int\| 0 <= b < BAYS implies #[trigger] w[b] == owner(rs.subrange(0, i + 1), b) by {` |

The exercise's step is W2 with one more case: a bss byte of segment `i` was not written by
`copy_segment`, so it still holds the image of the first `i` segments there, and `lemma_bss_zero`
says that is 0.

## Traps

- **Loop isolation hides the `requires`** in both loops. `load`'s loop needs both restated, and
  they feed different calls. `copy_segment` needs both: its `p_vaddr + p_filesz <= IMG_LEN` comes
  from the `fits_image` forall plus `valid`'s `p_filesz <= p_memsz`, and its file bound from
  `valid`. `lemma_bss_zero` needs only `valid`. So dropping `valid(..)` gives "precondition not
  satisfied" at both calls, and dropping only the `fits_image` forall gives it at `copy_segment`
  alone.
- **Restate the length.** A loop that calls `set`, or passes `&mut mem` to a function, keeps
  `mem.len() == IMG_LEN` only through its invariant: `set`'s index bound and the length clause of
  the `ensures` fail without it.
- **Every exec `+` on `u64` is an overflow goal**: `p.p_vaddr + j` and `p.p_offset + j`. The
  bounds `p_vaddr + p_filesz <= IMG_LEN` and `p_offset + p_filesz <= file.len()` make them safe,
  once they are in the invariant.
- **No need to zero the bss by hand.** A second loop would need a second frame invariant. Start
  from `vec![0u8; IMG_LEN as usize]`: a byte no file part covers is already 0, and
  `lemma_bss_zero` proves that no earlier segment wrote it.
- **Call `lemma_bss_zero` only at a bss byte.** Its `requires` says the address is in segment
  `i`'s memory range; at any other address it gives "precondition not satisfied".
- **Induction on the wrong variable.** `lemma_bss_zero` calling itself at `i - 1` (with `decreases
  i` added; without it Verus stops at "recursive function must have a decreases clause") fails:
  the address is in segment `i`, not in `i - 1`. Generalize to a prefix length the helper owns (R5).
- **`image_byte(ph@, …)` is not `image_byte(ph@.subrange(0, ph.len() as int), …)`** to the
  verifier until `assert(ph@.subrange(0, ph.len() as int) =~= ph@);` says so.
- **`subrange` and `Seq` indices take `int`.** Write `ph@.subrange(0, i as int)`; `i + 1` on a
  `usize` is already an `int` in spec code.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a zeroed buffer of `n` bytes | `let mut mem: Vec<u8> = vec![0u8; n as usize];` | R1 |
| write one byte | `mem.set(i, b);` (needs `i < mem.len()`) | R1 |
| a `requires` bound inside a loop | restate it in the invariant | R2 |
| `x + j` cannot overflow, `(x + j) as usize` is in range | `invariant x + len <= LIMIT` with `j < len` | R2 |
| the rest of a `&mut` Vec is unchanged | `invariant v.len() == N, forall\|a: int\| 0 <= a < N ==> #[trigger] v[a] == if lo <= a < lo + j { … } else { old(v)[a] }` | R3 |
| unfold a last-element spec fn on a prefix | `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | R4 |
| induction over a prefix | `proof fn l(s, m: int, …) requires 0 <= m <= s.len(), forall\|k\| 0 <= k < m ==> P(s[k]) … decreases m { if m > 0 { /* R4 step */ l(s, m - 1, …); } }` | R5 |
| "segment `j` holds `a`, `k < j`" gives "segment `k` does not" | nothing: the pairwise `valid` fact fires on `ph[k]`, `ph[j]` | R6 |
| a one-point lemma at every point | `assert forall\|a: int\| R(a) implies Q(a) by { lemma(a); }` | R7 |
| one more segment in the outer invariant | after `copy_segment`, `assert forall` over the addresses with `lemma_prefix_step` and, at a bss byte, `lemma_bss_zero` | W2 |
| the prefix of all of `ph` is `ph@` | `assert(ph@.subrange(0, ph.len() as int) =~= ph@);` | M037 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

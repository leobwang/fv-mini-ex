# M149 · W^X hardening pass: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `assert`,
`spec fn`, `proof fn`, `u64`, `Vec` and its view `v@`, `&mut` parameters with `old`/`final`, `Option`
and `matches`, and `assert(F) by (bit_vector);` (E029). The paging model is M145's. **New here:** a
loop that changes a `&mut Vec` with `set` (its length and its untouched entries in the invariant),
one invariant per case of a conditional write, a `bit_vector` fact about `|`, keeping a fact about
the new values in its own invariant, and a lemma that needs no body because the verifier unfolds the
spec by itself.

**The paging model** (the fixed text at the top of the spec; every page-table problem of this
topic uses the same text). It is the x86-64 subset '4KP+2MP': 4 levels of tables of 512 entries,
4 KiB pages, and 2 MiB pages at L2 only. Excluded: 1 GiB pages, 5-level paging, caching and
accessed/dirty bits (and PAT), protection keys. `enforce_wx` itself uses only the entry bits; the
rest of the model is there for `wx_view`.

| Symbol | Meaning |
|---|---|
| `mem: Seq<u64>` | physical memory as 8-byte words; frame `f` (a 4 KiB physical page) is the 512 words `f*512 .. f*512+511` |
| `ent(mem, f, i)` | entry `i` of the table in frame `f`: `mem[f*512 + i]` |
| `pte_present(e)` (P, bit 0), `pte_rw(e)` (RW, bit 1), `pte_us(e)` (US, bit 2), `pte_ps(e)` (PS, bit 7), `pte_nx(e)` (NX, bit 63) | the entry's present, writable, user-accessible, 2 MiB-page and no-execute bits. Each is written `e & mask != 0` |
| `pte_frame(e)` | the frame the entry names: its address field, bits 12..51, shifted down by 12 |
| `l4i(va)` … `l1i(va)` | the table indices of a virtual address: `(va / 2^39) % 512` … `(va / 2^12) % 512` |
| `Perm { w, u, x }`, `Tr { pa, perm }` | a permission (write, user, execute) and a translation (physical address, permission) |
| `walk(mem, cr3, va)` | the MMU's walk from the L4 table in frame `cr3`: `None` at the first non-present entry; a 2 MiB page at L2 when PS is set, else a 4 KiB page at L1. `perm` is the AND of RW, of US and of !NX over every entry read |
| `lvl: Map<nat, nat>`, `wf(mem, cr3, lvl)` | ghost: each page-table frame and its level (1..4); `wf` says every table lies inside `mem`, and every present entry of a level-`l` table (`l >= 2`) that is not a 2 MiB leaf names a level-`l-1` table |
| `wx_safe(e)` | W^X ("write XOR execute") for one entry: not RW = 1 and NX = 0 together |
| `leaves_wx(mem, lvl)` | every present **leaf** entry is `wx_safe`: every present entry of a level-1 table, and every present PS = 1 entry of a level-2 table |
| `wx_view` | already proved: under `wf` and `leaves_wx`, no translation `walk` gives is both writable and executable |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M149` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, on `t[i]` or `t.set(i, …)` | `i < t.len()` is not known in the loop | `t.len() == 512` in the invariant (R1) |
| invariant not satisfied at end of loop body, on a "done so far" invariant | the pass does not keep it: the value read was not known to be the original (R2), or a bit fact about the written value is missing (R4) | the untouched-entries invariant (R2); a `bit_vector` assert before the write (R4) |
| postcondition not satisfied, on a `forall` postcondition | the invariants at `i = 512` do not give that clause | the invariant for that case (R3), or for that fact about the new values (R5) |
| postcondition not satisfied, on `final(t).len() == 512` | the length was forgotten by the loop | R1 |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| bitvector assertion not satisfied | the formula is false at 64 bits, or needs a fact the bit-vector solver cannot see | check the constants; add `requires` (E114) |

In the trees Verus writes `final(v)` as `mut_ref_future(old(v))`, `old(v)` as
`mut_ref_current(old(v))`, and `v[j]` as `v.view().index(j)`.

---

## Part 1 · `enforce_wx`

Statement: one pass over a level-1 (leaf) table `t` of 512 entries. A present entry with RW = 1 and NX = 0 (writable
and executable) becomes `old | NX`, where NX is `0x8000_0000_0000_0000` (bit 63): it keeps write and
loses execute. Every other entry is unchanged, which rules out "clear the table". Afterwards no
present entry is writable and executable. The pass treats every present entry alike, so it is meant
for a leaf table: on an L2 table it would also set NX in entries that point to L1 tables, and by the
AND over the levels that takes execute away from all 512 pages below each of them.

### The loop over a `&mut Vec`

**R1 · `v.len() == n` in the invariant** changes the **context**. The loop changes `v` with `set`, so
inside and after the loop only the invariant describes `v`, even its length. Without the line,
`v.set(i, …)` cannot show `i < v.len()`, and what `set` wrote is then unknown too. Placeholders:
`v: &mut Vec<u64>` with 16 entries, set to 0.

| Experiment | Verifier |
|---|---|
| off R1 `v.len() == 16,` | ✗ precondition `v.set(i, 0);` · ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] == 0,` · ✗ postcondition `final(v).len() == 16,` |

**R2 · `forall|j: int| i <= j < n ==> v[j] == old(v)[j]` in the invariant** changes the **context**:
the entries the loop has not reached are still the originals. `old(v)` is `v` at the start of the
**function**, not of the loop. Without the line, `e = v[i]` read in the body is just some `u64`, not
`old(v)[i]`, and the entry written from it cannot be shown right. Placeholders: `v` with 16 entries;
each becomes `old & 0xff_ff00` (its frame field only).

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| i <= j < 16 ==> v[j] == old(v)[j],` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] == old(v)[j] & 0xff_ff00u64,` |
| probe `assert(e == old(v)[i as int]);` | ✓ known |

### A write under a condition

**R3 · one invariant per case** changes the **goal list**. A write under a condition,
`if c(e) { v.set(i, g(e)); }`, leaves two kinds of entries behind: where `c` held, the entry is
`g(old)`; elsewhere it is `old`. Each kind needs its own "done so far" invariant, each carrying one
postcondition: the postcondition with the bound `16` replaced by `i` and `final(v)` by `v`. The exec
test `e & 2 != 0` is the text of `writable(e)`, so the branch condition is the spec's fact with no
bridge (unlike `>>`, see M145). Placeholders: entries with `writable(e)` (bit 1) become
`old & 0xff_ff03`; the others stay.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i && !writable(old(v)[j]) ==> v[j] == old(v)[j],` | ✗ postcondition `forall\|j: int\| 0 <= j < 16 && !writable(old(v)[j]) ==> final(v)[j] == old(v)[j],` · ✘ `(mut_ref_future(old(v))).view().index(j) == (mut_ref_current(old(v))).view().index(j)` |

In the exercise the cases are "present, writable and executable" and its negation. The
postconditions already name both.

### What `|` does

**R4 · `assert((e | 2u64) & 2u64 != 0) by (bit_vector);`** changes the **context**: after `e | 2`,
bit 1 is set. The ordinary solver gives `|` no meaning (like `>>` and `&`), so `writable(e | 2)` is
unknown until the bit-vector solver proves it. Write the `u64` suffix on every literal in the assert.
Placeholders: `e: u64`, `writable` = bit 1.

| Experiment | Verifier |
|---|---|
| probe `assert(writable(e \| 2));` | ✗ unknown |
| off R4 `assert((e \| 2u64) & 2u64 != 0) by (bit_vector);` | ✗ postcondition `writable(d),` |

In the exercise the bit is NX: `(e | 0x8000_0000_0000_0000u64) & 0x8000_0000_0000_0000u64 != 0`,
which is `pte_nx` of the new entry, so the new entry is `wx_safe`.

**R5 · a fact about the new values, in its own invariant,** changes the **goal list**. The R4 assert
proves the bit fact about the one value written in this pass. The invariant
`v[j] == old(v)[j] | 2` for the earlier entries does not give it back: the verifier does not
re-prove a bit fact for every `j`. So the fact gets its own invariant, which the assert keeps from
pass to pass. Placeholders: every entry becomes `old | 2`; the postcondition says every entry is
writable.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|j: int\| 0 <= j < i ==> writable(#[trigger] v[j]),` | ✗ postcondition `forall\|j: int\| 0 <= j < 16 ==> writable(#[trigger] final(v)[j]),` · ✘ `writable((mut_ref_future(old(v))).view().index(j))` |

In the exercise this is the fourth postcondition. For the entries left unchanged it holds without a
bit fact: they were not "present, writable and executable", so a present one is already `wx_safe`.

### Why a pass over the leaves is enough

**R6 · a lemma proved by unfolding**: each `requires` changes the **context**, and the body is empty.
`look` (like `walk`) is a non-recursive spec fn, so the verifier unfolds it by itself, and a
quantified `requires` fires on the `slot(…)` terms the unfolding produces. Here: no valid root entry
names the root itself, and every valid entry of every other table is read-only. Then no lookup is
writable, whatever the root entry says, because the result's bit is the AND over both levels.
Placeholders: the toy two-level table `look`, `slot`, `valid`, `writable`, `frame16`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|i: nat\| i < 16 && valid(#[trigger] slot(mem, root, i)) ==> frame16(slot(mem, root, i)) != root,` | ✗ postcondition `look(mem, root, a) matches Some(p) ==> !p.1,` · ✘ `!p.1` |
| off R6 `forall\|f: nat, j: nat\| f != root && j < 16 && valid(#[trigger] slot(mem, f, j)) ==> !writable(slot(mem, f, j)),` | ✗ postcondition `look(mem, root, a) matches Some(p) ==> !p.1,` · ✘ `!p.1` |

`wx_view` in the exercise is the same argument at four levels: `wf` plays the first `requires` (each
level's entries name a table one level down, so the entry `walk` stops at is a leaf entry), and
`leaves_wx` the second. That is why its body is empty, and why hardening only the leaf tables (L1
tables, and the 2 MiB entries of L2 tables) is enough.

### Worked combination

**W1 · R1 + R2 + R3:** scrub a toy table: every invalid entry becomes the word 0 and every valid entry
is kept. A conditional write, so one invariant per case for the entries done (R3), the untouched rest
(R2), and the length (R1). There is no bit fact: the new value `0` and the test `v[i] & 1 == 0` need
none.

| Experiment | Verifier |
|---|---|
| off W1 `v.len() == 16,` | ✗ precondition `if v[i] & 1 == 0 {` · ✗ precondition `v.set(i, 0);` · ✗ postcondition `final(v).len() == 16,` |
| off W1 `forall\|j: int\| 0 <= j < i && valid(old(v)[j]) ==> v[j] == old(v)[j],` | ✗ postcondition `forall\|j: int\| 0 <= j < 16 && valid(old(v)[j]) ==> final(v)[j] == old(v)[j],` · ✘ `(mut_ref_future(old(v))).view().index(j) == (mut_ref_current(old(v))).view().index(j)` |
| off W1 `forall\|j: int\| 0 <= j < i && !valid(old(v)[j]) ==> v[j] == 0,` | ✗ postcondition `forall\|j: int\| 0 <= j < 16 && !valid(old(v)[j]) ==> final(v)[j] == 0,` · ✘ `(mut_ref_future(old(v))).view().index(j) == 0` |
| off W1 `forall\|j: int\| i <= j < 16 ==> v[j] == old(v)[j],` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i && valid(old(v)[j]) ==> v[j] == old(v)[j],` · ✗ invariant maintained `forall\|j: int\| 0 <= j < i && !valid(old(v)[j]) ==> v[j] == 0,` |

The exercise is W1 with the exercise's condition and new value `e | NX`, plus what W1 does not need:
the bit fact about the new value (R4) and the invariant that keeps it (R5).

## Traps

- **The loop forgets `t`, even its length** (R1). Without `t.len() == 512` the read `t[i]` and the
  write `t.set(…)` fail, far from the missing line.
- **`old(t)` is `t` at the start of the function.** The untouched-entries invariant (R2) is what ties
  the value read in the body to `old(t)[i]`.
- **`|` means nothing outside `bit_vector`** (R4), like `>>` and `&`. Put the `u64` suffix on every
  literal in the assert.
- **A bit fact proved in the body covers one value** (R5). "Every entry done is `old | NX`" does not
  give "every entry done has NX set": keep the second as its own invariant.
- **NX has the opposite polarity.** Execute is allowed when NX is 0, so an entry is writable and
  executable when RW = 1 and NX = 0. The policy sets NX; clearing RW, or clearing P, fails the
  postcondition that the changed entry is `old | NX`.
- **No `u64 as usize` cast here:** `t` is indexed by the loop's `usize` `i`. Problems that read `mem`
  with a `u64` index (M145) need `assert(k < mem.len());` before the first read, because `wf`'s bound
  on `mem@.len()` does not make the cast exact.
- **Triggers:** for these invariants Verus's automatic trigger choice works (it may print a
  low-confidence note, which is not an error); a `#[trigger]` on `t[j]` or on `old(t)[j]` works as well.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the length of a `&mut Vec` the loop `set`s | `invariant t.len() == 512,` | R1 |
| the entries not reached yet | `forall\|j: int\| i <= j < 512 ==> t[j] == old(t)[j],` | R2 |
| the entries done, for a conditional write | one invariant per case: the postcondition with `512` → `i`, `final(t)` → `t` | R3 |
| a branch on a spec bit | the spec fn's own text: `if e & 1 != 0 && e & 2 != 0 && …` | R3 |
| what `e \| NX` does | `assert((e \| 0x8000_0000_0000_0000u64) & 0x8000_0000_0000_0000u64 != 0) by (bit_vector);` | R4 |
| keep a fact about the new values | its own invariant: `forall\|j: int\| 0 <= j < i && P(t[j]) ==> Q(t[j]),` | R5 |
| a lemma about a non-recursive spec fn | try an empty body first; add `requires` that fire on the terms the unfolding produces | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

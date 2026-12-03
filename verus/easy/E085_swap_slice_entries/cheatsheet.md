# E085 · Swap two slice entries: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `usize`, `assert`, and `&mut`
parameters with `old`/`final` (E024). **New here:** a `&mut [u64]` slice: its view `s@` (a
`Seq<u64>`), reading `s[k]` and writing `s[k] = x;`, the bounds goal each index adds, and an update
chain `q.update(a, x).update(b, y)` as a postcondition.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E085` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not met: index in bounds for this access | a read `s[k]` or a write `s[k] = x;` where `k < s.len()` is not known (tree: `tmp% < (length(…))` ✘) | a `requires` (or invariant) that bounds the index (R1) |
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | on return the slice is not the sequence the clause names | the missing write (R1), a write that used a value already overwritten (R2), or writes in the wrong order (R3) |
| `… =~= …` followed by `datatype is opaque here` in the tree | a failed `==` between two sequences, compared element by element; the tree cannot split it further | probe single entries with `assert(s[m] == …);` to find the wrong one |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `` `core::slice::impl&%0::swap` is not supported `` | `s.swap(i, j)` has no Verus specification at this pin; nothing is verified | write the entries yourself (R1, R2) |
| no method named `set` found for mutable reference `&mut [u64]` | `s.set(k, x)` needs `use vstd::slice::SliceAdditionalExecFns;`, and is then deprecated | write `s[k] = x;` (R1) |

In the trees Verus writes `final(s)` as `mut_ref_future(old(s))`, `old(s)` as
`mut_ref_current(old(s))`, `s@` as `s.view()`, and a plain parameter `k` as `old(k)`.

---

## Part 1 · `swap_entries`

Statement: a slice `s: &mut [u64]` and two indices `i`, `j` below its length. `q.update(k, x)` is
the sequence `q` with entry `k` replaced by `x`. On return, `final(s)@` is `old(s)@` (the contents
on entry) with entry `i` set to old entry `j`, then entry `j` set to old entry `i`. When `i == j`
the slice is unchanged.

### Writing into a slice

**R1 · `s[k] = x;`** adds a **goal** and changes the **context**. The goal is `k < s.len()`
("precondition not met: index in bounds for this access"); it must follow from `requires`, where a
`&mut` parameter is written bare (`s.len()` there is the length on entry). Afterwards `s@` is the
previous `s@` with entry `k` replaced by `x`, that is `s@.update(k, x)`: the same length, and every
other entry unchanged. A read `s[k]` adds the same goal. Placeholders: a slice of readings
`s: &mut [u64]`, a slot `k: usize` that is cleared.

| Experiment | Verifier |
|---|---|
| off R1 `k < s.len(),` | ✗ precondition `s[k] = 0;` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| off R1 `s[k] = 0;` | ✗ postcondition `final(s)@ == old(s)@.update(k as int, 0),` |
| probe `assert(s.len() == old(s).len());` | ✓ known |
| probe `assert(forall\|m: int\| 0 <= m < s.len() && m != k ==> s[m] == old(s)[m]);` | ✓ known |
| probe `s[k + 1] = 0;` | ✗ precondition `s[k + 1] = 0;` · ✗ postcondition `final(s)@ == old(s)@.update(k as int, 0),` · ✘ `tmp% < (length((mut_ref_current(s))))` |

Without the `requires` the write fails its bounds check, and only that: after a failed check
Verus assumes it and goes on, so the postcondition still verifies. The probes show the
context after the write: the length and the other entries are unchanged. The last probe writes
one slot further, which may be past the end: the bounds check fails, and the extra write also
breaks the postcondition.

### Keeping an entry value

**R2 · a read `let t = s[k];`** adds the same **goal** as a write, `k < s.len()`, and changes the
**context**: `t == s@[k]`. `t` is a copy, so it keeps that value after `s[k]` is overwritten.
`old(s)@[k]` is spec code: an `assert` may use it, exec code may not. So a value that a later line
needs is saved in a temporary before a write destroys it. Placeholders: two slots `a, b: usize`
(possibly equal); slot `a`'s reading moves to slot `b`, and slot `a` is cleared first.

| Experiment | Verifier |
|---|---|
| off R2 `a < s.len(),` | ✗ precondition `let t = s[a];` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| probe `assert(s[a as int] == old(s)[a as int]);` | ✗ unknown |
| probe `assert(t == old(s)[a as int]);` | ✓ known |
| probe `s[b] = s[a];` | ✗ postcondition `final(s)@ == old(s)@.update(a as int, 0).update(b as int, old(s)@[a as int]),` |

Without the bound on `a`, the read is the first access that fails its bounds check (the later
write to `a` then counts as checked). After `s[a] = 0;` slot `a` no longer holds its entry value
(first probe), but `t` does (second probe). The last probe writes slot `b` again, from the cleared
slot instead of `t`: slot `b` ends with 0 and the postcondition fails. The exercise needs the same
move: its first write destroys a value that its last write needs.

### Update chains and equal indices

**R3 · an update chain `q.update(a, x).update(b, y)` in `ensures`** changes the **goal**: the final
slice must equal that sequence entry by entry (an `==` between sequences written in `ensures` is
compared element by element). The updates apply left to right, so entry `b` is `y`, and entry `a`
is `x` only when `a != b`: when `a == b` the later update wins. Two writes `s[a] = x; s[b] = y;` in
the chain's order match it in both cases. The guide writes them in the other order, `s[b] = 2;`
then `s[a] = 1;`, which is right only when `a != b`: the step is that `requires`. Placeholders: two
slots `a, b: usize` that get the marks 1 and 2.

| Experiment | Verifier |
|---|---|
| off R3 `a != b,` | ✗ postcondition `final(s)@ == old(s)@.update(a as int, 1).update(b as int, 2),` |
| probe `assert(s[b as int] == 2);` | ✓ known |
| probe `assert(old(s)@.update(a as int, 1).update(a as int, 2) =~= old(s)@.update(a as int, 2));` | ✓ known |

Without `a != b`, the case `a == b` breaks the reversed writes: the slice ends with 1 in slot `a`
where the chain says 2. The last probe is the rule itself: with equal indices only the later
update counts. In the exercise `i == j` is allowed, but then both updates write the same value
(entry `i` of `old(s)@`), so the swap leaves the slice unchanged and needs no special case.

### Worked combinations

**W1 · R2 then R1, in the skeleton's order:** rotate the first three readings left (slot 0 gets
slot 1's reading, slot 1 gets slot 2's, slot 2 gets slot 0's). Placeholders: a slice `s` with
`3 <= s.len()`. Save slot 0's entry value in `t` (R2), write slots 0 and 1 from their right
neighbours (R1), then write `t` into slot 2.

| Experiment | Verifier |
|---|---|
| probe `assert(s[0] == old(s)[1] && s[1] == old(s)[2]);` | ✓ known |
| off W1 `s[2] = t;` | ✗ postcondition `final(s)@ == old(s)@.update(0, old(s)@[1]).update(1, old(s)@[2]).update(2, old(s)@[0]),` |
| probe `s[2] = s[0];` | ✗ postcondition `final(s)@ == old(s)@.update(0, old(s)@[1]).update(1, old(s)@[2]).update(2, old(s)@[0]),` |

After the first two writes, slots 0 and 1 are done (the probe), and slot 0's entry value lives
only in `t`. Reading slot 0 instead (last probe) copies slot 1's old reading into slot 2. The
exercise has the same order with two slots: save, overwrite, then write the saved value.

## Traps

- **`s.swap(i, j)` and `Vec::swap` are not supported at this pin**: "`core::slice::impl&%0::swap`
  is not supported", before anything is verified. Write the entries yourself.
- **`s.set(k, x)` is not in the prelude for slices** ("no method named `set`"). With
  `use vstd::slice::SliceAdditionalExecFns;` it works but is deprecated: write `s[k] = x;`.
- **`s[i] = s[j]; s[j] = s[i];` does not swap.** After the first write `s[i]` already holds `s[j]`'s
  value, so the second write copies it back. Save one entry value first (R2).
- **`old(s)` cannot be read by exec code.** It is spec code; save the value in a temporary.
- **In `requires`, write `s.len()`, `s[k]` bare**: they mean the values on entry. In `ensures`, a
  bare `s` is an error: write `old(s)@` or `final(s)@`.
- **Spec indices are `int`.** `old(s)@[j as int]`, `q.update(i as int, x)`: a bare `usize` index
  in a `Seq` is a type error.
- **`i == j` is allowed.** The update chain then sets the same entry twice, and the later update
  wins (R3). In the swap both updates write the same value, so it needs no special case; for
  different values, write in the chain's order.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| write entry `k` of `s: &mut [u64]` | `s[k] = x;` (needs `k < s.len()` known) | R1 |
| bound an index for a `&mut` slice | `requires k < s.len(),` (bare `s`: the length on entry) | R1 |
| the contents after a write | `s@ == (previous s@).update(k, x)`; length and other entries unchanged | R1 |
| keep an entry value across a write | `let t = s[k];` before the write | R2 |
| the contents on entry / on return, in `ensures` | `old(s)@`, `final(s)@` | R2, R3 |
| two writes as a postcondition | `final(s)@ == old(s)@.update(a as int, x).update(b as int, y)` | R3 |
| equal indices in a chain | the later `update` wins; write in the chain's order | R3 |
| rotate a few entries in place | `let t = s[0]; s[0] = s[1]; s[1] = s[2]; s[2] = t;` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

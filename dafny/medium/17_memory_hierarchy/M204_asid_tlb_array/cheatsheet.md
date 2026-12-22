# M204 · ASID-tagged TLB: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method whose name starts with
**Rn** there (R1 is `R1_find`, R2 `R2_first`, R3 `R3_cell`, R4 `R4_renumber`, W1 `W1_revoke`, W2
`W2_rebook`). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
datatypes with update syntax `d.(f := v)`, maps, ghost predicates, and the "untouched cells"
invariant of a loop that writes an array in place (E011). **New here:** an array of datatype values
written in place under `modifies`, `old(a[k])` in loop invariants, a scan that leaves with `break`
and remembers an index, ghost parameters, and a "no two entries" property over pairs of indices.

**Symbols.** A **TLB** (translation lookaside buffer) caches recent address translations. Each
process has an address space named by an **ASID** (address-space identifier) and a page table
mapping **VPN**s (virtual page numbers) to **PFN**s (physical frame numbers). All page tables
together are `pt: PageTables`, a `map<int, map<int, int>>` from ASID to (VPN to PFN), and
`Maps(pt, asid, vpn, pfn)` says `pt` translates page `vpn` of `asid` to frame `pfn`.

| Name | Meaning |
|---|---|
| `SIZE` | 8, the number of TLB entries |
| `Entry(valid, asid, vpn, pfn)` | one TLB entry; an invalid entry is an empty slot (its other fields mean nothing) |
| `Hit(e, asid, vpn)` | `e` is valid and tagged `(asid, vpn)`: a lookup of that pair finds `e`. A compiled predicate, so code may call it |
| `Valid(tlb, pt)` | `SIZE` entries; every valid entry agrees with `pt`; no two valid entries answer the same `(asid, vpn)` (hardware raises a "multiple hit" fault on that) |
| `SameExcept(pt, pt', asid, vpn)` | `pt'` translates every page other than `(asid, vpn)` exactly as `pt` does |
| `victim` | the slot the replacement policy chose for a fill, used when no entry answers `(asid, vpn)` |
| `ghost pt` | a parameter only specs and proofs may use; compiled code reading it is rejected before verification |

Entries are **tagged** with their ASID, so the entries of several processes share the TLB. A
context switch only changes which ASID the CPU looks up with: no entry becomes wrong and nothing
is flushed. Only reusing an ASID for a new process (whose page table starts empty) needs
`RecycleAsid`. Unmapping or remapping one page needs `InvalidatePage`. The model is the ARMv8-A
ASID scheme (x86 PCIDs work the same way) with one level of TLB and two invalidations: by page
(ARM `TLBI VAE1`, x86 `INVLPG`) and by ASID (ARM `TLBI ASIDE1`, x86 `INVPCID` single-context).
Single core, no timing.

**Guide objects** (hotel key cards, in `guide.dfy`). `Card(active, room, guest)`: an active card
opens room `room` and was issued to `guest`. `Opens(c, r)` = `c.active && c.room == r`, a compiled
predicate. `OneKey(a)`: no two active cards in `a: array<Card>` open the same room. `Agree(a,
booked)`: every active card belongs to the guest that the ghost map `booked` (room to guest) has
for its room.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as a line inside a predicate's body. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M204` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| out-parameter 'pfn' (or 'j'), which is subject to definite-assignment rules, might be uninitialized at this return point | the method can return without assigning that out-parameter (here: the empty stub bodies of `Lookup` and `Fill`) | assign it on every path, e.g. `j := victim;` first, or `return false, 0;` |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | an invariant that supplies the missing fact |
| Related location: this proposition could not be proved | the line inside a predicate (here `Valid`) that fails | look at which line: agreement with `pt`, or no two hits |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the "untouched cells" invariant (R4), or a `break` (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix it at `i = 0` |
| index out of range | an index (here `tlb[j]`) not known to be in `0 .. tlb.Length - 1` | keep the index's range known, e.g. by the `break` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Lookup`

Statement: on a hit, return the frame `pt` gives for `(asid, vpn)`; on a miss, no entry answers
`(asid, vpn)`. `pt` is ghost, so the frame must come from the TLB entry: the agreement line of
`Valid` says it is the right one.

### A scan

**R1 · a scan: `for i := 0 to a.Length` with "none so far matches"** changes the **goal list**.
The invariant `forall k :: 0 <= k < i ==> !P(a[k])` holds at `i = 0` and is kept by a pass that
does not return. A `return` inside the loop ends that path: the `ensures` are goals there, and the
invariant is not checked. After the loop the invariant holds at `i = a.Length`, so nothing
matches. Placeholders: `a: array<Card>`, room `r: int`, `Opens(c, r)` for the match.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall k :: 0 <= k < i ==> !Opens(a[k], r)` | ✗ postcondition `ensures !found ==> forall k :: 0 <= k < a.Length ==> !Opens(a[k], r)` |
| probe `assert a[i].active;` | ✓ known |
| probe `assert forall k :: 0 <= k < a.Length ==> !Opens(a[k], r);` | ✓ known |

The first probe sits on the return path, after `if Opens(a[i], r)`: the condition of the `if` is
known there.

## Part 2 · `Fill`

Statement: given the translation `pt` has for `(asid, vpn)` (`Maps(pt, asid, vpn, pfn)`), write
`Entry(true, asid, vpn, pfn)` into one slot `j` and change nothing else. Fill has no miss
precondition: on a TLB the OS fills in software (MIPS), the OS may load a translation the TLB
already holds. So `j` is the slot of an entry that already answers `(asid, vpn)` if there is one
(MIPS: probe with `TLBP`, then write that slot with `TLBWI`), else `victim` (`TLBWR`).
`Valid(tlb, pt)` must still hold, so writing into `victim` while another entry answers the same pair
(two valid entries, a multiple hit) is wrong.

### Leaving a scan early

**R2 · `break`** changes the **context** after the loop: either the loop ran to the end (the
invariant at `i = a.Length`) or it left at the `break` (the state there: `j == i` and a match).
The invariant is not checked at a `break`, so "none so far" survives finding a match. A variable
assigned only just before the `break` keeps its old value on the other exit, so `j` needs no
invariant. Placeholders: `a: array<Card>`, `r: int`, a default slot `d` with `0 <= d < a.Length`.

| Experiment | Verifier |
|---|---|
| off R2 `break;` | ✗ postcondition `ensures 0 <= j < a.Length` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> !Opens(a[k], r)` |
| probe `assert j == d;` | ✗ unknown |
| probe `assert j == d \|\| Opens(a[j], r);` | ✓ known |

Without the `break` the loop goes on after a match: "none so far" is then false at `i + 1`, and `j`
is a loop variable whose range is forgotten.

### Writing a cell of an array of datatypes

**R3 · `modifies a`, `old(a[k])` and `a[i] := a[i].(f := v)`** change the **context**.
`modifies a` lets the method write `a`'s cells. `old(a[k])` is cell `k` when the method started:
the index `k` is read now, the cell then. After the update, cell `i` has the new field value, its
other fields are unchanged, and so is every other cell. Placeholders: `a: array<Card>`,
`0 <= i < a.Length`.

| Experiment | Verifier |
|---|---|
| probe `assert a[i].room == old(a[i]).room;` | ✓ known |
| probe `assert forall k :: 0 <= k < a.Length && k != i ==> a[k] == old(a[k]);` | ✓ known |
| probe `assert a[i] == old(a[i]);` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3:** revoke the key of room `r`. The scan starts with `j := -1`, leaves with
`break` at the card that opens `r`, and after the loop deactivates cell `j` if the scan found one.
Afterwards no card opens `r`, with no step: either the scan found none (the invariant at
`i = a.Length`), or it found one, and by `OneKey` before the write that card was the only one. The
write comes after the loop, so every other cell is unchanged without an invariant (R3).

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < i ==> !Opens(a[k], r)` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> !Opens(a[k], r)` |
| probe `assert j == -1 \|\| (0 <= j < a.Length && Opens(a[j], r));` | ✓ known |

The probe sits after the loop: the two exits are `j == -1` (the loop ran to the end) and the
`break` (`j` was a matching index).

## Part 3 · `InvalidatePage`

Statement: the OS changed the translation of one page; `pt'` is the new page table and
`SameExcept(pt, pt', asid, vpn)`. Invalidate exactly the entries that answered `(asid, vpn)` when
the method started, leave every other entry as it was, and end with `Valid(tlb, pt')`. The frame
postcondition rules out flushing the whole TLB. The cell update `tlb[i] := tlb[i].(valid := false)`
is R3 (Part 2), now inside a loop.

### The two invariants of an in-place loop

**R4 · visited cells and untouched cells** change the **goal list**. A loop that writes `a`
forgets every cell of `a` at the loop head (ANNOTATION_EFFECTS, *Loops*), as in E011. With the
cell update of R3 and `old(a[k])`, it needs two
invariants about `old(a[k])`: the visited cells `0 <= k < i` are what the postcondition says (the
postcondition with `i` for `a.Length`), and the cells `i <= k < a.Length` are untouched,
`a[k] == old(a[k])`. Without the second, the body cannot relate `a[i]` to `old(a[i])`, and the
first is "not maintained". Placeholders: `a: array<Card>`, the rewrite "guest + 1".

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]).(guest := old(a[k]).guest + 1)` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]).(guest := old(a[k]).guest + 1)` |
| off R4 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]).(guest := old(a[k]).guest + 1)` |

### Worked combination

**W2 · R3 + R4:** rebook room `r` for guest `g`: every card that opens `r` now belongs to `g`, and
every other card stays. `Agree` holds for the updated ghost map `booked[r := g]` with no step: the
rewritten cards have room `r`, and the other active cards have other rooms, where the two maps
agree. The loop is R4's with an `if` around the write, and its first invariant is the
postcondition with `i` for `a.Length`, tested on `old(a[k])`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k :: 0 <= k < i ==> a[k] == if Opens(old(a[k]), r) then old(a[k]).(guest := g) else old(a[k])` | ✗ postcondition `ensures Agree(a, booked[r := g])` · ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == if Opens(old(a[k]), r) then old(a[k]).(guest := g) else old(a[k])` |
| off W2 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == if Opens(old(a[k]), r) then old(a[k]).(guest := g) else old(a[k])` |
| probe `assert Agree(a, booked[r := g]);` | ✓ known |

The first `off W2` row's `Agree` error has its related location on the line of `Agree`'s body.

## Part 4 · `RecycleAsid`

Statement: before ASID `asid` goes to a new process, invalidate exactly the valid entries tagged
`asid`, and nothing else; afterwards `Valid(tlb, pt[asid := map[]])`, the page tables with an empty
table for that ASID. No new entry: the loop and the two invariants are `InvalidatePage`'s (R3, R4),
with "valid and tagged `asid`" as the test, and `Valid` for the new map needs no step (W2).

## Traps

- **The "untouched cells" invariant.** A loop that writes the array forgets every cell, including
  those it has not reached. Without `forall k :: i <= k < tlb.Length ==> tlb[k] == old(tlb[k])` the
  "already visited" invariant is "not maintained", even though the body is right (R4).
- **`old(tlb[k])`, not `tlb[k]`, in the test of the "already visited" invariant.** After the write,
  `Hit(tlb[k], …)` is false for every invalidated entry, so the invariant must look at the entry as
  it was when the method started.
- **Writing the victim slot without the scan.** `Fill` has no miss precondition, so an entry may
  already answer `(asid, vpn)`. If one does, the TLB then holds two valid entries for one pair:
  `Valid(tlb, pt)` fails, with the related location on its no-two-hits line.
- **Without `break` in `Fill`,** the loop goes on past the match: "none so far" is not maintained,
  and `j`, now assigned on a pass that continues, loses its range ("index out of range" at the
  write).
- **A full flush does not satisfy the spec.** Invalidating every entry (or every entry of the
  ASID in `InvalidatePage`) breaks the frame postcondition. Tagged entries exist so that a context
  switch keeps the other processes' translations.
- **`pt` and `pt'` are ghost.** The frame in a hit must come from the TLB entry (`tlb[i].pfn`);
  reading `pt` in code is rejected before verification ("ghost variables such as pt are allowed
  only in specification contexts").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| scan for a match | `for i := 0 to a.Length invariant forall k :: 0 <= k < i ==> !P(a[k]) { if P(a[i]) { return …; } }` | R1 |
| leave a scan at the first match, keep its index | `j := d;` before the loop, `if P(a[i]) { j := i; break; }` | R2 |
| write one field of a cell | `a[i] := a[i].(valid := false);` under `modifies a` | R3 |
| the value of a cell when the method started | `old(a[k])` | R3 |
| change the one cell with a key | scan with `break`, then write cell `j` after the loop | W1 |
| visited cells, in an in-place loop | `invariant forall k :: 0 <= k < i ==> (postcondition at k)` | R4 |
| untouched cells, in an in-place loop | `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | R4 |
| a fact about a changed ghost map (`booked[r := g]`, `pt'`, `pt[asid := map[]]`) | nothing: it follows once the frame is proved | W2 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

# M152 · Usable frames from the E820 map: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `assert`, `while`/`for` loops with
invariants, `u16`/`u32`/`u64`, `Vec` and its view `v@`, structs, `spec fn`, `proof fn`, `forall` and
`exists` in specs, and `&&&` (a conjunction written one conjunct per line). One more piece of syntax
appears in the signature: `#![trigger map[i]]` at the start of a `forall` tells Verus which term
instantiates it (here: every element the code reads). **New here:** a nested loop, a flag kept as
`<==> exists` over the scanned prefix, the witness assert that an `exists` over a spec fn needs, a
`forall` precondition restated for an overflow goal, and the definitions of values computed before
a loop restated inside it.

**The boot memory model** (the frozen text at the top of the spec). Firmware describes physical
memory with the E820 map (named after the BIOS call `int 0x15, eax = 0xE820`); Linux turns it into
memblock regions in `e820__memblock_setup`. The subset here: only "kind 1 or not".

| Symbol | Meaning |
|---|---|
| `E820Entry { addr, size, kind }` | one entry: the bytes `[addr, addr + size)` (half-open: `addr + size` is the first byte after it). `kind == 1` is usable RAM; every other kind (2 reserved, 3 ACPI tables, 4 ACPI NVS, 5 bad memory, …) counts as reserved |
| `map: Seq<E820Entry>` | the map, in any order; entries may overlap. `addr + size <= 2^52` for each (52-bit physical addresses) |
| frame `f` | the 4 KiB of physical memory `[f*4096, f*4096 + 4096)`; frames `0 .. nframes - 1` with `nframes <= 2^40` |
| `ram_covers(map, i, f)` | entry `i` is RAM and contains the whole frame: `addr <= f*4096` and `f*4096 + 4096 <= addr + size` |
| `reserved_overlaps(map, i, f)` | entry `i` is reserved and shares at least one byte with the frame: `size > 0`, `addr < f*4096 + 4096` and `f*4096 < addr + size` |
| `usable(map, f)` | some entry `ram_covers` the frame, and no entry `reserved_overlaps` it |

So a RAM entry that ends in the middle of a frame does not make that frame usable (round inward),
and a reserved entry that touches one byte of a frame takes all of it (round outward). Entries are
not merged: two adjacent RAM entries that each cover half of a frame do not make it usable. That is
a choice of this model, not kernel behaviour: Linux first sanitizes the map (`e820__update_table`
merges adjacent and overlapping entries of the same type, and `memblock_add` merges again), so there
the frame would be usable. Read the map here as one that is already sanitized, or accept that a
frame split across two RAM entries is lost.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M152` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied at end of loop body, on a flag's `<==> exists` invariant | the body set the flag, but the verifier did not find the entry that makes the `exists` true; or `lo`/`hi` are unknown in the inner loop, so the exec test says nothing about the spec fn (then a witness assert fails too) | assert the spec fn at the current index just before setting the flag (R3); restate `lo` and `hi` (R5) |
| invariant not satisfied at end of loop body, on the outer `out[g]` invariant | the inner loop's invariants do not say what the flags mean, so the pushed value is unknown | a `<==> exists` invariant per flag (R4) |
| assertion failed, on a witness assert | the exec tests do not give the spec fn's conditions: a test is missing (`size > 0`), or `lo`/`hi` are unknown in the inner loop | the missing test; restate `lo == f * 4096` and `hi == lo + 4096` (R5) |
| possible arithmetic underflow/overflow on `e.addr + e.size` (tree: `e.addr + e.size < 18446744073709551616 ✘`) | the bound on the entries is not known in this loop | restate the `forall` from `requires` (R2) |
| possible arithmetic underflow/overflow on `f * 4096` | the bound on `nframes` is not known in the loop | restate `nframes <= 0x100_0000_0000` (R1) |
| invariant not satisfied before loop | the invariant is false (or unknown) at the start: for an inner loop, the outer loop's invariants do not give it | restate it in the outer loop too |
| postcondition not satisfied | at the return the invariants do not give that `ensures` clause | the invariant it should come from (R6) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a
parameter `v` as `old(v)`, and `f as nat` as `clip(nat, f)`.

---

## Part 1 · `usable_frames`

Statement: return `out`, one `bool` per frame `f < nframes`, with `out[f] == usable(map@, f)`.
The work is two nested loops: over the frames, and for each frame over the whole map.

### Bounds for exec arithmetic

**R1 · a bound restated in the invariant** changes the **context** inside the loop, and with it
the overflow goal of a product. Inside a loop the function's `requires` are not known, so `h < n`
says nothing until `n <= 1000` is restated. A product with a **literal** (`h * 60`, `f * 4096`) is
linear, so from the bound the verifier proves the product's range by itself (the probe). In the
exercise `f < nframes <= 2^40` gives `f * 4096 < 2^52`. Placeholders: `n: u64`, the hour `h`.

| Experiment | Verifier |
|---|---|
| off R1 `n <= 1000,` | ✗ overflow `w.push(h * 60);` · ✘ `h * 60 < 18446744073709551616` |
| probe `assert(h * 60 < 60_000);` | ✓ known |

**R2 · a `forall` precondition restated in the invariant** changes the **context**: it is a fact
about every element, and it fires at the element the body reads, because its trigger is `v[k]` and
`&v[i]` is `v[i]` (the probe). Then the sum `s.from + s.len` has a bound and cannot overflow. In the
exercise the bound is `map[i].addr + map[i].size <= 2^52`, needed in both loops: the inner loop
reads the entries, and the outer one must know the bound to enter the inner loop. Placeholders:
`v: &Vec<Span>`, shifts with `from + len <= 1440`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|k: int\| #![trigger v[k]] 0 <= k < v.len() ==> v[k].from + v[k].len <= 1440,` | ✗ overflow `let end = s.from + s.len;` · ✗ invariant maintained `t <= 1440,` · ✘ `s.from + s.len < 65536` |
| probe `assert(s.from + s.len <= 1440);` | ✓ known |

### Exists and its witness

**R3 · `assert(P(w));` at a witness `w`** changes the **context**: the term `P(w)` now exists. A
goal `exists|k| … P(k)` is proved only when some term matches its trigger; the verifier never
invents a witness. When the `exists`'s only candidate trigger is a spec fn call, `on_duty(v, k, p)`
here and `ram_covers(map, i, f)` in the exercise, no read of `v[i]` matches it, so the `exists` is
unknown even though every fact about `v[i]` is (the probe). Writing the call at `i` makes it known.
Placeholders: `v: Seq<Span>`, the index `i`, the minute `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| 0 <= k < v.len() && on_duty(v, k, p));` | ✗ unknown |
| off R3 `assert(on_duty(v, i, p));` | ✗ postcondition `exists\|k: int\| 0 <= k < v.len() && on_duty(v, k, p),` |

**R4 · a flag kept as `found <==> exists|k| 0 <= k < i && P(k)`** changes the **goal list**: the
invariant says what the flag means for the part scanned so far, and at `i = v.len()` it is the
`exists` over all of `v`. Both directions are kept: setting the flag needs a witness at `i`, and
leaving it needs "`P(i)` is false". Here `P(k)` is `v[k] == p`, whose trigger `v[k]` the read
`v[i]` supplies, so no R3 step is needed; with `on_duty(v@, k, p)` it is (W1). Placeholders:
`v: &Vec<u64>`, the value `p`.

| Experiment | Verifier |
|---|---|
| off R4 `found <==> exists\|k: int\| 0 <= k < i && v[k] == p,` | ✗ postcondition `found <==> exists\|k: int\| 0 <= k < v.len() && v[k] == p,` · ✘ `found` |

### Values from outside the loop

**R5 · a value computed before a loop** (`let lo = h * 60;`) changes nothing inside it: there the
verifier knows only the invariant, so even `lo`'s definition is gone. Restate it,
`invariant lo == h * 60`. The function's `requires` are gone too: `h < 1000` is not known in the
loop, so neither is `lo < 60_000` (the probe). In the exercise the inner loop needs
`lo == f * 4096` and `hi == lo + 4096`, which the outer body computed. Placeholders: `h: u64`,
`v: &Vec<u64>`.

| Experiment | Verifier |
|---|---|
| off R5 `lo == h * 60,` | ✗ invariant maintained `c ==> exists\|k: int\| 0 <= k < j && v[k] == h * 60,` |
| probe `assert(lo < 60_000);` | ✗ unknown |

### Building the result

**R6 · `w.len() == i` and `forall|k: int| 0 <= k < i ==> w[k] == F(k)`** change the **goal list**:
the invariant "every entry pushed so far is right" plus the length, which says where the next push
lands. `push` leaves earlier entries unchanged. Placeholders: `w: Vec<bool>`, the rule
`F(k) = (v[k].from < 60)`.

| Experiment | Verifier |
|---|---|
| off R6 `w.len() == i,` | ✗ postcondition `w.len() == v.len(),` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == (v[k].from < 60),` · ✘ `spec_vec_len(w) == spec_vec_len(old(v))` |
| off R6 `forall\|k: int\| 0 <= k < i ==> w[k] == (v[k].from < 60),` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> w[k] == (v[k].from < 60),` · ✘ `w.view().index(k) == (old(v).view().index(k).from < 60)` |

### Worked combinations

**W1 · R2 + R4 + R3:** is some shift on duty at minute `p`? One flag over the shifts: the bound on
the shifts restated for `s.from + s.len` (R2), the flag `<==> exists` over the scanned shifts (R4),
and the witness assert just before setting it (R3), because `on_duty` is the `exists`'s trigger.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| #![trigger v[k]] 0 <= k < v.len() ==> v[k].from + v[k].len <= 1440,` | ✗ overflow `let end = s.from + s.len;` · ✘ `s.from + s.len < 65536` |
| off W1 `r <==> exists\|k: int\| 0 <= k < i && on_duty(v@, k, p as nat),` | ✗ postcondition `r <==> exists\|k: int\| 0 <= k < v.len() && on_duty(v@, k, p as nat),` · ✘ `r` |
| off W1 `assert(on_duty(v@, i as int, p as nat));` | ✗ invariant maintained `r <==> exists\|k: int\| 0 <= k < i && on_duty(v@, k, p as nat),` |

**W2 · R1 + R6 + R5:** for every hour `h < n`, is every event before hour `h`? A loop over the
hours that pushes one `bool` each (R6), with `n <= 1000` restated for `h * 60` (R1), and inside it
a loop over the events with a flag that starts `true` and is cleared by a late event. The inner
loop needs `lo == h * 60` again (R5). Clearing the flag needs no witness step: the read `v[j]` is
the trigger of the flag's `forall`. After the inner loop, `w` is still known (the probe): a loop
forgets only what it modifies, once it is over.

| Experiment | Verifier |
|---|---|
| off W2 `n <= 1000,` | ✗ overflow `let lo = h * 60;` · ✘ `h * 60 < 18446744073709551616` |
| off W2 `forall\|g: int\| 0 <= g < h ==> w[g] == all_before(v@, g as nat),` | ✗ postcondition `forall\|h: int\| 0 <= h < n ==> w[h] == all_before(v@, h as nat),` · ✘ `all_before(old(v).view(), clip(nat, h))` |
| off W2 `lo == h * 60,` | ✗ invariant maintained `ok <==> forall\|k: int\| 0 <= k < j ==> v[k] < h * 60,` |
| off W2 `ok <==> forall\|k: int\| 0 <= k < j ==> v[k] < h * 60,` | ✗ invariant maintained `forall\|g: int\| 0 <= g < h ==> w[g] == all_before(v@, g as nat),` |
| probe `assert(w.len() == h);` | ✓ known |

The exercise puts W1's flag, twice, inside W2's nesting: `good` for `ram_covers` and `bad` for
`reserved_overlaps`, each with its own witness assert, and pushes `good && !bad`. What is left to
you: the exec tests that match the two spec fns, on the range `lo .. hi` and the entry's
`addr .. end`.

## Traps

- **Containment is not overlap.** `ram_covers` needs the whole frame inside the entry
  (`addr <= lo && hi <= end`); `reserved_overlaps` needs one shared byte (`addr < hi && lo < end`).
  Mixing them up makes partial frames usable, or lets a reserved byte slip through.
- **`size > 0` is part of the overlap.** With `size == 0`, `addr < hi && lo < end` still holds for
  an `addr` strictly inside the frame, but the entry has no bytes. Without the exec test the
  witness assert fails.
- **Reserved wins, whatever the order.** Do not stop at the first matching entry: a reserved entry
  later in the map still clears the frame. Scan the whole map with two flags.
- **The witness assert goes before the flag is set,** in the branch that sets it (R3). Without it the
  flag's invariant is "not satisfied at end of loop body", although it is true.
- **Inner loops forget the outer body's `let`s** (R5) and the function's `requires` (R1, R2).
  Restate `lo`, `hi` and the entry bound in the inner invariant, and both `requires` in the outer one.
- **`f` is a `u64`, the spec's frame a `nat`**: write `f as nat` (and `j as int` for an index) inside
  spec calls.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `f * 4096` cannot overflow in the loop | `invariant nframes <= 0x100_0000_0000` | R1 |
| `e.addr + e.size` cannot overflow in the loop | restate the `requires` `forall\|i: int\| #![trigger map[i]] …` in the invariant | R2 |
| an `exists` over a spec fn, at the current index | `assert(P(map@, j as int, f as nat));` before setting the flag | R3 |
| "the flag means: some scanned entry has P" | `invariant good <==> exists\|i: int\| 0 <= i < j && P(map@, i, f as nat)` | R4 |
| a value from before the loop, inside it | `invariant lo == f * 4096, hi == lo + 4096` | R5 |
| "every entry pushed so far is right" | `invariant out.len() == f, forall\|g: int\| 0 <= g < f ==> out[g] == …` | R6 |
| whole frame inside an entry | `addr <= lo && hi <= addr + size` | |
| an entry shares a byte with the frame | `size > 0 && addr < hi && lo < addr + size` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# M147 · Map a page into an existing PT: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `assert`, `spec fn`, `proof fn`, `u64`,
`Vec` and its view `v@`, `&mut` parameters (`old(v)` is the value at entry, `final(v)` at exit),
`Seq::update`, `assert forall|x| P(x) implies Q(x) by { … }`. From M145: the paging model below,
the `bit_vector` bridge from a shift-and-mask to the spec's `/` and `%` (M145 R1), and exact
`u64 as usize` casts for `Vec` reads (M145 R3). From E114: a `bit_vector` assert with `requires`.
**New here:** proving several fields of a freshly built entry in one `bit_vector` assert, an exact
cast for `Vec::set`, the frame fact after a one-word write, a helper lemma whose `requires` carry a
quantified fact, a `bit_vector` assert where the ordinary solver runs out of resources, and an
`IMap` equality proved key by key.

**The paging model** (the frozen text at the top of the spec, the same in every page-table problem
of this topic). It is the x86-64 subset '4KP+2MP': 4 levels of tables of 512 entries, 4 KiB pages,
and 2 MiB pages at L2 only. Excluded: 1 GiB pages, 5-level paging, caching and accessed/dirty bits
(and PAT), protection keys.

| Symbol | Meaning |
|---|---|
| `mem: Seq<u64>` | physical memory as 8-byte words; frame `f` (a 4 KiB physical page) is the 512 words `f*512 .. f*512+511` |
| `ent(mem, f, i)` | entry `i` of the table in frame `f`: `mem[f*512 + i]` |
| `pte_present(e)` (P, bit 0), `pte_rw(e)` (RW, bit 1), `pte_us(e)` (US, bit 2), `pte_ps(e)` (PS, bit 7), `pte_nx(e)` (NX, bit 63) | the entry's present, writable, user-accessible, 2 MiB-page and no-execute bits |
| `pte_frame(e)` | the frame the entry names: its address field, bits 12..51 (mask `0x000F_FFFF_FFFF_F000`), shifted down by 12 |
| `l4i(va)`, `l3i(va)`, `l2i(va)`, `l1i(va)` | the table indices of a virtual address: `(va / 2^39) % 512`, `(va / 2^30) % 512`, `(va / 2^21) % 512`, `(va / 2^12) % 512` (L4 = PML4, L3 = PDPT, L2 = PD, L1 = PT, the page table) |
| `cr3` | the frame of the top (L4) table |
| `Perm { w, u, x }`, `Tr { pa, perm }` | a permission (write, user, execute) and a translation (physical address, permission) |
| `walk(mem, cr3, va)` | the MMU's walk: read L4, L3, L2; stop at L2 when its PS is set (2 MiB page), else read L1 (`pa = frame*4096 + va % 4096`). `None` at the first non-present entry. `perm` is the AND of RW, of US and of !NX over every entry read |
| `lvl: Map<nat, nat>` | ghost: each page-table frame and its level (1..4) |
| `wf(mem, cr3, lvl)` | `mem.len() <= 2^49`; `cr3` is a level-4 table; every table lies inside `mem`; every present entry of a level-`l` table (`l >= 2`) that is not a 2 MiB leaf names a level-`l-1` table; every 2 MiB leaf has address bits 12..20 zero |

**The add-ons** (first defined here; later problems copy the same text):

| Symbol | Meaning |
|---|---|
| `tree(mem, lvl)` | no table has two parents: two present non-leaf entries (in tables of level `>= 2`, not 2 MiB leaves) that name the same frame are the same entry `(f, i)`. So each table is reached by one path only |
| `isolation(mem, lvl)` | no leaf maps a page-table frame: a present L1 entry names a frame outside `lvl`, and a 2 MiB leaf's 512 frames are all outside `lvl`. A process can never write its own page tables |
| `permissive_upper(mem, lvl)` | every non-leaf entry has RW = 1, US = 1, NX = 0, so a page's permission is its leaf's. Linux does this for user-space tables; its kernel-half upper entries have US = 0, which this model does not cover |
| `view(mem, cr3)` | `IMap<nat, Tr>`: each virtual page number `vpn < 2^35` whose first byte `vpn * 4096` translates, mapped to that translation. `IMap::new(dom, val)` builds a map from a domain predicate and a value function |
| `walk_l1(mem, cr3, va)` | (this problem only) the L1 table the walk for `va` reaches: `Some(frame of va's L2 entry)` when the L4, L3 and L2 entries are present and the L2 entry is not a 2 MiB page |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M147` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| function body check: Resource limit (rlimit) exceeded | the solver searched and gave up; usually a fact it needs is missing, or the context is so large that it gets lost | the missing step (the frame fact, the view's assert forall), a `bit_vector` assert for arithmetic (R4), or move the reasoning into a lemma with a small context |
| assertion failed, on the frame fact's `assert forall` | the write's index is not known: the `usize` cast is not exact, or the index is not bridged | `assert(k < mem.len());` before `mem.set` (R2); the index bridge (M145 R1) |
| assertion failed, on the view's `assert forall` | a page's new walk is not the claimed one | for va's page: the entry's fields (R1); for other pages: the frame fact (R3) and the lemma |
| postcondition not satisfied, on `isolation(final(mem)@, lvl)` | the new entry's frame is not known to be `pa / 4096`, or not known to be present | the entry's `bit_vector` assert (R1) |
| requires not satisfied, on a line of a `bit_vector` assert's `requires` | that hypothesis is not known in the context of the assert | establish it first, or put the assert inside the case where it holds |
| bitvector assertion not satisfied / assertion failed on a `by (bit_vector)` assert | false at 64 bits, or it needs a fact the bit-vector solver cannot see | restate the `let`s and hypotheses in its `requires` (R1) |
| Could not automatically infer triggers for this quantifier | the bound variable appears only inside arithmetic (`vpn * 4096`), which cannot be a trigger | mark the term to match by hand: `#[trigger] walk(mem@, cr3 as nat, vpn * 4096)` |
| IntRange error: expected finite-width integer for bit-vector, got Int(Nat) | a `nat` (or a `nat`-typed spec fn such as `l1i`) inside `bit_vector` | write the fact on `u64` values: take `u64` parameters, and spell the index as `(a / 0x1000u64) % 512u64` |

In the trees Verus writes a parameter `mem` as `old(mem)`, `final(mem)` as
`mut_ref_future(old(mem))`, and `mem@` as `mem.view()`.

---

## Part 1 · `map_in_l1`

Statement: write one leaf entry into slot `l1i(va)` of the L1 table `l1` that `va`'s walk already
reaches, and change no other word of `mem` (nor its length). The entry is exactly
`pa | 1 | 4 | (if w { 2 } else { 0 }) | (if x { 0 } else { 2^63 })`: present, user, `RW = w`,
`NX = !x`, address `pa`, and no other bit. The last `ensures` pins all of that:
`final(mem)@ == old(mem)@.update(l1 * 512 + l1i(va), <that word>)`. A stray bit would be a real
bug: Global (bit 8) on a user page keeps its TLB entry across a CR3 switch. Then `view` gains
exactly the page `va / 4096` with `Tr { pa, perm: Perm { w, u: true, x } }`, and `wf`, `tree`,
`isolation` and `permissive_upper` still hold with the same `lvl`. The slot is empty before: replacing a live entry
would also need a TLB flush (H078), so this function only fills holes.

### The new entry

**R1 · a fresh entry built with `|` and if-expressions, plus ONE
`assert(…) by (bit_vector) requires …;`** changes the **context**: afterwards every field of the
entry is a known fact. The bit-vector solver sees only the assert's own `requires`, not the `let`
that built `e`, so the definition of `e` and the facts about its inputs are restated there.
Literals inside the `requires`, including those in an if-expression, carry a `u64` suffix. Spec fns
with `u64` arguments, such as `valid(e)`, may appear in it (they unfold); a spec fn returning `nat`,
such as `frame16`, may not, so its field is written out on `u64`. Placeholders: the toy entry
`e = (f << 8) | 1 | (if w { 2 } else { 0 })`, `f: u64` with `f < 2^16`.

| Experiment | Verifier |
|---|---|
| probe `assert(valid(e)) by (bit_vector);` | ✗ unknown |
| off R1 `assert(valid(e) && writable(e) == w && (e & 0xff_ff00u64) >> 8u64 == f) by (bit_vector) requires e == (f << 8u64) \| 1u64 \| (if w { 2u64 } else { 0u64 }), f < 0x1_0000u64;` | ✗ postcondition `valid(e),` · ✗ postcondition `writable(e) == w,` · ✗ postcondition `frame16(e) == f,` · ✘ `valid(e)` · ✘ `frame16(e) == old(f)` |

In the exercise the entry is `pa | 1 | 4 | (if w { 2 } else { 0 }) | (if x { 0 } else { NX })`, and
one assert gives present, not PS, `RW == w`, US, `NX == !x`, and
`(e & 0x000F_FFFF_FFFF_F000u64) >> 12u64 == pa / 0x1000u64` (its `requires`: the definition of `e`,
`pa < 2^52`, `pa % 4096 == 0`).

### The write

**R2 · `v.set(k as usize, x)`** changes the **context**: afterwards `v@ == old(v)@.update(k, x)`,
every other word unchanged. As for a read (M145 R3), the value of `k as usize` is known only when
`k` is known to fit a `usize`, which may be 32 bits. `assert(k < v.len());` compares with the
`Vec`'s length, a `usize`, and makes the cast exact. A bound on `v@.len()` does not count.
Placeholders: `v: &mut Vec<u64>`, `k: u64` with `requires k < old(v)@.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(k < v.len());` | ✗ postcondition `final(v)@ == old(v)@.update(k as int, x),` |

### The frame fact

**R3 · `assert forall|f, i| <not the written slot> implies #[trigger] slot(new, f, i) == slot(old, f, i) by {}`**
changes the **context**. A quantified fact about the old memory (`tables_ok`'s third clause here;
`wf`, `tree`, `isolation` and `permissive_upper` in the exercise) fires only on its trigger, a term
`slot(old, …)`. After the write, the goals speak about `slot(new, …)`, and nothing creates the
matching `slot(old, …)` term, so the old facts never fire. The frame fact rewrites every
`slot(new, f, i)` other than the written one into `slot(old, f, i)`, and the old facts apply again.
The `by {}` is empty: the `Seq::update` rules prove each instance. Placeholders: memories
`old`, `new` with `new == old.update(t * 16 + j, x)`, a leaf table `t != root`, `j < 16`.

| Experiment | Verifier |
|---|---|
| off R3 `assert forall\|f: nat, i: nat\| i < 16 && (f != t \|\| i != j) implies #[trigger] slot(new, f, i) == slot(old, f, i) by {}` | ✗ postcondition `tables_ok(new, root),` · ✘ `clip(nat, clip(nat, frame16(slot(old(new), old(root), i)) + 1) * 16) <= old(new).len()` |

In the exercise the trigger is `ent(mem@, f, i)` and the excluded slot is `(l1, i1)`. With it, all
four invariants of the new memory verify with no further step: the written slot is in a level-1
table, which `wf`, `tree` and `permissive_upper` do not constrain, and `isolation` gets the new
entry's frame from R1 and the `requires` that `pa`'s frame is not in `lvl`.

### Arithmetic the solver gives up on

**R4 · one `bit_vector` assert where `/` and `%` exhaust the ordinary solver** changes the
**context**. Facts such as "two numbers whose digit fields agree are equal" are true by
mixed-radix uniqueness, but the ordinary solver handles each `/` and `%` by a constant through
case splits, and with several of them it may run out of resources. Whether it does depends on how
many other facts are around: alone, a fact may verify; inside a larger proof, the same fact fails.
The bit-vector solver decides it every time. Its `requires` must restate the hypotheses on `u64`.
Placeholders: `a b: u64` with `same_nibbles(a, b)`: both below `2^32`, all eight nibbles equal.

| Experiment | Verifier |
|---|---|
| probe `assert(a == b) by (bit_vector);` | ✗ unknown |
| off R4 `assert(a == b) by (bit_vector) requires same_nibbles(a, b);` | ✗ out of resource `proof fn r4_same_word(a: u64, b: u64)` |

In the exercise the fields are the four table indices, and the conclusion is "same page":
`a / 0x1000u64 == va / 0x1000u64`, from `a, va < 2^47` and
`(a / 0x80_0000_0000u64) % 512u64 == (va / 0x80_0000_0000u64) % 512u64` and the same for `0x4000_0000`,
`0x20_0000`, `0x1000`. These are the spec's `l4i`..`l1i` written on `u64`: `l4i` takes a `nat`, and a
`nat` cannot appear in `bit_vector`.

### Comparing two maps key by key

**R5 · `assert forall|k| P(k) implies #[trigger] <new at k> == <old at k> by { lemma(…k…); }`**
changes the **context**: it states the pointwise fact for every key, each proved by a lemma call.
An `IMap` equality in an `ensures` then follows by itself: Verus compares the two maps key by key
(extensionality), and the pointwise fact answers each key (the probe shows that `=~=` is then
known). Without the pointwise fact, the solver would have to find the per-key argument alone.
Placeholders: `s t: Seq<u64>` of equal length, every `t[k]` agreeing with `s[k]` nibble by nibble;
`as_map(s)`, the map from each index to its element.

| Experiment | Verifier |
|---|---|
| off R5 `assert forall\|k: nat\| k < s.len() implies #[trigger] t[k as int] == s[k as int] by { r4_same_word(t[k as int], s[k as int]); }` | ✗ out of resource `proof fn r5_as_map(s: Seq<u64>, t: Seq<u64>)` |
| probe `assert(as_map(t) =~= as_map(s));` | ✓ known |

In the exercise the keys are page numbers `vpn < 2^35`, and the pointwise fact is
`walk(mem@, cr3 as nat, vpn * 4096) == (if vpn == key { Some(tr) } else { walk(old(mem)@, cr3 as nat, vpn * 4096) })`.
`vpn` occurs only inside `vpn * 4096`, and arithmetic cannot be a trigger, so Verus says "Could not
automatically infer triggers for this quantifier" until you mark `#[trigger]` on the new walk (the
term the map comparison produces). The lemma is called only for `vpn != key`.

### Worked combination

**W1 · R1 + R2 + R3:** write a new leaf entry into slot `j` of the toy leaf table `t` (not the
root) and keep `tables_ok`. Build the entry and prove its fields (R1), write it with an exact cast
(R2), and state the frame fact (R3) so that `tables_ok` of the old memory reaches the new one.

| Experiment | Verifier |
|---|---|
| off W1 `assert(valid(e) && writable(e) == w && (e & 0xff_ff00u64) >> 8u64 == f) by (bit_vector) requires e == (f << 8u64) \| 1u64 \| (if w { 2u64 } else { 0u64 }), f < 0x1_0000u64;` | ✗ postcondition `valid(slot(final(mem)@, t as nat, j as nat)),` · ✗ postcondition `frame16(slot(final(mem)@, t as nat, j as nat)) == f,` · ✘ `valid(slot((mut_ref_future(old(mem))).view(), old(t), old(j)))` |
| off W1 `assert forall\|g: nat, i: nat\| i < 16 && (g != t \|\| i != j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}` | ✗ postcondition `tables_ok(final(mem)@, root as nat),` · ✘ `tables_ok((mut_ref_future(old(mem))).view(), old(root))` |

The line `assert(t * 16 + j < mem.len());` is not a step: in W1 the solver happens to find the exact
cast without it. In the exercise it does not (see Traps), so keep it there.

W1 is steps 2 to 4 of the exercise. What the exercise adds, and W1 does not show, is the view:
a lemma of your own for the pages that did not change (it needs `tree` and R4) and the
page-by-page comparison (R5), where va's own page is the one new key.

## Traps

- **The `usize` cast of the write.** Write `assert(l1 * 512 + i1 < mem.len());` before
  `mem.set((l1 * 512 + i1) as usize, e)` (R2). Without it the write's position is unknown: the
  frame fact fails with "assertion failed", and `map_in_l1` runs out of resources. With it, the
  `ensures` on `final(mem)@` (one word changed, to exactly `e`) holds by itself when `e` is
  built with the spec's expression, term for term. Outside `bit_vector`, `|` is not known to be
  commutative: `pa | 4 | 1 | …` gives "Resource limit (rlimit) exceeded" on `map_in_l1`. Then
  add `e == pa | 1u64 | 4u64 | …` (the spec's order) to R1's `bit_vector` conclusion. `wf` bounds
  `mem@.len()` by `2^49`, more than a 32-bit `usize` can hold, so the bound alone does not make the
  cast exact.
- **Without the frame fact, the old invariants are silent** (R3). The four invariants and the view
  all depend on it; without it the solver runs out of resources instead of naming a clause.
- **Put the other pages in a lemma.** Inside `map_in_l1` the context is large (four invariants of
  two memories, `walk` unfolded for both). Without the lemma, the solver did prove the other pages
  in one form of the solution, but small, equivalent edits (binding the index with `let k`, writing
  `l1i(va as nat)` for `i1` in the frame fact, or splitting the pointwise statement into "other
  pages" and "va's page") each turned that into "Resource limit (rlimit) exceeded". With the lemma
  all of these verify.
- **The lemma needs its case split.** The same-page `bit_vector` assert is only true in the case
  where `a`'s walk reaches the written slot; asserted unconditionally, its index `requires` are
  "not satisfied". In the other case, the solver sees by itself that `a`'s walk reads only
  unchanged entries. `tree` needs no explicit use: its quantifier fires on the L2, L3 and L4 entries
  of the two walks.
- **`bit_vector` takes no `nat`**: give the lemma `u64` parameters (`va: u64, a: u64`), call it
  with `(vpn * 4096) as u64`, and write the indices on `u64` inside the assert (R4).
- **The view's `assert forall` needs `#[trigger]`** on `walk(mem@, cr3 as nat, vpn * 4096)`.
- **va's own page needs no step.** `permissive_upper` makes the AND over L4, L3 and L2 all-true,
  so the permission is the leaf's, and R1's facts give `pa` and the bits.
- **`pa`'s frame must not be a table** (`!lvl.contains_key(pa / 4096)`): it is what keeps
  `isolation` true. Removing it from the `requires` makes the solution fail.
- **Literals in a `bit_vector` assert carry a suffix** (`0x1ffu64`, `2u64` inside an
  if-expression).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the slot index, as the spec's `l1i(va)` | `assert((va >> 12u64) & 0x1ffu64 == (va / 0x1000u64) % 512u64) by (bit_vector);` | M145 R1 |
| all fields of a new entry | `assert(pte_present(e) && … && (e & MASKu64) >> 12u64 == pa / 0x1000u64) by (bit_vector) requires e == pa \| 1u64 \| …, pa < …u64, pa % 0x1000u64 == 0u64;` | R1 |
| write one word with a `u64` index | `assert(k < mem.len()); mem.set(k as usize, e);` | R2 |
| everything else is unchanged | `assert forall\|f: nat, i: nat\| i < 512 && (f != l1 \|\| i != i1) implies #[trigger] ent(mem@, f, i) == ent(old(mem)@, f, i) by {}` | R3 |
| mixed-radix arithmetic the solver gives up on | `assert(a / 0x1000u64 == va / 0x1000u64) by (bit_vector) requires …;` (on `u64`) | R4 |
| a lemma that sees the frame fact | put the `forall` in its `requires`; the caller's R3 assert proves it | R3 R5 |
| an `IMap` equality | `assert forall\|vpn: nat\| vpn < N implies #[trigger] F(new, vpn * K) == … by { lemma(…); }`; the `==` then follows | R5 |
| a trigger when the variable is under arithmetic | `#[trigger]` on the function call that contains it | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

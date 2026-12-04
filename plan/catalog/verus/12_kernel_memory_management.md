# Verus 12 · Kernel memory management

Catalog section for `verus/medium|hard/12_kernel_memory_management/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E113, E114, E115, M145; the learner solved M145 with 5 runs and no hints)

- **The frozen paging model is M145's spec region, not map_page_in_l1's.** Copy everything from `// ---- Paging model 'x86-64 4KP+2MP' ...` down to the end of `wf` verbatim into every page-table problem. That covers:
  - the decoders `pte_present/pte_rw/pte_us/pte_ps/pte_nx(e: u64) -> bool`, written as `e & 0x..u64 != 0`;
  - `pte_frame(e) -> nat`, defined as `((e & 0x000F_FFFF_FFFF_F000u64) >> 12u64) as nat`;
  - the indices `l4i..l1i(va: nat) -> nat`, the accessor `ent(mem: Seq<u64>, f: nat, i: nat)`, and the structs `pub struct Perm { pub w, pub u, pub x }` and `pub struct Tr { pub pa: nat, pub perm: Perm }`;
  - `pte_perm`, `and_perm`, `walk(mem, cr3: nat, va: nat) -> Option<Tr>` and `wf(mem, cr3: nat, lvl: Map<nat, nat>)`.
  - `wf` contains `mem.len() <= 0x2_0000_0000_0000` and the 2 MiB clause `ent & 0x1F_F000u64 == 0`. It does NOT say that non-present entries are 0 or that stray bits are 0.
  - Never edit this text. Add new facts as separate, named predicates after `wf`: `tree`, `isolation`, `permissive_upper`, `view`, and, when needed, an `entries_clean`-style predicate for "non-present == 0, no stray bits". The first problem that defines one of these fixes its text (catalog names, `IMap::new` keyed by vpn < 2^35), and every later problem copies it.
- **E113 and E114 are standalone warm-ups and do not use the frozen text.** E113's `l4i(va: u64)` uses `va as nat`. E114 uses `(e >> k) & 1 == 1` decoders and `pte_addr -> u64`. Mediums and hards must not copy these forms.
- **Exec signature shape:**
  - Take `mem: &Vec<u64>` or `&mut Vec<u64>`, `cr3: u64`, `va: u64` and `Ghost(lvl): Ghost<Map<nat, nat>>`. Exec code never mentions `lvl`.
  - Write requires as `wf(mem@, cr3 as nat, lvl)` and `va < 0x8000_0000_0000`.
  - Return results as tuples, such as `(u64, bool, bool, bool)`, tied to `Tr` with `ensures match r { Some(t) => walk(..) == Some(Tr{..}), None => walk(..) is None }`.
  - Spec fns are private `spec fn` in problem files and `pub open spec fn` in guides.
- **Allocator shape (E115):**
  - A private struct with exec fields, a `Ghost<Set<nat>>` field (`used` or `free`) and `spec fn wf(&self)`. Never `#[verifier::type_invariant]`.
  - Methods take `requires old(self).wf()` and give `ensures final(self).wf()`, plus `match r { Some(f) => fresh && exact ghost change, None => exhaustion && *final(self) == *old(self) }`.
  - The None arm must rule out an always-None stub.
  - Update ghost state with `proof { self.used@ = self.used@.insert(f as nat); }`.
- **Concurrency, crash and leakage:** this topic has no channel, crash or leakage model. The only multi-CPU content is H078's spec-level TLB state machine, and its step relation is frozen in the spec.
- **File layout:**
  - Header line: `// ID | Title | time | constructs`. Then GOAL, optional `BANNED:` (E113 bans `/ % checked_div checked_rem` and the `_euclid` forms), then the GUIDE block.
  - The only import is `use vstd::prelude::*;` (add `vstd::imap::IMap` etc. only when used), and everything sits inside `verus! { }`.
  - The SKELETON block goes directly above `// BEGIN SPEC` for free fns. For methods it goes inside the `impl`, above the method's `// BEGIN SPEC`.
  - Hints H1–H3 go after the closing `} // verus!`. Solutions carry `// WHY:` comments.
- **SKELETON phrasing:**
  - Numbered steps in plain words, with the entry tags (`R1`, `R3 W1`) right-aligned on each step line.
  - The block ends with `Checkpoints. Without <step>: "<exact Verus message>" on `<exact source text>`; ...`, quoting the error kinds verbatim: "possible arithmetic underflow/overflow", "postcondition not satisfied", "precondition not satisfied", "assertion failed", "bitvector assertion not satisfied".
  - Every listed checkpoint must actually be measured by the writer. The learner confirmed three; the lower-level-bridge and offset-bridge checkpoints have not been tested by a learner.
  - Say when an order is free. Example: computing the frame before the PS test and reusing it for the 2 MiB leaf is fine.
- **Guide placeholder objects** (never the exercise's x86 objects):
  - Page-table guides use M145's toy two-level table: 16-entry tables, 16-bit addresses, one permission bit, names `valid`, `writable`, `frame16` (bits 8..23), `slot(mem, f, i) = mem[f*16+i]`, `look`, `tables_ok`.
  - Bit-encoding guides use 16/32-bit words: `join`/`join3` (an i386 2-level split), or a made-up 32-bit descriptor with `on(d, k)` and `fld(d)`.
  - Allocator guides use counters and pools (`Meter{count, limit, marks}`, `Stock{left}`, `Pool{low, free}` with `ok()`), never frames.
- **Measured facts:**
  1. `>>` and `&` mean nothing outside `by (bit_vector)`. Each table index needs its own bridge, written on u64, e.g. `assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);`. The nat-typed `l4i` cannot appear inside bit_vector; the u64-arg spec fns of E113 can, and the solver unfolds them.
  2. The bit-vector solver sees only the assert's own `requires`, not the `let`s or the fn's requires (E113, E114).
  3. Literals inside an if-expression in a bit_vector `requires` need a suffix (`2u64`). Otherwise Verus reports "type annotations needed".
  4. Exact `u64 as usize` casts: one `assert(k < mem.len());` before the first read is enough for every later read. `wf`'s `mem@.len()` bound alone is not, because usize may be 32-bit. `global size_of usize` is rejected under --no-cheating.
  5. Table frames need no bound assert: the `ent`-triggered quantifiers in `wf` fire when `walk` unfolds. Leaf frames do need `assert(((e & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);`, plus an offset bridge (`0x1f_ffff` or `0xfff`).
  6. Permissions are ANDed over every level read, with `x = x && e & NX == 0` (NX has inverted polarity).
  7. E115 needs no assert: freshness and `wf` follow from `wf` at entry.
- **Avoid (learner feedback):**
  - M145's W1 was almost a template, so the exercise was "nearly mechanical". Later mediums should not give a W entry with the same shape as the exercise. Leave at least one real combination step (a new branch, a frame argument, a refinement step) for the learner to assemble.
  - Keep the R3 usize-cast subtlety in Traps for every page-table problem that reads `mem`.
  - Do not reintroduce the inconsistency between E113's "literals need no suffix" and M145's "use u64 suffixes in bit_vector". Write the suffix on every literal in a bit_vector assert.


**Scope:** Verus 12 teaches verified kernel memory management on a frozen x86-64 subset. Part one is address translation: VA index extraction, PTE encoding, a 4-level page-table walk over flat physical memory, and map/unmap/split/collapse proved against an abstract IMap view in the NrOS style. It also covers W^X, page-table isolation, kernel-half sharing, and TLB shootdown as a spec-level state machine. Part two is physical and virtual allocators: bump, bitmap, buddy, slab, refcounts/COW, VMA gap search and the boot memory map. Boundaries: generic bit and bitmap encodings go to topic 10. User-pointer validation, IOMMU, ELF loading and hypervisor isolation go to 21. Cache/DRAM modelling goes to 17. PPtr/PCell heaps go to 06/07. Real concurrency (atomics, locks) goes to 08, so here the only multi-CPU content is the spec-level TLB machine.

**Libraries and features:** vstd::prelude (Seq, Set, Map, Vec specs, Ghost); vstd::imap::IMap (abstract VA->translation view; `use vstd::imap::IMap;`); vstd::set_lib::set_int_range; vstd::bits::{lemma_u64_shl_is_mul, lemma_u64_pow2_no_overflow, lemma_u64_low_bits_mask_is_mod, low_bits_mask}; vstd::arithmetic::power2::{pow2, lemma2_to64, lemma_pow2_strictly_increases}; by (bit_vector) with `requires`; by (nonlinear_arith); u64::trailing_zeros and u16::trailing_zeros (real specs: bit r set, minimality, r < width); Vec::remove; std::mem::swap. Not used: tokenized state machines, PPtr/PCell, atomics, #[verifier::type_invariant] (wf() is simpler; see features).

**Modeling rules** (every problem in this topic states these):

- Paging subset 'x86-64 4KP+2MP': 4-level paging (PML4=L4, PDPT=L3, PD=L2, PT=L1), 512-entry tables of u64 entries, 4 KiB pages, and 2 MiB pages via PS at L2 only. Excluded: 1 GiB pages (the walk ignores PS at L4/L3 and well-formed tables have it 0), LA57 5-level paging (milestone only), PAT/PCD/PWT/G/A/D, protection keys, SMEP/SMAP, CR0.WP=0. Entry bits used: P=bit0, RW=bit1, US=bit2, PS=bit7 (L2 only), NX=bit63, address field = bits 12..51 (mask 0x000F_FFFF_FFFF_F000). Every other bit is 0 in a well-formed table. A 2 MiB entry has address bits 12..20 zero. A non-present entry in a well-formed table is the word 0.
- Physical memory is one flat Seq<u64>/Vec<u64> of 8-byte words. Frame f holds table words f*512 .. f*512+511 (spec fn ent(mem, f, i) = mem[f*512+i]). Frame number = physical address >> 12, and frames are < 2^40. Each problem bounds mem.len() in requires or wf. No `global size_of usize` (rejected under --no-cheating). Exec indices are u64 values bounded by mem.len() and then cast to usize.
- Virtual addresses are u64. The spec defines indices arithmetically: l4i(va) = (va / 2^39) % 512, l3i = (va / 2^30) % 512, l2i = (va / 2^21) % 512, l1i = (va / 2^12) % 512, offset = va % 4096. Exec code uses shifts and masks, and the learner bridges the two with by (bit_vector). User problems take the lower canonical half va < 2^47. Only kernel_half_sharing uses the upper half 0xFFFF_8000_0000_0000 <= va < 2^64.
- The walk semantics are frozen: walk(mem, cr3, va) -> Option<Tr{pa, perm}> reads L4..L1, stopping at a present PS=1 L2 entry, where pa = frame*4096 + va % 2^21. It returns None on any non-present entry. The effective permission is the AND of RW, the AND of US, and the AND of !NX over every level visited (SDM 4.6 subset).
- Structural well-formedness wf(mem, cr3, lvl) uses a ghost level map lvl: Map<nat,nat> (frame -> table level 1..4). cr3 has level 4. Every level-l frame lies inside mem. Every present non-leaf entry of a level-l table points to a frame of level l-1. Optional frozen add-ons, named identically wherever used: tree(mem, lvl), where every table frame has at most one parent entry and cr3 has none; isolation(mem, lvl), where no leaf maps a page-table frame (for a 4K leaf, frame(e) not in lvl.dom(); for a 2 MiB leaf, none of frame(e)..frame(e)+511 is in lvl.dom()); permissive_upper(mem, lvl), the Linux convention that non-leaf entries have RW=1, US=1, NX=0.
- The abstract view is view(mem, cr3) = IMap<nat, Tr> keyed by virtual page number vpn = va/4096 with vpn < 2^35 (lower half only), built with IMap::new from walk(mem, cr3, vpn*4096). Refinement claims are stated as view' == view.insert(..) / .remove(..) / == view. Pointwise forms (forall va, walk' == ...) are used when the problem is local to one table.
- Single core, no interrupts, no concurrency. The one exception is the TLB problem, where the TLBs of exactly 3 CPUs are a spec-level state machine. A TLB caches only present translations; invlpg drops one entry and a flush drops all. Steps form a frozen spec relation, and N CPUs is a milestone.
- Allocators number frames 0..NFRAMES and expose a ghost Set/Map of allocated (or free) frames or blocks. Success ensures freshness (not allocated before) and the exact ghost state change. Failure ensures exhaustion or a violated frozen condition, so a solution that always fails cannot pass. A double free is either a precondition violation or a detected Err, as each problem says. Any frame on a free list is never the target of a leaf entry and never in lvl.dom().
- Fixed small instances first: 512-entry radix, 4 levels, buddy pool of 16 frames (MAX_ORDER 4), slab page of 4096 bytes, 3 CPUs, 2 address spaces of 8 pages. General versions are milestones.
- Safety properties only (invariants, refinement, 'never'). No liveness. Integers only. Time appears only as integer generation counters.
- Structs with Vec fields use an explicit wf() spec fn in requires/ensures, not #[verifier::type_invariant]. Direct &mut method calls on a field of a type-invariant struct are rejected at this pin, and the workarounds (std::mem::swap or clone-and-assign) are noise for this topic.
- Every page-table problem copies the same frozen model text (names, bit masks, walk, wf, tree, isolation, permissive_upper, view) into its spec region, so a learner sees one model across the topic. The pilot problem map_page_in_l1 fixes the exact text.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E113 | Split a virtual address | easy | 2-3 min |  |
| E114 | Build a page-table entry | easy | 2-3 min |  |
| E115 | Bump frame allocator | easy | 1-3 min |  |
| M145 | Translate a virtual address | medium | 15-20 min |  |
| M146 | Write-protect 512 GiB with one bit | medium | 8-12 min |  |
| M147 | Map a page into an existing PT | medium | 15-20 min |  |
| M148 | Split a 2 MiB page | medium | 15-20 min |  |
| M149 | W^X hardening pass | medium | 8-12 min |  |
| M150 | Share the kernel half | medium | 15-20 min |  |
| M151 | Find an unmapped area | medium | 15-20 min |  |
| M152 | Usable frames from the E820 map | medium | 15-20 min |  |
| M153 | Bitmap frame allocator | medium | 15-20 min |  |
| M154 | Buddy and parent of a block | medium | 10-15 min |  |
| M155 | Slab on one page | medium | 15-20 min |  |
| M156 | Frame reference counts | medium | 15-20 min |  |
| H078 | TLB shootdown and deferred free | hard | 30-60 min |  |
| H079 | Map a page, allocating tables | hard | 1-2 h |  |
| H080 | Unmap and reclaim empty tables | hard | 1-2 h |  |
| H081 | Collapse 512 pages into 2 MiB | hard | 1-2 h |  |
| H082 | Buddy allocator | hard | 1.5-2 h |  |
| H083 | Slab cache with double-free detection | hard | 45-90 min |  |
| H084 | Copy-on-write fork | hard | 1.5-2 h |  |

#### E113 · Split a virtual address

`va_split_indices` · easy · 2-3 min

- **Spec:** fn split_va(va: u64) -> (r: (u64, u64, u64, u64, u64)) requires va < 2^48. It ensures r.0, r.1, r.2, r.3 < 512, r.4 < 4096, and va as int == r.0*2^39 + r.1*2^30 + r.2*2^21 + r.3*2^12 + r.4. By mixed-radix uniqueness these are exactly the PML4/PDPT/PD/PT indices and the page offset.
- **Constructs:** by (bit_vector) on shifts/masks; u64 literals in bit_vector
- **Notes:** An empty proof hits the rlimit (p1), so the recombination needs one bit_vector assert with `requires va < 0x1_0000_0000_0000u64`. The lesson is shift/mask <-> division by powers of two. Trap: literals inside bit_vector need the u64 suffix.

#### E114 · Build a page-table entry

`build_pte` · easy · 2-3 min

- **Spec:** fn make_pte(addr: u64, w: bool, u: bool, x: bool) -> (e: u64) requires addr & 0xfff == 0 and addr < 2^52. It ensures pte_addr(e) == addr, pte_present(e), pte_rw(e) == w, pte_us(e) == u, pte_nx(e) == !x and !pte_ps(e), and no bit outside {P, RW, US, NX, address} is set. It uses the topic's frozen bit decoders (P=0, RW=1, US=2, PS=7, NX=63, address mask 0x000F_FFFF_FFFF_F000).
- **Constructs:** by (bit_vector) requires ... (bit_vector forgets the context)
- **Notes:** The one lesson: a plain `by (bit_vector)` fails because the facts about addr and the let-bound flag words are not visible, so they are restated in `requires` (p2/p10). The 'no other bit' clause rules out stray bits and matches the subset's well-formedness. Build the flag words with if-expressions first.

#### E115 · Bump frame allocator

`bump_frame_allocator` · easy · 1-3 min

- **Spec:** struct Bump { next: u64, end: u64, used: Ghost<Set<nat>> } with frozen wf: next <= end and used.contains(f) <==> f < next. fn alloc(&mut self) -> Option<u64> requires old(self).wf() and ensures final(self).wf(). Some(f) ==> f < end, f was not in old used, and new used == old used.insert(f). None ==> old next == end and self is unchanged.
- **Constructs:** Ghost<Set<nat>> field, ghost update in proof { } inside a &mut self method
- **Notes:** The stub `None` fails the None clause. Introduces the allocator spec pattern that every later allocator reuses: freshness, the exact ghost change, and exhaustion on failure. Uses wf(), not type_invariant.

#### M145 · Translate a virtual address

`translate_walk` · medium · 15-20 min

- **Spec:** fn translate(mem: &Vec<u64>, cr3: u64, va: u64, Ghost(lvl): Ghost<Map<nat,nat>>) -> (r: Option<(u64, bool, bool, bool)>) requires wf(mem@, cr3, lvl) and va < 2^47. It ensures r is Some iff walk(mem@, cr3, va) is Some, and then r == (pa, w, u, x) of that walk, including the 2 MiB branch (pa = frame*4096 + va % 2^21).
- **Constructs:** bit_vector index bridge, u64->usize indexing bounded by wf, Option, effective-permission AND across levels
- **Notes:** The exec code must use shifts and masks, while the spec uses arithmetic indices. Traps: the bound on index frame*512+i comes from wf ((f+1)*512 <= mem.len()) together with frame < 2^40; forgetting the PS=1 L2 branch; taking permissions from the leaf instead of ANDing over all visited levels. `global size_of usize` is rejected under --no-cheating.

#### M146 · Write-protect 512 GiB with one bit

`write_protect_l4_region` · medium · 8-12 min

- **Spec:** fn write_protect_l4(mem: &mut Vec<u64>, cr3: u64, i: u64, Ghost(lvl): Ghost<Map<nat,nat>>) requires wf(mem, cr3, lvl) and i < 512. It clears RW in L4 entry i and writes nothing else (final mem@ == old mem@.update(cr3*512+i, _)). It ensures wf(final(mem), cr3, lvl) and, for every va < 2^47: walk'(va) == ro(walk(va)) if l4i(va) == i, and walk'(va) == walk(va) otherwise. ro keeps pa, US and X and sets w = false.
- **Constructs:** bit clear e & !2, field preservation by bit_vector, x86 AND semantics of RW across levels, frame reasoning for a non-leaf write
- **Notes:** p17: an empty proof fails; one bit_vector fact (P, frame, PS, US and NX unchanged, RW cleared) plus the automatic frame lemma closes it. The reason the write cannot affect other levels is that levels in lvl are unique, so cr3 is never a lower table. Teaches that a parent entry restricts every descendant, which is why kernels can make whole regions read-only cheaply. It sits at the low end of medium; the guide should not reveal the bit fact before H2.

#### M147 · Map a page into an existing PT

`map_page_in_l1` · medium · 15-20 min

- **Spec:** fn map_in_l1(mem: &mut Vec<u64>, cr3: u64, l1: u64, va: u64, pa: u64, w: bool, x: bool, Ghost(lvl)) requires wf, tree, isolation and permissive_upper; walk_l1(mem@, cr3, va) == Some(l1); the L1 slot l1i(va) of l1 is 0 (not present); va and pa 4K-aligned, va < 2^47, pa < 2^52; pa/4096 not in lvl.dom(). It ensures view(final mem) == view(old mem).insert(va/4096, Tr{pa, Perm{w, u: true, x}}), and that wf, tree, isolation and permissive_upper still hold with the same lvl.
- **Constructs:** make_pte, one-word Vec::set, same-page lemma by bit_vector, IMap =~= with assert forall + #[trigger]
- **Notes:** Probed (p9/p16, reran at rlimit 10). The frame lemma is automatic. The learner needs the tree uniqueness case split, then same_page (bit_vector on u64 casts), then IMap extensionality with a manual trigger. Also teaches 'page-table pages are never mapped' (the isolation clause) as a preserved invariant: the pa/4096 not in lvl premise is what keeps it. Build this problem first: it is the pilot that fixes the shared model text.

#### M148 · Split a 2 MiB page

`split_huge_page` · medium · 15-20 min

- **Spec:** fn split_huge(h: u64) -> (t: Vec<u64>) requires pte_present(h), pte_ps(h), address bits 12..20 of h zero, and only subset bits set. It ensures t.len() == 512 and, for all i < 512: pte_present(t[i]), !pte_ps(t[i]), frame(t[i]) == frame(h) + i, perm(t[i]) == perm(h), and t[i] has only subset bits. Plus proof fn split_equiv(h, t, va) ensuring frame(t[l1i(va)])*4096 + va % 4096 == frame(h)*4096 + va % 2^21, i.e. the local translation is preserved.
- **Constructs:** push loop with a per-entry table invariant, bit_vector on (h & !0x80) | (i << 12) under the 2 MiB alignment requires, offset split arithmetic
- **Notes:** Models Linux split_huge_pmd (building the new PT). Trap: without the alignment premise, OR-ing i<<12 corrupts the address. The x86 PAT bit 12 is outside the subset, which is why bits 12..20 are zero. The offset-split arithmetic is automatic (p14); the work is the bit lemma and the loop invariant. Whole-view preservation is the job of the collapse hard problem, not this one.

#### M149 · W^X hardening pass

`wx_hardening_pass` · medium · 8-12 min

- **Spec:** fn enforce_wx(t: &mut Vec<u64>) requires old(t).len() == 512. It ensures, for every i, that if final t[i] is present then !(pte_rw && !pte_nx), i.e. never writable and executable. An entry that was not present, or already W^X-safe, is unchanged. Otherwise final t[i] == old t[i] | NX (the frozen policy is to remove exec, not write). Plus proof fn wx_view: wf(mem, cr3, lvl) and every present leaf entry (L1 entries, PS=1 L2 entries) of every table in lvl W^X-safe ==> for every va, walk(va) is Some ==> !(perm.w && perm.x).
- **Constructs:** for loop with Vec::set, old(t) in invariants with #[trigger], per-entry bit_vector, case split; effective-permission reasoning
- **Notes:** Models CONFIG_DEBUG_WX / the W^X policy. The 'unchanged unless violating' clause rules out zeroing the table. Bit facts about e | (1<<63) are not automatic. wx_view verifies with an empty body (reviewer probe r3); it is in the spec so the learner sees why leaf-level W^X is enough under AND semantics, and the guide says it is free. Trap: the auto-trigger on old(t)@[j] vs t@[j] in the invariant.

#### M150 · Share the kernel half

`kernel_half_sharing` · medium · 15-20 min

- **Spec:** fn new_address_space(mem: &mut Vec<u64>, kpml4: u64, n: u64, Ghost(lvl)) requires wf(mem, kpml4, lvl), n not in lvl.dom(), (n+1)*512 <= mem.len(). It writes the 512 words of frame n and nothing else: entries 0..255 become 0, entries 256..511 become copies of kpml4's. It ensures wf(final mem, n, lvl.insert(n, 4)) and wf(final mem, kpml4, lvl.insert(n, 4)). For every upper-half va (0xFFFF_8000_0000_0000 <= va < 2^64), walk(mem', n, va) == walk(mem, kpml4, va). For every va < 2^47, walk(mem', n, va) is None. walk(mem', kpml4, va) == walk(mem, kpml4, va) for all va.
- **Constructs:** 512-iteration loop with a two-range invariant, writes into a fresh frame are invisible to existing walks, upper half <-> l4i >= 256 (bit_vector or div), Ghost lvl
- **Notes:** Models pgd_alloc cloning the kernel PGD entries. It deliberately does NOT use tree, because kernel L3 tables get two parents, which is real x86 sharing. Trap: proving the old space is unchanged needs n not in lvl.dom(), so the writes never hit a reachable table. Disjointness of f*512+i ranges is linear (constant multiplier), so it is automatic.

#### M151 · Find an unmapped area

`find_unmapped_area` · medium · 15-20 min

- **Spec:** VMAs are Vec<(u64,u64)> of half-open page intervals [s,e) with s < e, sorted and disjoint (e_k <= s_{k+1}), and hi <= 2^40. fn find_gap(vmas, lo, hi, n) -> Option<u64> requires n > 0 and lo <= hi. Some(a) ==> lo <= a, a + n <= hi, [a, a+n) overlaps no VMA, and a is the lowest such start (every b in [lo, a) is invalid). None ==> no valid start exists in [lo, hi - n].
- **Constructs:** sorted-interval invariant, 'no valid start below cur' invariant, interval overlap reasoning, overflow-safe a + n
- **Notes:** Models get_unmapped_area / first-fit mmap. VMAs may lie partly or wholly outside [lo, hi); the loop must skip them. Key invariant (the H3 hint): every valid start is >= cur, where cur = max(lo, end of the previous VMA). The lowest-start clause rules out 'return hi - n'. Trap: overflow in a + n (bounded by hi <= 2^40).

#### M152 · Usable frames from the E820 map

`boot_memory_map_frames` · medium · 15-20 min

- **Spec:** Regions are Vec<(u64 base, u64 len, u32 kind)>. kind == 1 means usable, anything else reserved (a named E820 subset). Regions may overlap and be unsorted, with base + len <= 2^52. fn usable_frames(regions, nframes) -> (out: Vec<bool>) requires nframes <= 2^40. It ensures out.len() == nframes and out[f] <==> (some usable region contains [f*4096, f*4096+4096)) && (no reserved region intersects that range).
- **Constructs:** nested loops with exists/forall invariants, interval containment vs intersection, multiplication-by-4096 overflow bound, ghost witness
- **Notes:** Models e820__memblock_setup / memblock. The <==> makes the spec exact (rules out all-false). Frozen choice: partial frames at region edges are not usable (round inward). Trap: reserved wins over usable on overlap; express this as forall over reserved regions, not first-match.

#### M153 · Bitmap frame allocator

`bitmap_frame_allocator` · medium · 15-20 min

- **Spec:** struct Bitmap { words: Vec<u64> } with nframes = 64*words.len() and allocated(f) = bit(words[f/64], f%64). fn alloc(&mut self) -> Option<u64>: Some(f) ==> f < nframes, !old.allocated(f), new.allocated(f), and every g != f is unchanged. None ==> every frame is allocated and self is unchanged. fn free(&mut self, f: u64) -> Result<(), ()> requires f < nframes: Err iff !old.allocated(f) (double free detected, self unchanged); otherwise only f is cleared.
- **Constructs:** word-scan loop with an 'earlier words full' invariant, (!w).trailing_zeros(), set/clear-bit bit_vector lemmas with a variable shift, the all-ones lemma via forall in a bit_vector requires
- **Notes:** u64::trailing_zeros has a real spec (reviewer r7). Trap: the nonzero fact !w != 0 must be proved by bit_vector before calling trailing_zeros. Bit facts stated through a spec fn must be restated in raw (w >> j) & 1 form for bit_vector (p11). Differs from topic 10's bitmap problem: here the point is the allocator contract (freshness, exhaustion, double-free detection), not the encoding.

#### M154 · Buddy and parent of a block

`buddy_block_arithmetic` · medium · 10-15 min

- **Spec:** A block is (b, k) with k <= 10 (MAX_ORDER) and b < 2^32, and aligned(b, k) is b % pow2(k) == 0. fn buddy_of(b, k) -> u64 returns b ^ (1 << k) and fn parent_of(b, k) -> u64 returns b & !(1 << k), both requiring aligned(b, k). They ensure: the buddy is aligned at k and differs from b; [b, b+2^k) and [buddy, buddy+2^k) are disjoint; buddy_of(buddy, k) == b; the parent is aligned at k+1 and is min(b, buddy); every frame in [parent, parent+2^(k+1)) lies in exactly one of the two halves.
- **Constructs:** vstd::bits::lemma_u64_shl_is_mul + lemma_u64_pow2_no_overflow (shift <-> pow2), lemma_u64_low_bits_mask_is_mod (mask <-> mod), bit_vector with variable shifts and sub()/add()
- **Notes:** The spec is in arithmetic (pow2, %) and the exec code in bits; the learner links them with the vstd lemmas, which need lemma_u64_pow2_no_overflow first (p3). Trap: `(1u64 << k) - 1` is int in spec; write sub(1u64 << k, 1u64). These lemmas are reused by the buddy_allocator hard problem.

#### M155 · Slab on one page

`single_page_slab` · medium · 15-20 min

- **Spec:** struct Slab { free: Vec<u16>, size: u64, used: Ghost<Set<nat>> } on one 4096-byte page with 16 <= size <= 4096 and nslots = 4096 / size. Frozen wf: free has no duplicates, every free slot < nslots, and used == { s*size : s < nslots, s not in free }. fn new(size) -> Slab ensures wf and used is empty. fn alloc(&mut self) -> Option<u64>: Some(off) ==> off % size == 0, off + size <= 4096, off was not in used, [off, off+size) is disjoint from [o, o+size) for every old used o, and used' == used.insert(off). None ==> for every s < nslots, used contains s*size. fn free(&mut self, off: u64) requires used.contains(off) and ensures used' == used.remove(off). wf is preserved.
- **Constructs:** wf with Seq::no_duplicates + ghost Set, push loop in new, Vec pop/push with ghost updates, by (nonlinear_arith) for slot*size bounds and range disjointness
- **Notes:** size need not be a power of two (e.g. 96), so the offset reasoning is genuinely nonlinear: s != s' ==> |s*size - s'*size| >= size, and off/size recovers the slot in free. The None clause is a forall over slots, not a Set cardinality, to avoid len() reasoning. Double free is excluded by precondition here; slab_cache_bitmap detects it.

#### M156 · Frame reference counts

`frame_refcounts` · medium · 15-20 min

- **Spec:** struct RefTable { cnt: Vec<u32>, maps: Ghost<Seq<nat>> } over N = cnt.len() frames, where maps lists the frame of every live mapping. wf: every element of maps is < N, and for all f < N, cnt[f] == count(maps, f) (a recursive count spec on Seq). fn get(&mut self, f: u64) -> Result<(),()> requires wf, f < N, cnt[f] > 0 (get_page on a live page): Err iff cnt[f] == u32::MAX (self unchanged), else maps' == maps.push(f). fn put(&mut self, f: u64, Ghost(i): Ghost<int>) requires wf, 0 <= i < maps.len(), maps[i] == f: maps' == maps.remove(i), and it returns true iff !maps'.contains(f) (the last reference is gone, so the frame may be freed; no leak, no early free). wf is preserved.
- **Constructs:** recursive count spec on Seq, inductive helper lemmas for count over push and remove and count == 0 <==> !contains, overflow check, Vec::set
- **Notes:** 'No double free' is structural: put needs an existing mapping index, so cnt[f] > 0 and the decrement cannot underflow. The count-over-remove and count-zero-iff-absent lemmas need induction and are not automatic. Returning cnt'[f] == 0 alone would be tautological, which is why the result is tied to !maps'.contains(f). This is the core of cow_fork_refcounts.

#### H078 · TLB shootdown and deferred free

`tlb_shootdown_deferred_free` · hard · 30-60 min

- **Spec:** Spec-level state S { pt: Map<nat,nat> (vpn -> pfn), tlb: Seq<Map<nat,nat>> of length 3, gen: nat, done: Seq<nat> (per-CPU flushed generation, length 3), pending: Map<nat,nat> (pfn -> generation tag), free: Set<nat> }. Frozen init: pt, tlb[c] and pending are empty, gen == 0, done == [0,0,0], and free is arbitrary. The frozen next relation has six steps. fill(c, v) with v in pt sets tlb[c][v] = pt[v]. invlpg(c, v) removes v from tlb[c]. unmap(v) with v in pt removes v from pt, sets pending[pt[v]] = gen+1 and increments gen. flush(c) empties tlb[c] and sets done[c] = gen. release(p), allowed when p is pending and pending[p] <= done[c] for all c < 3, removes p from pending and adds it to free. map(v, p) with p in free and v not in pt sets pt[v] = p and removes p from free. Safety: no pt entry and no tlb[c] entry maps a frame in free. The learner writes inv(s) (body hole) and proves init ==> inv, inv && next ==> inv', inv ==> safe.
- **Constructs:** learner-found inductive invariant, Seq of Maps, per-CPU quantifiers with triggers, generation counters, Map/Set reasoning
- **Milestones:**
  1. proof fn pt_clean_preserved: if pt frames are neither free nor pending, pt is injective, and pending frames are not free, then every step keeps these three facts (pt injectivity is needed by unmap).
  2. proof fn tlb_stale_ok_preserved: if every tlb[c] entry (v, p) has pt[v] == p, or p pending with pending[p] > done[c], and done[c] <= gen for all c, then every step keeps this.
  3. proof fn release_safe: under the invariant, if pending[p] <= done[c] for all c, then no tlb[c] and no pt entry maps p.
  4. Optional: generalize from 3 CPUs to N = tlb.len() == done.len().
- **Notes:** Models Linux mmu_gather + tlb_gen. Reviewer probe r4: with the right 6-clause invariant, all three obligations verify with EMPTY bodies, so the whole difficulty is finding the invariant. Hence 30-60 min, not 45-90. Solution path: start from safe, see unmap/release fail, add the pending/done clause, then done <= gen and pt injectivity. inv = true fails inv ==> safe, and inv = false fails init, so no trivial inv passes. Safety only; the generation counter is an integer. The single-CPU Map TLB is trivial (p13), which is why no TLB medium exists.

#### H079 · Map a page, allocating tables

`map_with_table_allocation` · hard · 1-2 h

- **Spec:** struct PageTable { mem: Vec<u64>, cr3: u64, free: Vec<u64>, lvl: Ghost<Map<nat,nat>> } with frozen wf: the model's wf + tree + isolation + permissive_upper; free frames are zeroed, distinct, inside mem, disjoint from lvl.dom(), and never the target of a leaf entry (including 2 MiB ranges). fn map_4k(&mut self, va: u64, pa: u64, w: bool, x: bool) -> Result<(), MapErr> requires wf, va < 2^47, va and pa 4K-aligned, pa < 2^52, and pa/4096 not in lvl.dom() and not in free. Ok ==> view' == view.insert(va/4096, Tr{pa, Perm{w, u: true, x}}) and view did not contain va/4096. Err(AlreadyMapped) ==> view contains va/4096 (also via a 2 MiB page) and self is unchanged. Err(OutOfFrames) ==> view' == view. wf is always preserved.
- **Constructs:** exec walk with table allocation from a free list, Ghost lvl updates (lvl.insert(n, l)), IMap refinement, zeroed-table lemma, tree/isolation preservation
- **Milestones:**
  1. Installing a zeroed fresh frame n (not in lvl, not leaf-mapped) under a 0 level-l slot, with lvl.insert(n, l-1), preserves wf, tree and isolation and leaves view unchanged.
  2. Frame lemma at any level: writing slot (t, i) of a level-l table changes walk(va) only for va whose path reads (t, i).
  3. same_page: equal l4i..l1i for va, vb < 2^48 imply va/4096 == vb/4096 (bit_vector).
  4. Leaf write: view' == view.insert(page, tr) (the map_page_in_l1 statement).
  5. Optional, general radix/levels: define walk_l(mem, f, l, va) recursively for L levels of 2^b entries (L = 5 is LA57) and prove milestones 1-2 once for all levels.
- **Notes:** Solution path: a helper ensure_next(level) gets or creates the next table (read the slot; if 0, pop a free frame and write a permissive non-leaf entry). It is called three times with ensures 'view unchanged, wf, walk reaches level l-1', followed by the map_page_in_l1 leaf write. Model: NrOS / verified-nrkernel style abstract view. Traps: AlreadyMapped must also catch a present PS=1 L2 entry; the 'free frames are not leaf-mapped' wf clause is what keeps isolation when a free frame becomes a table. OutOfFrames after a partial descent may leave new empty tables (view unchanged).

#### H080 · Unmap and reclaim empty tables

`unmap_with_table_reclaim` · hard · 1-2 h

- **Spec:** Same PageTable struct and wf as map_with_table_allocation. fn unmap_4k(&mut self, va: u64) -> Option<u64> requires wf, va < 2^47, va 4K-aligned, and va not covered by a present PS=1 L2 entry. None ==> view does not contain va/4096 and self is unchanged. Some(pa) ==> pa == view[va/4096].pa and view' == view.remove(va/4096). The leaf word is set to 0. If the L1 table becomes all-zero, its L2 entry is cleared and the frame is pushed onto free. No leak: lvl'.dom() and set(free') partition the same set as lvl.dom() and set(free). wf is preserved, including 'free frames are zeroed, unreachable and not leaf-mapped'.
- **Constructs:** all-zero check loop, removing a table from the ghost level map, tree uniqueness to show unreachability, set conservation
- **Milestones:**
  1. An all-zero table contributes no translations: if every word of table t is 0, then no va's walk goes through a present entry of t.
  2. Clearing an L2 entry that points to an all-zero L1 table leaves view unchanged.
  3. Under tree, the freed table's only parent is the cleared slot, so lvl.remove(t) still satisfies wf and t is unreachable; under isolation, t is not leaf-mapped.
  4. Optional cascade: also reclaim an L2 and then an L3 table that become empty (stop at L4).
- **Notes:** Solution path: walk down recording frames (as in translate_walk), write 0 at the leaf (the map_page_in_l1 frame argument with remove instead of insert), run the 512-word zero-check loop, and if the table is empty clear the parent slot and push the frame. Linux free_pgtables / NrOS unmap analog. Since non-present entries are 0 in the model, 'empty' means all words 0, which keeps the zeroed-free-frame clause.

#### H081 · Collapse 512 pages into 2 MiB

`collapse_huge_page` · hard · 1-2 h

- **Spec:** Same PageTable struct and wf. fn collapse(&mut self, va: u64) -> Result<(), ()> requires wf and va 2 MiB-aligned, va < 2^47. It succeeds only if va's L4, L3 and L2 entries are present, the L2 entry is non-huge and points to an L1 table t, and t has all 512 entries present with frame(e_i) == frame(e_0) + i, frame(e_0) % 512 == 0 and identical perms. It then writes a PS=1 entry with address frame(e_0)*4096 and those perms into the L2 slot, zeroes t, removes it from lvl and pushes it onto free. Ok ==> view' == view (the same IMap) and wf. Err ==> self unchanged.
- **Constructs:** checking loop establishing a contiguity/uniformity predicate, huge-entry construction by bit_vector, converse of split equivalence, zeroing an unreachable frame, IMap equality
- **Milestones:**
  1. The check loop's invariant gives contiguous_uniform(mem, t): for all i < 512, entry i is present, frame == base + i, and perm == perm(e_0).
  2. For every va in the 2 MiB range, the huge translation frame(h)*4096 + va % 2^21 with perm meet(L4, L3, perm(h)) equals the 4K translation via t (this uses permissive_upper on the old L2 entry; the converse of split_huge_page).
  3. After the L2 write, t is unreachable (tree), so zeroing t's 512 words does not change any walk; t is not in base..base+511 (isolation), so pushing t keeps 'free frames are not leaf-mapped'.
  4. view' == view by IMap extensionality (pages outside the 2 MiB range are untouched by the frame lemma).
- **Notes:** Models khugepaged collapse_huge_page (single core, no concurrent faults). Solution path: check loop; build h with bit ops and a bit_vector lemma; write the L2 slot; zero t with a 512-iteration loop whose invariant keeps view fixed; update lvl and free. It differs from split_huge_page in three ways: the learner proves whole-view preservation, decides the check, and reclaims a table.

#### H082 · Buddy allocator

`buddy_allocator` · hard · 1.5-2 h

- **Spec:** A pool of 16 frames (MAX_ORDER 4). struct Buddy { free: Vec<(u64,u64)>, alloc: Ghost<Map<nat,nat>> } (block start -> order). Frozen wf: every free and allocated block (b, k) has k <= 4 and is aligned to its order inside [0,16); all blocks (free and allocated) are pairwise disjoint; every frame < 16 lies in some block; the free list has no duplicates; coalesced: no two free blocks are buddies of the same order. fn alloc(&mut self, k: u64) -> Option<u64> requires wf and k <= 4. Some(b) ==> aligned(b, k), b not in old alloc, alloc' == alloc.insert(b, k). None ==> no free block of order >= k exists and self is unchanged. fn free(&mut self, b: u64, k: u64) requires wf, alloc.contains_key(b), alloc[b] == k, and ensures alloc' == alloc.remove(b). wf is preserved.
- **Constructs:** buddy bit lemmas from buddy_block_arithmetic, Vec::remove, split loop, coalescing loop with a 'coalesced except the carried block' invariant, alignment-based disjointness
- **Milestones:**
  1. Two aligned blocks are either nested or disjoint (the classic buddy lemma, via pow2/mod).
  2. Split: replacing a free (b, k) by (b, k-1) and (buddy, k-1) keeps alignment, disjointness and coverage.
  3. Merge: removing free (b, k) and (buddy, k) and adding (parent, k+1) keeps wf.
  4. Coalescing loop invariant: wf holds except that the carried block (c, j) is not yet in the free list and may have a free buddy.
- **Notes:** Solution path: alloc scans for the smallest free order >= k, removes it, and splits down, pushing the upper halves. free takes the order (like Linux __free_pages(page, order)) and loops: find (c ^ (1<<j), j) in the free list, remove it, merge, j++. Use Vec::remove (swap_remove gives no multiset fact, p12). With wf' and alloc' == alloc.insert(b, k), freshness implies disjointness from all live blocks. Linux's MAX_ORDER 10 and a general pool size are left out.

#### H083 · Slab cache with double-free detection

`slab_cache_bitmap` · hard · 45-90 min

- **Spec:** struct Cache { pages: Vec<u64> (at most 4 distinct slab frames, each < 2^40), used: Vec<u16> (one 16-bit bitmap per page, same length), objs: Ghost<Set<nat>> } with object size 256 (16 per page). wf: objs == { pages[s]*4096 + 256*j : s < pages.len(), j < 16, bit j of used[s] }. fn alloc(&mut self) -> Option<u64>: Some(a) ==> a % 256 == 0, a lies inside one slab page, [a, a+256) is disjoint from every old object, objs' == objs.insert(a). None ==> every bit of every used[s] is set. fn free(&mut self, a: u64) -> Result<(),()>: Err iff a is not in objs (wild pointer or double free; self unchanged), else objs' == objs.remove(a). fn grow(&mut self, f: u64) requires pages.len() < 4, f < 2^40, f not in pages: it adds f with an all-zero bitmap, and objs is unchanged.
- **Constructs:** u16 bitmaps with bit_vector, u16::trailing_zeros, address decomposition a = page*4096 + 256*j, page lookup by a/4096, set <-> bitmap correspondence lemma, Err-based double-free detection
- **Milestones:**
  1. Bitmap <-> set: setting bit j of used[s] adds exactly pages[s]*4096 + 256*j to the abstract set, and clearing it removes exactly that address.
  2. Decomposition: a in objs ==> a/4096 is one of the pages and (a % 4096)/256 is a set bit of that page's bitmap.
  3. free soundness: if a/4096 is not a slab page, or a % 256 != 0, or the bit is clear, then a is not in objs (Err is exactly right).
  4. Disjointness of distinct objects from distinct (page, slot) pairs.
- **Notes:** Differs from single_page_slab: bitmap encoding, address validation, double-free detection by Err, and multiple pages. Linux SLUB with freelist hardening, reduced to bitmaps. Solution path: scan pages for used[s] != 0xFFFF, take (!used[s]).trailing_zeros() (u16 has a spec; prove !w != 0 by bit_vector first, probe r7), and set the bit; free validates a, then tests and clears the bit.

#### H084 · Copy-on-write fork

`cow_fork_refcounts` · hard · 1.5-2 h

- **Spec:** Two address spaces A and B of 8 pages each (Vec<Option<(u64 frame, bool w)>>), 16 frames, cnt: Vec<u32>, data: Vec<u64> (one word of content per frame), free: Vec<u64>, and ghost abstract contents ga, gb: Seq<Option<u64>>. Frozen wf: cnt[f] == number of mappings to f across A and B; f in free iff cnt[f] == 0 (free distinct); a writable mapping has cnt == 1; ga[p] == data[frame of A[p]] if A[p] is mapped, else None (same for B). fn fork(&mut self) requires wf and B empty: B copies A, writable pages become read-only in both, and counts are incremented; it ensures ga' == ga and gb' == ga. fn write(&mut self, space, p, v) requires wf, p mapped in that space, and free non-empty. On a read-only page with cnt > 1 it allocates a frame, copies, decrements the old count, and maps the new frame writable. With cnt == 1 it makes the page writable in place. It then writes v. It ensures that space's abstract contents == old.update(p, Some(v)) and the other space's contents are unchanged. wf is preserved.
- **Constructs:** count over two Vecs with update lemmas, writable ==> exclusive invariant, allocation from a free list, ghost abstract contents, loop invariant for fork
- **Milestones:**
  1. count lemmas: changing one mapping in A or B changes the mapping count only at the old and new frames, by -1/+1.
  2. Exclusivity: wf && A[p] writable ==> no other mapping (in A or B) uses that frame, so an in-place write changes only ga[p].
  3. fork loop invariant: after copying pages 0..i, counts and contents agree and no page below i is writable.
  4. Fault path: the new frame comes from free (cnt 0, unmapped), so writing it is invisible to the other space.
- **Notes:** The point is the isolation theorem: after fork, a write in one space never changes what the other reads. It is Linux's anon-exclusive / writable-implies-exclusive rule. Counts are <= 16, so u32 never overflows (state this in the card). Solution path: prove the count lemmas once (as in frame_refcounts), then fork is a loop and write is a three-way case split (writable / cnt == 1 / copy). Out-of-frames on copy is excluded by the frozen precondition that free is non-empty.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| by (bit_vector): VA index extraction equals the arithmetic definition | yes | assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512) by (bit_vector); likewise for 30, 21, 12 and va & 0xfff == va % 4096: verified (draft p1_bits.rs) |
| arithmetic recombination va == sum idx*2^k without help (tier honesty for va_split_indices) | **no** | Rerun by reviewer: p1_bits.rs empty body -> 'Resource limit (rlimit) exceeded'. With assert(..) by (bit_vector) requires va < 0x8000_0000_0000u64 on u64 it verifies. So the easy problem really needs bit_vector |
| bit_vector does not see context; `by (bit_vector) requires ...` fixes it | yes | let i = (va >> 39) & 0x1ff; assert(i == ..) by (bit_vector) -> 'bitvector assertion not satisfied'; adding requires i == (va >> 39u64) & 0x1ffu64 -> verified (p10_exec.rs). Reviewer r7: assert(x != 0) by (bit_vector) requires x == !w, w != 0xFFFFu16 was needed before x.trailing_zeros() |
| PTE construction/decoding with bit_vector + requires (make_pte) | yes | Draft p2_pte.rs: e = addr \| 1 \| w \| x; field asserts by (bit_vector) requires addr & 0xfffu64 == 0, addr < 0x10_0000_0000_0000u64, ... verified. A reviewer rerun of p2_pte.rs shows 5 verified and 2 errors; the errors are deliberate negative probes in that file (empty-proof variants), consistent with the easy tier |
| u64 subtraction in spec/bit_vector context | yes | `(1u64 << k) - 1` is int in spec (E0308 inside &); `sub(1u64 << k, 1u64)` and `add(k, 1u64)` work in by (bit_vector) with a variable shift k < 20 |
| vstd shift<->pow2 and mask<->mod lemmas | yes | use vstd::arithmetic::power2::{pow2, lemma_pow2_strictly_increases, lemma2_to64}; use vstd::bits::{lemma_u64_shl_is_mul, lemma_u64_pow2_no_overflow, lemma_u64_low_bits_mask_is_mod, low_bits_mask}; lemma_u64_pow2_no_overflow(k as nat) then lemma_u64_shl_is_mul(1u64, k) gives (1u64 << k) as nat == pow2(k as nat) (p3_pow.rs) |
| vstd::imap::IMap::new + insert + extensional equality | yes | Reviewer rerun of p16_view.rs at --rlimit 10: '4 verified, 0 errors'. view = vstd::imap::IMap::new(\|p: nat\| p < .. && walk(mem, cr3, p * 4096) is Some, \|p: nat\| walk(..)->Some_0); assert(view(m2,cr3) =~= view(mem,cr3).insert(..)). The assert forall needs a manual #[trigger] |
| vstd::set_lib::set_int_range | yes | Reviewer r6_misc.rs: use vstd::set_lib::set_int_range; let s = set_int_range(0, 10); assert(s.len() == 10); assert(s.contains(3)); verified. Set::new returns Option<Set> (draft p5) |
| Map remove/dom, Set disjoint, Seq::no_duplicates, map![] witnesses | yes | m.remove(k).dom() == m.dom().remove(k); a.disjoint(b); s.drop_last().no_duplicates(); map![0nat => ..]: verified (p4_coll.rs, p13_tlb.rs) |
| Ghost<Set<nat>> field updated in a proof block of a &mut self method | yes | proof { self.used@ = self.used@.insert(f as nat); }: the bump allocator with a wf() spec verified (p15_bump.rs) |
| #[verifier::type_invariant] on a struct with Vec fields | **no** | CORRECTED by reviewer. r1_ti.rs: self.v.push(1) -> 'this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind'. But it is not unusable. Draft p7_ti.rs (let mut w = self.v.clone(); w.set(0,3); self.v = w;) verified, and r2_ti.rs (std::mem::swap(&mut w, &mut self.v); w.push(x); self.v = w;) verified. The topic still uses explicit wf() because the workaround is noise |
| global size_of usize == 8 | **no** | Reviewer r5_glob.rs: 'external_body/assume_specification not allowed with --no-cheating'. Without it, r6_misc.rs fn idx(mem: &Vec<u64>, f: u64, i: u64) requires (f + 1) * 512 <= mem.len(), i < 512 { mem[(f * 512 + i) as usize] } verified |
| u64::trailing_zeros spec (bit set + minimality) | yes | Reviewer r7_tz.rs: fn tz64(w: u64) -> (r: u32) requires w != 0 ensures r < 64, (w >> r as u64) & 1 == 1 { w.trailing_zeros() } and ensures forall\|j: u64\| j < r ==> #[trigger] ((w >> j) & 1) == 0 both verified |
| u16::trailing_zeros spec (for slab_cache_bitmap) | yes | Reviewer r7_tz.rs: let x: u16 = !w; assert(x != 0) by (bit_vector) requires x == !w, w != 0xFFFFu16; let r = x.trailing_zeros(); assert((w >> r as u16) & 1 == 0) by (bit_vector) requires x == !w, (x >> r as u16) & 1 == 1, r < 16; ensures r < 16: verified. Without the x != 0 fact the trailing_zeros-derived requires fail |
| forall inside a bit_vector requires (bitmap all-ones lemma) | yes | assert(w == 0xFFFF_FFFF_FFFF_FFFFu64) by (bit_vector) requires forall\|j: u64\| j < 64 ==> (w >> j) & 1u64 == 1u64; verified once the forall is restated in raw bit form (p11_misc.rs) |
| set-bit with variable shift | yes | ((w \| (1u64 << b)) >> j) & 1u64 == 1u64 <==> (j == b \|\| (w >> j) & 1u64 == 1u64) by (bit_vector) requires b < 64, j < 64; verified |
| Vec::remove / Vec::swap_remove specs | yes | v.remove(i) ensures final(v)@ == old(v)@.remove(i as int): verified. swap_remove gives no to_multiset equality (postcondition failed), so use remove (p12_vec.rs) |
| one-word write frame lemma for the 4-level walk (automation level) | yes | p8_walk.rs: proof fn frame_write(..) requires wf, lvl[t]==1, !(walk_l1(mem,cr3,va)==Some(t) && l1i(va)==i) ensures walk(mem.update(t*512+i, e), cr3, va) == walk(mem, cr3, va) {}: an EMPTY body verifies (walk is non-recursive). The work in map problems is in same-page and IMap steps |
| map into existing L1 refines view.insert (map_page_in_l1 feasibility) | yes | Reviewer rerun of p9_map.rs at --rlimit 10: '3 verified, 0 errors'. same_page by (bit_vector) on u64 casts plus tree case split |
| write-protect an L4 entry: pointwise walk change | yes | Reviewer rerun of p17_wp.rs at --rlimit 10: '5 verified, 0 errors'. Draft: an empty proof fails, and one bit_vector field-preservation assert on e & !2u64 closes it |
| leaf-level W^X implies view-level W^X (tier honesty for wx_hardening_pass) | yes | Reviewer r3_wx.rs: proof fn wx_view requires wf(mem,cr3,lvl), leaves_wx(mem,lvl), walk(mem,cr3,va) is Some ensures !(perm.w && perm.x) with an EMPTY body: '1 verified'. So that lemma is free; the medium's work is the exec loop |
| 3-CPU TLB shootdown + deferred free: inductiveness once the invariant is written (tier honesty) | yes | Reviewer r4_tlb.rs: with a 6-clause inv (done[c] <= gen; pt frames not free/pending; pt injective; pending not free; every tlb[c] entry agrees with pt or is pending with tag > done[c]), init_inv, inv_safe and step_inv over a 6-way Step enum all verify with EMPTY bodies: '3 verified'. The hard problem's whole difficulty is finding the invariant, so it is retiered to 30-60 min |
| Map-level single-CPU TLB coherence lemmas | yes | Reviewer rerun of p13_tlb.rs: '4 verified, 0 errors' with empty bodies. So a single-CPU TLB medium would be trivial and is not in the catalog |
| huge-page offset split arithmetic | yes | proof fn split(va: nat) ensures va % 0x20_0000 == ((va / 0x1000) % 512) * 0x1000 + va % 0x1000 {}: automatic (p14_arith.rs) |

**Open questions for the topic pilot:**

- Shared model text: walk/wf/tree/isolation/permissive_upper/view (~60-70 lines) is copied into the spec region of 9 problems (translate, write_protect, map_in_l1, wx (wx_view), kernel_half, and the 3 page-table hards; split_huge uses only the bit decoders). Confirm that check.py and guide_sync handle spec regions this large, and decide whether the cheatsheet documents the model once per problem or links a topic-level page.
- Pilot order: build map_page_in_l1 first (probed) to freeze the exact names and bit masks, including the 2 MiB-range form of isolation added in review. Then translate_walk and write_protect_l4_region, then the three page-table hard problems.
- Tier honesty to measure in learner simulation: write_protect_l4_region (one bit_vector assert; tiered 8-12 min), wx_hardening_pass (its view lemma is free, so the loop carries the tier), and tlb_shootdown_deferred_free (step lemmas are automatic once inv is right, so the tier rests on finding the invariant; retiered to 30-60 min). If the TLB problem simulates under 30 min, add a Protect(v) downgrade step (RW 1->0 needing shootdown) to the frozen relation.
- buddy_allocator coverage formulation: 'every frame < 16 lies in some block' (exists) vs a ghost per-frame owner Seq vs 'pairwise disjoint + sum of 2^order == 16'. Pick whichever keeps the solution under the strict rlimit; the pilot should try exists first.
- 1 GiB pages and LA57 are excluded from the subset. Decide whether a later hard problem should add a 5-level walk, or whether the general-levels milestone in map_with_table_allocation is enough.
- Overlap with topic 10 (bitmaps) for bitmap_frame_allocator and slab_cache_bitmap, and with topic 21 (kernel services) for any user-accessibility check. Coordinate titles and constructs with those catalogs.
- #[verifier::type_invariant]: direct &mut method calls on a field are rejected (no_unwind), but std::mem::swap-out/assign-back and clone-and-assign verify (reviewer r2, draft p7). Topic 04's catalog should know this, and this topic uses wf() everywhere.

<details><summary>Reviewer's changes to the draft</summary>

- Corrected the type_invariant feature claim. Direct &mut field method calls are rejected, but std::mem::swap-out/assign-back (reviewer probe r2_ti.rs) and clone-and-assign (p7_ti.rs) both verify, so the feature is not unusable with Vec fields. The topic still uses wf(), and the modeling rule now says why.
- Added and verified feature evidence that the catalog relies on: u64::trailing_zeros minimality and u16::trailing_zeros specs (r7; the !w != 0 fact needs bit_vector first), set_int_range import, u64->usize indexing bounded by (f+1)*512 <= len (r6), global size_of rejection (r5), and reruns of p9/p16/p17/p13 at rlimit 10.
- tlb_shootdown_deferred_free: probe r4 shows that once the 6-clause invariant is written, init/step/safety all verify with empty bodies. Retiered from 45-90 to 30-60 min. Froze init and the exact effect of map(v, p) (it removes p from free), which were missing. Replaced the milestones with lemma statements (a 'single CPU' milestone was a different system, not a helper lemma). Noted the needed pt-injectivity clause.
- Modeling rules: isolation now covers the whole 512-frame range of a 2 MiB leaf. Without this, collapse_huge_page and the free-list reasoning could be unsound. Also added that a non-present entry in a well-formed table is 0, that frames are < 2^40, that the view domain is vpn < 2^35 (the lower half; the draft probe used 2^36), and that free-list frames are never leaf-mapped.
- map_with_table_allocation: the wf now requires free frames to be not leaf-mapped. Otherwise popping a free frame as a table could break isolation, because a user page could alias the new table. Ok also ensures view did not contain va/4096.
- unmap_with_table_reclaim and collapse_huge_page: wf preservation now explicitly includes 'free frames not leaf-mapped'. In collapse, the success condition states that the L4/L3/L2 entries are present and the L2 entry is non-huge, and milestone 2 names the permissive_upper dependency.
- wx_hardening_pass: added proof fn wx_view (leaf-level W^X implies view-level W^X), which teaches the AND semantics. Probe r3 shows it is automatic, so it adds domain meaning without inflating the tier. Retiered to 8-12 min.
- write_protect_l4_region: retiered to 8-12 min (one bit_vector fact) and pinned that only one word is written.
- single_page_slab: replaced 'None ==> used has nslots elements' (Set cardinality, painful and off-lesson) with a forall over slots. Added fn new(size) so the wf'd state is constructible.
- frame_refcounts: fixed put's signature (exec code needs f, so it is put(f, Ghost(i)) with maps[i] == f). The return value is now tied to !maps'.contains(f), because 'count == 0' was tautological against the definition. Added the count-zero-iff-absent lemma to the constructs.
- buddy_allocator: free now takes the order, free(b, k) with alloc[b] == k, because exec code cannot read the ghost map (Linux __free_pages also takes the order). None also leaves self unchanged, and k <= 4 is part of block well-formedness.
- slab_cache_bitmap: pages are bounded < 2^40 and used has the same length as pages. grow requires pages.len() < 4 and keeps objs unchanged. The None clause is now exact (all bits set). The solution path uses u16::trailing_zeros directly (probed).
- find_unmapped_area: VMAs may now lie outside [lo, hi) (more realistic; the loop must skip them), hi <= 2^40 is frozen for overflow, and the invariant hint is fixed to cur = max(lo, previous end).
- build_pte: added 'no other bit set' so the result matches the subset's well-formedness. bump: None also leaves self unchanged. cow_fork: frozen that the counts are <= 16 (no u32 overflow) and that write returns contents == old.update(p, Some(v)).
- No duplicates found against verus/INDEX.md (E29 bit tricks and H08 popcount are generic bit lessons, not PTE/allocator contracts). Within the topic, map_page_in_l1 and split_huge_page are intended building blocks of the hard problems and teach different things. Counts unchanged: 3 easy, 12 medium, 7 hard; no existing problems absorbed.

</details>

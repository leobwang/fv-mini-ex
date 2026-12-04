# Verus 04 · Structs, View, type invariants

Catalog section for `verus/medium|hard/04_structs_view_type_invariants/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E088, E089, E090, M051)

- **No channel, crash or leakage model** in this topic. Everything is single-threaded, sequential and functional-correctness only (Modeling rules). The "state machine" is a struct plus its methods.
- **Data shape.** Fields are private machine ints (u8/u16/u32/u64). Every struct has `impl View for S { type V = …; closed spec fn view(&self) -> V }`, written `self@`. Use a tuple view `(int, int)` / `(nat, nat)` for pairs, or a `nat` view for a scalar encoding (Clock: `(60 * self.h + self.m) as nat`). Contracts on a `pub struct` mention only `self@` and `pub closed spec fn` observers that take `self` by value (`done()`, `total()`, returning `x as int`), never fields.
- **Style T spelling.** Write `#[verifier::type_invariant] spec fn inv(self) -> bool` (by value, as in E090/M051; E089's `&self` also works, but standardize on `self`). Put one `&&& F` conjunct per line so each line can be toggled. When the learner writes the invariant, the stub is `false // TODO`, and the GOAL says "Write the body of inv (stub: false)". Use the proof lines exactly as written: `proof { use_type_invariant(self); }` for `&self` and `proof { use_type_invariant(&*self); }` for `&mut self`, placed before the first field write.
- **Module encapsulation (M051 pattern).** Inside `verus!`: `mod m { use vstd::prelude::*; pub struct S { private } impl View … impl S { … } }`. Below the module: a frozen `use m::S; fn client() { … assert(…); }` inside BEGIN/END SPEC, which verifies from the `ensures` alone. Put a frozen `fn is_…(&self) ensures <field bounds> { proof { use_type_invariant(self); } }` inside the module to pin `inv` from above. The view alone is too weak for it (h=0, m=150), so the learner cannot satisfy it with a weaker invariant.
- **File layout.** Header line `// ID | Title | time | constructs`, then a GOAL block, then a GUIDE block ("Entries R1–Rn…", cheatsheet.md / guide.rs lines). `use vstd::prelude::*;` goes at the top and again inside each `mod`. Each frozen item gets its own `// BEGIN SPEC … // END SPEC` region. To make a frozen `inv` signature with a learner body, end the spec region after `spec fn inv(self) -> bool`. A SKELETON for an item inside a split spec region sits above `mod` or between regions. HINTS H1–H3 go at the end, after `} // verus!`. Stub bodies: `false // TODO` and `0 // TODO`, an empty `{}` for `&mut` unit methods, and a valid placeholder literal for constructors. The solution adds one `// WHY:` comment at the subtle line.
- **Paths.** Easy problems go in `verus/easy/E0xx_slug/`, mediums in `verus/medium/04_structs_view_type_invariants/Mxxx_slug/`. Link the cheatsheet to ANNOTATION_EFFECTS.md with `../../` from easy folders and `../../../` from medium folders.
- **SKELETON format.** `/* SKELETON · fn_name` with numbered steps, each ending with the entry it uses (`R4`, `R4, W1`, or `(R2)`). Then add `Checkpoints (measured on the solution).` and the form `Without step k: "<exact Verus message>" on <code>, ✘ <tree line>`. Also cover the stub (`The stub's false: …`) and the wrong-form variant (`With use_type_invariant(self) instead of R4's form: "this type is not a datatype"`). The learner confirmed that all of M051's checkpoints match exactly; keep measuring them this way.
- **Guide placeholders** (never the exercise's objects): Score{hits,misses} (E088), Battery{charge,cap} (E089), Window{start,len} (E090), Length{ft: u16, inch: u8} in `mod ruler` with `inv` `inch < 12 && ft < 5000` and view `12*ft+inch` (M051). For later problems, pick new everyday objects: no clocks, percentages, progress or ranges, and none of the exercise's own nouns. Guide layout: a "the guide's own objects" header, Part R (one `rk_…` fn per construct, the taught line marked `// ◀ Rk`, probes `// ? …`), then Part W (`wk_…` combinations) for mediums and up. Its HOW TO USE block names `tools/check-file <path>/guide.rs` and `tools/guide_sync.py -v verus ID`.
- **Learner snag (fixed in M051, repeat it in every guide).** `tools/check-file` accepts only problem.rs, solution.rs and guide.rs, and refuses scratch copies with "not a problem file". The HOW TO USE block must say: "to try a SKELETON checkpoint in problem.rs, edit problem.rs in place, save, and undo afterwards."
- **Measured facts at the pinned Verus.** Cite these verbatim:
  - `use_type_invariant(self)` on `&mut self`: "this type is not a datatype". Verus stops before verifying anything.
  - `use_type_invariant` outside the module: "type invariant function … is not visible to this program point".
  - Literal or `*self = S{..}`: "constructed value may fail to meet its declared type invariant" (the ✘ tree shows `tmp%`). Only the new fields are checked.
  - Field write: "value may fail to meet its declared type invariant after assignment", re-checked after each assignment with the other fields at their old values. So without `use_type_invariant(&*self)`, even correct code fails, with ✘ on the other field's bound.
  - `inv` = `false` hides every other hole: only the constructor literal fails.
  - `inv` = `true` gives an overflow or division-by-zero error in the methods. One missing conjunct gives one error, because Verus assumes a failed fact and continues.
  - Inside the module a closed view's body is known; outside it is opaque.
  - Body code cannot compute with `self@`: E0308 "expected u64, found int", or "'int' can only be used in ghost code".
  - Spec `x / 0` is not known to be 0, so guarding a division in exec code does not prove the `ensures`. The invariant must state `0 < d`.
  - Arithmetic on two u8 values stays in u8: widen with `as u16`, narrow `t / 60` and `t % 60` with `as u8`. The tree shows `x as u16` as `clip(u16, x)` and `&mut` self as `mut_ref_current(self)`.
  - Each `+ - *` gets its own overflow check (up to 3 errors on one line).
  - `t == 12*(t/12) + t%12` for a literal divisor needs no lemma.
- **Recurring traps** (put them in every Style T cheatsheet's Traps): the invariant is not assumed until you ask; `&mut` needs `&*self`; ask before you assign; the stub's `false` hides other holes, so fill `inv` first; an invariant that is too weak fails in methods and one that is too strong fails at literals, so read the error's location; overflow-safe comparison (`x >= a && x - a < len`, with the test first); the Style T mutation-rules NOTE (no `&mut` field calls such as push; IndexMut is checked before the store; swap-and-rebuild).
- **Prerequisites.** Later problems cite E088 (View), E089 (use_type_invariant, `&*self`, assignment re-check) and E090 (writing `inv`: strong enough for methods, weak enough for constructors), not E064 alone. M051's cheatsheet cites M049 for `impl View`, so build M049 before releasing M051 or retarget that citation to E088.
- **Catalog drift to fix (coordinator).** The built E089 is `get` + `complement` on `Percent` with view `nat`, not `get`/`headroom` with a `value()` accessor. The built E090 is `Progress{done,total}` with `inv` / `new` / `remaining` / `percent` (it adds the division-by-zero goal), not `Ordered{lo,hi}`. M051 as built (k < 1440, wrap with `% 1440`) measured 5 verifier runs and about 8-12 learner minutes against the stated 5-10.

Source files: /home/leobwang/code/learn/fv-mini-ex/verus/easy/E088_read_a_span_through_its_view/, /home/leobwang/code/learn/fv-mini-ex/verus/easy/E089_percent_type_invariant/, /home/leobwang/code/learn/fv-mini-ex/verus/easy/E090_write_the_type_invariant/, /home/leobwang/code/learn/fv-mini-ex/verus/medium/04_structs_view_type_invariants/M051_wall_clock_module/, /home/leobwang/code/learn/fv-mini-ex/plan/catalog/verus/04_structs_view_type_invariants.md


**Scope:** Topic 04 teaches how a Verus struct gets an abstract value and a representation invariant. It covers `impl View` with a `closed spec fn view` and contracts stated only through the view and closed accessors; `spec fn well_formed` threaded through requires/ensures (Style W); and `#[verifier::type_invariant]` with `use_type_invariant` (Style T), including its measured mutation rules (re-check after every field write, IndexMut checked before the store, swap-and-rebuild). It also covers auxiliary or redundant representation state, canonical forms, layered abstraction, and views into Seq, Seq<Seq>, nat, tuple, Map, Set and ISet. Boundaries: raw Vec algorithms with no struct abstraction belong to 03. Traits, generic bounds and closures belong to 05. Box/PPtr linked structures, hash maps and binary heaps belong to 06. Tracked permissions, PCell and arenas belong to 07. Ghost fields that only record history, as in M30 and the undo log, stay here.

**Libraries and features:** vstd::prelude (View, Seq incl. Seq::new / reverse / subrange / to_set / no_duplicates / unique_seq_to_set, Map::new(Set, fn) / insert / remove, Set, ISet via prelude: ISet::new / union); vstd::set_lib::{set_int_range, lemma_int_range, lemma_len_subset} (sparse-set pigeonhole only); vstd std_specs for Vec (push, pop, set, insert, remove, truncate, clone, IndexMut), Option, Result; core::mem::swap (core::mem::replace is unsupported); #[verifier::type_invariant] + use_type_invariant; Ghost<T> fields; by (nonlinear_arith) (matrix only); Rust mod privacy.

**Modeling rules** (every problem in this topic states these):

- Every struct has an abstract value given by `impl View for S { type V = ...; closed spec fn view(&self) ... }`, written as `self@`. Public method contracts mention only the view and named `closed spec fn` accessors (capacity(), universe(), nrows(), coeff(k), history(), num_edges()), never raw fields. The view type and the view body are frozen unless the GOAL says the learner writes them.
- Measured rule: a `pub fn` on a `pub struct` with private fields cannot mention those fields in requires/ensures ('disallowed: field expression for an opaque datatype ... must be well-formed everywhere'). Such contracts go through closed accessors. Private helper fns (not `pub`) may mention fields.
- Each problem's GOAL names one invariant style, and the frozen spec fixes it. Style W: `spec fn well_formed(&self) -> bool`, required as `old(self).well_formed()` and ensured as `final(self).well_formed()`. Style T: `#[verifier::type_invariant]` on a struct whose fields are all private, used through `proof { use_type_invariant(self); }` or `use_type_invariant(&*self)`. When the learner writes the invariant body, the GOAL says so and its stub is `false`.
- Style T mutation rules, frozen as a NOTE on every Style T card and measured at the pinned Verus. (a) Verus rejects any `&mut` call on a field that is not `no_unwind`, which includes Vec::push, pop, set and insert. (b) A plain field assignment `self.f = e` is allowed, and the invariant is re-checked right after it, so the order of assignments matters. (c) An IndexMut write `self.v[i] = x` is checked at the end of the call to `vec_index_mut`, BEFORE x is stored. It therefore verifies only when the invariant does not constrain cell i at that moment, for example an invariant about lengths only, or a cell beyond the live prefix. A write of a value that obviously satisfies the invariant into a constrained cell still fails. (d) Updates that hit constrained cells, or that pass through an invalid intermediate state, use swap-and-rebuild: `proof { use_type_invariant(&*self); }`, `std::mem::swap(self, &mut placeholder)`, destructure, mutate the locals, then `*self = S { .. }`. Alternatives are a consuming `self` method, or building a new struct functionally. `std::mem::replace` is unsupported.
- Enums cannot carry a type invariant, and structs with crate-public fields cannot either. Encapsulation across modules uses `mod m { pub struct S { private fields } }` with `pub` methods and a closed view. A frozen client outside the module proves facts from the contracts alone.
- Element and index types are fixed machine types: u8, u16, u32, u64, i64, usize. Every overflow is ruled out by an explicit precondition or by a closed bound (capacity, epoch_left() > 0, num_edges() + k <= usize::MAX). There are no floats. Sizes and capacities are fixed at construction unless an operation such as grow, add_channel or push_vertex is in the frozen spec.
- Finite abstract sets and maps use vstd `Set`/`Map` (built from finite sets, e.g. `Map::new(keys@.to_set(), |k| ...)`, `s.to_set()`). Integer-range or unbounded sets, such as interval coverage, use `ISet<int>` built with `ISet::new`. Membership predicates that sit under quantifiers are wrapped in a named `spec fn` (for example `in_iv(p, x)`) so that triggers fire.
- Everything is single-threaded with no raw pointers and no Box. The only ghost state is `Ghost<T>` fields that record abstract history or contents. There are no tracked resources.
- Problems state only safety and functional-correctness properties. Complexity claims such as O(1) clear, O(1) get_min or O(1) cursor moves are described in the GOAL but not verified.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E088 | Read a struct through its view | easy | 2-3 min |  |
| E089 | Use a type invariant | easy | 1-2 min |  |
| E090 | Write the type invariant | easy | 2-3 min |  |
| M049 | Stack with a Seq view | medium | 10-15 min | M16 |
| M050 | Running statistics | medium | 10-15 min | M30 |
| M051 | Wall clock behind a module | medium | 5-10 min |  |
| M052 | Mutating a type-invariant struct | medium | 15-20 min |  |
| M053 | Min-stack with a prefix-min column | medium | 15-20 min |  |
| M054 | Epoch-stamped array with O(1) clear | medium | 8-12 min |  |
| M055 | Sorted-Vec map: lookup | medium | 10-15 min |  |
| M056 | Compressed sparse row graph | medium | 15-20 min |  |
| M057 | Row-major matrix | medium | 15-20 min |  |
| M058 | Canonical polynomial | medium | 15-20 min |  |
| M059 | Interval set: membership and validation | medium | 15-20 min |  |
| M060 | Two-stack queue over a verified stack | medium | 30-60 min |  |
| H022 | Ring buffer queue | hard | 30-60 min | H04 |
| H023 | Editor with an undo log | hard | 45-90 min |  |
| H024 | Sorted-Vec map: insert and remove | hard | 1-2 h |  |
| H025 | Gap buffer text editor | hard | 1-2 h |  |
| H026 | Sparse set (Briggs-Torczon) | hard | 1-2 h |  |
| H027 | Interval set: insert with coalescing | hard | 1-2 h |  |

#### E088 · Read a struct through its view

`read_a_span_through_its_view` · easy · 2-3 min

- **Spec:** A private `struct Span { start: u64, len: u64 }` has a frozen `impl View` with `type V = (int, int)` and view `(start as int, start as int + len as int)`, the half-open range [start, start+len). Implement `fn contains(&self, x: u64) -> (r: bool) ensures r == (self@.0 <= x && x < self@.1)`. There is no precondition, so start + len may exceed u64::MAX.
- **Constructs:** impl View, self@ with a tuple view, overflow-safe comparison
- **Notes:** Trap: computing `self.start + self.len` overflows. Write `x >= self.start && x - self.start < self.len`. The stub body `false` fails. The view is frozen; the lesson is reading contracts through `@`.

#### E089 · Use a type invariant

`percent_type_invariant` · easy · 1-2 min

- **Spec:** `pub struct Percent { v: u8 }` has a frozen `#[verifier::type_invariant] spec fn inv(&self) -> bool { self.v <= 100 }` and a closed accessor `pub closed spec fn value(&self) -> int`. Implement `pub fn get(&self) -> (r: u8) ensures r <= 100, r == self.value()` and `pub fn headroom(&self) -> (r: u8) ensures r == 100 - self.value()`. The u8 subtraction in headroom needs the invariant.
- **Constructs:** use_type_invariant(self)
- **Notes:** Without `proof { use_type_invariant(self); }` you get 'postcondition not satisfied' and an underflow on 100 - v. This is the only new construct. The guide shows `assert(self.v <= 100)` failing before the call and passing after it. The contracts use value(), not the field, because a pub fn contract on a pub struct cannot name private fields (measured).

#### E090 · Write the type invariant

`write_the_type_invariant` · easy · 2-3 min

- **Spec:** `pub struct Ordered { lo: u64, hi: u64 }` with closed accessors lo_s()/hi_s(). The learner writes the body of the `#[verifier::type_invariant]` spec fn (stub `false`) and the bodies of `new(a: u64, b: u64) -> (r: Ordered)` and `width(&self) -> (r: u64)`. `new` ensures lo_s() <= hi_s() and ((lo_s() == a && hi_s() == b) || (lo_s() == b && hi_s() == a)). `width` ensures r == hi_s() - lo_s().
- **Constructs:** #[verifier::type_invariant], invariant checked at every construction
- **Notes:** Measured (p17): an invariant of `true` gives 'possible arithmetic underflow/overflow' in width, and `false` gives 'constructed value may fail to meet its declared type invariant'. The intended invariant is lo <= hi.

#### M049 · Stack with a Seq view

`stack_view` · medium · 10-15 min, was M16

- **Spec:** As in the existing M16. A private `struct Stack { items: Vec<u64> }`; the learner writes the body of `closed spec fn view` (V = Seq<u64>, top = last element). They implement new, push, pop (None on empty, else Some(last) and drop_last), peek and len, all specified only in terms of the view.
- **Constructs:** impl View, closed spec fn view, &mut self, final(self), Option in ensures
- **Notes:** Absorbed unchanged and converted to the folder format. It is the first medium because every later problem assumes the View pattern. The two-stack-queue hard problem reuses this Stack, frozen in its own module.

#### M050 · Running statistics

`running_statistics` · medium · 10-15 min, was M30

- **Spec:** As in the existing M30. `struct Stats { count: u64, total: u64, max: u64, seen: Ghost<Seq<u64>> }` with a frozen `well_formed`: count == seen.len(), total == sum(seen), max is an upper bound that is attained when seen is non-empty, and max == 0 when it is empty. Implement `add(&mut self, x: u64)`. It requires well_formed, count < u64::MAX and total + x <= u64::MAX, and ensures well_formed and seen' == seen.push(x).
- **Constructs:** well_formed struct invariant (Style W), Ghost field, &mut self, recursive sum spec, =~= inside arguments
- **Notes:** Absorbed unchanged, and it stays Style W. Under Style T, add would need swap-and-rebuild because its three fields are coupled, and the mixer already teaches that. It introduces Style W and a ghost field as auxiliary abstraction state.

#### M051 · Wall clock behind a module

`wall_clock_module` · medium · 5-10 min

- **Spec:** `mod clock` contains `pub struct Clock { h: u8, m: u8 }` with private fields and a frozen `impl View` with V = nat, view = 60*h + m (minutes since midnight). The learner writes the body of the `#[verifier::type_invariant]` (stub `false`). They implement `pub fn midnight() -> Clock` (view 0) and `pub fn minutes(&self) -> (r: u16)`, which ensures r == self@ and r < 1440. They also implement `pub fn advance(&mut self, k: u16)`, which requires k < 1440 and ensures final(self)@ == (old(self)@ + k) % 1440. A frozen client outside the module, with a frozen body, must verify from the contracts alone: midnight, advance(1000), advance(440), then assert minutes() == 0.
- **Constructs:** learner-written type invariant, mod privacy with a pub struct and private fields, nat view, field assignments re-checked one at a time
- **Notes:** Measured (r3): once the invariant h < 24 && m < 60 is in place, advance verifies with no hints: compute t, wrap once, nh = t/60, nm = t%60, then assign. Retimed from 10-15 to 5-10. A `true` invariant fails `r < 1440` and the overflow checks; `false` fails midnight. Distinct from M18 (a closed spec fn behind a module) and from percent: here a module boundary plus a type invariant protect a representation, and a client consumes it. An enum is not allowed as the representation (no type invariants on enums).

#### M052 · Mutating a type-invariant struct

`mixer_levels_rebuild` · medium · 15-20 min

- **Spec:** `pub struct Mixer { levels: Vec<u8> }` (per-channel volume) has the frozen type invariant `forall i: levels[i] <= 100`, view Seq<u8> = levels@, and a frozen `open spec fn cap100(x: int) -> int` (min(x, 100)). Implement four methods. `new(n: usize)` gives n zeros. `set_level(&mut self, i: usize, x: u8)` requires i < self@.len() and ensures final@ == old@.update(i, cap100(x)). `add_channel(&mut self, x: u8)` ensures final@ == old@.push(cap100(x)). `boost_all(&mut self, d: u8)` keeps the length and ensures, for every i, final@[i] == cap100(old@[i] + d).
- **Constructs:** type invariant mutation rules, Vec::push/set rejected on fields, IndexMut checked before the store, whole-struct std::mem::swap, destructure and rebuild, loop over a local Vec
- **Notes:** Replaces the draft's bounded_stack_rebuild (a fourth stack variant that did not show the more surprising pitfall). Measured (r5): `self.levels[i] = 7` FAILS even though 7 <= 100, because the invariant is checked at the end of vec_index_mut, before the store. `self.levels.push(x)` and `.set` are rejected outright ('should be marked no_unwind'). Working idiom: `proof { use_type_invariant(&*self); }`, swap self with `Mixer { levels: Vec::new() }`, destructure, then Vec::set or a while loop on the local, then `*self = Mixer { levels }`. If the use_type_invariant call is omitted, the rebuild fails 'constructed value may fail...'. The card shows the idiom and the learner applies it three times, once with a loop invariant. The stated rule is version-specific (pinned Verus).

#### M053 · Min-stack with a prefix-min column

`min_stack` · medium · 15-20 min

- **Spec:** Private `struct MinStack { items: Vec<i64>, mins: Vec<i64> }` with a frozen view `items@` (Seq<i64>). The learner writes the body of `spec fn well_formed` (stub `false`) and implements five methods. `new` ensures well_formed and an empty view. `push(x)` ensures well_formed and view.push(x). `pop() -> Option<i64>` follows Stack semantics: None iff empty, else Some(last), view.drop_last(), well_formed. `len` ensures r == self@.len(). `get_min() -> (r: i64)` requires well_formed and a non-empty view, and ensures (forall i: r <= self@[i]) && self@.contains(r). The GOAL says get_min must read only `mins.last()` (O(1), not verified).
- **Constructs:** learner-designed well_formed, auxiliary representation state, forall + exists in a postcondition, witness maintenance under push
- **Notes:** The invariant to discover: mins.len() == items.len(), and for each i, mins[i] is <= every items[j] with j <= i and equals some such items[j]. `false` fails new and `true` fails get_min. Possible trap: scanning items in get_min also meets the spec; the GOAL and HINTS steer to mins.last(). Distinct from M30, whose max is a single scalar: here the auxiliary state is a whole column that must survive pop.

#### M054 · Epoch-stamped array with O(1) clear

`epoch_array_clear` · medium · 8-12 min

- **Spec:** Private `struct EpochArray { vals: Vec<u64>, stamp: Vec<u64>, epoch: u64 }` with a frozen view `Seq::new(vals.len(), |i| if stamp[i] == epoch { vals[i] } else { 0 })` and a frozen `epoch_left()` = u64::MAX - epoch. The learner writes `well_formed` (stub `false`) and implements four methods. `new(n)` ensures well_formed and a view of n zeros. `get(i)` requires well_formed and i < self@.len(), and ensures r == self@[i]. `set(i, x)` ensures well_formed and view.update(i, x). `clear()` requires well_formed and epoch_left() > 0, and ensures well_formed and view == Seq::new(old len, |_| 0).
- **Constructs:** view through a validity filter, learner-designed well_formed, Seq::new extensional equality
- **Notes:** Measured (r4): with the invariant `vals.len() == stamp.len() && forall i: stamp[i] <= epoch`, all four bodies verify with only =~= asserts. Without the stamp conjunct, clear fails (r4b), because epoch += 1 could revive a stale entry. The bodies are short and the creative part is the invariant; that puts it at the low end of medium.

#### M055 · Sorted-Vec map: lookup

`sorted_map_lookup` · medium · 10-15 min

- **Spec:** Private `struct SortedMap { keys: Vec<u64>, vals: Vec<u64> }` with a frozen `well_formed` (equal lengths; keys strictly increasing, stated pairwise). Frozen view `Map::new(keys@.to_set(), |k| vals@[idx_of(keys@, k)])`, where `idx_of(ks, k) = choose|i| 0 <= i < ks.len() && ks[i] == k`. Implement `get(&self, k: u64) -> (r: Option<u64>)` by a linear scan that stops at the first key >= k. It requires well_formed and ensures: r is None ==> !self@.contains_key(k), and r matches Some(v) ==> self@.contains_key(k) && self@[k] == v.
- **Constructs:** Map view via Map::new, choose plus uniqueness from strict sortedness, to_set membership
- **Notes:** Changed from binary search to a linear scan with early exit. Binary-search windows are M07 (topic 03) and added time but no topic-04 lesson. Sortedness is still needed: early exit at keys[i] > k proves absence. The new part is the found case: choose returns some j with keys[j] == k, and strictness forces j == i, so the map value is vals[i]. Feasibility: p8 (binary-search version) verified at --rlimit 5; the scan is simpler. This is the setup for the insert/remove hard problem.

#### M056 · Compressed sparse row graph

`csr_adjacency` · medium · 15-20 min

- **Spec:** Private `struct Csr { offs: Vec<usize>, adj: Vec<u32> }` stores a directed graph in CSR form (the layout used by graph and sparse-matrix libraries). Frozen `well_formed`: offs.len() >= 1, offs[0] == 0, offs.last() == adj.len(), and offs non-decreasing, stated pairwise (forall i <= j). Frozen view Seq<Seq<u32>> = Seq::new(offs.len() - 1, |v| adj@.subrange(offs[v], offs[v+1])), the neighbor list of each vertex; num_edges() = adj.len(). Implement four methods. `new()` gives the empty graph. `degree(v)` requires v < self@.len() and ensures r == self@[v].len(). `neighbor(v, k)` requires k < self@[v].len() and ensures r == self@[v][k]. `push_vertex(&mut self, nbrs: &Vec<u32>)` requires well_formed and num_edges() + nbrs.len() <= usize::MAX, and ensures well_formed and view == old view.push(nbrs@).
- **Constructs:** variable-length Seq<Seq> view defined by an offset array, subrange views, copy loop with a concatenation invariant, pointwise =~= on unchanged rows
- **Notes:** New entry, to reach the medium target with a distinct lesson: unlike the matrix, rows have different lengths, and their boundaries come from an invariant on a second array. Measured (r6): degree and neighbor verify with no hints. push_vertex needs a loop invariant adj@ == a0 + nbrs@.subrange(0, j), then `assert forall i < old len: self@[i] =~= old@[i]` using offs[i] <= offs[i+1] <= a0.len(). Full solution: '5 verified, 0 errors'. Graph algorithms over CSR are out of scope.

#### M057 · Row-major matrix

`row_major_matrix` · medium · 15-20 min

- **Spec:** `pub struct Matrix { rows: usize, cols: usize, data: Vec<i64> }` has the frozen type invariant data.len() == rows * cols and closed nrows()/ncols(). Its view is Seq<Seq<i64>> = Seq::new(rows, |i| Seq::new(cols, |j| data[i*cols + j])). Implement `zeros(rows, cols)`, which requires rows * cols <= usize::MAX and ensures the dimensions and that every entry is 0. Implement `get(i, j)`, which requires i < nrows() and j < ncols() and ensures r == self@[i][j]. Implement `set(&mut self, i, j, x)`, which keeps the dimensions and ensures final@ == old@.update(i, old@[i].update(j, x)).
- **Constructs:** type invariant, by (nonlinear_arith) index bound, nested Seq view, assert forall + =~= on nested sequences
- **Notes:** Measured (p10c, rerun): a full solution verified. Needed pieces: a lemma 0 <= i*c + j < r*c, and the injectivity of (a, b) -> a*c + b for b < c, both by nonlinear_arith. Triggers go on `self@[a][b]`; Verus rejects a trigger on an arithmetic index. Here, unlike the mixer, the IndexMut write `self.data[k] = x` is allowed, because the invariant constrains only the length (rule c). The card states that contrast.

#### M058 · Canonical polynomial

`canonical_polynomial` · medium · 15-20 min

- **Spec:** `pub struct Poly { c: Vec<i64> }` has the frozen type invariant c.len() > 0 ==> c@.last() != 0 (no trailing zeros) and the closed `coeff(k: nat) -> int` (c[k] when k < len, else 0). Implement `from_vec(v: Vec<i64>) -> (p: Poly)`, which ensures forall k: p.coeff(k) == (if k < v.len() { v[k] } else { 0 }). Implement `same(&self, o: &Poly) -> (r: bool)`, which ensures r == (forall|k: nat| self.coeff(k) == o.coeff(k)).
- **Constructs:** canonical-form type invariant, use_type_invariant on two values, witness for inequality, trimming loop before construction
- **Notes:** Measured (p11, rerun). The lesson: the canonical form makes semantic equality decidable by comparing representations. When the lengths differ, use_type_invariant on both values gives the witness k = longer.len() - 1. from_vec trims a local Vec (Vec::pop is allowed on a local), so the invariant is checked once, at construction. No polynomial arithmetic is asked for.

#### M059 · Interval set: membership and validation

`interval_set_membership` · medium · 15-20 min

- **Spec:** `pub struct IntervalSet { iv: Vec<(u64, u64)> }` has the frozen type invariant valid(iv@): every lo < hi, and iv[i].1 < iv[i+1].0 (sorted, disjoint, non-touching). The frozen named predicate is `in_iv(p, x) = p.0 <= x < p.1`, and the view is ISet<int> = cov(iv@) = ISet::new(|x| exists i: in_iv(iv[i], x)). Implement `contains(&self, x: u64) -> (r: bool)`, which ensures r == self@.contains(x). Implement `from_vec(v: Vec<(u64, u64)>) -> (r: Option<IntervalSet>)`: r is Some ==> r@ == cov(v@), and r is None ==> !valid(v@).
- **Constructs:** ISet<int> view, named membership predicate for triggers, runtime validation before construction, use_type_invariant
- **Notes:** The predicate must be named: with an inline `#[trigger] s[i].1` the extensional ISet proof fails (p14, rerun), and with in_iv it succeeds (p15). A linear scan is acceptable for contains. from_vec teaches that a type-invariant value can be constructed only after its invariant has been checked at runtime. It sets up the coalescing hard problem.

#### M060 · Two-stack queue over a verified stack

`two_stack_queue_layered` · medium · 30-60 min

- **Spec:** A frozen `mod stack`, entirely inside a spec region with its bodies, provides `pub struct Stack` (Vec-backed, private fields, closed Seq<u64> view) with contracts for new, push, pop, len and is_empty. Implement `struct Queue { front: Stack, back: Stack }` using only Stack's public API. The frozen view is `front@.reverse() + back@`, with front's top as the queue head. Implement four methods. `new()` gives the empty view. `push_back(x)` requires self@.len() < usize::MAX and ensures view.push(x). `pop_front() -> Option<u64>` gives None iff the view is empty, else Some(self@[0]) with view.drop_first(). `len()` ensures r == self@.len().
- **Constructs:** layered abstraction (reasoning only through an inner type's view), Seq::reverse, transfer loop invariant, module privacy
- **Milestones:**
  1. transfer(&mut self): requires front@.len() == 0, ensures back@.len() == 0 and final(self)@ == old(self)@
  2. lemma: (s.push(x)).reverse() == seq![x] + s.reverse() (automatic in this vstd, so the milestone is an assert)
- **Notes:** Resolved open question: the whole inner module (bodies included) sits in a BEGIN/END SPEC region, so the freeze hash stops the learner from editing Stack. Solution path: transfer pops from back and pushes onto front, with loop invariant `front@.reverse() + back@ == Q` (Q = the queue view at entry); pop_front transfers when front is empty, then pops front. The reverse lemmas verify with empty bodies (p9, rerun). len adds the two stack lengths; push_back's precondition bounds the sum. The lesson is that Queue's proof never sees Stack's Vec. Not a duplicate of H04: same ADT, different proof technique.

#### H022 · Ring buffer queue

`ring_buffer` · hard · 30-60 min, was H04

- **Spec:** As in the existing H04. `struct RingBuffer { buf: Vec<u64>, head: usize, len: usize }` with the frozen capacity(), phys(i) (wrap without %) and view Seq::new(len, |i| buf[phys(i)]). The learner writes `well_formed` (stub `false`). They implement new(cap) (requires cap > 0), len, get(i), push_back (requires not full) and pop_front (requires non-empty), with ensures on the view, the capacity and well_formed.
- **Constructs:** learner-written well_formed, Seq::new view, wrap-around indices without %, &mut self
- **Milestones:**
  1. phys_index(&self, i) -> usize: an overflow-safe exec version of phys (compare i with cap - head)
  2. next_index(&self, k) -> usize: the slot after k, wrapping to 0
- **Notes:** Absorbed unchanged, Style W. Solution path: well_formed = buf non-empty, head < cap and len <= cap. With the two milestones every method is 1-3 lines, and Verus proves the view equalities pointwise.

#### H023 · Editor with an undo log

`undo_log_ghost_history` · hard · 45-90 min

- **Spec:** `struct Doc { text: Vec<u8>, log: Vec<Edit>, hist: Ghost<Seq<Seq<u8>>> }`, where `enum Edit { Appended, Deleted(u8), Set(usize, u8) }` stores inverse information. Frozen pieces: `valid_step(s, e)`, which says Appended needs s.len() > 0, Set(i, _) needs i < s.len(), and Deleted is always valid. `undo_step(s, e)`, which maps Appended to s.drop_last(), Deleted(c) to s.push(c) and Set(i, c) to s.update(i, c). `well_formed`: hist.len() == log.len() + 1, hist.last() == text@, and for every k < log.len(), valid_step(hist[k+1], log[k]) && undo_step(hist[k+1], log[k]) == hist[k]. Also view = text@ and history() = hist@. Implement new (history [empty]), append(c), delete_last() -> Option<u8>, set(i, c) (requires i < len) and undo() -> bool. Every successful edit ensures history' == history.push(view'). A failed delete_last on empty text returns None and changes nothing. undo returns true exactly when history.len() > 1, and then ensures view' == old history[len-2] and history' == old history.drop_last(); otherwise it returns false and changes nothing.
- **Constructs:** Ghost<Seq<Seq<u8>>> history, invariant over the whole history, Vec<enum> log with match, quantifier maintenance under push/drop_last
- **Milestones:**
  1. lemma: well_formed is preserved when a new version v and an inverse edit e with valid_step(v, e) and undo_step(v, e) == old text are pushed (states the forall over k after push)
  2. lemma: after popping the last log entry e, valid_step(text@, e) holds and undo_step(text@, e) == hist[len-2]
  3. set(i, c): records Set(i, old byte) before writing
- **Notes:** Fixed from the draft: without valid_step in the invariant, undo of Set(i, c) could not prove i < text.len() for text.set, and undo of Appended could not prove text is non-empty for pop. Probed: Ghost field update and Vec<Edit>::pop + match verify (p14). Solution path: each edit pushes its inverse and the new version, and the forall is maintained through `hist.push(v)[k] == hist[k]` for k < len. undo pops the log, matches, applies the inverse with Vec::pop/push/set, and sets hist = hist.drop_last(). Style W, so Vec field calls are allowed. Domain point: undo restores exactly the previous version, not just some text.

#### H024 · Sorted-Vec map: insert and remove

`sorted_map_insert_remove` · hard · 1-2 h

- **Spec:** Same representation, well_formed and Map view as the sorted_map_lookup medium. Implement `insert(&mut self, k: u64, v: u64)`, which requires well_formed and keys.len() < usize::MAX and ensures well_formed and final(self)@ == old(self)@.insert(k, v); an existing key is overwritten. Implement `remove(&mut self, k: u64) -> (r: Option<u64>)`, which ensures well_formed and final(self)@ == old(self)@.remove(k), with r == Some(old(self)@[k]) when the key was present and None otherwise.
- **Constructs:** Map view under Vec::insert/Vec::remove index shifting, choose uniqueness, =~= on maps, lower-bound search
- **Milestones:**
  1. find(&self, k) -> (p: usize, found: bool): lower bound, all keys[..p] < k, all keys[p..] >= k, found <==> p < len && keys[p] == k (a linear scan is acceptable)
  2. lemma: if keys' == keys.insert(p, k) and vals' == vals.insert(p, v) with sortedness preserved, then view' == view.insert(k, v)
  3. lemma: the analogous statement for Vec::remove at p and view.remove(k)
- **Notes:** Solution path: find, then either `self.vals.set(p, v)` (found) or Vec::insert on both vecs at p. Prove map equality with =~=. Domain: to_set(keys.insert(p, k)) == to_set(keys).insert(k). Values: idx_of(keys', k2) is the shifted index, by uniqueness from strictness. Vec::insert/remove specs are probed in p6 and the Map::new+choose view in p8 (both rerun). Style W is required: under a type invariant, Vec::insert on a field is rejected. The struct is private, so the contracts may mention keys.len().

#### H025 · Gap buffer text editor

`gap_buffer` · hard · 1-2 h

- **Spec:** `pub struct GapBuffer { buf: Vec<u8>, gs: usize, ge: usize }` has the frozen type invariant gs <= ge <= buf.len(), closed gap_len() and capacity(), and view (Seq<u8>, nat) = (buf@.subrange(0, gs) + buf@.subrange(ge, buf.len()), gs), that is, text and cursor. Implement new(cap) (empty text, cursor 0, capacity cap). `insert(c)` requires capacity() < usize::MAX / 2, grows when the gap is empty, and ensures text' == text[..cur] + [c] + text[cur..] and cur' == cur + 1. `delete_before() -> Option<u8>` returns None at cursor 0 with no change, else Some(text[cur-1]), removing that byte, with cur' == cur - 1. `move_left()` and `move_right()` keep the text and move the cursor by one (a no-op at the ends). `grow(extra)` requires capacity() + extra <= usize::MAX, keeps the view, and ensures gap_len' == gap_len + extra.
- **Constructs:** type invariant over indices only (IndexMut writes allowed), assignment order under per-write invariant checks, subrange-concatenation view, copy loops
- **Milestones:**
  1. move_left: self.buf[ge-1] = self.buf[gs-1]; then gs -= 1 BEFORE ge -= 1 (with an empty gap, the other order breaks gs <= ge); the view is unchanged by =~= on subranges
  2. move_right: the mirror image (ge += 1 before gs += 1)
  3. grow: copy buf[..gs] and buf[ge..] into vec![0; cap+extra] with pointwise loop invariants, then assign self.buf first (longer, so the invariant holds), then self.ge
  4. insert: grow if gs == ge, then self.buf[gs] = c; gs += 1
- **Notes:** Solution path: every operation is O(1) index writes plus `=~=` on subrange concatenations, except grow, which uses two copy loops on a local Vec. The invariant does not constrain buf contents, so `self.buf[i] = x` passes the IndexMut check (rule c; contrast the mixer). Field assignments are each re-checked, so the order matters, and the milestones name it. delete_before is just gs -= 1.

#### H026 · Sparse set (Briggs-Torczon)

`sparse_set_briggs_torczon` · hard · 1-2 h

- **Spec:** `pub struct SparseSet { dense: Vec<usize>, sparse: Vec<usize>, n: usize }` has the frozen type invariant dense.len() == sparse.len(), n <= dense.len(), and for all i < n: dense[i] < sparse.len() and sparse[dense[i]] == i. Entries of sparse outside the image of dense[..n] are unconstrained (garbage). Its view is Set<usize> = dense@.subrange(0, n).to_set(), with closed universe() = dense.len(). Implement six methods. `new(u)`. `contains(x)` requires x < universe() and ensures r == self@.contains(x). `insert(x)` requires x < universe() and ensures view' == view.insert(x) (a no-op if present). `remove(x)` requires x < universe() and ensures view' == view.remove(x) (swap with the last live slot). `clear()` sets n = 0 and gives the empty view. `len()` ensures r == self@.len(). All mutators keep universe().
- **Constructs:** type invariant with garbage-tolerant cells, IndexMut legality depends on which cells are constrained, swap-and-rebuild, injectivity to no_duplicates, set cardinality, pigeonhole via vstd::set_lib
- **Milestones:**
  1. lemma: the invariant implies dense@.subrange(0, n).no_duplicates()
  2. lemma: self@.len() == n (via unique_seq_to_set)
  3. lemma (pigeonhole): x < universe and x not in self@ imply n < universe (set_int_range, lemma_int_range, lemma_len_subset)
  4. remove via swap-and-rebuild: moving dense[n-1] into slot sparse[x] and setting sparse[last] preserves the invariant
- **Notes:** Corrected from the draft (measured r1). insert works IN PLACE with no hints (`self.dense[n] = x; self.sparse[x] = n; self.n = n + 1`), because both written cells are unconstrained at write time. remove cannot be done in place: `self.dense[j] = last` writes a constrained cell and fails at vec_index_mut whatever the ordering and hints, so remove uses swap-and-rebuild with Vec::set on the locals. The contrast is the lesson. The pigeonhole lemma verifies (p13, rerun) with `s.unique_seq_to_set(); lemma_int_range(0, u); lemma_len_subset(s.to_set().insert(x), set_int_range(0, u));`. Avoid lemma_no_dup_set_cardinality, whose precondition differs. contains reads sparse[x] unchecked and then guards with `s < n`: the invariant tolerates uninitialized-looking cells. Solution path: the milestones in order, then each operation is about 6 lines.

#### H027 · Interval set: insert with coalescing

`interval_set_insert_coalesce` · hard · 1-2 h

- **Spec:** Same IntervalSet type invariant valid(iv@), in_iv predicate and ISet view as the membership medium. Implement `insert(&self, lo: u64, hi: u64) -> (r: IntervalSet)`, which requires lo < hi and ensures r@ == self@.union(ISet::new(|x: int| lo <= x < hi)). The result is built functionally: the new struct is constructed once, so the type invariant (sorted, disjoint, non-touching) is checked at that construction.
- **Constructs:** functional rebuild under a type invariant, three-phase scan with region invariants, ISet extensional equality, merging touching intervals
- **Milestones:**
  1. lemma: cov(s.push(p)) == cov(s).union(ISet::new(|x| in_iv(p, x)))
  2. phase 1: copy every interval with .1 < lo; invariant: valid(out), cov(out) == cov(iv[..i]), and the last .1 < lo
  3. phase 2: merge every interval with .0 <= hi into (cur_lo, cur_hi) = (min, max); invariant: cov(iv[i0..i]) union [lo, hi) == [cur_lo, cur_hi)
  4. phase 3: push (cur_lo, cur_hi), then copy the rest; separation holds because iv[i].0 > cur_hi
- **Notes:** Solution path: the three phases above over a local Vec, then `IntervalSet { iv: out }` once. The milestone-1 lemma is already proved in p15. Touching intervals (iv[i].1 == lo, or iv[i].0 == hi) must merge, because the invariant demands strict separation; that is a frozen trap worth a checkpoint. It sits at the upper end of the band: the honest estimate is 1-2 h with the milestones.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| #[verifier::type_invariant] + use_type_invariant(self) / use_type_invariant(&*self) in &self and &mut self methods | yes | draft p1_tinv.rs: '4 verified, 0 errors'; re-confirmed in reviewer r3_clock.rs and r5_mixer.rs |
| type invariant failure messages (missing use_type_invariant, bad construction, bad assignment) | yes | draft p2_tinv_fail.rs: 'postcondition not satisfied', 'constructed value may fail to meet its declared type invariant', 'value may fail to meet its declared type invariant after assignment'; reviewer r5_mixer.rs reproduced the construction message when use_type_invariant was omitted before a rebuild |
| type invariant on a struct with a pub field / on an enum | **no** | draft p7_mod.rs: 'error: #[verifier::type_invariant]: a struct with a type invariant cannot have any fields public to the crate' (for `pub struct Pubf { pub x: u8 }` and for `pub enum E`) |
| Vec::push on a field of a type-invariant struct (RE-VERIFIED) | **no** | reviewer rerun of p3_tinv_vec.rs: 'this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind (note: this check is currently implemented overly-conservatively ...)' at `self.items.push(x)` |
| IndexMut write into a cell the type invariant constrains (CORRECTED: the draft said generally allowed) | **no** | reviewer r2_indexmut.rs: invariant `forall i < n: v[i] < 10`, body `if self.n > 0 { self.v[0] = 5; }` -> 'value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to `vstd::std_specs::vec::vec_index_mut`)'. The same happens for `v[j] = x` with requires x < 10. The check runs before the store. r5_mixer.rs `naive`: `self.levels[i] = 7` under `levels[i] <= 100` fails the same way. |
| IndexMut write into a cell the invariant does not constrain | yes | reviewer r1_sparse_inplace.rs insert_raw: `self.dense[n] = x; self.sparse[x] = n; self.n = n + 1;` verified with NO proof hints (dense[n] is beyond the live prefix; sparse[x] is outside the image of dense). draft p10c (matrix, invariant about length only) also verified. |
| in-place sparse-set remove under the type invariant | **no** | reviewer r1_sparse_inplace.rs remove_slot: `self.n = n1; self.sparse[last] = j;` pass, but `self.dense[j] = last` fails ('checked at end of call to vec_index_mut') even with the asserts `last < sparse.len()`, `sparse[last] == j` and injectivity proved just before it. Swap-and-rebuild is required. |
| pub fn contracts mentioning private fields of a pub struct | **no** | reviewer r1_sparse_inplace.rs (first version): 'error: disallowed: field expression for an opaque datatype ... because this is a requires clause of public function, this field expression must be well-formed everywhere'; making the fn non-pub fixed it |
| swap-and-rebuild idiom (whole-struct std::mem::swap, destructure, mutate locals with Vec::set / push / loops, `*self = S { .. }`) | yes | draft p16_bstack.rs rerun by reviewer: '1 verified, 0 errors'; reviewer r5_mixer.rs set_level (Vec::set) and boost_all (while loop over the local Vec, then rebuild) verified: '3 verified, 1 errors', the 1 error being the intentional naive IndexMut write |
| consuming-self method destructuring a type-invariant struct | yes | draft p5_rebuild.rs push_owned(self, x) -> Self with `let S { mut items, n } = self;`: '3 verified, 0 errors' |
| std::mem::replace (RE-VERIFIED) | **no** | reviewer r3_clock.rs: '`core::mem::replace` is not supported (note: you may be able to add a Verus specification to this function with `assume_specification`)' |
| mod clock: pub struct with private fields, type invariant, nat view, advance(k) with / and % by literals, frozen client outside the module (RE-VERIFIED) | yes | reviewer r3_clock.rs: advance with locals t, t2, nh = t2/60, nm = t2%60 then two field assignments, plus client midnight; advance(1000); advance(440); assert(minutes() == 0): '6 verified, 0 errors' with NO proof hints (hence retimed to 5-10 min) |
| ISet<int>: ISet::new, union, =~= (RE-VERIFIED) | yes | reviewer r3_clock.rs `assert(s(0,3).union(s(3,5)) =~= s(0,5))` with s = ISet::new(\|x\| lo <= x < hi) verified; draft p15_iset.rs rerun: '1 verified, 0 errors'; draft p14 (inline #[trigger] s[i].1) rerun still fails 'assertion failed' -> named predicate in_iv required |
| impl View with closed spec fn view, V = Seq<u64>, nat, (int,int), Map<u64,u64>, ISet<int>, Seq<Seq<_>>, Set<usize> | yes | draft p16 (Seq), p7b (nat), p17_span (tuple), p8 (Map), p6 (ISet), p10c (Seq<Seq>), p12 (Set<usize>); reviewer r6_csr.rs (Seq<Seq<u32>> via subranges) |
| Map::new(keys@.to_set(), \|k\| vals@[idx_of(keys@, k)]) with choose-based idx_of (RE-VERIFIED) | yes | draft p8_sortedmap.rs rerun by reviewer: '2 verified, 0 errors' |
| Seq::reverse lemmas automatic (RE-VERIFIED) | yes | draft p9_rev.rs rerun: push(x).reverse() =~= seq![x] + s.reverse(), drop_last/drop_first, involution, indexing all with empty bodies: '4 verified, 0 errors' |
| Vec::insert / Vec::remove / clone / truncate specs; deep_view; generic struct with type invariant and Ghost<Seq<T>> field (RE-VERIFIED) | yes | draft p6_misc.rs rerun: '8 verified, 0 errors' |
| row-major matrix: type invariant data.len()==rows*cols, nonlinear_arith index bound, nested Seq::new view, IndexMut set (RE-VERIFIED) | yes | draft p10c.rs rerun: '7 verified, 0 errors'; consistent with rule (c), since the invariant does not constrain contents |
| canonical polynomial: type invariant last coeff != 0, same() and from_vec (RE-VERIFIED) | yes | draft p11_poly.rs rerun: '4 verified, 0 errors' |
| sparse-set pigeonhole via unique_seq_to_set + vstd::set_lib (RE-VERIFIED) | yes | draft p13_card.rs rerun with `use vstd::set_lib::*;`: '1 verified, 0 errors' |
| epoch array: view through a stamp filter, Style W, Vec::set, =~= on Seq::new (tier probe) | yes | reviewer r4_epoch.rs: with the invariant `lens equal && forall i: stamp[i] <= epoch`, new/get/set/clear verify with only =~= asserts: '4 verified, 0 errors'. r4b_epoch_weak.rs without the stamp conjunct: clear fails 'assertion failed'. The discriminating conjunct is confirmed. |
| CSR adjacency: offsets + data, Seq<Seq<u32>> view by subranges, push_vertex copy loop (new entry) | yes | reviewer r6_csr.rs: new, degree, neighbor (no hints), push_vertex (loop invariant adj@ == a0 + nbrs@.subrange(0, j), then pointwise =~= on old rows): '5 verified, 0 errors' |
| Result<(), u64> in ensures; Ghost<Seq<Seq<u8>>> field update; Vec<enum> pop + match | yes | draft p16_bstack.rs (Result) rerun verified; draft p14_iset_enum.rs undo_one verified (that file's only error is the unrelated inline-trigger ISet assertion) |
| write-the-invariant warm-up discriminates: `true` and `false` bodies both fail | yes | draft p17_span.rs with inv lo<=hi: '3 verified'; p17b.rs with inv `true`: 'possible arithmetic underflow/overflow' in width(); `false` fails construction |

**Open questions for the topic pilot:**

- mixer_levels_rebuild and sparse_set rely on two Verus behaviours measured at the pinned version: &mut calls on fields of a type-invariant struct need no_unwind, and IndexMut is checked before the store. If a later pinned Verus relaxes either, those problems still verify, but their lessons weaken; re-probe r2/r5 on every toolchain bump.
- Four problems are stack-shaped (M16, min_stack, two_stack_queue, and H04's queue). Each teaches a distinct technique, but if variety matters more, min_stack could become a 'max-window counter' or similar. Not changed here.
- csr_adjacency is a new entry, added to reach 12 mediums with a distinct lesson (offset-array-defined variable rows). Confirm it does not collide with a planned graph topic; if it does, keep it here as the representation-only problem and leave traversal to that topic.

<details><summary>Reviewer's changes to the draft</summary>

- Corrected modeling rule (b)/(c) and the IndexMut feature claim. Measured (r2): an IndexMut write into a cell the type invariant constrains fails even when the new value obviously satisfies it, because the check runs at the end of vec_index_mut, before the store. Writes are legal only into unconstrained cells (length-only invariants, cells beyond the live prefix, garbage cells).
- Added a modeling rule and feature entry: a pub fn on a pub struct cannot mention private fields in requires/ensures ('field expression for an opaque datatype'), so contracts use closed accessors (measured r1).
- sparse_set: rewrote the note. The draft claimed insert breaks the invariant between writes, but in-place insert verifies with no hints (r1). Only remove needs swap-and-rebuild, because dense[j] is constrained. The milestones and constructs are updated to teach that contrast.
- Replaced bounded_stack_rebuild (a fourth stack variant) with mixer_levels_rebuild, which has the same Style T mutation lesson plus the more surprising IndexMut-before-store pitfall (naive `self.levels[i] = 7` fails, measured r5), Vec::push/set rejection, and a loop over a destructured local. set_level/boost_all verified with swap-and-rebuild; omitting use_type_invariant before the rebuild fails construction.
- Added csr_adjacency (medium) to reach the 12-medium target with a distinct lesson: a Seq<Seq> view whose row boundaries come from an offset-array invariant. A full solution verified (r6, 5 verified).
- wall_clock_module: measured (r3) that advance verifies with no hints, so the learner now writes the type invariant (stub false) and the time drops to 5-10 min. Clarified the distinction from M18.
- epoch_array_clear: tier probe (r4/r4b) confirms that the bodies need only =~= and that the stamp <= epoch conjunct is discriminating; retimed to 8-12 min.
- sorted_map_lookup: switched from binary search to a linear scan with early exit (resolving the draft's open question), because binary search duplicates M07 and adds no topic-04 lesson; retimed to 10-15 min. The hard insert/remove find milestone allows a linear scan.
- undo_log_ghost_history: added a frozen valid_step to well_formed. Without it, undo cannot prove i < len for Set or non-empty text for Appended, so the spec was unprovable as drafted. delete_last on empty text is now specified.
- two_stack_queue_layered: resolved the open question; the inner Stack module, bodies included, goes inside a spec region so it is frozen. Fixed the transfer loop invariant to be stated against the queue view.
- gap_buffer: made the assignment-order traps explicit in the milestones (gs before ge in move_left, the mirror in move_right, buf before ge in grow) and specified delete_before and grow's precondition.
- Minor precision fixes: Span view written with int casts; percent uses a closed value() because pub contracts cannot name private fields; RLE flatten base case and push precondition (empty view allowed); matrix get preconditions; sparse-set mutators keep universe().
- Re-ran the draft's probes p3, p6, p8, p9, p10c, p11, p13, p14, p15 and p16 at the pinned Verus; all reproduce as claimed. Re-verified that std::mem::replace is unsupported and that ISet union/=~= works (r3).
- Resolved the draft's open questions on M30 (stays Style W; the mixer teaches Style T rebuild) and on the medium count (now 12).

</details>

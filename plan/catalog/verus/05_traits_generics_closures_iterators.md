# Verus 05 · Traits, generics, closures, iterators

Catalog section for `verus/medium|hard/05_traits_generics_closures_iterators/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E091, E092, E093 and M062. The learner solved M062 in 3 verifier runs (1 to solve, 2 to test checkpoints), used no hints, took about 10-12 min, and both checkpoints it tested matched.)

- **Model shape:** there is no state machine, channel, crash or leakage model. Problems are generic code plus frozen contracts. Repeat these shapes exactly:
  - Higher-order fn: `fn apply<F: Fn(A) -> B>(f: F, x: A) -> (r: B) requires f.requires((x,)), ensures f.ensures((x,), r),`. The closure literal is `|x: u64| -> (y: u64) requires … ensures … { … }`. The closure result's name must differ from the enclosing fn's (`x`/`y` against `p`/`r`). A fact about results is written `forall|z| g.ensures((a,), z) ==> Q`, never `g.ensures((a,), v)`.
  - Std Ord: `T: Ord + Copy`, `requires T::obeys_cmp_spec()`, the ensures written over `a.cmp_spec(&b)`, exec code `match a.cmp(&b) { Ordering::Greater => …, _ => … }`.
  - Iterator loop: `for x in it: v.iter() invariant forall|j: int| 0 <= j < it.index@ ==> P(v[j]),`. Read the element as `*x`. Add no `it.index@ <= v.len()` invariant and no `decreases`.
  - Trait with abstract state: `spec fn` getters with no body (`contents()`, `cap()`), exec readers `len_exec()`/`cap_exec()` with `ensures n == self.f()`, and a `&mut self` mutator whose ensures use `final(self)`/`old(self)` and keep every other getter (`final(self).cap() == old(self).cap()`). The impl's spec fns are plain `spec fn` with bodies, frozen in their own `// BEGIN SPEC`/`// END SPEC` inside the impl. Impl methods restate no contract and write only `fn put(&mut self, b: u8) { … }` (named results such as `-> (n: usize)` are kept).
- **Files:** `use vstd::prelude::*;` goes outside `verus!`, plus `use vstd::std_specs::cmp::OrdSpec;` and `use core::cmp::Ordering;` when Ord is used. Leaving out OrdSpec is a compile error ("no method named `cmp_spec`"); the GOAL or SKELETON shows the line. Easy problems go in flat `verus/easy/`; mediums and hards go in `verus/medium|hard/05_traits_generics_closures_iterators/<ID>_<slug>/`.
  - Header: `// ID | Title | time | tags`, then GOAL, then GUIDE, then one `/* SKELETON · <fn> */` above each learner item, then `} // verus!`. HINTS H1–H3 go **after** `} // verus!` (the learner relied on this to cut them safely).
  - A frozen trait sits whole in a spec region. A default method's body sits between an `// END SPEC` after its ensures and a `// BEGIN SPEC` before the trait's closing `}`.
  - Frozen clients (`client()`, `fill_four`) are spec regions. A frozen second impl (M062's `Closed`) pins the trait's items.
  - Stubs fail on purpose: `0 // TODO`, `a // TODO`, `false // TODO`, `{}` for unit methods.
  - The solution carries trailing `// WHY:` comments on invariants that are not obvious.
- **SKELETON phrasing:** numbered steps in plain sentences, each ending in a right-aligned entry tag (`R2`, `R1, W1`).
  - Say which facts arrive "by itself" (`*x == v@[it.index@]`; a push extends a `subrange` prefix, no `=~=`).
  - End with a `Checkpoints.` paragraph: each deletion, the quoted error, the clause it points at (for a trait method, "pointing at … in the trait"), and the `✘` tree line when useful, all measured on the solution.
  - Calibration: M062's SKELETON gave every guard and invariant formula, and the learner called solving it "almost transcription". In later mediums, give each invariant's role and entry, and leave at least one formula for the learner to work out.
- **GOAL:** when the spec cannot force a construct (calling `apply`, the iterator form, a helper), the GOAL says so: "`p + p / 10` alone also passes, and teaches nothing" or "An index loop also verifies".
- **Guide placeholders:** never the problem's objects or types.
  - E091: `run` over `u32` lots with closures `dbl`, `tri` and a 50-cent fee.
  - E092: generic `T` only (`r1_compare`, `r2_below`).
  - E093: plain `&Vec<u64>` tasks (`has_seven`, `max`, `capped`).
  - M062: trait `Tank` (`level`/`limit`/`level_exec`/`limit_exec`/`fill_one`) and impl `Cup {ml, max}`, standing for `Sink`/`BoundedLog`. Default-method entries go inside the trait; free-fn entries (`r4_append_prefix` on `Vec<u8>`) and concrete-type entries (`r6_two_more`, `w2_fill_small`) go below it.
  - Entries are named `rN_*`/`wN_*`, with `// ◀ Rk` steps and `// ? ` probes.
- **Measured traps (cite these, don't re-probe):**
  - A closure with no `ensures` gives "postcondition not satisfied". A closure with no `requires` gives an overflow inside its body. A closure `requires` tighter than the caller's gives "precondition not satisfied" at the call, pointing at `f.requires`. A `requires`/`ensures` keyword left with no clause gives "type annotations needed".
  - On a generic `T`, `<=` fails (it needs `obeys_partial_cmp_spec`), exec `==` on `Ordering` fails (it has no spec), and `a.min(b)` fails (its spec uses `b.cmp_spec(&a)`). No `cmp_spec` law is known for a generic `T`. For `u64`, `obeys_cmp_spec()` and `cmp_spec` compute.
  - `it.index@` in exec code gives "cannot perform operation with mode spec". `it` after the loop gives rustc E0425.
  - A loop over `&mut self` forgets everything not in the invariant, even a getter the mutator keeps (R3).
  - A negated room guard gives `>=`, not `==`, without the restated bound `contents().len() <= cap()` (R5).
  - `subrange` takes `int` (`k as int`).
  - Adding a method with no body to a trait that a frozen impl doesn't implement panics with "no entry found for key" (`--no-verify` shows "missing … in implementation").
  - Overriding a default method means its contract must be proved again.


**Scope:** How to specify and verify code that is generic over behaviour. This covers traits whose methods carry contracts and whose laws are proof fn obligations, default methods, associated types, trait objects, and the vstd specs of std traits (PartialEq, Ord, Iterator). It also covers exec closures specified through f.requires / f.ensures (tied to Ghost spec_fns when a function value is needed) and iterator ghost state: for-loop `it.index@`, prophetic `remaining()`, user iterators via IteratorSpecImpl, and a user-designed non-prophetic iterator trait. Boundaries: View, type_invariant and struct well-formedness belong to topic 04, Box/PPtr data structures to topic 06, concrete byte encodings to topic 10, and replacement-policy guarantees to topic 17. Sorting and searching algorithms belong to topic 03; this topic revisits them only where the lesson is the generic comparator or the closure contract.

**Libraries and features:** Libraries and features this topic uses:
- vstd::prelude: traits with spec fn / proof fn / exec members, Ghost<T> (also as a trait-method parameter pattern), spec_fn types, Seq (take, filter, map_values) and Multiset.
- vstd::std_specs::cmp::{PartialEqSpec, PartialEqSpecImpl, OrdSpec, PartialOrdSpec}.
- vstd::laws_eq::obeys_concrete_eq (opaque, reveal).
- vstd::laws_cmp: obeys_cmp (obeys_cmp_spec is deprecated), obeys_cmp_ord, obeys_cmp_partial_ord and obeys_partial_cmp_spec_properties, all opaque. Strict transitivity is derivable after revealing all three. Non-strict laws were not derived, so the topic keeps its own TotalOrder trait.
- vstd::std_specs::iter::{IteratorSpec, IteratorSpecImpl}: remaining, obeys_prophetic_iter_laws, decrease, will_return_none, peek.
- std iterator adapters with vstd specs: slice Iter, Range, rev, zip, map, filter, take, skip.
- vstd::seq_lib: group_to_multiset_ensures, lemma_multiset_commutative. There is no lemma_swap_preserves_multiset.
- Seq::filter_distributes_over_add, core::cmp::Ordering, and Box<dyn Trait> (single trait only).

**Modeling rules** (every problem in this topic states these):

- Every trait the spec depends on sits whole in a spec region: its spec fns, its proof fn laws and every method's requires/ensures. An impl's spec fn bodies are frozen when the statement depends on them. Impl methods inherit the trait contract and must not restate it.
- Laws of an abstract structure (total order, monoid, codec round trip, inductive invariant, algebra identities) are stated in one of two ways. Either they are `proof fn` members of the trait, which every impl must prove and generic code calls as lemmas, or, when the structure comes from a closure, they are quantified `requires` over a Ghost spec_fn. They are never axioms or assumptions.
- Exec closures are specified only through `f.requires((args,))` and `f.ensures((args,), r)`. `f.ensures` is a relation, so a spec never assumes a closure is deterministic. When a client needs a function value, the frozen spec ties the closure to a Ghost spec_fn: `forall x, y. f.ensures((x,), y) ==> y == sf(x)`.
- Closures may not capture `&mut` (unsupported at the pin). Any state a higher-order function needs passes through arguments and return values, a Ghost invariant parameter, or a struct field.
- Iterator ghost state comes in three frozen forms. (1) A std for loop `for x in it: e` with `it.index@`, `it.seq()` and `it.history`. (2) A hand-driven std iterator using `remaining()` and `obeys_prophetic_iter_laws()`. (3) A user trait `Iter` with a non-prophetic `rest()`. A termination measure is never prophetic: use `decrease()->Some_0`, a counter or a non-prophetic view.
- A user type that is a std Iterator gets its spec through `impl IteratorSpecImpl` with `pub struct`, `pub` fields and `open spec fn`. Its `next` takes no requires, so it must be total, and the laws appear only in ensures, guarded by `obeys_prophetic_iter_laws()`.
- In ensures, a method call on the final value of a non-self `&mut` parameter is written `(*final(it)).remaining()`; `final(it).remaining()` is rejected. Inside a body, take a ghost snapshot (`let ghost o = out@;`) and assert about the current `out@` instead of writing `final(..)`.
- Generic containers state well-formedness as a `wf()` predicate in requires/ensures, not with `#[verifier::type_invariant]`. A type invariant plus `&mut` of a Vec field needs `no_unwind`, which Vec::insert/new do not satisfy at the pin. Type invariants belong to topic 04.
- Trait objects are `Box<dyn T>` or `&dyn T` with a single trait; `dyn Fn` is unsupported. Frozen clients build `Box<dyn T>` values through a helper fn that returns `Box<dyn T>`, because an unsize coercion inside a function body loses later Vec facts.
- Spec fns in impls of crate-private traits are plain `spec fn`, not `open` (open needs pub), following M26. The exception is IteratorSpecImpl, which needs pub + open.
- Integers only: money in integer cents, prices in integer ticks, fixed point as scaled integers. Every exec arithmetic op carries an overflow precondition or uses checked ops.
- The transition-system instances in verified_runner_for_transition_systems use a frozen shared-state model. Each `step` is one atomic transition chosen by an integer `choice`. There is no network, and `next` always allows stuttering (t == s). Sizes are fixed at 3 nodes or participants. Safety only, no liveness.
- A spec cannot force a learner to use a given helper (apply, compose, fold, zip). The GOAL names the intended construct, and the tier-honesty check applies to the holes as a whole.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E091 | Closure with a contract | easy | 2-3 min |  |
| E092 | Generic min through Ord::cmp | easy | 2-3 min |  |
| E093 | Loop over v.iter() with its ghost index | easy | 2-3 min |  |
| M061 | Counter trait | medium | 10-15 min | M26 |
| M062 | Default method verified once | medium | 10-15 min |  |
| M063 | Newest version via a total-order trait | medium | 15-20 min |  |
| M064 | Chunked reduction over a monoid | medium | 15-20 min |  |
| M065 | Lookup with a custom equality | medium | 10-15 min |  |
| M066 | Invoice total over trait objects | medium | 15-20 min |  |
| M067 | Higher-order all-satisfy | medium | 10-15 min | M41 |
| M068 | Fold with a caller-supplied invariant | medium | 15-20 min |  |
| M069 | Compose a fee and a tax closure | medium | 15-20 min |  |
| M070 | Binary search with a comparator closure | medium | 15-20 min |  |
| M071 | Memoize a closure | medium | 10-15 min |  |
| M072 | Mark-to-market with zip | medium | 10-15 min |  |
| M073 | Drive a std iterator by hand | medium | 10-15 min |  |
| M074 | A page-range iterator for for-loops | medium | 10-15 min |  |
| H028 | Generic sorted container | hard | 1-1.5 h |  |
| H029 | Sort price levels with a comparator closure | hard | 45-90 min |  |
| H030 | Cache safe under any eviction policy | hard | 45-75 min |  |
| H031 | Composable binary codecs | hard | 1-1.5 h |  |
| H032 | Iterator adapters with a ghost view | hard | 1-2 h |  |
| H033 | A generic runner for transition systems | hard | 1-1.5 h |  |
| H034 | Simplifier correct for every lawful algebra | hard | 1-1.5 h |  |

#### E091 · Closure with a contract

`closure_with_a_contract` · easy · 2-3 min

- **Spec:** Given (frozen, with body) `apply<F: Fn(u64) -> u64>(f: F, x: u64) -> (r: u64) requires f.requires((x,)) ensures f.ensures((x,), r)`. The learner fills `add_tax(p: u64) -> (r: u64) requires p <= 1_000_000 ensures r == p + p / 10` by calling `apply` on a closure literal that carries its own `requires`/`ensures`.
- **Constructs:** closure literal `|x: u64| -> (r: u64) requires .. ensures .. { .. }`, f.requires / f.ensures
- **Notes:** Trap (probed): a closure without an `ensures` clause gives the caller no fact about r, so the postcondition fails. Without `requires x <= 1_000_000` the closure body may overflow. This is the warm-up for M41's closure argument. The spec cannot force the call to apply, so the GOAL asks for it. Stub `0 // TODO`.

#### E092 · Generic min through Ord::cmp

`generic_min_via_ord` · easy · 2-3 min

- **Spec:** `min2<T: Ord + Copy>(a: T, b: T) -> (r: T) requires T::obeys_cmp_spec() ensures (r == a && a.cmp_spec(&b) != Ordering::Greater) || (r == b && a.cmp_spec(&b) == Ordering::Greater)`. A frozen client `min2(3u64, 5u64)` must then be known to equal 3.
- **Constructs:** vstd::std_specs::cmp::OrdSpec, obeys_cmp_spec, cmp_spec, match on core::cmp::Ordering
- **Notes:** Traps (probed): `if a <= b` on a generic T fails, because the PartialOrd operators need obeys_partial_cmp_spec. Exec `a.cmp(&b) == Ordering::Less` also fails, because Ordering's == has no spec, so use match. The stub `a // TODO` fails when a > b. The card shows `use vstd::std_specs::cmp::OrdSpec;`. The card notes that std Ord laws exist in vstd::laws_cmp, but generic non-strict reasoning with them is impractical at the pin, which is why newest_version uses its own trait.

#### E093 · Loop over v.iter() with its ghost index

`iterate_with_a_named_iterator` · easy · 2-3 min

- **Spec:** `all_below(v: &Vec<u64>, k: u64) -> (b: bool) ensures b <==> forall|i: int| 0 <= i < v.len() ==> v[i] < k`, written as `for x in it: v.iter()` with an early `return false`. The invariant is stated through `it.index@`.
- **Constructs:** `for x in it: v.iter()`, it.index@, `*x == v@[it.index@]` inside the body
- **Notes:** This repeats E13's task on purpose: the new construct is the named ghost iterator. An index loop also passes and cannot be banned, so the card frames the task. Stub `false // TODO`.

#### M061 · Counter trait

`counter_trait` · medium · 10-15 min, was M26

- **Spec:** Trait `Counter { spec fn value(&self) -> nat; fn get(&self) -> (r: u64) requires self.value() <= u64::MAX ensures r == self.value(); fn inc(&mut self) requires self.value() < 1000 ensures final(self).value() == old(self).value() + 1; }`. The learner implements it for `Simple { n: u64 }` (value = n) and for `Split { hi: u32, lo: u32 }` (value = hi * 2^32 + lo, with a carry when lo is u32::MAX). Then they write the generic client `inc_twice<C: Counter>(c: &mut C) requires c.value() < 999 ensures final(c).value() == old(c).value() + 2`.
- **Constructs:** trait with spec fn, method contracts inherited by impls, &mut self old/final, generic client using only trait contracts
- **Notes:** Existing problem (verus/medium/M26_counter_trait.rs + solutions/medium), moved unchanged into the topic folder and converted to the §13 folder format. The trap is Split's carry: value < 1000 forces hi == 0, so hi + 1 cannot overflow.

#### M062 · Default method verified once

`trait_default_method` · medium · 10-15 min

- **Spec:** Trait `Sink { spec fn contents(&self) -> Seq<u8>; spec fn cap(&self) -> nat; fn len_exec(&self) -> (n: usize) ensures n == contents.len(); fn cap_exec(&self) -> (n: usize) ensures n == cap; fn put(&mut self, b: u8) requires contents.len() < cap ensures final contents == old contents.push(b), cap unchanged; }`. It also has a default method `put_all(&mut self, xs: &Vec<u8>) -> (k: usize)`, which requires contents.len() <= cap. It ensures k <= xs.len(), cap unchanged, final contents == old contents + xs@.subrange(0, k), and k == xs.len() || final contents.len() == cap. The learner writes the default body, using only the trait's contracts, and implements Sink for `BoundedLog { buf: Vec<u8>, cap: usize }` (contents = buf@, frozen; wf: buf.len() <= cap is part of the impl's contents/cap spec and stated in the GOAL).
- **Constructs:** default method body in a trait, verification against abstract spec fns, loop with subrange invariant, impl inheriting the default
- **Notes:** Modeling: the default body sits inside the trait block, so use the DESIGN §5 split-region convention: one region for the trait header and signatures, then the editable body, then a region for the rest of the trait. Probed p35 (re-run OK). The stub `0 // TODO` fails whenever xs is nonempty and the sink is not full. Trap: the invariant must carry `self.cap() == old(self).cap()` and `contents.len() <= cap`.

#### M063 · Newest version via a total-order trait

`newest_version_total_order` · medium · 15-20 min

- **Spec:** Frozen trait `TotalOrder: Sized { spec fn le(self, other: Self) -> bool; proof fn le_refl(x) ensures x.le(x); proof fn le_trans(x, y, z) requires x.le(y), y.le(z) ensures x.le(z); proof fn le_total(x, y) ensures x.le(y) || y.le(x); fn leq(&self, other: &Self) -> (b: bool) ensures b == self.le(*other); }`. The learner implements it for `Version { major, minor, patch: u16 }` with a frozen lexicographic (semver precedence, no pre-release tags) `le`. They also write `newest<T: TotalOrder + Copy>(v: &Vec<T>) -> (i: usize) requires v.len() > 0 ensures i < v.len(), forall|j| 0 <= j < v.len() ==> v[j].le(v[i as int])`.
- **Constructs:** proof fn laws in a trait, calling T::le_trans / T::le_total from proof blocks in a generic loop, implementing laws for a concrete type
- **Notes:** Probed (p08 max_of). The Version law proofs are nearly automatic. The work is the generic loop: on a new max, assert forall + le_trans; otherwise le_total. This uses its own trait rather than std Ord, because generic non-strict Ord reasoning fails at the pin (reviewer r05) even though strict transitivity is derivable (r04).

#### M064 · Chunked reduction over a monoid

`chunked_reduction_monoid` · medium · 15-20 min

- **Spec:** Frozen trait `Monoid: Sized + Copy { spec fn op(a, b) -> Self; spec fn id() -> Self; proof fn assoc(a, b, c); proof fn id_l(a); proof fn id_r(a); fn combine(a, b) -> (r) ensures r == op(a, b); fn identity() -> (r) ensures r == id(); }` and `spec fn mconcat<M>(s: Seq<M>)`, folded left on drop_last. The learner proves `lemma_mconcat_split<M: Monoid>(a, b) ensures mconcat(a + b) == M::op(mconcat(a), mconcat(b))`. They write `reduce_two_chunks<M: Monoid>(v: &Vec<M>, k: usize) -> (r: M) requires k <= v.len() ensures r == mconcat(v@)`, which must reduce v[..k] and v[k..] separately and combine the two results. They also implement the trait for the newtypes `MaxU8(u8)` and `OrU8(u8)` (spec ops frozen).
- **Constructs:** generic induction proof over a trait's laws, =~= on concatenations, newtype impls, by (bit_vector) for OrU8 laws
- **Notes:** Probed end to end (reviewer r12, 14 verified, about 45 lines). This is the split-independence fact behind parallel and chunked reductions (per-shard partial results). It differs from newest_version: there the laws are used in an exec loop, here they drive an inductive generic lemma. Traps: induct on b's length (drop_last), not a's. bit_vector needs the u8 fields bound to locals first (`let (x, y, z) = (a.0, b.0, c.0)`). The MaxU8 laws are automatic.

#### M065 · Lookup with a custom equality

`custom_equality_lookup` · medium · 10-15 min

- **Spec:** Frozen `pub struct Key { pub id: u32, pub rev: u16 }` and frozen `impl PartialEqSpecImpl for Key` (obeys_eq_spec() = true; eq_spec = ids equal). The learner writes `impl PartialEq for Key`. They write the generic `find<T: PartialEq>(v: &Vec<T>, x: &T) -> (r: Option<usize>) requires T::obeys_eq_spec() ensures r matches Some(i) ==> i < v.len() && v[i].eq_spec(x), r is None ==> forall i !v[i].eq_spec(x)`. They also write the client `find_by_id(v: &Vec<Key>, id: u32) -> (r: Option<usize>)`, with the same shape in terms of `.id`.
- **Constructs:** vstd::std_specs::cmp::{PartialEqSpec, PartialEqSpecImpl}, obeys_eq_spec, eq_spec versus spec ==, generic search loop
- **Notes:** Probed p17, p26 (re-run OK). Trap: in find_by_id the probe Key has an arbitrary rev, so the result is not spec-equal (==) to the probe, only eq_spec-equal. Without the SpecImpl, Key's eq fails a std_specs postcondition. This differs from M02 (plain linear search): the lesson is how vstd specifies std traits.

#### M066 · Invoice total over trait objects

`invoice_over_trait_objects` · medium · 15-20 min

- **Spec:** Frozen trait `LineItem { spec fn cents(&self) -> nat; fn cents_exec(&self) -> (r: u64) ensures r == self.cents(); }`, frozen structs `Flat { cents: u32 }` and `PerUnit { qty: u32, unit_cents: u32 }` with their spec `cents`, and `spec fn total(s: Seq<Box<dyn LineItem>>) -> nat` (recursive on drop_last). The learner writes both cents_exec bodies and `invoice_total(items: &Vec<Box<dyn LineItem>>) -> (r: Option<u64>) ensures r matches Some(t) ==> t == total(items@), r is None ==> total(items@) > u64::MAX`.
- **Constructs:** Box<dyn Trait>, dynamic dispatch of spec and exec methods, checked_add, monotone-prefix helper lemma, nonlinear overflow bound for qty * unit_cents
- **Notes:** Probed p10, p18. Money is in integer cents. Pin quirks: `dyn Fn` is unsupported (re-confirmed), and an unsize coercion inside a body loses later Vec facts (p21, re-confirmed). Any frozen test client therefore builds boxes through helper fns that return Box<dyn LineItem>. The None branch needs a lemma that the total of a prefix is at most the total of the whole.

#### M067 · Higher-order all-satisfy

`higher_order_all_satisfy` · medium · 10-15 min, was M41

- **Spec:** `all_satisfy<F: Fn(u64) -> bool>(v: &Vec<u64>, f: F) -> (b: bool) requires forall|x: u64| f.requires((x,)) ensures b ==> forall i < v.len(): f.ensures((v[i],), true), !b ==> exists i < v.len(): f.ensures((v[i],), false)`. Then `all_small(v: &Vec<u64>) -> (b: bool) ensures b <==> forall i v[i] < 10`, which calls all_satisfy with a closure whose ensures pins its result.
- **Constructs:** closure parameters, f.requires / f.ensures, loop invariant restating closure preconditions, closure literal with contract
- **Notes:** Existing problem (verus/medium/M41_higher_order_all.rs + solutions/medium), moved unchanged into the topic folder and converted to the §13 folder format. Its card explains that f.ensures is a relation, which is why the false case needs a witness clause.

#### M068 · Fold with a caller-supplied invariant

`fold_with_a_caller_invariant` · medium · 15-20 min

- **Spec:** Frozen signature `fold<F: Fn(u64, u64) -> u64>(v: &Vec<u64>, init: u64, f: F, Ghost(inv): Ghost<spec_fn(int, u64) -> bool>) -> (r: u64)`. It requires inv(0, init); f.requires((acc, v[i])) whenever 0 <= i < len and inv(i, acc); and inv(i + 1, r) whenever inv(i, acc) && f.ensures((acc, v[i]), r). It ensures inv(v.len(), r). The learner writes fold, then `max_by_fold(v: &Vec<u64>) -> (m: u64) ensures m == maxs(v@)` (maxs frozen, recursive on drop_last, maxs(empty) = 0). max_by_fold calls fold with a max closure and the ghost invariant `|i, acc| acc == maxs(v@.subrange(0, i))`.
- **Constructs:** Ghost<spec_fn> parameter, quantified closure obligations with triggers, loop invariant re-stating requires, assert forall .. implies .. by in the client
- **Notes:** Probed p22 (re-run OK). This is the pattern for verified higher-order combinators: the caller supplies the invariant. Trap: the client's step obligation fails until it proves `subrange(0, i + 1).drop_last() =~= subrange(0, i)` inside an assert forall. Bind the closure and the ghost invariant with `let` before the call.

#### M069 · Compose a fee and a tax closure

`compose_two_closures` · medium · 15-20 min

- **Spec:** Frozen `compose<F: Fn(u64) -> u64, G: Fn(u64) -> u64>(f: F, g: G) -> (h: impl Fn(u64) -> u64)`. It ensures (1) h.requires((x,)) whenever f.requires((x,)) and every y with f.ensures((x,), y) satisfies g.requires((y,)); and (2) h.ensures((x,), r) ==> exists y. f.ensures((x,), y) && g.ensures((y,), r). The learner writes the returned move closure with its own contract. They also write the client `fee_then_tax(prices: &Vec<u64>) -> (out: Vec<u64>) requires every price <= 1_000_000 ensures out.len() == prices.len(), out[i] == (prices[i] + 50) + (prices[i] + 50) / 10`, which builds one composed closure and applies it in a loop.
- **Constructs:** returning impl Fn, move closures capturing closures, existential intermediate in ensures, nested-forall closure preconditions, loop invariants carrying closure facts
- **Notes:** Probed end to end (reviewer r07). compose's body is a single closure whose contract mirrors compose's ensures (about 4 lines), so the tier comes from the client. The client needs `let ghost fe = fee; let ghost tx = tax;` (or equivalent) and a loop invariant restating the price bound, `forall x <= 1_000_000 ==> h.requires((x,))`, the h.ensures-exists fact and the two closures' functional ensures. No choose is needed: the solver eliminates the existential once the closure ensures are in scope (corrects the draft's trap note).

#### M070 · Binary search with a comparator closure

`binary_search_by_key` · medium · 15-20 min

- **Spec:** `bsearch_by<T, F: Fn(&T) -> Ordering>(v: &Vec<T>, f: F, Ghost(key): Ghost<spec_fn(T) -> int>, Ghost(target): Ghost<int>) -> (r: Option<usize>)`. It requires: f.requires((&v[i],)) for every element; f.ensures((x,), o) ==> o == ord_of(key(*x), target) (ord_of frozen: Less / Equal / Greater by int comparison); and v sorted by key (key(v[i]) <= key(v[j]) for i < j). It ensures Some(i) ==> i < v.len() && key(v[i]) == target, and None ==> forall i key(v[i]) != target. Client: find an `Order { id: u64, lots: u32 }` by id in a Vec sorted by id.
- **Constructs:** closure over &T returning core::cmp::Ordering, Ghost<spec_fn> tie between closure and spec key, match on Ordering, overflow-safe midpoint
- **Notes:** Probed p32 (re-run OK). It overlaps the algorithm of M07 (topic 03), but the lesson is the comparator closure contract and the ghost key. Trap: exec `==` on Ordering has no spec, so match on it. The invariant must restate the quantified closure facts.

#### M071 · Memoize a closure

`memoized_closure` · medium · 10-15 min

- **Spec:** Generic `struct Memo<F: Fn(u64) -> u64> { f: F, cache: Vec<Option<u64>> }` with a frozen `wf`: every x satisfies f.requires, and every cached Some(v) at slot i satisfies f.ensures((i,), v). The learner writes `new(f, n: usize)`, which requires f total and ensures wf, n slots, all None, and field f unchanged. They write `get(&mut self, i: usize) -> (r: u64)`, which requires wf and i < cache.len(). It ensures final wf, old(self).f.ensures((i as u64,), r), cache length unchanged, and final f == old f. They also write a client that memoizes `|x| -> (r) ensures r == x * x % 1000` and proves that two gets of the same slot return equal values.
- **Constructs:** closure stored in a struct field, (self.f)(x), struct invariant quantifying self.f.ensures, &mut self with old/final
- **Notes:** Probed p35 (get re-run OK). Lesson: the cache only promises 'a value f could return'. Two gets agree only because this client's closure ensures is functional, and the cheatsheet contrasts this with a relational closure. Trap: an ensures that mentions a &mut param must say old(self) or final(self).

#### M072 · Mark-to-market with zip

`portfolio_value_with_zip` · medium · 10-15 min

- **Spec:** `portfolio_value(qty: &Vec<u32>, px: &Vec<u32>) -> (r: u64) requires qty.len() == px.len() <= 1000 ensures r == value(qty@, px@)`. qty holds position sizes in lots and px holds prices in integer ticks per lot. value is frozen and recursive on drop_last: the sum of qty[i] * px[i]. The loop must be `for p in it: qty.iter().zip(px.iter())`, with invariants over it.index@.
- **Constructs:** std iterator adapter zip in a for loop, `*p.0 == qty@[it.index@]` / `*p.1 == px@[it.index@]`, prefix invariant via subrange, nonlinear overflow bound
- **Notes:** Probed p04, p34 (zip index facts). Reshaped from the draft's 'Q8.8 dot product', whose fixed-point framing was decorative. The trap is the overflow bound: each product is below 2^64 / 2^10, and the running sum is at most index * (2^32 - 1)^2 < 1000 * 2^64 / 2^10 only if the GOAL fixes the bound. Pick u32 * u32 with len <= 1000 and return u128, OR use u16 inputs with a u64 result. Freeze one: u16 lots, u16 ticks, u64 result, so the sum is at most 1000 * (2^16 - 1)^2 < 2^42, which needs by (nonlinear_arith). An index loop also passes; the GOAL asks for zip.

#### M073 · Drive a std iterator by hand

`scan_a_std_iterator_by_hand` · medium · 10-15 min

- **Spec:** `take_below<'a>(it: &mut std::slice::Iter<'a, u64>, k: u64) -> (n: usize)`. It requires old(it).obeys_prophetic_iter_laws(), old(it).decrease() is Some, and old(it).remaining().len() <= usize::MAX. It ensures: n <= old remaining length; every one of the first n remaining items is below k; and if n is less than the length, item n is at least k and `(*final(it)).remaining() == old(it).remaining().subrange(n + 1, len)`, so exactly the scanned items and the stopper were consumed. If n equals the length, the final remaining is empty. Client: on `v.iter()`, conclude the same facts about v[0..n] and v[n].
- **Constructs:** vstd::std_specs::iter::IteratorSpec, prophetic remaining(), obeys_prophetic_iter_laws, decrease()->Some_0 as termination measure, loop + match it.next(), `(*final(it))` in ensures
- **Notes:** Probed p37 plus the reviewer's consumption clause (r09, verified). Traps (probed): `decreases r0.len() - n` with r0 = it.remaining() is rejected as prophetic, so use `decreases it.decrease()->Some_0` with invariant `it.decrease() is Some`. `final(it).remaining()` is rejected and must be written `(*final(it)).remaining()`; this belongs in the frozen spec and the cheatsheet. The client fact `*it.remaining()[j] == v@[j]` is automatic for a fresh v.iter().

#### M074 · A page-range iterator for for-loops

`page_range_iterator` · medium · 10-15 min

- **Spec:** Frozen `pub struct Pages { pub cur: u64, pub end: u64 }` and frozen npages(cur, end) = if cur <= end then (end - cur) / 4096 else 0. Also frozen: `impl IteratorSpecImpl for Pages` with remaining = Seq::new(npages, |i| (cur + 4096 * i) as u64), laws always on, will_return_none true, decrease = Some(npages), and peek. The learner writes `impl Iterator for Pages { type Item = u64; fn next }`, which must be total. They also write `collect_pages(start: u64, end: u64) -> (r: Vec<u64>) requires start % 4096 == 0, start <= end ensures r.len() == (end - start) / 4096, forall i r[i] == start + 4096 * i && r[i] % 4096 == 0`, using `for p in it: (Pages { cur: start, end })`.
- **Constructs:** vstd::std_specs::iter::IteratorSpecImpl (obeys_prophetic_iter_laws, remaining, will_return_none, decrease, peek), user type in a std for loop, total next without requires
- **Notes:** Probed p27, p36 (re-run OK). Traps: next has no requires, because the laws live only in ensures, so it must guard both `cur > end` and `end - cur < 4096` before advancing. Calling IteratorSpec::remaining inside next's body is a cyclic-definition error. The spec impl needs pub struct and fields and `open spec fn`, and `peek` is a required item.

#### H028 · Generic sorted container

`generic_sorted_vec` · hard · 1-1.5 h

- **Spec:** Frozen TotalOrder trait (as in newest_version, with `TotalOrder: Sized + Copy`) plus `spec fn sorted<T>(s)`, which says le holds for every pair i < j. `struct SortedVec<T: TotalOrder> { v: Vec<T> }` has a closed view to Seq<T> and a closed `wf() = sorted(v@)`. The learner implements four operations. (1) `new` returns an empty, wf container. (2) `insert(&mut self, x)` ensures wf and final@.to_multiset() == old@.to_multiset().insert(x). (3) `contains(&self, x: &T) -> bool` returns true exactly when some element is le-equivalent to x (le both ways), using a binary search via leq. (4) `pop_min(&mut self) -> Option<T>` ensures final wf, returns None exactly when old is empty, and on Some(m), m le every old element and old multiset == final multiset.insert(m). A frozen `Ticket { priority: u8, seq: u32 }` with a given lexicographic TotalOrder impl serves as the client type, and a frozen client inserts three tickets and pops the minimum.
- **Constructs:** generic struct over a law-carrying trait, wf predicate, closed View, Vec::insert/remove, to_multiset with subrange split, law calls inside assert forall, binary search over an abstract order
- **Milestones:**
  1. proof fn lemma_insert_sorted<T: TotalOrder>(s: Seq<T>, i: int, x: T) requires sorted(s), 0 <= i <= s.len(), forall k < i: s[k].le(x), i < s.len() ==> x.le(s[i]) ensures sorted(s.insert(i, x))
  2. proof fn lemma_insert_multiset<T>(s: Seq<T>, i: int, x: T) requires 0 <= i <= s.len() ensures s.insert(i, x).to_multiset() == s.to_multiset().insert(x)
  3. lower-bound loop invariant for contains: everything before lo is strictly below x (le but not ge), everything from hi on is ge x
  4. proof fn lemma_sorted_head_min<T: TotalOrder>(s: Seq<T>) requires sorted(s), s.len() > 0 ensures forall k: s[0].le(s[k]) (uses le_refl at k = 0)
- **Notes:** Probed p14 (re-run: generic insert verifies with le_total + le_trans and lemma_multiset_commutative; only the stubbed contains fails). It uses wf rather than type_invariant, because type_invariant + Vec::insert needs no_unwind (re-confirmed failure). The Ticket impl is given in full, because newest_version already teaches law implementations. Solution path: a linear scan for the insert position, then Vec::insert; a lower-bound binary search followed by one leq check; pop_min = remove(0) plus the head-min lemma. About 100-130 lines. The O(log n) of contains is not enforced.

#### H029 · Sort price levels with a comparator closure

`sort_by_comparator_closure` · hard · 45-90 min

- **Spec:** `sort_by<T: Copy, F: Fn(T, T) -> bool>(v: &mut Vec<T>, le: F, Ghost(sle): Ghost<spec_fn(T, T) -> bool>)`. It requires: total_preorder(sle), a frozen spec fn giving totality (trigger sle(a, b)) and transitivity (multi-trigger sle(a, b), sle(b, c)); le.requires for all arguments; and le.ensures((a, b), r) ==> r == sle(a, b). It ensures sorted_by(final(v)@, sle) (sle holds for every pair i < j) and final(v)@.to_multiset() == old(v)@.to_multiset(). Client: sort a Vec of `Level { price_ticks: u32, lots: u32 }` descending by price (best bid first). The client proves that the closure's spec relation is a total preorder and concludes that the first element has the highest price.
- **Constructs:** comparator closure with relational contract, laws as quantified requires on a Ghost spec_fn, multi-trigger instantiation, in-place swaps on &mut Vec<T>, to_multiset permutation
- **Milestones:**
  1. proof fn lemma_swap_multiset<T>(s: Seq<T>, i: int, j: int) requires 0 <= i, j < s.len() ensures s.update(i, s[j]).update(j, s[i]).to_multiset() == s.to_multiset() (body: broadcast use group_to_multiset_ensures)
  2. inner selection loop: the index m it keeps satisfies sle(v[m], v[k]) for every scanned k (needs totality when the comparator returns false)
  3. outer loop invariant: prefix sorted_by sle, and every prefix element sle every suffix element; after the swap, an assert forall split on b == m
  4. client: proof that the spec relation |a, b| a.price_ticks >= b.price_ticks is a total preorder
- **Notes:** Probed end to end (reviewer r11: selection sort, 4 verified, about 60 lines without the client). Trap found: `broadcast use group_to_multiset_ensures` inside the generic sort body did not discharge the multiset invariant after the two sets; a separate generic swap lemma (milestone 1) did. vstd has no lemma_swap_preserves_multiset. Distinct from H01 (insertion sort on u64): generic T, the comparator as a closure, and laws as quantified preconditions instead of trait proof fns. Stability is not required, and the GOAL says so.

#### H030 · Cache safe under any eviction policy

`cache_generic_over_eviction_policy` · hard · 45-75 min

- **Spec:** Frozen trait `Policy { spec fn wf(&self, cap: nat) -> bool; fn touch(&mut self, slot: usize, Ghost(cap): Ghost<nat>) requires old(self).wf(cap), slot < cap ensures final(self).wf(cap); fn victim(&mut self, Ghost(cap): Ghost<nat>) -> (s: usize) requires old(self).wf(cap), cap > 0 ensures s < cap, final(self).wf(cap); }`. `struct Cache<P: Policy> { slots: Vec<Option<(u64, u64)>>, pol: P }` has a frozen wf: slots.len() > 0, no two Some slots share a key, and pol.wf(slots.len()). Let held(c, p) mean that some slot of c equals Some(p).

The learner writes `get(&mut self, k) -> (r: Option<u64>)`. It ensures final wf and final slots == old slots. Some(v) means held(old, (k, v)); None means no old slot has key k.

They also write `put(&mut self, k, v) -> (evicted: Option<(u64, u64)>)`. It ensures final wf, slot count unchanged, and held(final, (k, v)). It also ensures every final pair is (k, v) or an old pair with a different key, and every old pair with a different key is still held unless it equals evicted. Finally, evicted == Some(p) ==> held(old, p), p.0 != k, and !held(final, p).

They write two policies: `Fifo { next: usize }` and `LruStamps { stamps: Vec<u64>, clock: u64 }` (victim = argmin stamp, touch stamps the slot, saturating clock).
- **Constructs:** generic struct parameterized by a policy trait, Ghost pattern params in trait methods, &mut field method calls on self.pol, parametric safety (holds for every lawful policy), no-duplicate-keys invariant, Option tuples in Vec
- **Milestones:**
  1. fn find_slot(&self, k: u64) -> (r: Option<usize>) ensures Some(i) ==> slots[i] has key k, None ==> no slot has key k
  2. fn free_slot(&self) -> (r: Option<usize>) ensures Some(i) ==> slots[i] is None, None ==> all slots full
  3. put frame: after slots.set(i, Some((k, v))) the only pair lost is old slots[i], which has a different key exactly in the victim case
  4. LruStamps::victim: argmin loop over stamps with invariant m < cap
- **Notes:** Probed (reviewer r10: the Policy trait with Ghost params, LruStamps victim/touch, and Cache::evict_into keeping key uniqueness all verify; uniqueness after set was automatic). The draft's put spec allowed spurious pairs and an unconstrained evicted value, so it was tightened with the 'every final pair is (k, v) or old' and evicted clauses. Boundary: topic 17 proves what LRU itself guarantees. Here the cache's safety must not depend on which slot the policy picks. Domain model: fixed capacity, u64 keys and values, no timing. Solution path: find, then free, then victim, with set and a frame assert-forall. About 120 lines including the two policies. Time lowered because uniqueness is near-automatic.

#### H031 · Composable binary codecs

`codec_composition` · hard · 1-1.5 h

- **Spec:** Frozen trait `Codec: Sized { spec fn enc(self) -> Seq<u8>; spec fn dec(s: Seq<u8>) -> Option<(Self, nat)>; proof fn roundtrip(x, rest) ensures dec(x.enc() + rest) == Some((x, x.enc().len())); proof fn dec_len(s) ensures dec(s) matches Some((_, n)) ==> n <= s.len(); fn encode(&self, out: &mut Vec<u8>) ensures final(out)@ == old(out)@ + self.enc(); fn decode(buf: &Vec<u8>, pos: usize) -> (r: Option<(Self, usize)>) requires pos <= buf.len() ensures match dec(buf@.subrange(pos, len)) { None => r is None, Some((x, n)) => r == Some((x, (pos + n) as usize)) }; }`. The learner implements it for u8, for u16 (little-endian; enc = [x % 256, x / 256] and dec frozen), and generically for `Pair<A: Codec, B: Codec>` (enc = a.enc() + b.enc(); dec chains A then B on the remaining subrange; both frozen). Client: a packet header `Pair<u16, Pair<u8, u16>>` (port, flags, length) encoded into a buffer that already holds a prefix decodes back to itself at the prefix's offset.
- **Constructs:** blanket generic impl over trait-bounded parameters, static trait spec fns (no self), proof obligations composed from component proofs, Seq associativity and subrange-shift reasoning, &mut Vec out-parameter with ghost snapshot
- **Milestones:**
  1. proof fn lemma_subrange_shift(s: Seq<u8>, p: int, n: int) requires 0 <= p, 0 <= n, p + n <= s.len() ensures s.subrange(p, s.len()).subrange(n, s.len() - p) == s.subrange(p + n, s.len())
  2. Pair::roundtrip from A::roundtrip(x.a, x.b.enc() + rest) and B::roundtrip(x.b, rest), with an associativity =~=
  3. Pair::dec_len from A::dec_len(s) and B::dec_len on the remaining subrange
  4. Pair::decode: call A::decode, then B::decode at the returned position, using dec_len so the position stays a valid usize
- **Notes:** Probed end to end (reviewer r01: u16 roundtrip and dec_len, Pair roundtrip, dec_len, encode and the generic exec decode, 8 verified). The draft's probe had only a stubbed decode. In Pair::encode, use `let ghost o = out@;` and assert on `out@` rather than writing final(out) in the body. Boundary with topic 10 (concrete encodings such as LEB128): here the lesson is that a generic impl's proof is assembled from the trait laws of its parameters. Solution path: about 100 lines.

#### H032 · Iterator adapters with a ghost view

`iterator_adapters_on_a_spec_trait` · hard · 1-2 h

- **Spec:** Frozen trait `Iter: Sized { type Item; spec fn inv(&self) -> bool; spec fn rest(&self) -> Seq<Self::Item>; fn next(&mut self) -> (r: Option<Self::Item>) requires old(self).inv() ensures final(self).inv(); if old rest is empty, r is None and rest is unchanged; otherwise r == Some(old rest[0]) and final rest == old rest.drop_first(); }`. Frozen adapter structs, each with its rest and inv:
- `VecIter { v: Vec<u64>, pos }`: rest = v@[pos..].
- `Map<I, F: Fn(I::Item) -> u64>` with `sf: Ghost<spec_fn(I::Item) -> u64>`: rest = inner.rest().map_values(sf); inv requires f total and f.ensures ==> sf.
- `Filter<I: Iter<Item = u64>, P: Fn(&u64) -> bool>` with Ghost sp: rest = inner.rest().filter(sp).
- `Take<I> { inner, n: usize }`: rest = inner.rest().take(n) if n <= len, else inner.rest().

The learner writes every next and `collect<I: Iter<Item = u64>>(it: &mut I) -> (r: Vec<u64>) requires old(it).inv() ensures r@ == old(it).rest()`. A frozen client collects take(3) of filter(even) of a VecIter.
- **Constructs:** user-designed iterator abstraction with non-prophetic ghost view, associated types and Item-equality bounds, generic structs over trait + closure + Ghost<spec_fn>, Seq::filter (opaque) reasoning, loops inside next with decreases on the inner view
- **Milestones:**
  1. proof fn lemma_filter_head(s: Seq<u64>, p: spec_fn(u64) -> bool) requires s.len() > 0 ensures s.filter(p) == if p(s[0]) { seq![s[0]] + s.drop_first().filter(p) } else { s.drop_first().filter(p) }
  2. Filter::next loop invariant: self.inv(), closure and sp fields unchanged, inner.rest().filter(sp) == old(self).rest(), decreases inner.rest().len()
  3. Take::next: return None when n == 0; otherwise delegate and decrement, proving take(n).drop_first() =~= drop_first().take(n - 1) only when n <= len
  4. collect: loop invariant r@ + it.rest() == old(it).rest(), with a ghost snapshot of rest before each next
- **Notes:** Probed end to end (reviewer r06: VecIter, Map, Filter, Take and collect all verify, 10 verified, about 90 lines). Map needs no proof. In Take, the drop/take assert must be guarded by n <= len, or it trips a Seq::take recommends. Why not std IteratorSpec: its remaining() is prophetic and cannot drive decreases (probed), which is the reason to design a non-prophetic view. This differs from M38 (filter evens): here filter is a lazy adapter proved against a ghost view.

#### H033 · A generic runner for transition systems

`verified_runner_for_transition_systems` · hard · 1-1.5 h

- **Spec:** Frozen trait `System { type State; spec fn init(s), next(s, t), inv(s), safe(s); proof fn init_inv(s) requires init(s) ensures inv(s); proof fn next_inv(s, t) requires inv(s), next(s, t) ensures inv(t); proof fn inv_safe(s) requires inv(s) ensures safe(s); fn initial(&self) -> (s) ensures init(s); fn step(&self, s: &State, choice: u8) -> (t) ensures next(*s, t); fn check(&self, s: &State) -> (b: bool) ensures b == safe(*s); }`. The learner writes `run<S: System>(sys: &S, choices: &Vec<u8>) -> (ok: bool) ensures ok`, which executes every choice and checks safety after each step. They also write two instances with frozen init, next and safe; inv is learner-written and must be strictly stronger than safe.
(a) TokenRing3: holder < 3 and crit flags for 3 nodes. Only the holder may enter; any critical node may exit; the token passes to (holder + 1) % 3 only when the holder is out of its critical section. safe means at most one node is critical.
(b) TwoPhaseCommit3: three votes as Option<bool>, each cast once; the coordinator decision is Option<bool>, decided once, with commit only when all votes are Some(true) and abort allowed any time before deciding. Each participant has `applied: Option<bool>`, which it may set only to the current decision. safe means no two participants applied different outcomes, and an applied commit implies every vote is Some(true).
- **Constructs:** associated State type, proof fn members as inductive-invariant obligations, generic exec loop using S::next_inv, choice decoding (choice % 3, choice / 3), stutter steps
- **Milestones:**
  1. run: loop invariant S::inv(s), established with S::init_inv and kept with S::next_inv; check returns true by inv_safe
  2. TokenRing3::inv: each critical node is the holder (which implies at most one is critical)
  3. TwoPhaseCommit3::inv: applied[i] is Some(d) ==> decision == Some(d), and decision == Some(true) ==> every vote is Some(true)
  4. step for both instances: decode choice into (node, action), take the action when enabled, else stutter
- **Notes:** Probed p31 (trait, generic runner, tuple State; re-run 10 verified). The draft's 2PC safety equalled its inductive invariant, so 'inv is learner-written' taught nothing. Per-participant `applied` makes inv a real strengthening of safe. Frozen model: shared state, atomic steps, no network, next includes stuttering (t == s), 3 nodes or participants fixed. Safety only. Lesson: a trait packages a verified-system interface, so one runner works for every system whose impl discharges the obligations. Solution path: about 120 lines, mostly the two instances.

#### H034 · Simplifier correct for every lawful algebra

`law_parametric_simplifier` · hard · 1-1.5 h

- **Spec:** Frozen `enum Expr { Lit(u8), Add(Box<Expr>, Box<Expr>), Mul(Box<Expr>, Box<Expr>) }` and trait `Algebra { type V; spec fn lit(n: u8) -> V; spec fn add(a, b) -> V; spec fn mul(a, b) -> V; proof fn add_zero(a) ensures add(a, lit(0)) == a; proof fn mul_one(a) ensures mul(a, lit(1)) == a; proof fn mul_zero(a) ensures mul(a, lit(0)) == lit(0); exec lit_e / add_e / mul_e(&self, ..) with matching ensures }`. Also frozen: spec `eval::<A>(e)` and spec `simp(e)`, which rewrites bottom-up on the right operand (e + 0 to e, e * 1 to e, e * 0 to 0). The learner writes:
- exec `simplify(e: Expr) -> (r: Expr) ensures r == simp(e)`;
- generic `proof fn simp_preserves<A: Algebra>(e) ensures eval::<A>(simp(e)) == eval::<A>(e)`;
- exec `eval_e<A: Algebra>(alg: &A, e: &Expr) -> (r: A::V) ensures r == eval::<A>(*e)`;
- two instances: Mod256 (V = u8, wrapping add/mul) and Bool (lit(n) = n != 0, add = or, mul = and).
- **Constructs:** generic spec fn parameterized by a trait with an associated type, proof by structural induction generic in the algebra, exec recursion over Box enum with decreases e, trait laws as rewrite justifications
- **Milestones:**
  1. simp_preserves by induction on e: recurse on both children, then call A::add_zero / A::mul_one / A::mul_zero for the rewritten node
  2. exec simplify: simplify both children, then match on the right result (Expr::Lit(0) / Expr::Lit(1)) to choose the rebuilt node
  3. eval_e: recursion with decreases e
  4. Mod256 laws: ((a + 0) % 256), ((a * 1) % 256), ((a * 0) % 256), with spec ops matching wrapping_add / wrapping_mul
- **Notes:** Probed p33 (re-run: generic simp_ok, exec simplify on Box patterns and a Bool instance all verify). Lesson: correctness is proved once for every lawful algebra. A 'node count' algebra cannot implement the trait, because add_zero fails, and the cheatsheet points this out. Boundary: Lean topic 03's constant folding is over one fixed semantics. Solution path: about 90-120 lines.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| trait with spec fn + exec method contracts, generic client (M26 shape) | yes | p08_traits.rs / p25.rs: `trait Buf { spec fn len(&self) -> nat; fn len_exec(&self) -> (r: usize) ensures r == self.len(); }`, impl using plain `spec fn` -> verified |
| open spec fn in impl of private trait | **no** | error: function is marked `open` but not marked `pub`; use plain `spec fn` (p08) |
| proof fn members of a trait as laws (refl/trans/total), called generically as T::le_trans(..) | yes | p08_traits.rs `trait TotalOrder: Sized { spec fn le(self, other: Self) -> bool; proof fn le_trans(x: Self, y: Self, z: Self) requires x.le(y), y.le(z) ensures x.le(z); ...}`; generic max_of<T: TotalOrder + Copy> verified |
| trait default method with contract (loop over trait contracts) | yes | p35.rs default `fn put_all(&mut self, xs: &Vec<u8>) -> (k: usize) ... { while k < xs.len() && self.len_exec() < self.cap_exec() invariant ... }` -> re-run by reviewer: 3 verified, 0 errors |
| associated type, associated const, supertrait | yes | p08_traits.rs `trait Shape { type Unit; const SIDES: u64; ... }`, `trait Named: Shape`, `assert(Sq::SIDES == 4)` verified |
| Ghost<nat> pattern parameter in trait methods; generic struct calling &mut self.pol methods | yes | reviewer r10_policy.rs: `fn victim(&mut self, Ghost(cap): Ghost<nat>) -> (s: usize) requires old(self).wf(cap), cap > 0 ensures s < cap, final(self).wf(cap);` + `Cache<P: Policy>` calling `self.pol.victim(Ghost(self.slots.len() as nat))`, then `self.slots.set(s, Some((k, v)))` keeping key uniqueness -> 4 verified, 0 errors |
| user iterator trait with associated Item, Map/Filter/Take adapters, generic collect | yes | reviewer r06_adapters.rs: `struct Filter<I: Iter<Item = u64>, P: Fn(&u64) -> bool> { inner: I, p: P, sp: Ghost<spec_fn(u64) -> bool> }`, next with an inner loop `decreases self.inner.rest().len()` + head lemma; `Take<I>` rest uses `r.take(self.n as int)` (Seq::take exists); `collect<I: Iter<Item = u64>>` with invariant `r@ + it.rest() == old(it).rest()` -> 10 verified, 0 errors |
| Seq::filter head lemma | yes | p29_filter.rs `Seq::filter_distributes_over_add(seq![s[0]], s.drop_first(), p); reveal_with_fuel(Seq::filter, 2);` verified (re-used in r06) |
| blanket generic impl Codec for Pair<A: Codec, B: Codec> including exec decode | yes | reviewer r01_codec_decode.rs: u16 (enc `seq![(self % 256) as u8, (self / 256) as u8]`) roundtrip + dec_len, Pair roundtrip, Pair::dec_len, Pair::encode, and Pair::decode calling `A::decode(buf, pos)` then `B::decode(buf, p1)` with `A::dec_len` and a subrange-shift assert -> 8 verified, 0 errors (the draft's p30 had only stubbed decode) |
| ghost snapshot instead of final(out) inside an exec body | yes | r01: `let ghost o = out@; self.a.encode(out); self.b.encode(out); assert(out@ =~= o + self.enc());` verified |
| final(x).method() in ensures for a non-self &mut param | **no** | r09: `final(it).remaining()` -> error: The result of `final` must be dereferenced (either explicitly, as in `*final(x)` ...); `(*final(it)).remaining() == old(it).remaining().subrange(n + 1, ..)` verified (3 verified) |
| trait with associated State type + proof-obligation proof fns + generic runner | yes | p31_sys.rs `trait System { type State; spec fn inv(s: Self::State) -> bool; proof fn next_inv(..); fn step(&self, s: &Self::State, choice: u8) -> (t: Self::State) ensures Self::next(*s, t); }`, `fn run<S: System>(..) -> (ok: bool) ensures ok` -> re-run: 10 verified |
| generic spec fn eval::<A>(e) over Box enum; generic induction using trait laws; exec simplify on Box patterns | yes | p33_alg.rs re-run: 6 verified, 0 errors |
| dyn Trait (single trait) with spec fn dispatch | yes | p09/p10 `fn use_box(b: Box<dyn Area>) -> (r: u64) requires b.a() < 100 ensures r == b.a() { b.get() }` verified; p18 total_exec over &Vec<Box<dyn Shape>> verified |
| Box<dyn Fn(u64) -> u64> | **no** | reviewer r08_dynfn.rs: `fn call_box(f: Box<dyn Fn(u64) -> u64>, x: u64)` -> error: The verifier does not yet support the following Rust feature: dyn with more that one trait |
| Vec<Box<dyn T>> facts after unsize coercion in body | **no** | p21.rs re-run: `let b: Box<dyn Shape> = s; v.push(b); assert(v@.len() == 1)` -> assertion failed; the same push of a value from `fn mk_box() -> (b: Box<dyn Shape>) ensures b.area() == 9` verifies, including `v@[0].area() == 9` |
| closures with requires/ensures, f.requires / f.ensures | yes | p06_closures.rs `fn apply<F: Fn(u64) -> u64>(f: F, x: u64) -> (r: u64) requires call_requires(f, (x,)) ensures call_ensures(f, (x,), r) { f(x) }` verified; p34 `requires f.requires((x,)) ensures f.ensures((x,), r)` form verified |
| closure without ensures gives no result fact (trap) | yes | p34_easy.rs re-run: add_tax_bad -> postcondition not satisfied at 9:68; add_tax with `\|x: u64\| -> (r: u64) requires .. ensures r == x + x / 10` verified |
| closure capturing a mutable variable | **no** | error: Verus does not currently support closures capturing a mutable reference for variables of any mode (p15) |
| returning impl Fn from compose + client loop without choose | yes | reviewer r07_compose.rs: compose (p25 shape) + `fee_then_tax` with `let h = compose(fee, tax);` for loop invariant restating `forall\|x: u64\| x <= 1_000_000 ==> #[trigger] h.requires((x,))`, the h.ensures-exists fact, ghost copies `let ghost fe = fee;` with `fe.ensures ==> y == x + 50`, and the prices bound -> 3 verified, 0 errors; no choose needed, existential elimination is automatic. Without restating the prices bound and closure facts in the invariant, h.requires fails |
| closure stored in a generic struct field, called as (self.f)(x), wf quantifying self.f.ensures | yes | p35.rs Memo<F: Fn(u64) -> u64>::get re-run: verified |
| Ghost<spec_fn> parameter (caller-supplied invariant) for fold | yes | p22_fold.rs re-run: 4 verified, 0 errors |
| closure returning core::cmp::Ordering, matched in exec; spec_fn key tie; multi-trigger laws on spec_fn | yes | p32.rs re-run: 5 verified, 0 errors |
| exec == on Ordering | **no** | p11: `a.cmp(b) == core::cmp::Ordering::Less` -> postcondition not satisfied; `match a.cmp(b) { Ordering::Less => true, _ => false }` verified |
| generic sort_by with comparator closure and total_preorder requires on Ghost spec_fn | yes | reviewer r11_sortby.rs: selection sort `sort_by<T: Copy, F: Fn(T, T) -> bool>(v: &mut Vec<T>, le: F, Ghost(sle): Ghost<spec_fn(T, T) -> bool>)` with multi-trigger transitivity, `ensures sorted_by(final(v)@, sle), final(v)@.to_multiset() == old(v)@.to_multiset()` -> 4 verified, 0 errors after adding a separate generic swap-multiset lemma (broadcast use inside the sort body alone left the multiset invariant failing) |
| vstd::seq_lib::lemma_swap_preserves_multiset | **no** | r11: error[E0425]: cannot find function `lemma_swap_preserves_multiset` in module `vstd::seq_lib`; use `broadcast use vstd::seq_lib::group_to_multiset_ensures;` inside a learner lemma (E31/H01 shape) |
| std Ord / PartialEq / Clone specs for generic T | yes | p11_std.rs: `use vstd::std_specs::cmp::{PartialEqSpec, PartialOrdSpec, OrdSpec};` `requires T::obeys_cmp_spec()` + match on cmp; `requires T::obeys_eq_spec() ensures r == a.eq_spec(b)` verified |
| generic strict transitivity for std Ord via vstd::laws_cmp | yes | reviewer r04_ordtrans.rs: `requires vstd::laws_cmp::obeys_cmp::<T>(), a.cmp_spec(&b) == Less, b.cmp_spec(&c) == Less ensures a.cmp_spec(&c) == Less { reveal(vstd::laws_cmp::obeys_cmp_ord); reveal(vstd::laws_cmp::obeys_cmp_partial_ord); reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties); }` verified; requires is not vacuous (assert(false) fails); `broadcast use vstd::laws_cmp::group_laws_cmp; assert(obeys_cmp::<u64>())` verified. Corrects the draft's 'uninterpreted, not derivable'. laws_cmp::obeys_cmp_spec is deprecated (renamed obeys_cmp) |
| generic non-strict transitivity (cmp_spec != Greater) and reflexivity for std Ord | **no** | reviewer r05_ordmax.rs: the same three reveals do not prove `a.cmp_spec(&b) != Greater && b.cmp_spec(&c) != Greater ==> a.cmp_spec(&c) != Greater`, nor `v[0].cmp_spec(&v[0]) != Greater` -> postcondition / invariant failures. Generic std-Ord algorithms stay impractical, so the topic keeps its own TotalOrder trait |
| generic min2 via Ord::cmp vs `<=` on generic T (trap) | yes | p34_easy.rs re-run: min2 with `match a.cmp(&b) { Ordering::Greater => b, _ => a }` and `min2(3u64, 5u64) == 3` verified; min2_bad (`if a <= b`) postcondition fails at 18:13 |
| user PartialEq impl with custom eq_spec | yes | p26.rs re-run: `impl PartialEqSpecImpl for Key { open spec fn obeys_eq_spec() -> bool { true } open spec fn eq_spec(&self, other: &Key) -> bool { self.id == other.id } }` + `impl PartialEq for Key` -> 2 verified |
| Clone on generic T: Copy gives equality | **no** | p24_clone.rs clone_copy<T: Copy>(x) ensures y == *x { x.clone() } fails; use Copy (`*x`) instead |
| for x in it: v.iter() with it.index@, and std adapters rev / zip / map / filter / skip in for loops | yes | p01_iter.rs `assert(*x == v@[it.index@ as int])`; p04/p34 zip `assert(p.0 == a@[it.index@ as int])` verified |
| manual it.next() loop with remaining() / obeys_prophetic_iter_laws(), decreases it.decrease()->Some_0 | yes | p37_manual.rs re-run: 3 verified; reviewer r09 adds a consumption ensures `(*final(it)).remaining() == old(it).remaining().subrange(n + 1, ..)` -> verified with the same loop |
| prophetic remaining() in decreases | **no** | error: prophetic value not allowed for 'decreases' clause (p37) |
| implementing std Iterator for a user struct without IteratorSpecImpl | **no** | p02/p03: postconditions std_specs/iter.rs:38-53 fail; `impl IteratorSpec for X` conflicts with blanket impl |
| user std Iterator via IteratorSpecImpl, usable in for loops | yes | p36_pages.rs re-run: 3 verified; `use vstd::std_specs::iter::IteratorSpecImpl;` with open spec fns obeys_prophetic_iter_laws / remaining / will_return_none / decrease / peek (peek required), `for p in it: (Pages { .. })` |
| #[verifier::type_invariant] on generic container with &mut Vec field | **no** | p13_sorted.rs re-run: 2x error: cannot show this call will not unwind, in function marked 'no_unwind' |
| generic sorted insert with laws + to_multiset (wf, not type_invariant) | yes | p14_sorted_wf.rs re-run: insert verifies (2 verified); the only error is the deliberately stubbed `contains` returning false |
| generic monoid split lemma + chunked reduction + OrU8 laws by bit_vector | yes | reviewer r12_monoid.rs: `lemma_mconcat_split<M: Monoid>(a, b) decreases b.len()` with `(a + b).drop_last() =~= a + b.drop_last()` and M::assoc; reduce_range loop; `#[derive(Clone, Copy)] struct OrU8(u8)` laws via `let (x, y, z) = (a.0, b.0, c.0); assert((x \| y) \| z == x \| (y \| z)) by (bit_vector);` -> 14 verified, 0 errors |
| generic broadcast proof fn over a trait | yes | p18_dynvec.rs `broadcast proof fn mono_b<T: Mono>(x: int, y: int) requires x <= y ensures #[trigger] T::f(x) <= #[trigger] T::f(y) { T::mono(x, y); }` accepted |

**Open questions for the topic pilot:**

- Std Ord in generic code: strict transitivity is derivable at the pin by revealing obeys_cmp_ord, obeys_cmp_partial_ord and obeys_partial_cmp_spec_properties under `requires vstd::laws_cmp::obeys_cmp::<T>()` (reviewer r04). Non-strict transitivity and reflexivity of `cmp_spec != Greater` were not (r05). The topic keeps its own TotalOrder trait. Is a std-Ord easy or medium wanted later, built only on strict reasoning?
- Guide step/probe format (DESIGN §13) for closures: check that toggling a closure's `ensures` (an `// ◀` step) gives a stable, single error that guide_sync.py can match. The same check is needed for prophetic-iterator errors, whose output names std_specs/iter.rs lines rather than learner source.
- Several mediums (closure_with_a_contract, fold, compose, portfolio_value_with_zip, iterate_with_a_named_iterator) cannot force the intended helper or iterator form. Should the checker gain a 'REQUIRED:' card line (the inverse of BANNED), or is GOAL-only guidance accepted?
- Unsize coercion quirk (p21, re-confirmed): after `let b: Box<dyn T> = s` in a body, Vec::push gives no length fact. This may be a Verus bug worth reporting upstream. invoice_over_trait_objects avoids it with helper constructors.
- Topic size is 14 mediums against a target of about 12. Each teaches a distinct construct, so none was cut. If the coordinator wants 12, memoized_closure and portfolio_value_with_zip are the most mergeable.
- verified_runner_for_transition_systems (2PC + token ring, shared-state atomic steps) should be checked against Verus 08 (concurrency) and Dafny 11 (distributed protocols) once those catalogs exist, to avoid teaching 2PC twice. Here the lesson is the trait-packaged inductive-invariant interface, not the protocol.

<details><summary>Reviewer's changes to the draft</summary>

- features_checked: corrected 'generic transitivity for std Ord' from false to true for strict transitivity (r04: reveal obeys_cmp_ord + obeys_cmp_partial_ord + obeys_partial_cmp_spec_properties under laws_cmp::obeys_cmp). Added a false entry for non-strict / reflexive reasoning (r05). Noted that laws_cmp::obeys_cmp_spec is deprecated (renamed obeys_cmp). The libraries text was updated to match.
- features_checked: added a verified generic exec Pair::decode (r01). The draft's codec probe had decode stubbed, so the hard problem's core exec step was unverified.
- features_checked: added `(*final(it)).remaining()` (r09). Plain `final(it).remaining()` is a hard error. Also added a modeling rule on writing final in ensures and on ghost snapshots in bodies, which resolves the draft's open question about final(out) inside a proof block.
- features_checked: added the Filter/Take/collect adapters (r06, 10 verified; Seq::take exists), Ghost-pattern params in trait methods plus the generic policy cache (r10), the generic comparator sort_by (r11), and the monoid split lemma plus chunked reduce plus OrU8 bit_vector laws (r12). Each hard problem now has a probed solution path.
- features_checked: lemma_swap_preserves_multiset does not exist in vstd::seq_lib. In a generic sort, `broadcast use group_to_multiset_ensures` in the body did not discharge the multiset invariant; a separate swap lemma did. Recorded as a trap in sort_by's notes and milestone 1.
- features_checked: re-ran the draft's key probes (p13, p14, p21, p22, p26, p31, p32, p33, p34, p35, p36, p37) and re-confirmed dyn Fn unsupported (r08). Corrected the p14 evidence: insert verifies and the only failure is the stubbed contains.
- compose_two_closures: removed the wrong trap 'client must show the intermediate y is unique / use choose'. The probe shows existential elimination is automatic. The real trap is restating the price bound and the closure facts in the loop invariant, plus ghost copies of the moved closures.
- dot_product_with_zip reshaped to portfolio_value_with_zip (quantities x prices in integer ticks). The Q8.8/Q16.16 framing was decorative arithmetic. The overflow regime is frozen to u16 inputs, a u64 result and len <= 1000.
- scan_a_std_iterator_by_hand: added a consumption clause on `(*final(it)).remaining()`, so the spec pins exactly how much of the iterator was consumed (probed).
- cache_generic_over_eviction_policy: tightened put, which allowed spurious new pairs and an unconstrained evicted value. Added 'every final pair is (k, v) or an old pair', the evicted clauses, and 'get leaves slots unchanged'. Time lowered to 45-75 min, because key uniqueness after set was automatic in the probe.
- verified_runner_for_transition_systems: reshaped TwoPhaseCommit3 with per-participant `applied` outcomes, because the draft's inv equalled safe and taught no strengthening. Fixed the modeling rule that referred to this problem as 'H06', which is the existing BST map.
- generic_sorted_vec: the Ticket TotalOrder impl is now given (frozen), since newest_version already teaches law implementations. Tightened the pop_min statement to final wf and old multiset == final multiset.insert(m).
- sort_by_comparator_closure: time set to 45-90 min (a probed solution is about 60 lines). The client domain is now an explicit best-bid-first sort with a conclusion about the first element.
- counter_trait (M26): statement aligned with the actual file (`requires self.value() < 1000`, `inc_twice requires c.value() < 999`). M41's statement checked against its file. Both absorbed problems are present with correct IDs and titles.
- Minor precision fixes: page_range npages handles cur > end and next must guard it; memoized new/get ensure the f field is unchanged; bsearch ord_of and sortedness are made explicit; iterator_adapters gains a frozen client and a note distinguishing it from M38.

</details>

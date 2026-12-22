# Verus 06 · Heap data structures

Catalog section for `verus/medium|hard/06_heap_data_structures/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E094, E095, E096, M076. Learner on M076: solved on verifier run 1 of 10 (runs 2-9 tested checkpoints, run 10 a final pass), no hints, about 10-15 min. Both checkpoints it tested matched.)

- **No channel, crash or leakage model.** Everything is sequential and safety-only (Modeling rules). Each "state" is a frozen data type plus a frozen view. Ensures name `&mut` states `old(x)` / `final(x)`, never a bare `x`. Repeat these frozen shapes verbatim:
  - Heap: `spec fn parent(i: int) -> int { (i - 1) / 2 }`, and `spec fn is_heap(s: Seq<u64>) -> bool { forall|i: int| 0 < i < s.len() ==> #[trigger] s[parent(i)] <= #[trigger] s[i] }`. Heap problems call E094's `lemma_root_min(s, i)` (`decreases i`) rather than reproving it.
  - Box list (new problems): `struct Node { val: u64, next: Option<Box<Node>> }` and `spec fn lv(l: Option<Box<Node>>) -> Seq<u64>` with `decreases l` (None => `seq![]`, Some(n) => `seq![n.val] + lv(n.next)`). M075 keeps its migrated `enum List`/`to_seq` unchanged. Do not mix the two names.
  - PPtr: `PPtr<u64>` with `PointsTo<u64>`. Parameters are `Tracked(perm): Tracked<&PointsTo<_>>` or `Tracked<&mut PointsTo<_>>`. A returned cell is `(PPtr<_>, Tracked<PointsTo<_>>)`, read in ensures as `r.0`, `r.1@`. A `&mut` permission's ensures restate `final(perm).pptr() == p` and `final(perm).is_init()`, because callers learn only what the ensures say.
  - HashMap: `m: &mut HashMap<u64, u64>`, specified only through `m@` using `m@.dom().contains(k)` and `m@[k]`. A value computed in int is cast back with `as u64`, and the requires makes that cast exact.
- **Files.** Header `// ID | Title | time | tags`, then GOAL, an optional `// BANNED: a, b`, GUIDE, one `/* SKELETON · fn */` per learner item, frozen items in `// BEGIN SPEC`/`// END SPEC`, then `} // verus!`, then HINTS H1–H3.
  - Imports are named, never globs: `use vstd::prelude::*;`, `use vstd::simple_pptr::{PPtr, PointsTo};`, `use std::collections::HashMap;`.
  - Easy problems go in flat `verus/easy/`. Mediums and hards go in `verus/{medium,hard}/06_heap_data_structures/<ID>_<slug>/`. The ANNOTATION_EFFECTS link is `../../` from an easy folder and `../../../` from deeper ones.
  - Stubs: `0 // TODO`, a valid placeholder such as `PPtr::new(0) // TODO`, `{}` for unit fns.
  - The solution carries `// WHY:` comments on the subtle asserts.
- **BANNED.** A banned word also bans the spec method of the same name: banning `get` rules out `Map::get`, so specs write `m@[k]`. M076 bans `take, replace, swap, new` to force in-place mutation. A PPtr problem must never ban `new`, since that blocks `PPtr::new`. When the spec cannot force the intended construct, ban the alternatives and say why in the GOAL.
- **SKELETON.** Numbered steps, each ending with its entry tag (`R2`, `R1, R2`). Close with `Checkpoints (measured on the solution).` followed by: the deletion, the quoted Verus message, and the clause it points at. Use that heading text exactly; E095 wrote "Checkpoint", so standardize on the plural. Say which facts arrive "by itself" (M076: the connection from `*final(l)` to `*final(node.next)`).
- **Calibration (learner finding).** M076 was "W1 plus the R3 assert": its SKELETON and H3 gave both asserts verbatim, so the exercise taught little.
  - In later mediums, a W entry must not be the exercise with one operator swapped.
  - The SKELETON gives each assert's role and entry, and leaves at least one formula (an index-shift/`drop_first` assert, a loop invariant) for the learner to derive.
- **Guide placeholders** (never the problem's nouns or names; guides use `u32` where problems use `u64`):
  - E094: `back2(i) = i - 2`, `rises_by_twos(s)`.
  - E095: `q`/`pq`, with `r1_is_zero`, `r2_reset`, `r3_clear_odd`, `r4_new` (7), `r5_set_one`/`r5_use`, `w1_fresh_even`.
  - E096: a points table `HashMap<u64, u32>` (player to points), joining with 100, capped at 1000.
  - M076: `struct Cell { n: u32, rest: Option<Box<Cell>> }` with `nums(c)`.
  - Later Box-list guides may reuse Cell/nums. Heap, PPtr-list and hash-table guides pick new everyday objects. Layout is the same as topics 04 and 05: Part R `rk_…` with `// ◀ Rk`, probes `// ? `, Part W `wk_…`.
- **Output length (learner friction).** Plain `./check verus ID` prints only the last 25 lines. Auto-trigger "low confidence" notes fill that tail and cut off the `error:` kind.
  - Every cheatsheet's "Reading the verifier output" keeps M076's two rows: rerun with `./check -v verus ID`, and "trigger notes are not errors".
  - The guide's HOW TO USE block should also mention `./check -v verus ID` for trying problem.rs checkpoints, together with topic 04's "edit problem.rs in place, save, undo" line.
  - Prefer explicit `#[trigger]` in frozen foralls (as E094 does) to suppress the notes. If you add one, re-measure the checkpoints.
- **Measured facts (cite these, don't re-probe):**
  - Spec `/` floors: `parent(0) == -1`. On an int measure, a call missing its `if i > 0` guard gives "could not prove termination" and "precondition not satisfied". Passing `(i - 1) / 2` instead of `parent(i)` never fires `is_heap`: "postcondition not satisfied". E094's empty body gives "postcondition not satisfied", not rlimit.
  - `borrow` needs `pptr() == p` and `is_init()`. `write` needs only `pptr() == p`. `free` needs an empty cell (tree: `mem_contents() is Uninit`), so call `take` first, or use `into_inner`. `PointsTo` comes only from `PPtr::new`/`PPtr::empty()`. Trees print `perm.addr() == p.0`, `mem_contents() is Init`, `mem_contents().0`, `mut_ref_current`/`mut_ref_future`.
  - `m.entry(k).or_insert(v0)` returns `&mut V`. `*r = e` gives `m@ == old(m)@.insert(k, e)` once `r` is dead (prophecy). Any spec mention of `m` while `r` is live is E0502. Writing to a copy leaves the map unchanged. With `u64` keys no `broadcast use` is needed; adding it fails the necessity check. A failed whole-Map postcondition shows no ✘ tree ("datatype is opaque here").
  - `&mut` list recursion:
    - `decreases *l` (`decreases l` is an internal error). Without it: "recursive function must have a decreases clause" before verification.
    - Inside the `Some(node)` arm write `*old(l)`, not `*l` (borrow error).
    - The head bound needs `assert(lv(*old(l))[0] == node.val)`; without it, overflow on `node.val + 1`.
    - The tail bound needs `assert(lv(node.next) =~= lv(*old(l)).drop_first())`; without it, "precondition not satisfied" at the call.
    - Nothing is needed after the call.
    - In spec code, Box is transparent and `old(l)->0.rest` parses.
- **Catalog drift (coordinator).**
  - E094 note: the empty body gives "postcondition not satisfied", not rlimit.
  - E095 as built has three fns, `read`, `incr` and `alloc_inc` (R1–R5, W1), with a named import, not `use vstd::simple_pptr::*`.
  - E096 as built uses `entry().or_insert()` with `BANNED: get, remove`, not get + insert.
  - M076 as built uses `decreases *l` (not the old view length) and `BANNED: take, replace, swap, new`.

Source files: /home/leobwang/code/learn/fv-mini-ex/verus/easy/E094_heap_root_is_min/, /home/leobwang/code/learn/fv-mini-ex/verus/easy/E095_pptr_alloc_and_read/, /home/leobwang/code/learn/fv-mini-ex/verus/easy/E096_hashmap_add_to_entry/, /home/leobwang/code/learn/fv-mini-ex/verus/medium/06_heap_data_structures/M076_increment_list_in_place/, /home/leobwang/code/learn/fv-mini-ex/plan/catalog/verus/06_heap_data_structures.md


**Scope:** Verified heap-allocated and pointer-linked data structures in Verus: Box-owned lists and trees with recursive views, a binary heap on Vec, index-linked arena lists, lists linked with vstd::simple_pptr pointers whose permissions sit in a tracked map, and hash tables (std HashMap through its Map view, separate chaining, open addressing). Every structure is specified against an abstract Seq/Set/Map/Multiset view. Boundaries: topic 04 owns View/type_invariant/well_formed as language features on flat structs (M16, M30, H04 ring buffer). Topic 07 owns tokens, PCell and ghost resources that are not data structures. Topic 13 owns on-disk storage structures (B+-tree, LSM, slotted pages).

**Libraries and features:** vstd::prelude (Seq incl. reverse/remove/drop_first, Set, Map, Multiset, Box/Option specs, Vec specs incl. IndexMut), vstd::seq_lib::group_to_multiset_ensures, vstd::arithmetic::div_mod::{lemma_mod_bound, lemma_small_mod, lemma_mod_add_multiples_vanish}, vstd::simple_pptr::{PPtr, PointsTo}, vstd::map tracked API (Map::tracked_empty, tracked_insert, tracked_remove, tracked_borrow, Map::tracked_map_keys as an associated fn, Map::new(Set, closure), Set::range), vstd::modes::tracked_swap, std::collections::HashMap with its view m@ : Map<K,V> (vstd::std_specs::hash), Tracked<T>/Ghost<T> struct fields, std::mem::swap (std::mem::replace is NOT supported)

**Modeling rules** (every problem in this topic states these):

- Element, key and value types are u64. No generics, so every spec reads without trait bounds.
- Every structure has a frozen abstraction (view): a Seq for lists, queues and stacks; a Set or inorder Seq for BST keys; a Map or a Map-like spec predicate for hash tables; to_multiset for heaps. Operations are specified only against the view and the frozen well_formed predicate, never against the concrete layout alone.
- well_formed is frozen in every problem (it lives in the spec region). Hards freeze it too; the learner finds loop invariants and helper lemmas. Writing the representation invariant is H04's lesson in topic 04, not this topic's.
- Heaps are min-heaps on Vec<u64> with frozen index functions parent(i) = (i - 1) / 2 and children 2i+1, 2i+2. is_heap(s) means s[parent(i)] <= s[i] for every 0 < i < |s|. A heap operation states BOTH the heap property AND to_multiset preservation (insert x / remove r).
- Hash tables use a frozen hash: home slot or bucket = k % cap, with cap = table length > 0 fixed at construction. Open addressing is linear probing: probe(k, d, cap) = (k % cap + d) % cap. No resizing, no tombstones, no deletion unless the GOAL says so. std HashMap is used only through its m@ view, never its internals.
- "Not found" always means absent from the whole abstract structure (all buckets, all slots, the whole view), not just from the slots scanned.
- Pointers are vstd::simple_pptr::PPtr<T> only (no raw pointers, no unsafe). Ownership of a node is a PointsTo<T> permission. A collection of nodes is Tracked<Map<nat, PointsTo<Node>>> keyed by position in a Ghost<Seq<PPtr<Node>>>. Freeing consumes the permission (free needs an uninitialized permission, so take first). Leaks are not modeled.
- Arena (index-linked) lists store nodes in a Vec<Node> with usize links and NIL = usize::MAX. The logical order is a frozen Ghost<Seq<usize>> field. A handle is an arena index. well_formed includes nodes.len() < usize::MAX, because Verus does not otherwise know that a valid index differs from NIL. O(1) claims are informal: complexity is never a theorem.
- Size counters and cached lengths are usize/u64 with an explicit precondition bound (len < usize::MAX, or sizes < u64::MAX). Index arithmetic that can overflow (2k+2, h+d) is guarded by a frozen bound such as len < usize::MAX / 2.
- Safety only: functional correctness against the view, invariant preservation, no overflow. No liveness, no complexity theorems.
- Fixed small instance first: the PPtr track starts with exactly three nodes (a -> b -> c) before the general tracked-map stack and queue.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E094 | Heap root is the minimum | easy | 2-3 min |  |
| E095 | Allocate, write and read through a PPtr | easy | 2-3 min |  |
| E096 | Add to a HashMap entry | easy | 2-3 min |  |
| M075 | Boxed linked list | medium | 10-15 min | M27 |
| M076 | Increment every node in place | medium | 10-15 min |  |
| M077 | In-order traversal of a BST is sorted | medium | 15-20 min |  |
| M078 | BST rotation preserves order | medium | 15-20 min |  |
| M079 | Binary heap push by sift-up | medium | 15-20 min |  |
| M080 | Walk an arena-index linked list | medium | 15-20 min |  |
| M081 | Three-node PPtr list | medium | 10-15 min |  |
| M082 | PPtr stack with a tracked permission map | medium | 15-20 min |  |
| M083 | Histogram in a HashMap | medium | 15-20 min |  |
| M084 | Separate-chaining hash table | medium | 15-20 min |  |
| M085 | Open-addressing lookup with linear probing | medium | 15-20 min |  |
| H035 | Linked stack | hard | 45-90 min | H05 |
| H036 | BST map | hard | 1-2 h | H06 |
| H037 | Order-statistic tree: select and rank | hard | 1-2 h |  |
| H038 | Binary heap: pop-min and heapify | hard | 45-90 min |  |
| H039 | Arena doubly linked list with O(1) unlink | hard | 1-2 h |  |
| H040 | Linked queue with head and tail PPtrs | hard | 1-2 h |  |
| H041 | Open-addressing hash map insert | hard | 1-2 h |  |
| H162 | Expression compiler to a stack machine | hard | 45-75 min |  |

#### E094 · Heap root is the minimum

`heap_root_is_min` · easy · 2-3 min

- **Spec:** Given the frozen spec fns parent(i: int) -> int = (i - 1) / 2 and is_heap(s: Seq<u64>) := forall|i: int| 0 < i < s.len() ==> s[parent(i)] <= #[trigger] s[i], prove proof fn lemma_root_min(s: Seq<u64>, i: int) requires is_heap(s), 0 <= i < s.len() ensures s[0] <= s[i], decreases i (frozen).
- **Constructs:** induction along the parent chain (recursive proof fn call on parent(i)), heap index function, decreases on an int index
- **Notes:** Probe p7_heap.rs: the empty body fails (rlimit exceeded); `if i > 0 { lemma_root_min(s, parent(i)); }` closes it. Every later heap problem calls this lemma. Trap: parent(i) < i only for i > 0.

#### E095 · Allocate, write and read through a PPtr

`pptr_alloc_and_read` · easy · 2-3 min

- **Spec:** fn alloc_inc(x: u64) -> (r: (PPtr<u64>, Tracked<PointsTo<u64>>)) requires x < u64::MAX ensures r.1@.pptr() == r.0, r.1@.is_init(), r.1@.value() == x + 1. fn read(p: PPtr<u64>, Tracked(perm): Tracked<&PointsTo<u64>>) -> (r: u64) requires perm.pptr() == p, perm.is_init() ensures r == perm.value(). alloc_inc allocates with PPtr::new(x) and updates with write; read uses borrow.
- **Constructs:** vstd::simple_pptr::{PPtr, PointsTo}, PPtr::new returning (ptr, Tracked(perm)), p.borrow(Tracked(&perm)), p.write(Tracked(&mut perm), v), returning a Tracked value
- **Notes:** Import: use vstd::simple_pptr::*;. The spec forces a real allocation: only PPtr::new can produce a PointsTo whose pptr() is the returned pointer. Cheatsheet trap: `p.free(..)` needs an uninitialized permission, so take before freeing. Probed in p17_easy.rs and review/r1_free_init.rs.

#### E096 · Add to a HashMap entry

`hashmap_add_to_entry` · easy · 2-3 min

- **Spec:** fn add_to(m: &mut HashMap<u64, u64>, k: u64, d: u64) requires old(m)@.dom().contains(k) ==> old(m)@[k] + d <= u64::MAX ensures final(m)@ == old(m)@.insert(k, ((if old(m)@.dom().contains(k) { old(m)@[k] } else { 0 }) + d) as u64). The body reads the current value with get (a missing key counts as 0), then writes it back with insert.
- **Constructs:** std::collections::HashMap through its view m@ (Map<u64,u64>), get returning Option<&u64>, insert, dom().contains
- **Notes:** Reviewer probe review/r1_hash.rs verified with a 2-line body. For u64 keys no `broadcast use vstd::std_specs::hash::group_hash_axioms` is needed at this pin. The guide must not add that line as a step (it would fail the necessity check). Trap: the `as u64` cast in the frozen ensures.

#### M075 · Boxed linked list

`boxed_linked_list` · medium · 10-15 min, was M27

- **Spec:** Frozen: enum List { Nil, Cons(u64, Box<List>) } with spec fn to_seq(&self) -> Seq<u64> (Nil => seq![], Cons(x, t) => seq![*x] + t.to_seq()). Implement fn nth(&self, i: usize) -> (r: u64) requires i < self.to_seq().len() ensures r == self.to_seq()[i as int] (recursively), and fn to_vec(&self) -> (v: Vec<u64>) ensures v@ == self.to_seq() (with a loop that walks a &List cursor).
- **Constructs:** enum with Box, recursive spec view, recursive exec fn with decreases self, unreached(), loop with a &List cursor + loop ensures + decreases cur.to_seq().len()
- **Notes:** Existing problem; the spec is unchanged. Migrate its REFERENCE card and HINTS into guide/cheatsheet entries per DESIGN 13. Key invariant: v@ + cur.to_seq() == self.to_seq(). The Cons arm needs the push regrouping assert (H3).

#### M076 · Increment every node in place

`increment_list_in_place` · medium · 10-15 min

- **Spec:** Frozen: struct Node { val: u64, next: Option<Box<Node>> } and spec fn lv(l: Option<Box<Node>>) -> Seq<u64> (None => empty, Some(n) => seq![n.val] + lv(n.next)). Implement fn incr_all(l: &mut Option<Box<Node>>) requires forall|i| 0 <= i < lv(*old(l)).len() ==> lv(*old(l))[i] < u64::MAX, ensures lv(*final(l)).len() == lv(*old(l)).len() and forall|i| 0 <= i < len ==> lv(*final(l))[i] == lv(*old(l))[i] + 1. The fn mutates the nodes through &mut and does not rebuild the list.
- **Constructs:** &mut recursion through Option<Box<_>> (match l { Some(node) => .. &mut node.next }), old/final on a &mut list, decreases on the old view length, pointwise index-shift reasoning
- **Notes:** Probe p4_box.rs verified. Needed: assert(lv(*old(l))[0] == node.val) for the overflow check, and an index-shift assert forall i >= 1 after the recursive call. The lesson is mutable-borrow recursion, which M27 (shared refs) and H05 (take()) do not teach. The &mut signature rules out rebuilding by value.

#### M077 · In-order traversal of a BST is sorted

`bst_inorder_sorted` · medium · 15-20 min

- **Spec:** Frozen: enum Tree { Leaf, Node { left: Box<Tree>, key: u64, right: Box<Tree> } } with spec fns keys() -> Set<u64> (left.keys().union(right.keys()).insert(key)), inorder() -> Seq<u64> (left.inorder() + seq![key] + right.inorder()) and bst() (left.bst(), right.bst(), forall k in left.keys(): k < key, forall k in right.keys(): k > key, with #[trigger] on keys().contains). Prove proof fn lemma_inorder_sorted(t: Tree) requires t.bst() ensures forall|i, j| 0 <= i < j < t.inorder().len() ==> t.inorder()[i] < t.inorder()[j]. Implement fn append_inorder(&self, out: &mut Vec<u64>) ensures final(out)@ == old(out)@ + self.inorder().
- **Constructs:** two views of one Box tree (Set and Seq), induction on a tree in a proof fn with decreases t, choose witnesses for Seq::contains, &mut Vec accumulator across recursive exec calls
- **Notes:** Solution path: first prove the helper inorder().contains(k) <==> keys().contains(k) (p16_rot.rs verified it with choose witnesses), then case-split i and j against |left.inorder()|. Trap: index arithmetic across a three-way concat; assert s[|L| + 1 + i] == right.inorder()[i]. append_inorder is short (H05's push_all on a tree).

#### M078 · BST rotation preserves order

`bst_rotation` · medium · 15-20 min

- **Spec:** Same frozen Tree/keys/inorder/bst as bst_inorder_sorted. Implement fn rotate_right(self) -> (r: Tree) requires self.bst(), self is Node, (*self->left) is Node ensures r.bst(), r.inorder() == self.inorder(), r.keys() == self.keys(); and the mirror fn rotate_left(self) with requires (*self->right) is Node and the same ensures. Both are by value: destructure ((a x b) y c) and rebuild (a x (b y c)), and the mirror.
- **Constructs:** nested by-value destructuring of Box fields, ghost copies of moved subtrees, assert forall over Set membership to re-establish bst, Seq concat associativity with =~=
- **Notes:** Probe p16_rot.rs verified rotate_right at rlimit 5 with about 10 lines: let ghost l0 = *left; assert(l0.bst()); assert forall k in b.keys() implies k < y; assert forall k in the new right subtree's keys implies k > x (case split c / b / y); unfold asserts for the inorder; =~=. Trap: `self->left is Node` is a type error ('expected type to be datatype'); write `(*self->left) is Node`. The building block of AVL and red-black trees; distinct from H06's insert/delete.

#### M079 · Binary heap push by sift-up

`heap_push_sift_up` · medium · 15-20 min

- **Spec:** Frozen parent/is_heap as in heap_root_is_min. Implement fn swap(v: &mut Vec<u64>, i: usize, j: usize) requires i, j < len ensures final(v)@ == old(v)@.update(i, old(v)@[j]).update(j, old(v)@[i]) and final(v)@.to_multiset() == old(v)@.to_multiset(). Implement fn push(v: &mut Vec<u64>, x: u64) requires is_heap(old(v)@), old(v).len() < usize::MAX ensures is_heap(final(v)@), final(v)@.to_multiset() == old(v)@.to_multiset().insert(x). push appends x, then swaps it with its parent while it is smaller.
- **Constructs:** to_multiset with group_to_multiset_ensures, a weakened loop invariant ('heap except at k' plus the grandparent bridge clause), loop + break with a loop ensures, swap helper with a multiset contract
- **Notes:** Probe p8_siftup.rs verified with no asserts once the invariant was right: heap holds for all edges except into k, and every child of k is >= v[parent(k)] when k > 0. Give only the shape 'heap except at k' in the guide. The bridge clause is the creative part, so do NOT give the predicate in the stub, or the problem drops to easy. Traps: a loop with break needs a loop ensures (loop + ensures, or while + invariant_except_break + ensures); two inline v.set calls inside the loop did not keep the multiset invariant, so call swap.

#### M080 · Walk an arena-index linked list

`arena_list_walk` · medium · 15-20 min

- **Spec:** Frozen: struct Node { val: u64, next: usize }, NIL = usize::MAX, struct Arena { nodes: Vec<Node>, head: usize, order: Ghost<Seq<usize>> } with well_formed: nodes.len() < usize::MAX; every order[p] < nodes.len(); head == order[0], or NIL if order is empty; nodes[order[p]].next == order[p+1] for p < |order| - 1, and NIL for the last. view = Seq::new(|order|, |p| nodes[order[p]].val). Implement fn to_vec(&self) -> (r: Vec<u64>) requires well_formed ensures r@ == self.view(), and fn find(&self, x: u64) -> (r: Option<usize>) requires well_formed ensures (r is None ==> !self.view().contains(x)) and (r is Some ==> exists|p| 0 <= p < |order| && order[p] == r->0 && view[p] == x). Both follow next indices from head.
- **Constructs:** index-as-pointer linked structure in a Vec, Ghost<Seq<usize>> logical order, a ghost position counter in the loop invariant (cur == order[pos], or NIL when pos == |order|), decreases |order| - pos, why a pointer walk terminates
- **Notes:** The lesson: the ghost order, not the arena, bounds the walk and rules out cycles. Without a ghost pos the loop has no decreases measure. Distinctness of order is NOT needed here and is not in this well_formed (it is in the DLL hard). Trap found in the DLL probe: without nodes.len() < usize::MAX in well_formed, Verus cannot conclude cur != NIL from pos < |order|. find replaces the draft's get(h, p), which was a one-line index read; find makes 'not found' mean absent from the view.

#### M081 · Three-node PPtr list

`three_node_pptr_list` · medium · 10-15 min

- **Spec:** Frozen: struct Node { val: u64, next: Option<PPtr<Node>> }. (1) fn build3(x, y, z) -> (a, b, c, Tracked(pa), Tracked(pb), Tracked(pc)) ensures each perm's pptr() is its pointer and is_init, the values are x, y, z, and a.next == Some(b), b.next == Some(c), c.next == None. (2) fn sum3(a: PPtr<Node>, three &PointsTo perms) requires that linked shape (pa.pptr() == a, pa.value().next == Some(pb.pptr()), pb.value().next == Some(pc.pptr()), pc.value().next == None, all init) and the sum of the three values <= u64::MAX, ensures r == the sum. It receives only a's pointer, so it must follow the next fields. (3) fn unlink_middle(a, b, c, Tracked(pa): Tracked<&mut PointsTo<Node>>, Tracked(pb): Tracked<PointsTo<Node>>, Tracked(pc): Tracked<&PointsTo<Node>>) requires the shape ensures final pa.pptr() == a, is_init, final pa.value().next == Some(c), final pa.value().val == old val; pb is consumed (b freed).
- **Constructs:** PPtr::new for nodes that contain pointers, following Option<PPtr<Node>> links (unwrap, then match pptr() with the right perm), take/put through an &mut permission, free after take, `let tracked mut` for an owned tracked parameter
- **Notes:** Fixed small instance before the general tracked-map structures. p1_pptr.rs verified unlink_middle with no proof lines. Cheatsheet traps: `Tracked(mut pb)` in a parameter is 'ill-formed unwrap_parameter header' (reviewer re-probed), so bind and then `let tracked mut pb = pb0;`; free on an initialized perm fails, so take first.

#### M082 · PPtr stack with a tracked permission map

`pptr_stack_tracked_map` · medium · 15-20 min

- **Spec:** Frozen: struct Stack { top: Option<PPtr<Node>>, ptrs: Ghost<Seq<PPtr<Node>>>, perms: Tracked<Map<nat, PointsTo<Node>>> }, where ptrs[0] is the bottom and node i's next is ptrs[i-1] (None for i == 0). well_formed: for all i < |ptrs|, wf_node(i) (perms contains i, perms[i].pptr() == ptrs[i], is_init, next matches); top is the last ptr, or None when empty. view = Seq::new(|ptrs|, |i| perms[i].value().val) (bottom to top). Implement push(&mut self, x) ensures view == old.push(x), and pop(&mut self) -> Option<u64> ensures None iff empty, else Some(old.last()) and view == old.drop_last(). Both preserve well_formed, and pop frees the node.
- **Constructs:** Tracked<Map<nat, PointsTo>> field, self.perms.borrow_mut().tracked_insert / tracked_remove, ghost field update in proof { self.ptrs@ = .. }, assert forall over a #[trigger] wf_node(i) helper, Seq::new view with =~=
- **Notes:** p18_pstack.rs (re-run by reviewer) verified push and pop with about 12 proof lines (two assert-forall frame steps plus =~= on the view). Indexing from the bottom means push/pop never reindex; that is why the orientation is frozen, and the hard queue must reindex. Distinct from H05 by its ownership model (permission map vs Box).

#### M083 · Histogram in a HashMap

`hashmap_histogram` · medium · 15-20 min

- **Spec:** Frozen spec fn count(s: Seq<u64>, x: u64) -> nat (recursive on drop_last). fn histogram(v: &Vec<u64>) -> (m: HashMap<u64, u64>) requires v.len() < u64::MAX ensures forall|k: u64| m@.dom().contains(k) <==> v@.contains(k), and forall|k: u64| m@.dom().contains(k) ==> m@[k] == count(v@, k).
- **Constructs:** std HashMap view as a loop invariant over a prefix (v@.subrange(0, i)), get-or-default + insert, recursive count spec on drop_last with =~= on subrange push, Seq::contains witness reasoning (choose)
- **Notes:** The domain clause rules out trivial maps: the map's keys must be exactly the values that occur, and each count must be exact. Overlap: M04 (count spec) and M40 (fixed 256-bucket histogram) share the count idea; the new lesson is a map DOMAIN that grows with the prefix, which M40's fixed buckets do not have. Reviewer probe review/r8_hist.rs verified the loop. The one extra helper is the lemma !s.contains(x) ==> count(s, x) == 0 (induction), plus count(s, x) <= |s| for overflow. Renamed from hashmap_word_count (the keys are u64, not words).

#### M084 · Separate-chaining hash table

`chained_hash_table` · medium · 15-20 min

- **Spec:** Frozen: struct Chain { buckets: Vec<Vec<(u64, u64)>> } with well_formed: nb = buckets.len() > 0; every entry of bucket b has key % nb == b; keys within a bucket are distinct. spec fn has(&self, k, v) := exists|b, i| 0 <= b < nb && 0 <= i < |buckets[b]| && buckets[b][i] == (k, v). Implement fn get(&self, k) -> (r: Option<u64>) requires well_formed ensures (r is None ==> forall|v| !self.has(k, v)) and (r is Some ==> self.has(k, r->0)), scanning only bucket k % nb. Implement fn insert(&mut self, k, v) requires well_formed ensures final well_formed, final nb == old nb, and forall|k2, v2| final.has(k2, v2) <==> (if k2 == k { v2 == v } else { old.has(k2, v2) }). insert overwrites in place if k is in its bucket, else pushes.
- **Constructs:** nested Vec<Vec<_>> with IndexMut (self.buckets[b].push(e), self.buckets[b].set(i, e)), home-bucket invariant used to conclude global absence from one bucket's scan, exists over two indices with triggers, frame reasoning for untouched buckets
- **Notes:** The home-bucket invariant makes 'not found' mean absent from the whole table; without it the get spec is unprovable. Reviewer probe review/r3_chain.rs: `c.buckets[b].set(i, e)` and `(k % (nb as u64)) as usize` verified with no extra facts (the draft's cast trap does not arise). mem::replace is unsupported, and clone of Vec<(u64,u64)> does not give view equality, so hints must use IndexMut. Tier risk: get + insert with a two-index exists is the top of the medium band; the pilot should time it, and if it runs past 20 min, give has() as exists over b with a per-bucket helper bucket_has(b, k, v).

#### M085 · Open-addressing lookup with linear probing

`open_addressing_lookup` · medium · 15-20 min

- **Spec:** Frozen: table t: Vec<Option<(u64, u64)>>, cap = t.len() with 0 < cap < usize::MAX / 2, probe(k, d, cap) = (k % cap + d) % cap, has_key(t, j, k) := t[j] is Some && t[j].unwrap().0 == k, and no_gaps(t): every key k stored at slot j sits at some probe distance dk < cap (probe(k, dk, cap) == j), with all probes d < dk occupied. present(t, k) := exists|j| 0 <= j < cap && has_key(t, j, k). fn lookup(t: &Vec<Option<(u64, u64)>>, k: u64) -> (r: Option<u64>) requires the cap bound and no_gaps(t@) ensures (r is None ==> !present(t@, k)) and (r is Some ==> exists|j| has_key(t@, j, k) && t@[j].unwrap().1 == r->0). It probes d = 0, 1, .. until it finds k, finds an empty slot, or d == cap.
- **Constructs:** wrap-around index computation (h + d) % cap with an overflow bound, invariant 'no earlier probe holds k', choose of a witness slot and its probe distance, contradiction by case split dk < d / dk > d, exists postcondition with a witness assert
- **Notes:** p11_oa.rs (re-run) verified. Proof at the empty slot: if present, choose jj and dk; dk < d contradicts the invariant, and dk > d contradicts no_gaps because slot d is Some. At d == cap, the same with dk < cap. Traps: a u64 bound on t.len() does not bound usize, so the frozen bound is usize::MAX / 2; `t@[i]->0.0` is a parse error, so use unwrap() or has_key. Domain point: why linear probing can stop at the first empty slot.

#### H035 · Linked stack

`linked_stack` · hard · 45-90 min, was H05

- **Spec:** Frozen: struct Node { val: u64, next: Option<Box<Node>> }, struct Stack { head: Option<Box<Node>>, len: usize }, list_view, impl View for Stack (view = list_view(head)), and well_formed := len == view.len(). Implement len (r == view.len()), push (requires view.len() < usize::MAX, ensures view == seq![x] + old), pop (None and view unchanged iff empty, else Some(old[0]) and view == old.drop_first()), to_vec (r@ == view), and an in-place reverse that relinks nodes without a Vec (ensures view == old.reverse()). All preserve well_formed.
- **Constructs:** Option<Box<Node>>, take(), moving out of a Box (*node), recursive view, recursive exec push_all with decreases, while loop with a two-list reversal invariant, Seq::reverse lemmas, cached-length invariant
- **Milestones:**
  1. fn push_all(out: &mut Vec<u64>, l: &Option<Box<Node>>) ensures final(out)@ == old(out)@ + list_view(*l)
  2. proof fn lemma_reverse_cons(r, x, c) ensures (seq![x] + r).reverse() + c == r.reverse() + (seq![x] + c)
  3. proof fn lemma_reverse_reverse(s) ensures s.reverse().reverse() == s
- **Notes:** Existing problem; content unchanged. Migrate its REFERENCE/NOTE/HINTS into the guide and cheatsheet. Solution path: push/pop via take() in a few lines; to_vec via push_all recursion; reverse loop with invariant old@ == list_view(rev).reverse() + list_view(cur) plus a length sum, finished by lemma_reverse_reverse. The file itself says lemma_reverse_cons may be automatic (the reviewer's r2 probe shows the related cons-reverse fact is), so under DESIGN 13 measure each guide step's necessity on the real solution.

#### H036 · BST map

`bst_map` · hard · 1-2 h, was H06

- **Spec:** Frozen: enum Tree { Leaf, Node { left: Box<Tree>, key: u64, val: u64, right: Box<Tree> } }, as_map() (left.as_map().union_prefer_right(right.as_map()).insert(key, val)) and bst() (left keys < key < right keys via as_map().dom(), with triggers). Implement lookup(&self, k) (r is Some <==> k in dom, and r->0 == as_map()[k]), insert(self, k, v) -> Tree (bst and as_map == old.insert(k, v)) and delete(self, k) -> Tree (bst and as_map == old.remove(k)), all by structural recursion with decreases self.
- **Constructs:** Box tree consumed and rebuilt by value, Map view with union_prefer_right, =~= map extensionality, quantifier triggers on dom().contains, unreached(), decreases self, remove_min helper
- **Milestones:**
  1. proof fn lemma_go_left(t, k) requires t.bst(), t is Node, k < t->key ensures dom membership and value in t equal those in t->left
  2. proof fn lemma_go_right(t, k) (mirror)
  3. fn remove_min(self) -> (u64, u64, Tree) requires bst, self is Node ensures the key was in dom with that value, rest == as_map.remove(key), rest is bst, and key <= every key
- **Notes:** Existing problem; content unchanged. Solution path: each op matches, recurses into the one subtree that can hold k, rebuilds, and asserts !other.as_map().dom().contains(k) so the bst quantifier fires, then r.as_map() =~= expected. Deleting the root uses remove_min on the right subtree. Migrate the NOTE about triggers into a cheatsheet trap.

#### H037 · Order-statistic tree: select and rank

`order_statistic_tree` · hard · 1-2 h

- **Spec:** Frozen: enum Tree { Leaf, Node { left: Box<Tree>, key: u64, size: u64, right: Box<Tree> } } with keys(), inorder(), bst() as in bst_inorder_sorted, and sized() := recursively, every node's size == its inorder().len(). Implement fn size(&self) -> u64 requires sized ensures r == inorder().len(). fn select(&self, i: u64) -> u64 requires bst, sized, i < inorder().len() ensures r == inorder()[i]. fn rank(&self, k: u64) -> (r: u64) requires bst, sized ensures r <= inorder().len(), forall j < r: inorder()[j] < k, and forall r <= j < len: inorder()[j] >= k. fn insert(self, k: u64) -> Tree requires bst, sized, inorder().len() < u64::MAX ensures bst, sized, keys() == old.keys().insert(k). select and rank descend using the cached sizes (one root-to-leaf path).
- **Constructs:** augmented Box tree (a cached subtree size kept by the invariant), index arithmetic across left ++ [key] ++ right, turning inorder positions into key comparisons via a contains/keys lemma, rebuilding nodes while maintaining an augmented field, u64 bounds on sizes
- **Milestones:**
  1. proof fn lemma_inorder_keys(t, k) ensures t.inorder().contains(k) <==> t.keys().contains(k)
  2. proof fn lemma_size_bound(t) requires t.sized(), t is Node ensures left and right sizes < t's size (so l.size + r.size + 1 cannot overflow in insert)
  3. fn select(&self, i: u64) -> u64 (the frozen contract), done before rank as a warm-up
  4. fn rank for the case k <= key, then the case k > key (r = |L| + 1 + right.rank(k))
- **Notes:** Reviewer probe review/r7_ost.rs: select verifies with no proof lines, so it is the warm-up; rank and insert are the work. Solution path in one line: rank recurses left when k <= key and right otherwise, using lemma_inorder_keys so that bst's key quantifiers apply to inorder positions; insert copies H06's insert (no-op when k == key) and recomputes size = l.size + r.size + 1 with lemma_size_bound. Removed the draft's lemma_inorder_sorted milestone: rank does not need sortedness, and that lemma is bst_inorder_sorted's lesson. Teaches augmentation, which no other problem has. rank/insert are probe-level only; the pilot should confirm 1-2 h.

#### H038 · Binary heap: pop-min and heapify

`heap_pop_and_heapify` · hard · 45-90 min

- **Spec:** Frozen parent/is_heap and spec fn heap_from(s, lo) := forall 0 < j < |s| with parent(j) >= lo: s[parent(j)] <= s[j] (so is_heap(s) == heap_from(s, 0)). Implement fn heapify(v: &mut Vec<u64>) requires old(v).len() < usize::MAX / 2 ensures is_heap(final(v)@), final(v)@.to_multiset() == old(v)@.to_multiset() (bottom-up: sift down from n/2 - 1 to 0). Implement fn pop_min(v: &mut Vec<u64>) -> (r: u64) requires is_heap(old(v)@), 0 < old(v).len() < usize::MAX / 2 ensures is_heap(final(v)@), old(v)@.to_multiset().contains(r), final(v)@.to_multiset() == old(v)@.to_multiset().remove(r), and forall i < old len: r <= old(v)@[i].
- **Constructs:** sift-down with two children and the smaller-child choice, an invariant parameterised by a lower bound lo (down_from(s, lo, k)), outer heapify loop invariant heap_from(v@, i), multiset accounting for swap + pop, overflow-safe child indices 2k+1/2k+2, reuse of lemma_root_min in an assert forall
- **Milestones:**
  1. fn swap(v, i, j) ensures multiset preserved and the double-update value (as in heap_push_sift_up)
  2. spec fn down_from(s, lo, k): heap edges with parent >= lo hold except those out of k, and k's children are >= s[parent(k)] when k > lo (learner may change it)
  3. fn sift_down(v: &mut Vec<u64>, lo: usize) requires lo < len, heap_from(v@, lo + 1) ensures heap_from(v@, lo), multiset and length preserved
  4. pop_min: assert forall i implies v@[0] <= #[trigger] v@[i] by lemma_root_min, before swapping
- **Notes:** p9_siftdown.rs and p10_heapify.rs (re-run by reviewer: 5 + 5 verified) prove the whole problem at rlimit 5. The proof is almost entirely invariants, so the time goes into FINDING down_from and the lo-parameterised heap_from, not into proof lines; 45-90 min is honest for a learner. Traps: an early return for n == 0 keeps k < n; a loop with break needs a loop ensures. Solution path in one line: sift_down(lo) with a down_from(lo, k) invariant; the heapify loop runs i from n/2 down to 0 with heap_from(v, i); pop = swap(0, n-1), pop, sift_down(0).

#### H039 · Arena doubly linked list with O(1) unlink

`arena_doubly_linked_list` · hard · 1-2 h

- **Spec:** Frozen: struct Node { val: u64, prev: usize, next: usize }, NIL = usize::MAX, struct Dll { nodes: Vec<Node>, head: usize, tail: usize, order: Ghost<Seq<usize>> } with well_formed: nodes.len() < usize::MAX; order entries pairwise distinct; for each position p, link_ok(nodes, order, p) := order[p] < nodes.len() && nodes[order[p]].next == (order[p+1] or NIL at the end) && nodes[order[p]].prev == (order[p-1] or NIL at the start); head/tail are order's first/last (NIL if empty). view = values along order. Implement fn push_front(&mut self, x) -> (h: usize) requires nodes.len() < usize::MAX - 1 (allocates with nodes.push) ensures view == seq![x] + old view, order[0] == h. fn remove(&mut self, h: usize, Ghost(p): Ghost<int>) requires 0 <= p < |order|, order[p] == h ensures view == old view.remove(p), order == old order.remove(p), by O(1) relinking only. fn pop_back(&mut self) -> Option<u64> ensures None iff empty, else Some(old view.last()) and view == old view.drop_last(). All require and preserve well_formed.
- **Constructs:** index-linked doubly linked structure with a ghost order Seq, field updates through Vec IndexMut (self.nodes[x].next = y), Seq::remove position reasoning, distinctness to rule out aliasing between the prev and next updates, ghost position argument, frame reasoning for untouched arena slots
- **Milestones:**
  1. proof fn lemma_pos_unique(d, p, q) requires well_formed, order[p] == order[q] ensures p == q (from distinctness)
  2. spec fn link_ok(nodes, order, p) used with #[trigger], so well_formed is re-proved position by position
  3. remove for the interior case (p neither first nor last), then the head/tail cases
  4. push_front, then pop_back as remove(tail, |order| - 1)
- **Notes:** The list inside an LRU cache: handles give O(1) touch and evict. Reviewer probe review/r6_dll2.rs verified the full remove (all cases) with about 30 proof lines: assert link_ok at p-1, p, p+1 before the writes; then an assert forall over new positions q with oq = (q < p ? q : q+1) and distinctness asserts o[p-1] != o[oq] || oq == p-1, the same for p+1, and the o2[q±1] index facts. Trap found: without nodes.len() < usize::MAX, Verus cannot show o[p-1] != NIL, so the relinking writes fail; that bound is now frozen in well_formed. Detached nodes stay in the arena (no free list; say so in GOAL). Boundary: topic 07's arenas are permission-based, this one is index-based.

#### H040 · Linked queue with head and tail PPtrs

`pptr_linked_queue` · hard · 1-2 h

- **Spec:** Frozen: struct Node { val: u64, next: Option<PPtr<Node>> }, struct Queue { head: Option<PPtr<Node>>, tail: Option<PPtr<Node>>, ptrs: Ghost<Seq<PPtr<Node>>>, perms: Tracked<Map<nat, PointsTo<Node>>> } with well_formed: for i < |ptrs|, wf_node(i) (perms contains i, perms[i].pptr() == ptrs[i], is_init, next == Some(ptrs[i+1]) or None at the end); head/tail are Some of the first/last ptr, or None when empty. view = Seq::new(|ptrs|, |i| perms[i].value().val). Implement fn new() -> Queue (well_formed, empty view), fn enqueue(&mut self, x) ensures view == old view.push(x) in O(1) through the tail pointer, and fn dequeue(&mut self) -> Option<u64> ensures None and view unchanged iff empty, else Some(old view[0]) and view == old view.drop_first(), freeing the node. All preserve well_formed.
- **Constructs:** two pointers into one chain (why Box cannot do this), mutating the old tail node through its permission (tracked_remove, take/put, re-insert), moving a tracked map out of a Tracked field (vstd::modes::tracked_swap), reindexing it after removing index 0 (Map::tracked_map_keys with Map::new(Set::range(0, n - 1), |i| i + 1)), ghost Seq update
- **Milestones:**
  1. proof fn lemma_shift(tracked m: Map<nat, PointsTo<Node>>, n: nat) -> (tracked r: Map<nat, PointsTo<Node>>) requires forall i < n: m.dom().contains(i + 1) ensures forall i < n: r.dom().contains(i) && r[i] == m[i + 1]
  2. enqueue on an empty queue (head and tail both become the new pointer)
  3. enqueue on a non-empty queue (take the old tail perm out of the map, set next = Some(new), re-insert it, insert the new perm at index |ptrs|)
  4. dequeue (remove perm 0, take, free, swap the map out, shift it, ptrs = ptrs.drop_first())
- **Notes:** Reviewer probe review/r5b_pqueue.rs verified the full enqueue (both cases) and dequeue at rlimit 10, --no-cheating, with about 25 proof lines, keeping the draft's well_formed unchanged (r5c: no extra domain clause is needed). This settles the open design question: positional keys with reindexing are feasible, so freeze that design. Correction: dequeue must first move the map out of the field with `let tracked mut m = Map::tracked_empty(); vstd::modes::tracked_swap(self.perms.borrow_mut(), &mut m);` because Map::tracked_map_keys consumes the map; it is an associated fn (`m.tracked_map_keys(..)` does not compile). PointsTo::is_disjoint is not needed (dropped from constructs). Solution path in one line: enqueue allocates, patches the tail through its removed and re-inserted perm, and inserts the new perm at len; dequeue removes perm 0, takes and frees the node, then tracked_swap + tracked_map_keys shift, and re-proves wf_node(i) from old wf_node(i + 1) in an assert forall.

#### H041 · Open-addressing hash map insert

`open_addressing_insert` · hard · 1-2 h

- **Spec:** Frozen (as in open_addressing_lookup): probe, has_key, present, no_gaps. struct OaMap { slots: Vec<Option<(u64, u64)>>, m: Ghost<Map<u64, u64>> } with well_formed: 0 < cap = slots.len() < usize::MAX / 2; no_gaps(slots@); keys unique across slots (has_key(j1, k) && has_key(j2, k) ==> j1 == j2); and m agrees with the slots (m.dom().contains(k) <==> present(slots@, k), and has_key(slots@, j, k) ==> m[k] == slots@[j].unwrap().1). Implement fn get(&self, k) -> (r: Option<u64>) requires well_formed ensures r == (if m.dom().contains(k) { Some(m[k]) } else { None }). Implement fn insert(&mut self, k, v) requires well_formed and exists|j| 0 <= j < cap && slots@[j] is None, ensures well_formed, slots.len() unchanged, and final m == old m.insert(k, v). insert overwrites k's slot if k is present, else fills the first empty slot on k's probe sequence.
- **Constructs:** ghost Map field as the abstraction, invariant preservation when a None slot becomes Some (other keys' probe chains only gain occupancy), coverage of all slots by d -> (h + d) % cap for d < cap (vstd div_mod lemmas), uniqueness preservation, overwrite vs fresh-insert case split
- **Milestones:**
  1. proof fn lemma_probe_covers(k: u64, j: int, cap: int) requires 0 <= j < cap ensures exists|d| 0 <= d < cap && #[trigger] probe(k, d, cap) == j
  2. proof fn lemma_absent_at_gap(t, k, d): no_gaps(t), no probe < d holds k, and probe d is None, so !present(t, k) (the lookup argument as a lemma)
  3. proof fn lemma_fill_keeps_no_gaps(t, j, e): no_gaps(t), t[j] is None, and e's key reaches j over occupied probes, so no_gaps(t.update(j, Some(e)))
  4. get, reusing the lookup argument against the ghost map
- **Notes:** Builds on the medium lookup (p11_oa.rs). Reviewer probe review/r4_covers.rs verified lemma_probe_covers: d = j - h when j >= h, else j + cap - h, with vstd::arithmetic::div_mod::{lemma_mod_bound, lemma_small_mod, lemma_mod_add_multiples_vanish} (without them `0 <= k % cap < cap` alone fails). The 'some slot is None' precondition plus lemma_probe_covers rules out the loop reaching d == cap. Solution path in one line: probe loop with invariant 'probes < d are Some and hold no k'; on finding k, set the slot and m = m.insert(k, v) (occupancy unchanged, so no_gaps unchanged); on None, prove absence with lemma_absent_at_gap, write Some((k, v)), apply lemma_fill_keeps_no_gaps with dk = d, and update m. Deletion and tombstones are out of scope (say so in GOAL). The full insert is probe-level only; the pilot should time it.

#### H162 · Expression compiler to a stack machine

`expression_compiler` · hard · 45-75 min

- **Spec:** Frozen: `enum Expr { Const(i64), Var(usize), Add(Box<Expr>, Box<Expr>), Mul(Box<Expr>, Box<Expr>) }`; `enum Instr { Push(i64), Load(usize), Add, Mul }`; `spec fn eval(e: Expr, env: spec_fn(usize) -> int) -> int` (recursion on e; values are unbounded int); `spec fn step(i: Instr, st: Seq<int>, env) -> Seq<int>` with the top of the stack at the end of the Seq (Push and Load push one value; Add and Mul replace the last two values by their sum or product, and leave a stack of fewer than two values unchanged); `spec fn run(code: Seq<Instr>, st: Seq<int>, env) -> Seq<int>`, which executes from the front: st for empty code, else `run(code.drop_first(), step(code[0], st, env), env)`, `decreases code.len()`. One hole: `fn compile(e: &Expr) -> (code: Vec<Instr>)` ensures `forall|env: spec_fn(usize) -> int| #[trigger] run(code@, seq![], env) == seq![eval(*e, env)]`. The stub is `Vec::new() // TODO`.
- **Constructs:** Box enum AST, exec recursion over `&Expr` with `decreases e`, emitting into a `&mut Vec`, claim quantified over a `spec_fn` environment and a start stack, generalizing the empty-stack claim, append lemma for a front-peeling recursive spec, ghost snapshot of the output Vec, `=~=` inside a spec-fn argument [R29]
- **Milestones:**
  1. proof fn lemma_run_snoc(c: Seq<Instr>, i: Instr, st: Seq<int>, env: spec_fn(usize) -> int) ensures run(c.push(i), st, env) == step(i, run(c, st, env), env), by induction on c.len() with the stack generalized
  2. spec fn emitted(before: Seq<Instr>, after: Seq<Instr>, e: Expr) -> bool (a hole, stub `true // TODO`): what appending e's code to `before` does to a run, for every environment and every start stack. The formula is the learner's
  3. fn emit(e: &Expr, out: &mut Vec<Instr>) with `decreases e`: appends e's code to out; ensures emitted(old(out)@, final(out)@, *e)
- **Notes:** `exec` is a Verus keyword, so the shared row's exec is named `run`. compile has no frozen reference function: the contract fixes what the code does, for every environment, not which code it is. So any correct code is accepted, including the operands in the other order (measured: emitting b before a for Add verifies, because + commutes on values); GOAL asks for postfix order. A body that ignores e fails (`Vec::new()`: "postcondition not satisfied"). It differs from 05/law_parametric_simplifier (H034; a tree-to-tree rewrite, generic in the algebra) and 15/noninterference_while_free (H106; relational lemmas about an interpreter): here a tree becomes a flat sequence, and the difficulty is relating running a concatenation to running its parts. In the siblings (Lean H019, Dafny H054), compile is a pure function that joins sequences with ++ or +, with an exec-append lemma; the Vec-emitting form needs only the snoc lemma. The topic's rules on u64 element types and a frozen well_formed do not apply: an AST has no representation invariant.
  - Probed: the full solution (`compile` calls `emit` on an empty Vec) verifies at rlimit 10 and at the strict 5, 5 verified, both with `emitted` as a named predicate and with its formula inline in emit's ensures. The textbook form also verifies at 10 and 5: a recursive fn that returns a Vec and joins with `Vec::append`, using `run(c1 + c2, st, env) == run(c2, run(c1, st, env), env)`.
  - Checkpoints measured: without the closing `assert forall` in emit (formula inline), "postcondition not satisfied" on emit's ensures. With `emitted` left as `true`, the asserts in emit and compile give "assertion failed". In lemma_run_snoc, without `assert(c.push(i).drop_first() =~= c.drop_first().push(i))` in the step, or without `reveal_with_fuel(run, 2)` in the base case, "postcondition not satisfied".
  - Trap measured: after the last push, name the Vec before the push with `let ghost` and call the lemma on that name; calling it on `out@.drop_last()` instead gives "assertion failed". Not needed (measured): an `=~=` in the lemma's base case, an `=~=` after the lemma call in emit, and any proof in compile after the call of emit.
  - Solution path: lemma_run_snoc (15 min); find the formula of `emitted` (the empty-stack claim is not inductive, 15 min): the run of `after` is the run of `before` with eval(e, env) pushed; emit's match with one push after it, then a single `assert forall` over st and env (20 min). The solution is short for a hard (about 50 lines): the difficulty is the generalization, so `emitted` is a hole, and the SKELETON names what it must quantify over but not the formula (H3 may give it).

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Option<Box<Node>> lists, &mut recursion through Box (in-place update of node.val, then a recursive call on &mut node.next) | yes | Draft p4_box.rs re-run by reviewer: 11 verified, 0 errors. fn incr_all(l: &mut Option<Box<Node>>) { match l { Some(node) => { node.val = node.val + 1; incr_all(&mut node.next); } .. } } with decreases lv(*old(l)).len(). Needs assert(lv(*old(l))[0] == node.val) and an index-shift assert. |
| Box enum tree: by-value destructure and rebuild, `(*self->left) is Node` in requires | yes | Draft p16_rot.rs re-run: 5 verified. Reviewer probe review/r1_arrow.rs: `t->left is Node` gives 'error: expected type to be datatype'; write `(*t->left) is Node`. |
| Lemma relating a Box tree's inorder Seq and its keys Set | yes | p16_rot.rs proof fn lemma_inorder_keys(t, k) ensures t.inorder().contains(k) <==> t.keys().contains(k), decreases t, with choose witnesses: verified. |
| Order-statistic select on a size-augmented Box tree | yes | Reviewer probe review/r7_ost.rs: enum Tree { Leaf, Node { left: Box<Tree>, key: u64, size: u64, right: Box<Tree> } }, sized() := size == inorder().len(); fn select(&self, i: u64) recursing on left.size(): 4 verified, 0 errors with NO proof lines (bst is not even needed). So select is a warm-up; rank and insert carry the hard problem. |
| vstd::simple_pptr PPtr::new / borrow / write / take / put / into_inner / free | yes | `use vstd::simple_pptr::*;` Reviewer probe review/r1_free_init.rs: `let (p, Tracked(mut perm)) = PPtr::<u64>::new(x); let v = p.take(Tracked(&mut perm)); p.free(Tracked(perm));` verified. `p.free(Tracked(perm))` on an initialized perm gives 'error: precondition not satisfied'. |
| Tracked<PointsTo> parameters by value and by &/&mut; `Tracked(mut pb)` in a parameter | yes | fn f(.., Tracked(pa): Tracked<&mut PointsTo<Node>>, Tracked(pb0): Tracked<PointsTo<Node>>) then `let tracked mut pb = pb0;` works (p1_pptr.rs unlink_middle verified). Reviewer probe review/r1_bad_param.rs: `Tracked(mut pb): Tracked<PointsTo<Node>>` in a parameter gives 'error: ill-formed unwrap_parameter header'. |
| PointsTo spec API: pptr(), is_init(), value(), is_disjoint | yes | p2_pptr.rs re-run: 4 verified (proof { perm1.is_disjoint(&perm2); } then assert(p != q)). Not needed by any problem below: the full PPtr queue probe proved without it. |
| Tracked<Map<nat, PointsTo<Node>>> + Ghost<Seq<PPtr<Node>>> struct fields; tracked_empty, tracked_insert, tracked_remove, tracked_borrow, self.perms.borrow_mut()/borrow() | yes | p18_pstack.rs (push/pop with free) and p5_queue.rs re-run: verified. Reviewer probe review/r5b_pqueue.rs: full queue enqueue (empty and non-empty) + dequeue: 2 verified, 0 errors at rlimit 10, --no-cheating. |
| Reindexing a tracked map: Map::tracked_map_keys, and moving the map out of a Tracked field | yes | review/r5b_pqueue.rs dequeue: `let tracked mut m = Map::<nat, PointsTo<Node>>::tracked_empty(); vstd::modes::tracked_swap(self.perms.borrow_mut(), &mut m); let ghost key_map = Map::<nat, nat>::new(Set::<nat>::range(0, (n - 1) as nat), \|i: nat\| (i + 1) as nat); let tracked r = Map::tracked_map_keys(m, key_map); self.perms = Tracked(r);` verified. review/r1_mapkeys_method.rs: `m.tracked_map_keys(key_map)` gives 'error[E0599]: no method named `tracked_map_keys`'. `tracked_remove_keys(Set::full())` gave a type mismatch; tracked_swap is the working idiom. |
| std HashMap<u64,u64> with view: new, insert, get, contains_key, remove (no hash broadcast) | yes | Reviewer probe review/r1_hash.rs: `use std::collections::HashMap;` add_to (get + insert, ensures final(m)@ == old(m)@.insert(k, (..) as u64)), contains_key (b == m@.dom().contains(k)), remove (final(m)@ == old(m)@.remove(k)): 3 verified, 0 errors, WITHOUT `broadcast use vstd::std_specs::hash::group_hash_axioms`. |
| HashMap as a loop accumulator with a dom-quantified invariant (histogram) | yes | Reviewer probe review/r8_hist.rs: while loop with invariants `m@.dom().contains(k) <==> v@.subrange(0, i).contains(k)` and `m@[k] == count(prefix, k)`, choose witnesses for contains, verified (with --triggers-mode silent) apart from one temporary assume for the helper lemma `!s.contains(x) ==> count(s, x) == 0`, which is a plain induction the learner writes. |
| Seq::to_multiset with push/pop/update (group_to_multiset_ensures) | yes | broadcast use vstd::seq_lib::group_to_multiset_ensures; push gives .insert(x); pop needs assert(old == new.push(r)) (p7_heap.rs push_ms/pop_ms verified). A swap helper fn whose ensures carries the multiset fact is the working pattern. |
| Binary heap: root-min lemma, sift-up push, sift-down pop, bottom-up heapify | yes | p7_heap.rs: lemma_root_min verified with `if i > 0 { lemma_root_min(s, parent(i)); }`; the empty-body copy fails (rlimit exceeded). p8_siftup.rs, p9_siftdown.rs, p10_heapify.rs re-run by reviewer: 3, 5, 5 verified, 0 errors. |
| Vec IndexMut on nested and struct vectors: t[b].push(e), c.buckets[b].set(i, e), d.nodes[x].next = y | yes | p12_nested.rs push_into3 (`t[b].push(e)`) and p13_arena.rs (`d.nodes[x].next = y`) verified. Reviewer probe review/r3_chain.rs: `c.buckets[b].set(i, e)` with ensures buckets@[b]@ == old.update(i, e) and a frame for other buckets: verified. |
| usize/u64 home-bucket cast | yes | review/r3_chain.rs: fn home(k: u64, nb: usize) -> (b: usize) requires nb > 0 ensures b as int == k as int % nb as int { (k % (nb as u64)) as usize } verified with no extra facts. |
| std::mem::swap on a Vec element | yes | p12_nested.rs swap_out: `std::mem::swap(&mut bk, &mut t[b])` verified. |
| std::mem::replace | **no** | Reviewer probe review/r1_replace.rs: 'error: `core::mem::replace` is not supported'. Hints must not use it. |
| Vec<(u64,u64)>::clone view equality | **no** | p12_nested.rs re-run: `let mut bk = t[b].clone(); assert(bk@ == t@[b as int]@);` gives 'assertion failed'. Hints must use IndexMut or mem::swap instead of clone. |
| vec![None; n] for Vec<Option<(u64,u64)>>, match on t[j] | yes | p4_box.rs mk2 verified. In spec, `t@[i]->0.0` is a parse error; use t@[i].unwrap().0 or a has_key helper. |
| Open-addressing lookup with frozen no_gaps invariant | yes | p11_oa.rs re-run: 2 verified. Needs a frozen t.len() < usize::MAX / 2. |
| Probe-sequence coverage lemma (mod arithmetic) for open-addressing insert | yes | Reviewer probe review/r4_covers.rs: proof fn lemma_probe_covers(k, j, cap) requires 0 <= j < cap ensures exists\|d\| 0 <= d < cap && #[trigger] probe(k, d, cap) == j. Without lemmas, `0 <= k % cap < cap` fails (nonlinear mod). Verified with vstd::arithmetic::div_mod::lemma_mod_bound, lemma_small_mod and lemma_mod_add_multiples_vanish and a split j >= h / j < h. |
| Arena DLL remove by O(1) relinking against a ghost order | yes | Reviewer probe review/r6_dll2.rs: remove(&mut self, h, Ghost(p)) with link_ok(nodes, order, p) and pairwise distinctness, ensures well_formed, view == old.remove(p), order == old.order.remove(p): 2 verified, 0 errors, about 30 proof lines. WITHOUT `nodes.len() < usize::MAX` the writes to nodes[pr]/nodes[nx] fail (Verus cannot show o[p-1] != NIL). So that bound is frozen in well_formed. |
| Seq reverse cons lemma | yes | Reviewer probe review/r2_twostack.rs: proof fn rev_cons_auto(x, r) ensures (seq![x] + r).reverse() == r.reverse().push(x) {} verifies with an EMPTY body. fn rev_onto(src, dst) -> r ensures lv(r) == lv(src).reverse() + lv(dst) by by-value recursion: verified. |
| Loops with break and a loop ensures | yes | Reviewer probe review/r9_while_break.rs: `while i < v.len() invariant_except_break .. ensures .. decreases .. { if .. { break; } .. }` verified. The draft's claim that `while` loses the postcondition holds only for a while loop with plain `invariant` and no loop `ensures`. Both `loop` + ensures and `while` + invariant_except_break + ensures work (M20 teaches this). |
| final(x) in ensures must be dereferenced | yes | `final(p1) == old(p1)` errors: 'The result of `final` must be dereferenced'. `*final(p1) == *old(p1)` verified (draft evidence; `final(m)@` forms used throughout the reviewer probes). |

**Open questions for the topic pilot:**

- Migration of M27/H05/H06: their REFERENCE cards, NOTE lines and HINTS must become guide entries under DESIGN 13. H05's milestone lemma_reverse_cons may be automatic (the related cons-reverse fact is, per review/r2_twostack.rs), so measure each guide step's necessity on the real solution.
- HashMap problems: for u64 keys the hash axioms are automatic at this pin, so `broadcast use vstd::std_specs::hash::group_hash_axioms` would be an unnecessary guide step. Should one problem use a key type that needs obeys_key_model, to teach it, or should that move to topic 05 (traits)?
- Boundary with topic 07: pptr_stack_tracked_map and pptr_linked_queue use Tracked<Map<nat, PointsTo>>. Topic 07 should not repeat this pattern and should focus on tokens, PCell and resource algebra.
- The brief listed a doubly linked list with PPtr/PointsTo; the catalog has an index-based arena DLL instead, plus a PPtr singly linked queue. A PPtr DLL (vstd's own example) likely exceeds 2 h for this learner. Add it as an optional extra hard, or leave it to topic 07?
- arena_doubly_linked_list never reclaims detached slots. Is a free list worth a separate problem, or a later extension?
- Probe-level only (no full solution yet): order_statistic_tree rank/insert, open_addressing_insert, and chained_hash_table's insert. The pilot should build these first and check the time bands at rlimit 10 (especially chained_hash_table at the top of the medium band).

<details><summary>Reviewer's changes to the draft</summary>

- Re-ran every draft probe and wrote new reviewer probes under /private/tmp/claude-501/-Users-psixyzt-code-learn-fv-mini-ex/ddbeac06-29d7-4ce7-87d4-522fbd965e93/scratchpad/catalog/verus_06/review/ (r1_* feature checks, r2 two-stack, r3 chain, r4 probe cover, r5b full PPtr queue, r6_dll2 DLL remove, r7 OST select, r8 histogram, r9 while+break).
- pptr_linked_queue: fully verified enqueue and dequeue (review/r5b_pqueue.rs). This settles the draft's open question in favour of positional keys with reindexing. Added the missing idiom: vstd::modes::tracked_swap to move the map out of the Tracked field before Map::tracked_map_keys. Dropped is_disjoint from the constructs (not needed). Fixed the lemma_shift milestone statement.
- arena_doubly_linked_list: verified the full remove (review/r6_dll2.rs) and found that it FAILS without nodes.len() < usize::MAX (Verus cannot show an arena index != NIL). Moved that bound into the frozen well_formed and gave link_ok an explicit bounds conjunct. Added the same bound and trap to arena_list_walk.
- arena_list_walk: replaced the trivial get(h, Ghost(p)) (a one-line index read) with find(x) -> Option<usize>, whose None means x is absent from the whole view. Stated that distinctness is not needed here.
- order_statistic_tree: probe shows select verifies with zero proof lines, so it is now the warm-up milestone. Removed the lemma_inorder_sorted milestone (rank does not need sortedness, and it duplicated bst_inorder_sorted's lesson). Added a rank case-split milestone and made the size/len relation precise.
- open_addressing_insert: verified lemma_probe_covers (review/r4_covers.rs) and recorded the vstd div_mod lemmas it needs. Made the 'some slot is None', key-uniqueness and m-agreement clauses precise.
- two_stack_queue: the Seq cons-reverse lemma is automatic (empty body verifies) and rev_onto verified. Removed the claim that a hand-proved Seq lemma is needed, and made the dequeue/peek contracts explicit.
- hashmap_word_count renamed to hashmap_histogram (keys are u64). Probed the loop; recorded the one helper lemma it needs and the overlap with M04/M40 (the new lesson is the growing map domain).
- chained_hash_table: verified nested IndexMut set and the usize/u64 home-bucket cast. Removed the draft's spurious cast trap, added 'nb unchanged' to insert's ensures, and flagged the medium-band timing risk with a fallback reshape.
- heap_push_sift_up: resolved the draft's open question. The stub must NOT give the 'heap except at k' predicate (with it the problem drops to easy); swap's contract is stated precisely.
- features_checked: split the mixed mem::swap/replace/clone entry into one ok and two not-ok entries. Corrected the loop/break claim (while with invariant_except_break + ensures works; only plain invariant without a loop ensures loses the postcondition). Added entries for tracked_swap, the probe-cover lemma, the DLL NIL bound, OST select, the reverse lemma, the HashMap histogram and the usize cast. Re-verified Tracked(mut ..) parameter rejection, free-on-init failure, `t->left is Node` error, mem::replace unsupported, tracked_map_keys method-form error and HashMap without the hash broadcast.
- three_node_pptr_list: made the sum3 shape precondition and the unlink_middle postconditions (pptr, is_init, val unchanged) explicit.
- Checked all absorbed problems against their files: M27 'Boxed linked list', H05 'Linked stack', H06 'BST map' are present with the correct IDs and unchanged specs. Counts: 3 easy, 12 medium, 7 hard (on target, no padding).

</details>

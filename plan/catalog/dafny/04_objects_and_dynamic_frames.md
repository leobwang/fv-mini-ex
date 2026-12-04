# Dafny 04 · Objects and dynamic frames

Catalog section for `dafny/medium|hard/04_objects_and_dynamic_frames/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E086–E088 and M045)

- **Model (no channel, crash or leakage model).** The §13 domains do not apply here, and the only "model" is the heap. Each ADT class uses these exact names: a concrete field `data: array<int>` (or other named fields), `ghost var Contents` (a seq, set or map of ints) and `ghost var Repr: set<object>`. Its invariant is `ghost predicate Valid() reads this, Repr ensures Valid() ==> this in Repr`, with the body starting `this in Repr && data in Repr && …`. Contracts:
  - constructor: `ensures Valid() && fresh(Repr) && Contents == …`
  - mutator: `requires Valid() …`, `modifies Repr`, `ensures Valid() && fresh(Repr - old(Repr))`, plus one `ensures Contents == old(Contents)…`
  - query: no `modifies`
  - returned copy: `ensures s.Valid() && fresh(s.Repr) && s.Contents == Contents`
- **Frozen Client.** A top-level `method Client()` after the class. It builds two objects (`b` plus a second one, `s`), interleaves calls, and ends with `assert X.Valid() && X.Contents == [literal]` on each object. Easies with frame-only holes use `Client(a, b, c)` with explicit `requires c != a && c != b` instead.
- **Layout.** Problem and solution files have no module and sit at top level.
  - Header line: `// ID | Title | time | tags`. Then GOAL, an optional `// BANNED: …` line, and GUIDE ("Entries R1–Rk …").
  - Before each hole's `// BEGIN SPEC`: a block `/* SKELETON · <member> */` with numbered steps, each step tagged with its entry (`R2`, `W1`) in the right margin.
  - Holes are empty bodies `{ }`.
  - At the end: `/* HINTS */` H1–H3, where H3 is nearly the full solution.
  - A frame-only hole uses the split-region layout: the one editable `reads`/`modifies` line sits between `// END SPEC` and `// BEGIN SPEC`. The stub is the widest frame (`reads *`, `reads s`, `modifies s`).
  - When a frame lesson relies on the caller not seeing the body, ban `ensures`.
- **Checkpoints.**
  - Quote Dafny's message verbatim, give the error count, and say where it lands. Name the failing `Valid()` conjunct, e.g. "one 'a postcondition could not be proved on this return path', on Valid's Contents == data[..]".
  - List every error of a multi-error checkpoint. The learner had to ask why "index out of range" was among the five. Measure every count; do not estimate it.
- **Guide.** `module <ID>Guide`. It never uses the exercise's class, field or method names (no Cell, Buffer, Node, Contents, Valid, Set, Snapshot). Placeholders:
  - `Box` with `var w` or `var v`. For dynamic frames: a one-slot `cell: array<int>`, `ghost var Val`, `ghost var Repr` and `Inv()` (not `Valid`).
  - `Lamp` (`watts`, `on`) for field frames.
  - Each R entry gets its own copy of the class (`R2_Box`, `R3_Box`, `R5_Box`, `W1_Box`) so its errors stay local.
  - Part W uses objects that are not the exercise's.
  - The guide header gives `tools/check-file <repo path>`. It must also say that check-file takes only repo problem, solution and guide files, and give `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>` for scratch copies. M045 has this line; E086–E088 do not yet.
- **Cheatsheet sections, in order:**
  - Assumed / New here
  - Terms (mediums)
  - How to read an entry
  - Reading the verifier output (table: Dafny says | It means | Usual fix)
  - Part per hole
  - Traps
  - `## Cheatsheet` (table: Need | Write | Entry)
- **ANNOTATION_EFFECTS link:** `../../ANNOTATION_EFFECTS.md` from easy, `../../../ANNOTATION_EFFECTS.md` from medium and hard.
- **Measured facts: frames.**
  - A frame lesson needs an `opaque` function or predicate. With a visible body, Dafny unfolds it and `reads *` or `reads s` passes (E087, E088).
  - `reads *` combined with anything else is a resolution error.
  - A field frame `s`f` needs no `s !! t`.
  - A callee's frame must lie inside the caller's. An `ensures …unchanged` does not fix "call might violate context's modifies clause".
- **Measured facts: fresh and loops.**
  - `fresh` in a loop invariant counts from method entry.
  - At a loop head, Dafny forgets the fields of every object allocated in the method (the R3 probe `a.w == 5` fails).
  - Distinctness lessons use equal values (`val == 0`): with `val == i`, distinctness follows from the values.
- **Measured facts: arrays and constructors.**
  - `new int[n]` gives unknown elements, so write `new int[n](_ => 0)` with `seq(n, _ => 0)`.
  - Before `new;`, a constructor may only assign fields of `this`, never read them, so `Contents := data[..]` there is a resolution error.
  - Copy arrays with a `forall` statement, which needs no invariants. A `for` loop writing a fresh object's array without invariants gives 5 errors: the modifies error and index out of range at the write, and 3 postcondition errors at the return.
- **Measured facts: footprints.**
  - A shallow copy, or `s := this`, fails only on `fresh(s.Repr)`.
  - Dropping a mutator's `fresh(Repr - old(Repr))` breaks only the second and later calls: "call might violate context's modifies clause", and the second object's `Valid()` and `Contents` are lost.
  - Every one of these verified with no `{:autocontracts}` and no extra asserts.
- **Spell out derived facts.** The learner flagged that `s.data.Length == data.Length` is never explained. It follows from the constructor's `Contents == seq(n, _ => 0)` plus `Valid()`'s `Contents == data[..]`. Later SKELETONs must state every such derived fact and say that it needs no assert, as M045's SKELETON now does.
- **Catalog drift to fix.** The built E088 differs from its card. It is `Node {next: Node?, marked: bool}`, `opaque ghost predicate Closed(s)` with `reads s`next`, and `MarkAll(s)` with `modifies s`marked`, at 2-3 min. The card describes Reset and tag at 1-2 min. H031 (mark phase) should reuse the names `Node`, `next` and `marked`. The migrated problems keep their own field names: M044 `Stack` uses `data` and `size`, H025 `Queue` uses `buf`, `head`, `count` and `Capacity()`. New problems follow M044/M045's field order and contract text word for word.


**Scope:** Dafny's heap: classes and objects, frames (reads, modifies, field-granular frames o`f, fresh, unchanged, old, labels), the dynamic-frames idiom (Valid() plus ghost Repr plus ghost abstract state that clients reason about), traits with frames, and heap-linked structures (node chains, queues, doubly linked lists, mutable trees, hash tables, object graphs). Boundaries: immutable datatype structures belong to 03 (H05's BST stays there), module `refines` and abstract-to-concrete refinement belong to 09, storage-engine indexes (open addressing, persistence, the buffer pool) belong to 13. This topic is about getting heap ownership and frames right.

**Libraries and features:** Dafny 4.11.0 core language only (no DafnyStdLibs): class, trait/extends, constructor, array/array<seq<..>>, nullable class types (Node?), ghost var / ghost const fields, ghost predicate Valid() with reads/decreases, reads/modifies/fresh/unchanged/old/old@label, field-granular frame expressions (c`val, heap`children in reads and modifies), loop modifies clauses, aggregate forall statements, set comprehensions over objects, twostate lemma, opaque function, older parameters, {:autocontracts} (one problem only), ghost method parameters.

**Modeling rules** (every problem in this topic states these):

- Every ADT class exposes ghost abstract state (Contents: seq/set/map, or Total) plus ghost var Repr: set<object>. Clients, including the frozen Client method in every problem, reason only about these and the contracts, never about representation fields.
- Standard contract shape, frozen in every spec: ghost predicate Valid() reads this, Repr with ensures Valid() ==> this in Repr; constructors ensure Valid() && fresh(Repr); mutators have requires Valid(), modifies Repr, ensures Valid() && fresh(Repr - old(Repr)); queries have no modifies clause. Deviations are named on the card (Release in the pool problem modifies only this; Concat modifies both Reprs and promises fresh(other.Repr - old(other.Repr))).
- Recursive per-node Valid() must say decreases Repr. A recursive or dynamically dispatched method must say decreases Repr. A trait-level Valid() that implementations call on sub-objects says decreases Repr, 1.
- Each problem states which representation it freezes: a recursive per-node Valid (node chain, iterator, mutable BST) or a ghost spine seq<Node> owned by the container (queue, doubly linked list, reversal). Where Valid() is learner-designed (H04, linked queue, mutable BST, autocontracts set, CostInv, Pair.Valid), the frozen contract must return real data or the Client must assert concrete values, so that an unfaithful Valid cannot verify.
- Values are int/nat/bool and sequences, sets or maps of them. No real, no float. Hash function frozen as k % n, which is Euclidean and non-negative in Dafny for n > 0.
- Safety only. Loops and recursion must terminate, which is Dafny's default check, but nothing is stated about eventual behaviour. Cost is modelled only as ghost instrumentation counters (copies, ops), never as time. A ghost cost counter must be tied to the real work by a frozen two-state ensures (for an array: data != old(data) ==> copies == old(copies) + <elements moved>, data == old(data) ==> copies == old(copies)), so a solution cannot reallocate without paying.
- Warnings are errors, so specs must avoid: old() on ghost const fields; bodyless methods or functions (every spec member needs a body or a hole); multi-line ==> without parentheses; set comprehensions not wrapped in parentheses inside && chains; the identifier `witness` (reserved).
- Sets of owned nodes are typed: write {this as object} + Elems(s), with Elems(s: seq<Node>): set<Node>. Do not use set n: Node | n in s :: n as object, which defeats automation.
- Predicates that quantify existentially over seq<Obj> (paths) need an older parameter on the path argument.
- When an operation may write only one field of many objects (marking in a collector), the spec uses a field-granular frame (modifies heap`marked, reads heap`children) instead of a 'field unchanged' postcondition.
- Every problem ships a frozen Client method that exercises aliasing or disjointness: two objects of the class, interleaved calls, asserts on both.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E086 | Fresh cells in a loop | easy | 2-3 min |  |
| E087 | The reads clause is the frame | easy | 1-2 min |  |
| E088 | Frames that name a field | easy | 1-2 min |  |
| M042 | Counter class | medium | 8-12 min | M24 |
| M043 | Two-state lemma | medium | 15-20 min | M27 |
| M044 | Growable stack | medium | 15-20 min | M25 |
| M045 | Snapshot keeps its own frame | medium | 8-12 min |  |
| M046 | Array-backed set with autocontracts | medium | 12-18 min |  |
| M047 | Grow-and-shrink vector: amortized copy cost | medium | 15-20 min |  |
| M048 | Linked nodes with a recursive Valid | medium | 12-18 min |  |
| M049 | Iterator over a linked list | medium | 12-18 min |  |
| M050 | Node pool: ownership transfer | medium | 12-18 min |  |
| M051 | Subject and observers | medium | 10-15 min |  |
| M052 | Shapes trait | medium | 10-15 min | M26 |
| M053 | Composite accumulator through a trait | medium | 15-20 min |  |
| H025 | Circular buffer queue | hard | 45-90 min | H04 |
| H026 | Linked queue with a tail pointer and O(1) concat | hard | 45-90 min |  |
| H027 | Doubly linked list with removal by handle | hard | 60-120 min |  |
| H028 | In-place list reversal | hard | 45-90 min |  |
| H029 | Mutable binary search tree with object nodes | hard | 45-90 min |  |
| H030 | Hash table with chaining refines a map | hard | 60-120 min |  |
| H031 | Mark phase of a mark-sweep collector | hard | 60-120 min |  |

#### E086 · Fresh cells in a loop

`fresh_cells_in_a_loop` · easy · 2-3 min

- **Spec:** Frozen class Cell { var val: int; constructor (v: int) ensures val == v }. Implement method MakeCells(n: nat) returns (r: seq<Cell>) ensuring |r| == n, forall i :: 0 <= i < n ==> fresh(r[i]) && r[i].val == 0, and forall i, j :: 0 <= i < j < n ==> r[i] != r[j].
- **Constructs:** fresh in a loop invariant, new inside a loop, object distinctness
- **Notes:** Use val == 0, not val == i: with distinct values, distinctness follows from the values (p16b). With val == 0, dropping the distinctness invariant fails the postcondition (p16d). fresh in an invariant means 'allocated since method entry'. Differs from E33 (fresh array): here many objects and their identity.

#### E087 · The reads clause is the frame

`reads_clause_is_the_frame` · easy · 1-2 min

- **Spec:** Frozen class Cell { var val: int }. opaque function Total(a: Cell, b: Cell): int { a.val + b.val }, with its reads clause on an editable line between two spec regions (signature region, then body region). Frozen Client(a, b, c) requires c != a && c != b, modifies c, takes t := Total(a, b), writes c.val, and asserts Total(a, b) == t. The learner writes the reads clause.
- **Constructs:** reads clause on a function, frame axiom, opaque function (known from M17)
- **Notes:** Must be opaque: with a transparent body, `reads *` also passes the Client (p15b). With opaque: `reads *` fails the Client assert, `reads a` fails the reads check, `reads a, b` passes (p15c). Split-region layout per DESIGN 5.

#### E088 · Frames that name a field

`field_granular_frames` · easy · 1-2 min

- **Spec:** Frozen class Cell { var val: int; var tag: int }. method Reset(c: Cell) ensures c.val == 0 { c.val := 0; } with its modifies clause on an editable line between two spec regions. Frozen Client(c: Cell) has modifies c`val, saves t := c.tag, calls Reset(c), and asserts c.tag == t && c.val == 0. The learner writes the modifies clause.
- **Constructs:** field-granular frame expression o`f in modifies
- **Notes:** Probe r7: `modifies c`val` passes; `modifies c` gives 'call might violate context's modifies clause' and loses c.tag; no clause fails the write. Replaces the draft's 'increment a set of cells' warm-up, which repeated E34's aggregate forall. Prepares the mark-phase hard problem, whose spec uses modifies heap`marked and reads heap`children.

#### M042 · Counter class

`counter_class` · medium · 8-12 min, was M24

- **Spec:** Implement class Counter (var count: nat; constructor(start: nat) ensures count == start; Inc modifies this ensures count == old(count) + 1; Dec requires count > 0 modifies this ensures count == old(count) - 1), method Transfer(from, to: Counter) requiring from != to && from.count > 0 (modifies from, to; decrements from and increments to), and MakeTwo() returning fresh, distinct counters with counts 0 and 10.
- **Constructs:** class, fields, constructor, this, modifies this, modifies a, b, old on fields, fresh, aliasing
- **Notes:** Existing problem, moves unchanged into 04_objects_and_dynamic_frames. First medium of the topic.

#### M043 · Two-state lemma

`twostate_lemma` · medium · 15-20 min, was M27

- **Spec:** Frozen Sum over seq<int> (recursive on s[1..]). Prove twostate lemma SumBumped(a: array<int>, i: int): if 0 <= i < a.Length, a[i] == old(a[i]) + 1 and every other element is unchanged, then Sum(a[..]) == Sum(old(a[..])) + 1. Implement Bump(a, i) with modifies a and ensures Sum(a[..]) == Sum(old(a[..])) + 1, using the lemma.
- **Constructs:** twostate lemma, old in lemmas, seq update s[i := v], helper induction lemma
- **Notes:** Existing problem, unchanged. Two-heap reasoning; it is the topic's one problem about old as a heap rather than objects (see open questions).

#### M044 · Growable stack

`growable_stack` · medium · 15-20 min, was M25

- **Spec:** Class Stack with ghost Contents: seq<int>, ghost Repr, data: array<int>, size: nat, and frozen Valid() (this and data in Repr, 0 < data.Length, size <= data.Length, Contents == data[..size]). Implement the constructor (Valid, fresh(Repr), Contents == []), Push (doubles the array when full; Contents == old(Contents) + [x]; fresh(Repr - old(Repr))) and Pop (returns the last element, drops it). The frozen Client pushes 1..5, pops once and asserts x == 5 and Contents == [1, 2, 3, 4].
- **Constructs:** Valid(), ghost Repr, ghost Contents, fresh(Repr - old(Repr)), copying into a fresh array
- **Notes:** Existing problem, unchanged. It introduces the dynamic-frames contract shape that every later problem reuses.

#### M045 · Snapshot keeps its own frame

`snapshot_buffer` · medium · 8-12 min

- **Spec:** Frozen class Buffer { data: array<int>; ghost Contents: seq<int>; ghost Repr; Valid(): this, data in Repr && Contents == data[..] }. Implement constructor(n) (all zeros, fresh(Repr), |Contents| == n), Set(i, v) (requires Valid() && i < |Contents|; modifies Repr; ensures Valid() && fresh(Repr - old(Repr)) && Contents == old(Contents)[i := v]) and Snapshot() returns (s: Buffer) ensures s.Valid() && fresh(s.Repr) && s.Contents == Contents (a deep copy). The frozen Client snapshots b, writes b twice, then asserts s.Valid(), s's contents equal b's old contents, and b's new contents.
- **Constructs:** fresh(s.Repr) for a returned object, client-side disjointness, writing fields of a freshly allocated object
- **Notes:** The lesson is why every mutator promises fresh(Repr - old(Repr)): removing it from Set breaks the Client with 'call might violate context's modifies clause' and loses s.Valid() (p14b). That is the guide experiment. Bodies are short; keep at the low end of medium.

#### M046 · Array-backed set with autocontracts

`autocontracts_int_set` · medium · 12-18 min

- **Spec:** Frozen class {:autocontracts} IntSet { ghost var Contents: set<int>; var elems: array<int>; var n: nat }. The learner writes the body of ghost predicate Valid() (no reads clause: generated). Implement constructor() ensures Contents == {}, Contains(x) returns (b) ensures b <==> x in Contents (linear scan), and Add(x) ensures Contents == old(Contents) + {x} (grow by allocating a larger array when full). The frozen Client adds 3, 3, 5 and asserts Contains(3), !Contains(4) and Contents == {3, 5}.
- **Constructs:** {:autocontracts} (what it generates: Repr, requires/ensures Valid(), modifies Repr, fresh(Repr - old(Repr)), Repr update after a field swap), set comprehension over an array prefix, learner-designed Valid
- **Notes:** Placed after M25 so the learner sees the boilerplate written by hand, then generated. Probe r1: no warnings at 4.11; Valid = bounds && Contents == (set i | 0 <= i < n :: elems[i]); remaining work is the set-equality step in Add. The spec must not mention Repr. Contains/!Contains returning real answers forces a faithful Valid. Not storing duplicates is a hint, not a spec obligation. The only problem allowed to use autocontracts.

#### M047 · Grow-and-shrink vector: amortized copy cost

`vector_amortized_resize` · medium · 15-20 min

- **Spec:** Class Vec { data: array<int>; size: nat; ghost Contents: seq<int>; ghost copies: nat; ghost ops: nat; ghost Repr }. Frozen Valid() = representation facts (this, data in Repr, 0 < data.Length, size <= data.Length, Contents == data[..size]) && CostInv(), where ghost predicate CostInv() reads this, Repr has its body as a hole. Implement constructor() (Contents == [], copies == 0, ops == 0), Push(x) and Pop() (standard contract; ops == old(ops) + 1; exact Contents updates) with frozen accounting ensures data != old(data) ==> copies == old(copies) + |elements moved| (old(size) for Push, |Contents| for Pop) and data == old(data) ==> copies == old(copies), and public bounds copies <= 2 * ops and data.Length <= 4 * |Contents| + 3.
- **Constructs:** ghost cost instrumentation tied to reallocation by a two-state ensures, potential-function invariant, Valid composed of a learner-written conjunct
- **Notes:** Reshaped from the draft's append-only Vec, which was M25's doubling array again and whose ghost counter could be bypassed. The accounting ensures on data identity closes that gap (any reallocation changes data and must pay). Growing by +1 breaks copies <= 2*ops; never shrinking breaks the space bound, so both bounds force the design (double when full, halve when 4*size <= cap && cap >= 4). Trap: copies <= 2*ops is not inductive (r6b fails). Working CostInv (r6, 8 verified, no hints): copies + Phi <= 2*ops with Phi = if 2*size >= cap then 2*size - cap else cap/2 - size, plus size > 0 ==> cap <= 4*size and size == 0 ==> cap <= 3 (cap 3 is reachable; <= 2 fails). H2 names the potential method, H3 gives Phi.

#### M048 · Linked nodes with a recursive Valid

`node_chain_recursive_valid` · medium · 12-18 min

- **Spec:** Frozen class Node { val; next: Node?; ghost Contents: seq<int>; ghost Repr; ghost predicate Valid() reads this, Repr decreases Repr (this in Repr; if next != null then next in Repr, next.Repr <= Repr, this !in next.Repr, next.Valid(), Contents == [val] + next.Contents; else Contents == [val]) }. Implement the Node constructor(x, nxt) (requires nxt == null || nxt.Valid(); ensures Valid(), Contents, fresh(Repr - (if nxt == null then {} else nxt.Repr))), recursive Node.Append(x) (decreases Repr, modifies Repr, Contents == old(Contents) + [x], fresh(Repr - old(Repr))), and LinkedStack (head: Node?, frozen Valid) Push/Pop. Frozen Client uses two stacks.
- **Constructs:** nullable class types, recursive Valid with decreases Repr, recursive method with decreases Repr, updating ghost state after a recursive call
- **Notes:** With the frozen Valid, correct bodies verify without hints (p02). The work is the ghost bookkeeping after next.Append (Repr := Repr + next.Repr; Contents := [val] + next.Contents) and Repr growth in Push. Card trap: every node on the path changes its ghost state, which is why this representation cannot give an O(1) tail append (motivates the hard linked queue).

#### M049 · Iterator over a linked list

`linked_list_iterator` · medium · 12-18 min

- **Spec:** Given Node/LinkedStack from the node-chain problem (bodies supplied, frozen). Frozen class Iter { ghost const list: LinkedStack; cur: Node?; ghost Visited, Remaining: seq<int>; Valid() reads this, list, list.Repr: list.Valid(), this !in list.Repr, Visited + Remaining == list.Contents, cur's chain holds Remaining }. Implement constructor(l) requires l.Valid() ensures Valid() && fresh(this) && list == l && Visited == [] && Remaining == l.Contents, HasNext() returns (b) ensures b <==> Remaining != [], and Next() returns (x) requires Valid() && Remaining != [] modifies this ensures Valid() && list == old(list)... no: list unchanged follows from ghost const; x == old(Remaining)[0], Visited == old(Visited) + [x], Remaining == old(Remaining)[1..]. Then implement SumAll(l) returns (s) requires l.Valid() ensures s == Sum(l.Contents) with a while loop over the iterator.
- **Constructs:** an object whose Valid reads another object's Repr, ghost const field, modifies this only, client loop with invariants on another object's ghost state, old@label
- **Notes:** Do NOT write old(list) anywhere: list is a ghost const, so 'list == old(list)' is a warning-turned-error (r2); it is unchanged by construction. The iterator never modifies the list, so list.Valid() survives by its reads frame (needs this !in list.Repr, free in the constructor since this is fresh). Define Sum by its last element so Sum(Visited + [x]) unfolds. Loop invariants: it.Valid(), it.list == l, fresh(it), s == Sum(it.Visited), plus decreases |it.Remaining| and an extensionality assert via old@L (p02 verified). The native iterator construct is not used (see open questions).

#### M050 · Node pool: ownership transfer

`node_pool_ownership_transfer` · medium · 12-18 min

- **Spec:** Frozen class PNode { var val: int }, Elems(s: seq<PNode>): set<PNode>, and class Pool { var free: seq<PNode>; ghost Repr; Valid(): this in Repr && Repr == {this as object} + Elems(free) && free pairwise distinct }. Implement constructor, Available() returns |free|, Alloc() returns (n) with modifies this ensuring Valid(), n !in Repr, Repr == old(Repr) - {n}, (fresh(n) || n in old(Repr)) (reuse a free node or allocate), and Release(n) requiring Valid() && n !in Repr, modifies this, ensuring Valid() && Repr == old(Repr) + {n}. The frozen Client allocates a and b, asserts a != b, writes both, releases a, reallocates c, writes c, and asserts b.val is intact.
- **Constructs:** moving objects into and out of Repr, fresh-or-previously-owned postconditions, set extensionality on owned sets
- **Notes:** Elems must return set<PNode>; the `set n: PNode | n in s :: n as object` form fails even with hints (p12 vs p12b). c != b in the Client follows from the contract alone (b !in Repr after its Alloc; c fresh or from Repr). Release modifies only this: the node itself is not written. This is a free-list allocator, the ownership pattern under arena/slab allocators.

#### M051 · Subject and observers

`subject_observer` · medium · 10-15 min

- **Spec:** Frozen class Observer { var cache: int; var subject: Subject? } and class Subject { value: int; list: seq<Observer>; ghost obs: set<Observer>; Valid() reads this, obs: obs == set of list elements, list pairwise distinct, every o in obs has o.cache == value && o.subject == this }. Implement constructor(v) (obs == {}, value == v), Register(o) requires Valid() && o !in obs, modifies this, o, ensures Valid() && obs == old(obs) + {o}, and SetValue(v) requires Valid(), modifies this, obs, ensures Valid() && value == v && obs == old(obs). The frozen Client has two Valid subjects with disjoint obs, calls s1.SetValue(5), and asserts s2.Valid() and an s2 observer's cache unchanged.
- **Constructs:** invariant spanning objects the class does not own, modifies a ghost set of objects, loop over a seq with distinctness and a loop modifies clause, frame of an unrelated invariant
- **Notes:** Unlike Repr ownership, Valid reads observers that anyone can write; the card names this weakness (a third-party write to an observer, or registering one observer with two subjects, breaks Valid). The Client passes only because the obs sets are disjoint. Probe p11 verified Register, a SetValue loop (invariants on prefix caches and subject == this, `modifies obs`) and the Client.

#### M052 · Shapes trait

`shapes_trait` · medium · 10-15 min, was M26

- **Spec:** Trait Shape with function Perimeter(): nat reads this and method Grow(d: nat) modifies this ensures Perimeter() == old(Perimeter()) + 4 * d. Implement Square (side) and Rect (w, h) that extend it, with constructors and their Perimeter/Grow. The frozen Client builds Square(3) and Rect(2, 5), dispatches Grow(1) through a seq<Shape> on the Rect, and asserts r.Perimeter() == 18 and sq.Perimeter() == 12.
- **Constructs:** trait, extends, override specs, dynamic dispatch, upcast with as
- **Notes:** Existing problem, unchanged. Trait without frames; the composite accumulator problem next adds Repr/Valid to a trait.

#### M053 · Composite accumulator through a trait

`composite_accumulator_trait` · medium · 15-20 min

- **Spec:** Frozen trait Accumulator { ghost var Repr: set<object>; ghost var Total: int; ghost predicate Valid() reads this, Repr decreases Repr, 1 ensures Valid() ==> this in Repr; method Add(x: int) requires Valid() modifies Repr decreases Repr ensures Valid() && fresh(Repr - old(Repr)) && Total == old(Total) + x }. Implement class Leaf (var t: int) and class Pair (left, right: Accumulator) extending it: their Valid() bodies (holes), constructors (Leaf: Total == 0, fresh(Repr); Pair requires l.Valid() && r.Valid() && l.Repr !! r.Repr, ensures Valid() && Total == l.Total + r.Total && fresh(Repr - l.Repr - r.Repr)), and Add. The frozen Client builds Pair(Pair(Leaf, Leaf), Leaf), calls Add through the root and through a seq<Accumulator>, and asserts totals.
- **Constructs:** dynamic frames through a trait interface, Valid of children by dynamic dispatch, decreases Repr, 1, compositional Repr with disjointness
- **Notes:** Pair.Valid needs left/right in Repr, child.Repr <= Repr, this !in child.Repr, left.Repr !! right.Repr, child.Valid(), and Total == left.Total + right.Total; Leaf.Valid must tie Total to t (Client asserts totals, and a Leaf query is not needed since Total is ghost: the Client's assert on concrete totals after Adds forces Total bookkeeping). Pair.Add must update Repr := Repr + left.Repr (+ right). Probe p04 verified the whole design. Differs from M26 (no frames) and the node chain (one concrete class).

#### H025 · Circular buffer queue

`circular_buffer` · hard · 45-90 min, was H04

- **Spec:** Bounded FIFO queue class over a ring buffer (buf: array<int>, head: nat, count: nat, ghost Contents, ghost Repr) with frozen Wrap(k, n) = if k < n then k else k - n. The learner designs Valid() and Capacity(). Implement constructor(cap > 0) (Capacity() == cap), Enqueue (requires |Contents| < Capacity()), Front, and Dequeue, each with the standard Valid/Repr contract, Capacity preserved, and exact Contents updates. The frozen Client (capacity 2) interleaves enqueues and dequeues across the wrap point and asserts the values returned.
- **Constructs:** learner-designed Valid, modular ring indices without %, ghost Contents abstraction
- **Milestones:**
  1. WrapShift: Wrap(Wrap(h + 1, n) + i, n) == Wrap(h + 1 + i, n) for 0 <= h < n, 0 <= i, h + 1 + i < 2n
  2. Window(s, h, c): the logical contents of a ring with head h and c elements, with length and pointwise ensures
- **Notes:** Existing problem, unchanged. Solution path: Valid = objects in Repr, ranges, |Contents| == count, and forall i < count :: Contents[i] == buf[Wrap(head + i, buf.Length)]; then each method is a few lines. Topic 09 has the refinement (`refines`) version of a ring buffer; this one stays about the heap.

#### H026 · Linked queue with a tail pointer and O(1) concat

`linked_queue_tail_pointer` · hard · 45-90 min

- **Spec:** Frozen class QNode { var val: int; var next: QNode? } and class LinkedQueue { head, tail: QNode?; ghost Contents: seq<int>; ghost Repr } with Valid()'s signature frozen (reads this, Repr; ensures Valid() ==> this in Repr). The learner designs the body and may add ghost fields. Implement constructor, Enqueue(x) in O(1) at the tail (no loop, no recursion), Front, Dequeue, and Concat(other) in O(1): requires Valid() && other.Valid() && Repr !! other.Repr; modifies Repr, other.Repr; ensures Valid() && other.Valid() && Contents == old(Contents) + old(other.Contents) && other.Contents == [] && Repr !! other.Repr && fresh(Repr - old(Repr) - old(other.Repr)) && fresh(other.Repr - old(other.Repr)). The frozen Client concatenates two queues, then enqueues into both and dequeues from both, asserting values.
- **Constructs:** ghost spine seq<Node> owned by the container, invariants tying head/tail to the spine, moving nodes between two Reprs
- **Milestones:**
  1. Add ghost var Spine: seq<QNode> and state Valid in terms of it: Spine[i] in Repr, Spine[i].val == Contents[i], Spine[i].next == Spine[i + 1], head/tail are the ends, tail.next == null, Spine distinct, this !in Elems(Spine)
  2. Lemma: under that Valid, tail differs from every Spine[j] with j < |Spine| - 1 (so tail.next := n changes no other link)
  3. Concat: Spine := Spine + other.Spine, Repr := Repr + (other.Repr - {other}), other reset to the empty spine with Repr {other}
- **Notes:** O(1) is enforced by a card rule checked in review plus BANNED: while, and recursion is impossible without decreases on a non-recursive class; state 'BANNED: while' on the card. The per-node recursive Valid from the node-chain medium cannot give O(1) Enqueue; the insight is to move the abstraction into the container. Probe p06: with the spine Valid in containment form (Repr contains the spine, no exact equality), Enqueue, Dequeue and the Client verify without hints; exact Repr equality forces set-extensionality and object-typing trouble, so suggest containment in H2. The real work is Concat (disjointness, both Valids). Solution path: spine Valid, 3-line ghost updates per method, Concat linking tail.next := other.head plus spine/Repr transfer.

#### H027 · Doubly linked list with removal by handle

`doubly_linked_list` · hard · 60-120 min

- **Spec:** Frozen class DNode { val: int; prev, next: DNode? }, frozen ghost predicate Linked(N: seq<DNode>, head, tail: DNode?) reads set x | x in N (N pairwise distinct; for i < |N| - 1: N[i].next == N[i + 1] && N[i + 1].prev == N[i]; empty N iff head == tail == null; otherwise head == N[0], N[0].prev == null, tail == N[|N| - 1], tail.next == null), and class DList { head, tail; ghost Nodes: seq<DNode>; ghost Contents; ghost Repr; frozen Valid(): this in Repr, every Nodes[i] in Repr, Nodes[i].val == Contents[i], Linked(Nodes, head, tail) }. Implement constructor, PushFront(x) and PushBack(x) returning the fresh node handle n (Nodes == [n] + old(Nodes) / old(Nodes) + [n]), PopFront() returns (x), and Remove(ghost i: nat, n: DNode) requires Valid() && i < |Nodes| && Nodes[i] == n, ensures Contents == old(Contents)[..i] + old(Contents)[i + 1..] and Nodes == old(Nodes)[..i] + old(Nodes)[i + 1..], without loops. The frozen Client keeps three handles, removes the middle one, then the first, and asserts Contents.
- **Constructs:** bidirectional link invariant, ghost index parameter, old-heap link facts, index-shift reasoning over Nodes[..i] + Nodes[i + 1..]
- **Milestones:**
  1. Index-shift lemma: for N' == N[..i] + N[i + 1..], N'[k] == N[k] for k < i and N'[k] == N[k + 1] otherwise
  2. Remove: read p := n.prev and q := n.next first and assert which Nodes they are (N[i - 1] or null, N[i + 1] or null), before any write
  3. Remove postcondition: a forall statement over k < |Nodes| - 1 with cases k + 1 < i, k + 1 == i, k + 1 > i, citing old(N[k].next) / old(N[k + 1].prev)
  4. PushBack: the mirror of PushFront at the tail
- **Notes:** Modeling choice frozen in the spec: the adjacent-pair Linked form; the index-based form was flaky under the resource limit (p07), the adjacent-pair form verified Remove with 4 asserts and a 3-case forall (p07b, re-run by reviewer: 5 verified). Distinctness must be in Linked, because middle writes are framed only by it. Repr is containment form and a removed node stays in Repr (the card says so: the handle still belongs to the list and the caller must not write it). BANNED: while. This is the structure under an LRU cache (memory-hierarchy topic). Solution path: snapshot N := Nodes, relink p/q, update ghosts, one forall with three cases.

#### H028 · In-place list reversal

`in_place_list_reversal` · hard · 45-90 min

- **Spec:** Frozen class LNode { var val: int; var next: LNode? }, ghost predicate IsList(head: LNode?, N: seq<LNode>) reads set x | x in N (N pairwise distinct; head == N[0], or null when N is empty; N[i].next == N[i + 1]; last.next == null), and Rev<T>(s: seq<T>) (recursive on s[1..]). Implement method Reverse(head: LNode?, ghost N: seq<LNode>) returns (r: LNode?) with requires IsList(head, N), modifies set x | x in N, ensures IsList(r, Rev(N)) && forall x :: x in N ==> x.val == old(x.val), relinking the existing nodes in one loop without allocating (the frame and IsList over the same N rule out building a new list).
- **Constructs:** loop that mutates the heap, loop invariants over two node segments, framing of the untouched suffix, seq lemma about Rev
- **Milestones:**
  1. Lemma RevSnoc: Rev(s[..k + 1]) == [s[k]] + Rev(s[..k]) for 0 <= k < |s|
  2. Loop invariants: 0 <= k <= |N|, IsList(r, Rev(N[..k])) && IsList(cur, N[k..]) && vals unchanged, with k a ghost counter
  3. Frame step: writing cur.next (cur == N[k]) leaves IsList(nxt, N[k + 1..]) and the reversed prefix's links intact, by distinctness
- **Notes:** Probe p09: spec resolves without warnings; the naive loop fails only on invariant maintenance and the postconditions. N[..|N|] == N is needed at the exit. Distinct from M03 (array) and M22 (datatype): the lesson is two heap segments under mutation. Solution path: three-pointer loop with ghost k, RevSnoc, and asserts on N[..k+1][..k] and N[k..][1..] == N[k+1..].

#### H029 · Mutable binary search tree with object nodes

`mutable_bst` · hard · 45-90 min

- **Spec:** Frozen class TNode { key: int; left, right: TNode?; ghost Contents: set<int>; ghost Repr } and class Tree { root: TNode?; ghost Contents: set<int>; ghost Repr }. Only the signatures of both Valid()s are frozen (reads this, Repr; TNode's with decreases Repr). The learner designs both bodies. Implement Tree constructor (Contents == {}), Insert(k) (standard mutator contract, Contents == old(Contents) + {k}, via a recursive TNode.Insert), Contains(k) returns (b) ensures b <==> k in Contents by an iterative descent (BANNED recursion is not checkable, so the frozen Contains has no decreases and the card bans calling a TNode method from it), and Min() requires Valid() && Contents != {} ensures m in Contents && forall x :: x in Contents ==> m <= x (iterative). The frozen Client inserts keys out of order and asserts membership, non-membership and the minimum.
- **Constructs:** recursive ownership tree (child Repr inside parent Repr, siblings disjoint), learner-designed recursive Valid, iterative pointer descent with frame invariants
- **Milestones:**
  1. TNode.Valid(): this in Repr; for each non-null child: child in Repr, child.Repr <= Repr, this !in child.Repr, child.Valid(), keys of child.Contents on the correct side of key; left.Repr !! right.Repr; Contents == left ∪ {key} ∪ right
  2. TNode.Insert(k) contract: requires Valid(), modifies Repr, decreases Repr, ensures Valid(), fresh(Repr - old(Repr)), Contents == old(Contents) + {k}
  3. Descent invariant for Contains/Min: n != null ==> n.Valid() && n.Repr <= root.Repr && (k in Contents <==> k in n.Contents)
- **Notes:** Tier check: with a correct Valid, recursive Insert and Contains verify with no hints (p10), so freezing Valid would make this medium; Valid stays learner-designed and the descents are iterative (enforce by giving Contains/Min no TNode helpers and BANNED: a TNode method named in them is not mechanically checkable, so solution review checks it). Parenthesize multi-line ==> or the 'unusual indentation' warning becomes an error (p10). Distinct from H05 (immutable datatype BST, topic 03). Solution path: write the milestone Valid, then a 10-line recursive Insert and two while loops.

#### H030 · Hash table with chaining refines a map

`hash_table_chaining` · hard · 60-120 min

- **Spec:** Frozen Hash(k, n) = k % n (n > 0), NoDupKeys(b: seq<(int, int)>), and class HashMap { ghost M: map<int, int>; ghost Repr; buckets: array<seq<(int, int)>>; frozen Valid(): this, buckets in Repr, buckets.Length > 0, each bucket NoDupKeys, every entry e in bucket b has Hash(e.0, buckets.Length) == b && e.0 in M && M[e.0] == e.1, and every k in M has (k, M[k]) in buckets[Hash(k, buckets.Length)] }, plus NumBuckets(). Implement constructor(n > 0) (M == map[], NumBuckets() == n), Get(k) returns (found, v) (found <==> k in M; found ==> v == M[k]), Put(k, v) (M == old(M)[k := v]), Remove(k) (M == old(M) - {k}), and Resize() (M unchanged, NumBuckets() == 2 * old(NumBuckets()), rehashing every entry into a fresh array). All mutators use the standard contract. The frozen Client puts, overwrites, removes, resizes, and gets on two maps.
- **Constructs:** abstraction to a ghost map, array of value-type buckets, rehash into a fresh array (Repr change), nested loop invariants over processed buckets
- **Milestones:**
  1. BucketFind: index of key k in a NoDupKeys bucket, or |b| if absent, with spec
  2. BucketRemove(b, k): b without the entry for k; NoDupKeys preserved, membership of every other entry unchanged
  3. Resize invariant: the new array holds exactly the entries of old buckets [0, i) plus the first j entries of bucket i, each at Hash(key, 2n), each new bucket NoDupKeys
  4. Final Resize step: buckets := nb; Repr := Repr + {nb}; Valid follows from the invariant at i == old length
- **Notes:** Probe p08: spec resolves without trigger warnings, `new seq<(int, int)>[n](_ => [])` works, Get verifies against the frozen Valid with one invariant. Valid is frozen because the lesson is the heap representation and the rehash, not the abstraction design. Keys are unique across buckets because M is a function, which gives NoDupKeys after rehash. Coordinate with topic 13 so its hash index adds open addressing or persistence instead. Solution path: Put/Remove rewrite buckets[h] using BucketFind/BucketRemove; Resize is a two-level loop with the milestone invariant.

#### H031 · Mark phase of a mark-sweep collector

`gc_mark_phase` · hard · 60-120 min

- **Spec:** Frozen class Obj { var marked: bool; var children: seq<Obj> }, Closed(heap: set<Obj>) reads heap`children (children of heap objects stay in heap), IsPath(older p: seq<Obj>, heap) reads heap`children (non-empty, elements in heap, p[i + 1] in p[i].children), and Reachable(roots, n, heap) reads heap`children := exists p :: IsPath(p, heap) && p[0] in roots && p[|p| - 1] == n. Implement method Mark(heap, roots) with requires roots <= heap && Closed(heap) && no heap object marked, modifies heap`marked, ensures forall n :: n in heap ==> (n.marked <==> Reachable(roots, n, heap)), using an explicit worklist (a seq<Obj> stack).
- **Constructs:** object graph with cycles, worklist loop over heap objects, field-granular frames (modifies heap`marked), ghost path witnesses, completeness by a closure lemma, older parameters
- **Milestones:**
  1. ClosedMarked: if all roots are marked and every marked heap object's children are marked, every object on a path from a root is marked (induction on |p|)
  2. PathSnoc: IsPath(p, heap) && c in p[|p| - 1].children && c in heap ==> IsPath(p + [c], heap)
  3. Loop invariants: stack objects are in heap and marked; every marked object is Reachable; every marked object not on the stack has all children marked
  4. Termination: decreases |set o | o in heap && !o.marked|, |stack| (lexicographic)
- **Notes:** Reshaped: the field-granular frame modifies heap`marked replaces the draft's 'children unchanged' postcondition (children cannot be written at all), and reads heap`children makes Reachable invariant under marking by the frame axiom (r8: MarkAll preserves Reachable with no hints; empty Mark fails only the postcondition). Warm-up: field_granular_frames. `older` on IsPath's path parameter is required (r3 error without it); `witness` is reserved. Soundness: when marking child c of n, extract a path for n with :| from Reachable and extend it with PathSnoc. Completeness: ClosedMarked when the stack is empty. Initialise by marking the roots in a :| loop over a shrinking set. Solution path: two loops (roots, then worklist with an inner children loop) plus the two lemmas.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| unchanged(d) in ensures; method modifies only c | yes | draft p01_basics.dfy SetOne: `modifies c ensures c.val == 1 && unchanged(d)` verified |
| reads frame of a function survives writes to other objects (opaque Total) | yes | draft p15c.dfy: `opaque function Total(a: Cell, b: Cell): int reads a, b` passes client; `reads *` gives 'assertion might not hold'; `reads a` gives 'insufficient reads clause to read field' |
| transparent function body defeats a reads-precision exercise | yes | draft p15b.dfy: non-opaque Total with `reads *` still passes the client, so the warm-up must use `opaque function` |
| field-granular modifies clause c`val (reviewer probe) | yes | r7.dfy: Reset(c) with `modifies c`val` and Client `modifies c`val` asserting c.tag unchanged: 4 verified; with `modifies c`: 'call might violate context's modifies clause' + 'assertion might not hold' |
| field-granular reads heap`children on a ghost predicate over set<Obj> with older parameter; modifies heap`marked (reviewer probe) | yes | r8_gc_field.dfy: Closed/IsPath(older p)/Reachable all `reads heap`children` resolve; MarkAll with `modifies s`marked` and an aggregate forall preserves Reachable with no hints (6 verified); empty Mark body fails only its postcondition |
| Reachable preserved across a marked write even with coarse reads heap (reviewer probe) | yes | r4_gc_frames.dfy MarkOne: `requires Reachable(roots,n,heap) modifies o ensures Reachable(roots,n,heap) { o.marked := true; }` verified (4 verified) |
| aggregate forall over a set of objects (modifies s) | yes | draft p18_incset.dfy verified; r8 MarkAll `forall o \| o in s { o.marked := !o.marked; }` verified |
| modifies set comprehension over seq of objects + loop modifies clause | yes | draft p01 IncAll verified |
| disjointness operator !! on set<object> | yes | draft p01 Disjoint, p03 AddBoth `requires a.Repr !! b.Repr` verified |
| ghost method parameter | yes | draft p07b `Remove(ghost i: nat, n: DNode)`; reviewer re-ran p07b_dll.dfy: 5 verified, 0 errors |
| k % n non-negative for int k, n > 0 | yes | draft p01 lemma ModNonneg `ensures 0 <= k % n < n` proved with empty body |
| fresh(...) in loop invariant; new objects distinct from earlier ones | yes | draft p16c verified; p16d (distinctness invariant removed) fails postcondition |
| nullable class type Node?, recursive ghost predicate Valid() reads this, Repr decreases Repr | yes | draft p02_node_chain.dfy verified; p10_bst.dfy TNode.Valid recursive on two children verified |
| recursive method with decreases Repr updating ghost Contents/Repr | yes | draft p02 Node.Append verified without hints |
| ghost const field assigned in constructor | yes | draft p02 Iter `ghost const list: LinkedStack`; reviewer r2_ghostconst.dfy constructor `list := l` verified |
| old() on a ghost const field | **no** | reviewer r2_ghostconst.dfy: `ensures list == old(list)` gives Warning 'Argument to 'old' does not dereference the mutable heap, so this use of 'old' has no effect' and 'Compilation failed because warnings were found and --allow-warnings is false' |
| labels and old@L | yes | draft p02 SumAll: `label L: var x := it.Next(); assert it.Visited[..\|it.Visited\|-1] == old@L(it.Visited);` verified |
| trait with ghost var fields, abstract Valid() overridden, dispatch through seq<Trait> | yes | draft p03_trait_frames.dfy 22 verified |
| composite: trait Valid calling Valid() of trait-typed children (decreases Repr, 1), dispatched Add with decreases Repr | yes | draft p04_composite.dfy 16 verified |
| exists over seq<Obj> in a predicate (paths) without older | **no** | reviewer r3_path.dfy: 'a exists expression involved in a predicate definition is not allowed to depend on the set of allocated references, but values of 'p' (of type 'seq<Obj>') may contain references (see documentation for 'older' parameters)' |
| older parameter fixes the path predicate | yes | reviewer r4/r8: `ghost predicate IsPath(older p: seq<Obj>, heap: set<Obj>)` with Reachable `exists p :: IsPath(p, heap) && ...` resolves, no trigger warnings; draft p05e ClosedMarked verified |
| identifier `witness` | **no** | draft p05: `ghost var witness: ...` gives parse error 'invalid Ident' (reserved keyword) |
| set comprehension inside && chain needs parentheses | yes | draft p06: unparenthesized form gives a type error; parenthesized resolves; reviewer r1 `Contents == (set i \| 0 <= i < n :: elems[i])` resolves |
| ghost-spine queue with tail pointer (containment-form Repr) | yes | draft p06_queue_spine.dfy Enqueue/Dequeue/Client verified with no hints |
| doubly linked list Remove-by-handle with ghost Nodes, adjacent-pair Linked | yes | reviewer re-ran p07b_dll.dfy: 'Dafny program verifier finished with 5 verified, 0 errors' (Valid uses containment `Nodes[i] in Repr`; Remove keeps n in Repr) |
| array of seq buckets, map ghost state, map minus, function in old() | yes | draft p08_hash.dfy `new seq<(int, int)>[n](_ => [])`, `M - {k}`, `old(NumBuckets())` resolve; Get verified |
| bodyless method in spec | **no** | draft p08: 'This ensures clause is part of a bodyless method. Add the {:axiom} attribute' warning, an error under warnings-as-errors |
| in-place reversal spec over ghost spine | yes | draft p09_reverse.dfy resolves without warnings; naive loop fails only on invariants/postconditions |
| mutable BST with recursive Repr ownership | yes | draft p10_bst.dfy Insert/Contains recursive verified with no hints once Valid is right |
| subject/observer with Valid reading a ghost set of observers; frame of a second subject | yes | draft p11_mediums.dfy Register, SetValue loop, ObsClient verified |
| append-only growable array: CostInv plus copy-accounting two-state ensures (reviewer probe) | yes | r5_vec.dfy: Append with `ensures data != old(data) ==> copies == old(copies) + old(size)`, `data == old(data) ==> copies == old(copies)`, `copies <= 2 * \|Contents\| && data.Length <= 2 * \|Contents\| + 1` and CostInv `copies == data.Length - 1 && data.Length <= 2 * size + 1`: 6 verified, no hints |
| grow-and-shrink vector: potential-function invariant (reviewer probe) | yes | r6_vec_shrink.dfy: Push doubles when full, Pop halves when 4*size <= cap && cap >= 4; CostInv `copies + Phi() <= 2 * ops && (size > 0 ==> data.Length <= 4 * size) && (size == 0 ==> data.Length <= 3)` with Phi = if 2*size >= cap then 2*size - cap else cap/2 - size: 8 verified, no hints. r6b (CostInv without Phi, i.e. copies <= 2*ops): 2 errors. First attempt with `size == 0 ==> data.Length <= 2` failed in Pop (cap 3 is reachable) |
| pool Repr as {this as object} + Elems(free), Elems: set<PNode> | yes | draft p12b.dfy verified; p12.dfy with `set n: PNode \| n in s :: n as object` fails 4 obligations |
| {:autocontracts} class at 4.11 without warnings (reviewer probe) | yes | r1_autoc.dfy: `class {:autocontracts} IntSet` with learner Valid (no reads clause), constructor, linear-scan Contains and Client: '4 verified, 0 errors', no deprecation warning; draft p17 Add with array swap accepted |
| native iterator declaration (yields, MoveNext) | yes | draft p13_misc.dfy `iterator Upto(n: nat) yields (x: nat)` verified; not used in the catalog |
| snapshot client relies on fresh(Repr - old(Repr)) | yes | draft p14_snapshot.dfy verified; p14b (fresh clause removed) gives 'call might violate context's modifies clause' |

**Open questions for the topic pilot:**

- IDs: the 8 new mediums and 6 new hards need IDs. Either append (M46+, H11+) or renumber Dafny topic by topic as Lean did (lean_renumber.py has no Dafny counterpart yet). Easy warm-ups: flat in dafny/easy/ as E46+ (DESIGN 2 plans 45 easy), or under the topic folder?
- M27 (twostate lemma over an array sum) is two-heap reasoning, not objects. Keep it here as the old/twostate problem, or move it to 01 (specs and proof engineering)? This catalog keeps it.
- Structural bans (no while in linked_queue_tail_pointer Enqueue/Concat and DLL Remove; iterative Contains/Min in mutable_bst) are partly expressible with BANNED: while, but 'no recursion' and 'no TNode helper' are not mechanically checkable. Accept solution review, or extend the checker with a per-method construct ban?
- Dafny's native `iterator ... yields` construct works at 4.11 (p13) but is niche, and its client contracts need care. Add it as a later easy warm-up or skip it? This catalog uses a class-based iterator instead.
- Cross-topic overlap to coordinate: hash_table_chaining vs topic 13 'hash index'; doubly_linked_list vs an LRU cache in a memory-hierarchy topic (which could build LRU on this DLL's frozen spec); circular_buffer vs topic 09 'abstract queue to ring buffer' (refinement version).
- Topic 09 handles `refines`. Should hash_table_chaining instead be stated as a module refinement of an abstract Map module, or stay with ghost-map abstraction as drafted?
- DLL Remove keeps the removed node in Repr (containment Valid, p07b). A variant that returns ownership (Repr == old(Repr) - {n}) needs an exact-Repr Valid and was not probed; adopt only after probing.

<details><summary>Reviewer's changes to the draft</summary>

- Dropped easy 'increment_a_set_of_cells': its construct (aggregate forall statement, old) duplicates E34/E11 on arrays; the only new piece was a set-typed modifies clause.
- Added easy 'field_granular_frames' (modifies c`val), probed (r7): the right clause passes, `modifies c` breaks the Client with a modifies-clause error. Field frames were missing from the topic and the reshaped GC problem uses them.
- Reshaped medium 'growable_array_amortized_cost' into 'vector_amortized_resize' (grow and shrink, potential-function CostInv). The draft repeated M25's doubling array and admitted the known gap (reallocation outside Grow is not counted). Frozen two-state accounting ensures on data identity now close the gap, and the bounds copies <= 2*ops and data.Length <= 4|Contents|+3 force both doubling and halving. Probed: r5 (append-only with accounting) and r6 (grow/shrink, 8 verified with CostInv); r6b (no potential) fails, so the tier is honest. Removed the frozen Grow and the related open question.
- Reshaped hard 'gc_mark_phase': modifies heap`marked and reads heap`children (probed r8) replace the 'children unchanged' postcondition, and make Reachable framed under marking. Termination milestone written as an explicit lexicographic decreases.
- linked_queue_tail_pointer: added ensures fresh(other.Repr - old(other.Repr)) so clients can keep using other modularly, dropped redundant this != other (implied by Repr !! other.Repr), made O(1) explicit (BANNED: while), and added distinctness / this !in spine to milestone 1.
- doubly_linked_list: spelled out Linked's end conditions and the Valid frozen in p07b (re-run: 5 verified), fixed the Repr choice (containment; removed node stays in Repr, said on the card), BANNED: while, and the Client now removes two handles.
- mutable_bst: Client also asserts non-membership; noted that the iterative-only rule is review-checked, not mechanically checked.
- linked_list_iterator: added Next's full contract (x == old(Remaining)[0], etc.), HasNext's ensures, and fresh(this) on the constructor; repeated that old(list) on the ghost const is a warning-turned-error (re-probed r2).
- node_chain_recursive_valid: gave the Node constructor its contract (nxt Valid, fresh(Repr - nxt.Repr)); time 12-18 min.
- autocontracts_int_set: re-probed at 4.11 with no warnings (r1); Client also asserts !Contains(4); 'no duplicates stored' marked as a hint, not a spec obligation.
- Reordered mediums so M26 (trait, no frames) sits directly before the composite accumulator (trait with frames), and M27 sits right after M24.
- Re-verified features myself: autocontracts (r1), old on ghost const (r2, fails), exists over seq<Obj> without older (r3, fails with the exact error), older plus field frames (r4, r8), DLL p07b re-run. Added these and the new probes to features_checked.
- Checked the absorbed problems against their files: M24 Counter class, M25 Growable stack, M26 Shapes trait, M27 Two-state lemma, H04 Circular buffer queue, all present with correct IDs and titles. Statements now match the files (M25's Valid includes 0 < data.Length; the M26 Client asserts 18 and 12). No duplicates against dafny/INDEX.md: M41 is a functional queue, M44 a datatype graph, M03/M22 are array/datatype reversals, H05 an immutable BST.
- Counts: 3 easy, 12 medium (4 absorbed + 8 new), 7 hard (1 absorbed + 6 new), on target.

</details>

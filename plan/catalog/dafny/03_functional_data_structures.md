# Dafny 03 · Functional data structures

Catalog section for `dafny/medium|hard/03_functional_data_structures/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E082, E083, E084, E085 and M035. The learner run solved M035 in 7 verifier runs with no hints, and every checkpoint matched Dafny.)

- **Model shape:** there is no state machine, channel, crash or leakage model. Each problem is an immutable datatype with a ghost abstraction and, where there is one, a ghost invariant. Repeat these exactly:
  - `datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)` with `ghost function Inorder` (`Inorder(l) + [k] + Inorder(r)`) or `ghost function Elems(t): multiset<int>` (`Elems(l) + multiset{k} + Elems(r)`).
  - `ghost predicate LocalHeap` (min-heap: `l.Node? ==> k <= l.key`).
  - `datatype Heap = E | T(rank: nat, key: int, left: Heap, right: Heap)` with `function Rank(h) { if h.E? then 0 else h.rank }`, `ghost predicate Leftist` (checks `Rank(r) <= Rank(l) && n == Rank(r) + 1`) and `Make(k, a, b)`. H018 reuses this smart constructor with the same contract.
  - `datatype Rose<T> = Node(val: T, kids: seq<Rose<T>>)` with the pairs `F`/`FAll`. `FAll` is written `if |ts| == 0 then … else F(ts[0]) ⊕ FAll(ts[1..])`. A function that builds a sequence of trees uses `[F(ts[0])] + FAll(ts[1..])`. `MapSeq` peels off the first element.
  - Read a cached field only through a total function, never `.rank` on a child.
- **Files:** each problem is a top-level file with no `module` and no `import`. Easy problems go in flat `dafny/easy/`; mediums and hards go in `dafny/medium|hard/03_functional_data_structures/<ID>_<slug>/`. A problem with several learner items has one `BEGIN SPEC`/`END SPEC` region per item, with that item's SKELETON just above it (M035 has two). Helper and companion lemmas go after `END SPEC` ("outside the spec regions"). Stubs are `t // TODO` or `E // TODO` for functions and `{}` for lemmas. problem.dfy and solution.dfy differ only in bodies and helpers. A `// WHY:` line goes above each non-obvious helper or assert in the solution.
- **Header:** `// ID | Title | time | tags`, then GOAL, then the GUIDE block, then `SKELETON · <Name>` blocks, then HINTS H1–H3 at the end of the file. Every `{:induction false}` gets one GOAL clause and one Traps bullet. E084 is an example: "RootIsMin carries {:induction false}, which stops Dafny from proving it by an induction of its own".
- **When a spec lemma gets `{:induction false}` (all measured):**
  - Put it on the spec lemma only if automatic induction proves the empty stub. It does for E084 RootIsMin.
  - Leave it off when the empty stub already fails:
    - E082 FlattenOk: the accumulator is fixed at `[]`.
    - M035 FlattenSize and FlattenMap: automatic induction never makes the call that crosses to the partner lemma.
  - In SKELETONs, tell the learner to put it on their own `…All` companions and sequence helpers:
    - Without it, a companion verifies without its call on `ts[1..]`, but never without the call on `ts[0]`.
    - A sequence helper verifies without its call on `a[1..]`, but never without its R3 asserts.
- **Naming:**
  - Spec lemmas: `<Thing>Ok`, `RootIsMin`, `FlattenSize`, `FlattenMap`.
  - Partner functions: `<F>All` (`SizeAll`, `FlattenAll`, `MapAll`).
  - Companion lemmas: name them `<Lemma>All`, meaning `L(t)` / `LAll(ts)`, as the M035 cheatsheet writes them. The pilot's `FlattenAllSize` is the odd one out; use `FlattenMapAll`'s form.
  - Generic sequence helpers: `<F>Concat(f, a, b)`.
- **SKELETON phrasing:**
  - Use numbered steps, each a plain sentence followed by a right-aligned `R2` or `R3, W1`.
  - Say which unfoldings happen "by itself" and which need an assert. Say it for **every** concatenation step, including the left side of a partner, e.g. `FlattenAll(MapAll(f, ts))` unfolds through `[MapRose(f, ts[0])] + MapAll(f, ts[1..])` with no assert. The learner wasn't sure about exactly this.
  - End with `Checkpoints.`, quoting the exact message and where it points ("on the companion's ensures, at the nonempty branch", "at the body's opening brace", "related location `n == Rank(r) + 1`").
  - Measure every checkpoint.
  - **SKELETONs and cheatsheet Traps must never refer to H1–H3.** State the helper in words or as a formula. (M035 had a dangling "H3" reference; it is fixed.)
- **Guide placeholders** go in `module <ID>Guide`, with entries `R<k>_name` and `W<k>_name`. They never use the exercise's datatype, abstraction or invariant names, and the Part W line names what it avoids.
  - E082: `List`, `Rev`, `RevAcc`, `FastRev`; in W, `Tree(left, val, right)`, `Size`, `SizeAcc`.
  - E083: `List`/`Items`, and `Rope = Chunk(c) | Cat(front, back)` with `Flat`.
  - E084: `BT = Tip | Bin(lo, val, hi)` with `Vals`/`AllBelow`, and `IList` with `LVals`/`Chain`.
  - E085: `CList = Nil | Cons(len, head, tail)` with `Len`, `Vals`, `Valid`, plus `Pair`/`PairOk`/`W1_MkPair`.
  - M035: `Dir(files: nat, subs: seq<Dir>)` with `Files`/`FilesAll`, `Counts`/`CountsAll`, `Total`, `Double`/`DoubleAll`.
  - Later problems: reuse `Dir` for nested datatypes, `Rope` for sequence-as-tree, and `CList` for caches.
- **Measured facts:**
  - **Unfolding:**
    - Ghost abstractions unfold by themselves on constructors (two levels each side in E083).
    - `+` regrouping is free, and so are `|a + b| == |a| + |b|` and `s + [] == s`.
    - Multiset membership in `A + B` splits by itself, and `x in Elems(t)` gives `t.Node?`.
    - `x in Elems(l) || x in Elems(r)` is not known (the `x == k` case).
  - **Sequence extensionality:** `(a + b)[1..] == a[1..] + b`, and `a + b == b` when `a` is empty, are **not** automatic. Each needs an assert.
  - **Termination:**
    - A nested-through-seq pair needs no `decreases`: `t.kids`, `ts[0]` and `ts[1..]` are all smaller.
    - A call on a tree built anew (`Node(ts[0].val, ts)`) gives "cannot prove termination".
  - **Shapes:**
    - A shape `requires` (`t.Node? && t.left.Node?`) lets one nested case be the whole match. Without it: "missing case in match expression".
    - Shape `ensures` (root key, child key) are what rule out the identity stub; `Inorder` alone does not.
    - Rotations use the nested pattern `case Node(Node(a, x, b), y, c)`. The destructor form also verifies, so note that in Traps.
  - **Guarded calls:** an induction under a `requires` guards each call with `if x in Elems(l) … else if x in Elems(r)`. A plain `else` gives "a precondition for this call could not be proved".
  - **Concatenation helper:** call it at the terms in the exact order of the unfolded goal. Swapped arguments leave the postcondition error.
- **Learner friction to avoid:** the E082–E085 and M035 guide headers lack M006's two lines on scratch copies:
  - "copy problem.dfy or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`"
  - "(tools/check-file accepts only the four files of a problem folder)"

  Every later guide header carries them. The learner tested checkpoints on scratch copies, and `tools/check-file` rejected them with "not a problem file".


**Scope:** Dafny topic 03 teaches immutable algebraic data structures. Each one is specified by a ghost representation invariant plus a ghost abstraction function (set, multiset, seq or map). It covers generic lists and trees, nested datatypes (rose trees, tries with map children), heaps (leftist, binomial, and the absorbed array heap H06), search trees (BST delete, BST as a finite map, join-based set operations, treaps, AVL and red-black insert) and trees that represent sequences (balanced build, persistent vector, segment tree, Braun tree). Array algorithms (sorts, heapsort, searches) belong to topic 02. Classes and dynamic frames belong to topic 04. Abstract modules, refinement and the two-list queue M41 belong to topic 09. Routing-table longest-prefix match belongs to topic 12 (H058). B+-trees and on-disk indexes belong to topic 13.

**Libraries and features:** Dafny 4.11.0 core only. There is no --standard-libraries, so each problem defines its own Option. Features used:
- datatypes: generic, recursive, and nested through seq<...> and map<char, ...>
- match: nested constructor patterns and tuple scrutinees
- ghost predicate and ghost function for every invariant and abstraction
- functions with requires/ensures, including lemma calls inside function bodies (`L(x); e`)
- tuple results, destructured with `var (a, f, b) := e;`
- lemmas: {:induction false}, mutual lemmas with lexicographic `decreases t, 1` / `decreases ts, 0`
- set, multiset, seq and map values; set comprehensions over map domains and over tuples; map union `+` and update `m[k := v]`
- `var x :| P` for elimination, `assert ... by`, `forall` statements
H06 alone uses an array method with modifies and {:trigger}.

**Modeling rules** (every problem in this topic states these):

- Every structure is an immutable datatype, and its operations are Dafny `function`s with contracts. No methods, except in the absorbed H06, which stays an array method.
- Every problem freezes three things: (a) the representation invariant as a recursive `ghost predicate` (BST, HeapOrd/LocalHeap, Leftist, Braun, Perfect, Valid, IsTreap, Balanced, RB); (b) an abstraction function (Contents: set<int>, Elems: multiset<int>, Inorder/ToSeq: seq<int>, Model: map<int, int>, Pairs: set<(int, int)>); (c) for each operation, an ensures that states both that the invariant is preserved and the exact effect on the abstraction (`Contents(Insert(t, x)) == Contents(t) + {x}`). A spec with only one of the two is never accepted.
- Abstraction functions and spec-only helpers (Contents, Elems, ToSeq, Model, Pairs, Sum) are `ghost function`s. Then a compiled operation cannot just return the spec: `Contains(t, x) = x in Contents(t)` is a resolution error with a ghost Contents but verifies with a compiled one (probe r15). The absorbed problems keep their frozen text; H05's compiled Contents is listed as an open question.
- Keys and payloads are `int`, or a generic T in the list and rose-tree problems. No real or floating-point values anywhere.
- Search trees are strict: no duplicate keys, `<` on the left and `>` on the right. Heaps are min-heaps with duplicates allowed, so their abstraction is a multiset. H06 keeps its existing max-heap spec. Treap priorities are strictly increasing downward, and distinct priorities are an explicit DistinctPrio precondition wherever an operation needs them.
- A cached field (leftist rank, AVL height, segment-tree size and sum, binomial rank) is checked inside the invariant against the value recomputed from the children. Black height is recomputed by a function, never stored.
- Running time is never claimed and cannot be enforced; any correct body passes. Efficiency appears only as a structural theorem or a shape invariant: leftist `Pow2(rank) <= size + 1`, red-black `height <= 2 * black height`, binomial `size == Pow2(rank)`, the AVL, Braun and perfect-tree shapes, the treap's unique representation, and the persistent vector's frozen path-sharing predicate.
- A spec lemma that Dafny would prove by automatic induction is marked {:induction false}. One GOAL clause and one Traps bullet say why.
- Termination: Dafny's default measure is the parameter tuple. Only a signature whose default tuple starts with an unbounded `int` parameter, or one that needs a non-structural measure, puts an explicit `decreases` in the frozen region: Braun `Cons(x, t)` gets `decreases t`, `FromSorted(s)` gets `decreases |s|`. No problem in this topic makes finding a measure the point. Leftist Merge's default `decreases a, b` suffices (measured).
- Mutual recursion over a nested datatype (seq<Rose<T>>, seq<BTree>) is written as a pair of mutually recursive functions F / FAll with `decreases t, 1` and `decreases ts, 0`. It is never written as a seq comprehension over a lambda, because lemmas about lambda-built sequences fail on term identity (probe p13).
- Lemma facts that an operation needs go into function bodies (`LenOk(l, d - 1); e`), never into ensures. A precondition is stated over the abstraction (`i < |ToSeq(t)|`), not by a lemma call.
- Each problem is self-contained: it restates its own datatype and spec functions and imports nothing from another problem.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E082 | Linear-time in-order flatten | easy | 2-3 min |  |
| E083 | Rotate right preserves in-order | easy | 1-2 min |  |
| E084 | Local heap order gives a global minimum | easy | 2-3 min |  |
| E085 | Leftist smart constructor | easy | 2-3 min |  |
| M031 | Generic list append | medium | 10-15 min | M21 |
| M032 | List reverse involution | medium | 15-20 min | M22 |
| M033 | Map and filter | medium | 10-15 min | M34 |
| M034 | Tree mirror | medium | 15-20 min | M23 |
| M035 | Rose trees: size, flatten and map | medium | 12-18 min |  |
| M036 | Balanced BST from a sorted sequence | medium | 12-18 min |  |
| M037 | BST as a finite map | medium | 10-15 min |  |
| M038 | Persistent vector on a perfect tree | medium | 10-15 min |  |
| M039 | Segment tree: range-sum query | medium | 15-20 min |  |
| M040 | Braun tree as a flexible array | medium | 15-20 min |  |
| M041 | Trie with a Contents set | medium | 15-20 min |  |
| H018 | Leftist heap: merge and the logarithmic right spine | hard | 15-20 min |  |
| H019 | Binary search tree | hard | 45-90 min | H05 |
| H020 | Join-based set operations on BSTs | hard | 60-120 min |  |
| H021 | Treap: delete by join, and unique representation | hard | 45-90 min |  |
| H022 | AVL insert with rotations | hard | 60-120 min |  |
| H023 | Red-black insert (Okasaki) | hard | 60-120 min |  |
| H024 | Binomial heap | hard | 90-120 min |  |

#### E082 · Linear-time in-order flatten

`inorder_with_accumulator` · easy · 2-3 min

- **Spec:** Given `datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)`, the naive `Inorder(t)`, `InorderAcc(t, acc) = match t case Leaf => acc case Node(l, k, r) => InorderAcc(l, [k] + InorderAcc(r, acc))` and `Flatten(t) = InorderAcc(t, [])`, prove `lemma {:induction false} FlattenOk(t: Tree) ensures Flatten(t) == Inorder(t)`.
- **Constructs:** generalizing an accumulator into a helper lemma quantified over every acc
- **Notes:** Retiered from medium. Measured (r12): once the learner states `InorderAcc(t, acc) == Inorder(t) + acc`, auto-induction proves it with an empty body, and FlattenOk is one call, so the only content is the generalization idea. The empty FlattenOk stub fails (p11). The GOAL should say 'state a lemma about InorderAcc(t, acc) for every acc'.

#### E083 · Rotate right preserves in-order

`rotate_right_preserves_inorder` · easy · 1-2 min

- **Spec:** Given `datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)` and `Inorder`, write `function RotR(t: Tree): Tree requires t.Node? && t.left.Node?`. It must satisfy `ensures Inorder(RotR(t)) == Inorder(t)`, `ensures RotR(t).Node? && RotR(t).key == t.left.key` and `ensures RotR(t).right.Node? && RotR(t).right.key == t.key`: the old left child becomes the root, and the old root becomes its right child.
- **Constructs:** nested constructor pattern `case Node(Node(a, x, b), y, c)`, a requires on the tree's shape
- **Notes:** The two shape ensures rule out the identity stub. The proof is automatic once the body is right (p11), so the lesson is the nested pattern. It prepares the AVL, red-black and treap rotations.

#### E084 · Local heap order gives a global minimum

`heap_root_is_min` · easy · 2-3 min

- **Spec:** Given Tree, `ghost function Elems(t): multiset<int>` and `ghost predicate LocalHeap(t)` (at every node the key is <= the key of each non-empty child), prove `lemma {:induction false} RootIsMin(t: Tree, x: int) requires LocalHeap(t) && t.Node? && x in Elems(t) ensures t.key <= x`.
- **Constructs:** structural induction that picks the child containing x, multiset membership
- **Notes:** Without {:induction false}, Dafny proves it alone; the empty stub fails (p11). The point: a local invariant implies a global property. It prepares the binomial heap's RootIsMin over seq kids. The leftist medium deliberately uses global heap order, because with local order its Merge verifies with no proof (r1).

#### E085 · Leftist smart constructor

`leftist_smart_constructor` · easy · 2-3 min

- **Spec:** Given `datatype Heap = E | T(rank: nat, key: int, left: Heap, right: Heap)`, `Rank(h)` (0 for E, else the stored rank), `ghost function Elems` and `ghost predicate Leftist(h)` (at every node Rank(right) <= Rank(left) and the stored rank == Rank(right) + 1), write `function Make(k: int, a: Heap, b: Heap): Heap requires Leftist(a) && Leftist(b)` with `ensures Leftist(Make(k, a, b)) && Make(k, a, b).T? && Make(k, a, b).key == k && Elems(Make(k, a, b)) == multiset{k} + Elems(a) + Elems(b)`.
- **Constructs:** datatype with a cached field checked by an invariant, smart constructor
- **Notes:** Measured (r14): the stub `T(0, k, a, b)` and a version that never swaps the children both fail; the swapping version verifies with no proof. It teaches 'cache plus invariant', which the leftist medium, AVL heights, the segment tree and binomial ranks reuse.

#### M031 · Generic list append

`generic_list_append` · medium · 10-15 min, was M21

- **Spec:** Existing M21, unchanged. For `datatype List<T> = Nil | Cons(head: T, tail: List<T>)` with Append given, write `Map<T, U>(f: T -> U, l: List<T>)`, pinned by two ensures (Nil maps to Nil; Cons maps to Cons(f(head), Map(f, tail))). Then prove the `{:induction false}` lemmas AppendAssoc and MapAppend: `Map(f, Append(a, b)) == Append(Map(f, a), Map(f, b))`.
- **Constructs:** generic datatype, two type parameters, higher-order function parameter, structural induction with match
- **Notes:** Absorbed as is; the solution passes at 5M (re-run). It opens the list block. Its REFERENCE card becomes GUIDE/cheatsheet entries during migration.

#### M032 · List reverse involution

`list_reverse_involution` · medium · 15-20 min, was M22

- **Spec:** Existing M22, unchanged. With List<T>, Append and naive `Rev` given, prove `lemma {:induction false} RevRev<T>(l: List<T>) ensures Rev(Rev(l)) == l`. The learner must invent the helper lemmas: Append(a, Nil) == a, associativity, and Rev(Append(a, b)) == Append(Rev(b), Rev(a)).
- **Constructs:** helper-lemma discovery, induction on the first list, calc (optional)
- **Notes:** Absorbed as is; passes at 5M. The learner's helper lemmas may use auto-induction.

#### M033 · Map and filter

`map_and_filter` · medium · 10-15 min, was M34

- **Spec:** Existing M34, unchanged. Write `MapSeq<T, U>(f, s)`, pinned by length and pointwise ensures. Prove the `{:induction false}` lemmas FilterSound (every x in Filter(p, s) is in s and satisfies p) and FilterConcat: `Filter(p, a + b) == Filter(p, a) + Filter(p, b)`.
- **Constructs:** higher-order functions on seq, seq comprehension, extensionality `(a + b)[1..] == a[1..] + b`
- **Notes:** Absorbed as is; passes at 5M. It works on seq, not on a datatype; see the open question about topic 01.

#### M034 · Tree mirror

`tree_mirror` · medium · 15-20 min, was M23

- **Spec:** Existing M23, unchanged. For generic `Tree<T> = Leaf | Node(left, val, right)`, write `Mirror` (the spec pins Leaf to Leaf). Prove the `{:induction false}` lemmas MirrorMirror (involution), SizeMirror and InorderMirror: `Inorder(Mirror(t)) == RevSeq(Inorder(t))`.
- **Constructs:** generic tree, structural induction on two children, a reverse-of-concatenation seq helper lemma
- **Notes:** Absorbed as is; passes at 5M.

#### M035 · Rose trees: size, flatten and map

`rose_tree_size_and_map` · medium · 12-18 min

- **Spec:** Given `datatype Rose<T> = Node(val: T, kids: seq<Rose<T>>)` and frozen mutually recursive spec functions Size/SizeAll, Flatten/FlattenAll (preorder) and MapRose/MapAll (each pair with `decreases t, 1` / `decreases ts, 0`), prove two `{:induction false}` lemmas: `FlattenSize(t) ensures |Flatten(t)| == Size(t)` and `SizeMap(f, t) ensures Size(MapRose(f, t)) == Size(t)`.
- **Constructs:** nested datatype through seq, mutually recursive lemmas with lexicographic decreases tuples, seq slice extensionality
- **Notes:** The learner writes companion lemmas over seq<Rose<T>> (FlattenAllSize, SizeMapAll) with matching decreases tuples. Probes p1 and p14 verify, and the empty stub fails. MapRose must not be defined with `seq(|kids|, i => ...)`: lemmas about that form fail on lambda identity (p13). Distinct from old M20 (mutual recursion on nat, now topic 01): here the recursion is over a nested datatype.

#### M036 · Balanced BST from a sorted sequence

`balanced_bst_from_sorted` · medium · 12-18 min

- **Spec:** Given Tree, `ghost function Contents`, Inorder, Size, strict BST, `ghost predicate SizeBalanced(t)` (at every node |Size(l) - Size(r)| <= 1) and `StrictlySorted(s)` (forall i < j :: s[i] < s[j]), write `function FromSorted(s: seq<int>): Tree requires StrictlySorted(s) decreases |s|`. It must satisfy `ensures Inorder(FromSorted(s)) == s` and `ensures BST(FromSorted(s)) && SizeBalanced(FromSorted(s))`.
- **Constructs:** recursion on slices s[..m] and s[m+1..], helper lemmas Contents(t) == set of Inorder(t) and Size(t) == |Inorder(t)|, sortedness of slices
- **Notes:** p8 re-run: with the middle-split body, Inorder == s verifies alone, but BST and SizeBalanced fail (4 errors), so helper lemmas are needed. The stub `Leaf` fails Inorder. Inorder == s together with BST and SizeBalanced pins the result.

#### M037 · BST as a finite map

`bst_finite_map` · medium · 10-15 min

- **Spec:** Given `datatype Option<T> = None | Some(value: T)`, `datatype Tree = Leaf | Node(left: Tree, key: int, val: int, right: Tree)`, `ghost function Keys(t): set<int>`, strict BST over keys, and `ghost function Model(t): map<int, int>` with `Model(Leaf) == map[]` and `Model(Node(l, k, v, r)) == (Model(l) + Model(r))[k := v]`, write two functions. `Lookup(t, k): Option<int>` has `requires BST(t)` and `ensures Lookup(t, k) == if k in Model(t) then Some(Model(t)[k]) else None`. `Insert(t, k, v)` has `requires BST(t)` and `ensures BST(Insert(t, k, v)) && Model(Insert(t, k, v)) == Model(t)[k := v]`, so an existing key's value is overwritten.
- **Constructs:** map-valued abstraction, map union `+` and update `m[k := v]`, map extensionality, Option result, domain lemma `Model(t).Keys == Keys(t)` called inside function bodies
- **Notes:** New entry, to keep a map abstraction in the topic after LPM was dropped. Measured: bodies alone give 4 errors (r6). With `lemma Dom(t) ensures Model(t).Keys == Keys(t) {}` (auto-induction) called on l, r and the new subtree, everything verifies at 5M (r6b). Distinct from H05: map semantics with overwrite, and an Option-valued lookup instead of a bool membership test. Model is ghost, so Lookup cannot just read the map.

#### M038 · Persistent vector on a perfect tree

`persistent_vector` · medium · 10-15 min

- **Spec:** Given `datatype PTree = Leaf(v: int) | Node(l: PTree, r: PTree)`, `Pow2`, `ghost predicate Perfect(t, d: nat)` (all leaves at depth d) and `ghost function ToSeq(t)` (the leaves, left to right), write `Get(t, d, i)` and `Set(t, d, i, x)`. Get has `requires Perfect(t, d) && i < |ToSeq(t)|` and `ensures Get(t, d, i) == ToSeq(t)[i]`. Set has the same precondition and three ensures: `Perfect(Set(t, d, i, x), d)`, `ToSeq(Set(t, d, i, x)) == ToSeq(t)[i := x]`, and a frozen `ghost predicate OffPathShared(t, Set(t, d, i, x), d, i)`. OffPathShared requires Perfect(t, d) and says that at every node on the path, the child not containing index i (split at Pow2(d - 1)) is the same value as in t.
- **Constructs:** seq model of a tree, index arithmetic against Pow2(d - 1), a length lemma called inside a function body, seq update over concatenation
- **Notes:** Measured (r11): with `LenOk(l, d - 1);` (|ToSeq(t)| == Pow2(d)) called in both bodies, everything including OffPathShared verifies at 5M (7 verified); without it, 6 errors (p7b). OffPathShared rules out rebuilding the whole tree: the identity stub fails it (r10). ToSeq must be ghost, or `Get = ToSeq(t)[i]` would pass. The draft's ToSeq was a compiled function; fixed.

#### M039 · Segment tree: range-sum query

`segment_tree_range_sum` · medium · 15-20 min

- **Spec:** Given `datatype Seg = Leaf(v: int) | Node(l: Seg, r: Seg, size: nat, sum: int)`, compiled readers `Size(t)` (1 for a Leaf, else the cached size) and `Total(t)` (v for a Leaf, else the cached sum), `ghost function ToSeq(t)` (the leaves, left to right), `ghost function Sum(s: seq<int>)` (recursive from the front) and `ghost predicate Valid(t)` (at every node size == Size(l) + Size(r) and sum == Total(l) + Total(r)), write `function Query(t: Seg, lo: nat, hi: nat): int`. It has `requires Valid(t) && lo <= hi <= |ToSeq(t)|` and `ensures Query(t, lo, hi) == Sum(ToSeq(t)[lo..hi])`, and should answer from the cached sum when [lo, hi) covers the whole node.
- **Constructs:** cached aggregate checked by an invariant, range decomposition (left part, right part, or both), Sum over a concatenation lemma, slice-of-concatenation identities, factoring a proof into lemmas to stay under the resource limit
- **Notes:** New entry. Measured: with all the slice reasoning inline, Query runs out of resource at 5M (r17). With three lemmas (ValidOk: Valid ==> Size == |ToSeq| && Total == Sum(ToSeq); SumConcat; Straddle: for lo <= |a| <= hi, Sum((a + b)[lo..hi]) == Sum(a[lo..]) + Sum(b[..hi - |a|])) it verifies at 5M, and the bodies-only version fails (r17b). The card should warn about the out-of-resource trap. SumConcat is the old M14 fact (now topic 01) used as a step. Distinct from the persistent vector: cached aggregates and range decomposition, not point access with path copying.

#### M040 · Braun tree as a flexible array

`braun_flexible_array` · medium · 15-20 min

- **Spec:** Given Tree (int values), `ghost function Size`, `ghost predicate Braun(t)` (at every node Size(r) <= Size(l) <= Size(r) + 1), `ghost function Interleave(a, b) = if |a| == 0 then b else [a[0]] + Interleave(b, a[1..])` and `ghost function ToSeq` with `ToSeq(Node(l, x, r)) == [x] + Interleave(ToSeq(l), ToSeq(r))`, write two functions. `Cons(x, t)` has `requires Braun(t)`, `decreases t` and `ensures Braun(Cons(x, t)) && ToSeq(Cons(x, t)) == [x] + ToSeq(t)`. `Get(t, i)` has `requires Braun(t) && i < |ToSeq(t)|` and `ensures Get(t, i) == ToSeq(t)[i]`; index 0 is the root, odd i goes left and even i > 0 goes right.
- **Constructs:** size-balance invariant, interleaving seq model, index lemmas Interleave(a, b)[2j] == a[j] and [2j + 1] == b[j], length lemma |ToSeq(t)| == Size(t)
- **Notes:** Reshaped by the draft after p6: Okasaki's insert and O(log^2 n) size verify with no proof, and their efficiency cannot be enforced. With the interleave model, the bodies alone give 7 errors (p15 re-run). `decreases t` is frozen because the default tuple starts with the int x. ToSeq and Interleave must be ghost. Drop this entry first if the topic is too heavy on seq-model trees.

#### M041 · Trie with a Contents set

`trie_contents` · medium · 15-20 min

- **Spec:** Given `datatype Trie = Trie(isEnd: bool, kids: map<char, Trie>)`, `ghost function Contents(t): set<string> = (if t.isEnd then {""} else {}) + (set c, w | c in t.kids && w in Contents(t.kids[c]) :: [c] + w)` and `Empty() = Trie(false, map[])`, write `Member(t, w)` with `ensures Member(t, w) <==> w in Contents(t)` and `Insert(t, w)` with `ensures Contents(Insert(t, w)) == Contents(t) + {w}`; both have `decreases w`. A frozen Client inserts "to", "tea" and "ten" into Empty() and asserts Contents == {"to", "tea", "ten"} and !Member(t, "te").
- **Constructs:** recursive datatype through map values, set comprehension over a map domain, existential elimination `var c, v :| ...`, set extensionality by two forall statements
- **Notes:** p2 verifies the whole path, and r7 re-checked it with a ghost Contents. The Client is cheap: measured at 10M from the ensures alone, with no helper asserts. Contents must be ghost, or `Member = w in Contents(t)` passes (r15). The hard part is Insert's set equality. H2 should suggest the characterization `[c] + v in Contents(t) <==> c in t.kids && v in Contents(t.kids[c])`.

#### H018 · Leftist heap: merge and the logarithmic right spine

`leftist_heap` · hard · 15-20 min

- **Spec:** Given the leftist `Heap` datatype, Rank, `ghost function Elems` (multiset), `ghost predicate HeapOrd(h)` (global: every key is <= every element of both of its subtrees), Leftist, Size, Pow2 and the frozen `Make` smart constructor (with its body), write four functions:
- `Merge(a, b)`: requires HeapOrd and Leftist of both; ensures both for the result and `Elems(Merge(a, b)) == Elems(a) + Elems(b)`.
- `Insert(h, x)`: the same invariants, and `Elems(h) + multiset{x}`.
- `FindMin(h)`: `requires HeapOrd(h) && h.T?`; ensures `FindMin(h) in Elems(h) && forall y :: y in Elems(h) ==> FindMin(h) <= y`.
- `DeleteMin(h)`: requires both invariants and h.T?; ensures both invariants and `Elems(DeleteMin(h)) == Elems(h) - multiset{FindMin(h)}`.
Then prove `lemma {:induction false} RankBound(h) requires Leftist(h) ensures Pow2(Rank(h)) <= Size(h) + 1`.
- **Constructs:** merge along right spines, transitivity of heap order across a multiset union (forall assert in a function body), induction using the leftist inequality, Pow2 monotonicity helper lemma
- **Notes:** Merges the draft's leftist_heap and leftist_rank_bound. Measured:
- With the draft's LOCAL order, Merge verifies with no proof at all (r1, r1b). With global order it fails one branch (r1c).
- The default `decreases a, b` suffices, so the draft's editable decreases line had nothing to teach and is gone.
- Solution (r2, 5M, 13 verified): in Merge, `assert forall z :: z in Elems(b) ==> y <= z;` and `assert forall z :: z in Elems(m) ==> x <= z;`. Insert, FindMin and DeleteMin are one-line bodies. RankBound needs RankBound(l), RankBound(r) and Pow2Mono(Rank(r), Rank(l)); its empty stub fails (r2b).
RankBound is the reason the invariant exists: merge walks a right spine of at most log2(n + 1) nodes.

#### H019 · Binary search tree

`binary_search_tree` · hard · 45-90 min, was H05

- **Spec:** Existing H05, unchanged. On `datatype Tree = Leaf | Node(left, key: int, right)` with Contents and strict BST, implement Contains (`<==> x in Contents(t)`), and Insert and Delete, each preserving BST and changing Contents by `+ {x}` / `- {x}`. Prove InorderSorted: the in-order traversal of a BST is strictly increasing. A frozen Client checks a concrete insert/delete sequence.
- **Constructs:** Contents abstraction, BST invariant, tuple-returning RemoveMin, in-order index case split
- **Milestones:**
  1. RemoveMin(t): (int, Tree) returns the minimum and the rest, with a strict lower bound on the remaining keys
  2. InorderContents: x in Inorder(t) <==> x in Contents(t)
- **Notes:** Absorbed as is (it covers the brief's 'BST delete'); passes at 5M. Solution path: RemoveMin replaces a two-child node's key by the right subtree's minimum; InorderSorted is induction plus a forall i, j split at index |Inorder(l)|. Known weakness: its Contents is a compiled function, so `Contains(t, x) = x in Contents(t)` passes (r15b). See open questions.

#### H020 · Join-based set operations on BSTs

`bst_set_operations_by_split` · hard · 60-120 min

- **Spec:** On a strict-BST Tree with `ghost function Contents` and BST frozen, implement `Union(t1, t2)`, `Intersection(t1, t2)` and `Difference(t1, t2)`. Each requires BST(t1) && BST(t2) and ensures BST of the result, with Contents equal to `Contents(t1) + Contents(t2)`, `Contents(t1) * Contents(t2)` and `Contents(t1) - Contents(t2)` respectively. The card suggests the divide-and-conquer form behind parallel set operations: recurse on t1 and split t2 at t1's root key.
- **Constructs:** tuple result (Tree, bool, Tree) with destructuring `var (a, f, b) := Split(t2, k)`, set-comprehension contents specs, concatenating two ordered trees without a middle key, divide and conquer on two trees
- **Milestones:**
  1. Split(t, k): (Tree, bool, Tree) with BST parts, found == (k in Contents(t)), and the left/right Contents == {x in Contents(t) | x < k} / {x | x > k}
  2. Join2(a, b) requires every key of a < every key of b; ensures BST and Contents(a) + Contents(b)
  3. Bounds lemma: if every key of Contents(t) is < k, the same holds for any tree whose Contents is a subset (used to re-establish BST at the new root)
- **Notes:** p10 re-run: bodies alone give 6 errors (Split contents, Union BST and contents, a Join2 precondition, Intersection), so the proof is real. Solution path: prove Split and Join2 by structural induction with set-comprehension ensures; then each operation is one recursive case plus a BST re-establishment assert (about 120 lines). Any correct algorithm passes (efficiency is unenforceable); the split form is the suggested one. The trees are unbalanced on purpose: balance is the job of the treap, AVL and red-black problems.

#### H021 · Treap: delete by join, and unique representation

`treap_unique_representation` · hard · 45-90 min

- **Spec:** Given `datatype Treap = Leaf | Node(left: Treap, key: int, prio: int, right: Treap)` and these frozen spec functions:
- `ghost function Pairs(t): set<(int, int)>`;
- `ghost predicate IsTreap(t)`: at every node, each pair in the left subtree has key < k and prio > p, and each pair in the right has key > k and prio > p;
- `ghost predicate DistinctPrio(s)`;
- `ghost predicate Fresh(t, k, p)`: no pair in t has key k or priority p.
Implement `Insert(t, k, p)` (requires IsTreap(t) && Fresh(t, k, p); ensures IsTreap and Pairs == Pairs(t) + {(k, p)}) and `Delete(t, k)` (requires IsTreap(t) && DistinctPrio(Pairs(t)); ensures IsTreap and Pairs == set q | q in Pairs(t) && q.0 != k). Then prove three lemmas:
- `Unique(t1, t2)`: IsTreap(t1) && IsTreap(t2) && Pairs(t1) == Pairs(t2) ==> t1 == t2.
- `DeleteInsert(t, k, p)`: under IsTreap(t), DistinctPrio(Pairs(t)) and Fresh(t, k, p), `Delete(Insert(t, k, p), k) == t`.
- `InsertCommutes`: inserting two fresh pairs with distinct keys and priorities in either order gives the same tree.
- **Constructs:** two orders in one invariant (BST on keys, heap on priorities), rotations, merging two treaps by priority, a canonical-form (uniqueness) theorem by induction, structural equality derived from equal abstractions
- **Milestones:**
  1. RootMinPrio: IsTreap(t) && t.Node? && q in Pairs(t) && q != (t.key, t.prio) ==> t.prio < q.1
  2. Subtrees are determined: for IsTreap(Node(l, k, p, r)), Pairs(l) == set q | q in Pairs(t) && q.0 < k, and symmetrically for r
  3. Join(a, b) requires IsTreap of both, DistinctPrio(Pairs(a) + Pairs(b)) and every key of a < every key of b; ensures IsTreap and Pairs(a) + Pairs(b)
- **Notes:** New entry; it replaces the LPM hard (dropped as a duplicate of topic 12 H058). It teaches what no other problem here does: a uniquely represented (history-independent) structure, so equal contents give equal trees and Delete exactly undoes Insert, which is false for plain BSTs (H05).
Measured:
- Insert by BST descent plus one rotation per level verifies with only the frozen ensures (r4b). Its job is to feed the corollaries.
- Join needs two forall-statement asserts, and Delete is then automatic (r5).
- Unique is about 25 lines and its stub fails (r3).
- The whole path, including DeleteInsert and InsertCommutes (each one Unique call plus set algebra), is 10 verified, 0 errors at 5M (r18).
Solution path: Join by comparing root priorities, then Delete by Join at the found node, then Unique by root-is-min-priority plus subtree characterization plus induction, then the corollaries (about 100 lines).

#### H022 · AVL insert with rotations

`avl_insert` · hard · 60-120 min

- **Spec:** Given `datatype AVL = Leaf | Node(left: AVL, key: int, right: AVL, height: nat)`, `H(t)` (0 for Leaf, else the cached height), `ghost function Contents`, strict BST and `ghost predicate Balanced(t)` (every cached height == 1 + Max(H(l), H(r)) and -1 <= H(l) - H(r) <= 1), implement `Contains(t, x)` (`<==> x in Contents(t)`) and `Insert(t, x)`. Insert requires BST(t) && Balanced(t) and ensures BST, Balanced, `Contents(Insert(t, x)) == Contents(t) + {x}` and `H(t) <= H(Insert(t, x)) <= H(t) + 1`.
- **Constructs:** cached-height invariant, single and double rotations, a rebalance function with a carefully stated contract, height-change postcondition
- **Milestones:**
  1. Mk(l, k, r) smart constructor computing the height; ensures Balanced when both children are balanced and within 1 of each other
  2. Rebalance(l, k, r) requires both children balanced, BST, ordered around k, and -2 <= H(l) - H(r) <= 2; ensures Balanced, BST, Contents == Contents(l) + {k} + Contents(r), Max(H(l), H(r)) <= H(result) <= 1 + Max(...), and the exact height when the children were already within 1
  3. Per-case lemmas for the double rotations (left-right, right-left), if one Rebalance proof exceeds the resource limit
- **Notes:** p16 re-run: once Rebalance has the contract above, Insert verifies alone; the only failures (5) are in the double-rotation case. Solution path: Mk and Rebalance with the contract, discharge each rotation case with Contents/height asserts (or per-case lemmas, to stay under 5M), and Insert follows. Distinct from red-black (cached height difference, not a color discipline) and from the treap (balance by an invariant, not by priorities).

#### H023 · Red-black insert (Okasaki)

`red_black_insert` · hard · 60-120 min

- **Spec:** Given `datatype Color = R | B`, `datatype RBT = E | T(c: Color, l: RBT, k: int, r: RBT)`, `ghost function Contents`, strict BST, `BH(t)` (black nodes on the left path), `BlackBal(t)` (BH(l) == BH(r) everywhere), `NoRedRed(t)`, `IsRed`, `Height(t)` and `RB(t) = BST && BlackBal && NoRedRed && !IsRed(t)`, implement `Member(t, x)` (`<==> x in Contents(t)`) and `Insert(t, x)` (requires RB(t); ensures `RB(Insert(t, x)) && Contents(Insert(t, x)) == Contents(t) + {x}`). Prove `lemma {:induction false} HeightBound(t) requires RB(t) ensures Height(t) <= 2 * BH(t)`.
- **Constructs:** Okasaki's 4-case balance via nested patterns on a tuple, an intermediate 'infrared' invariant (a red-red violation allowed only at the root), black-height preservation, blackening the root, a strengthened induction for the height bound
- **Milestones:**
  1. Infra(t): both children satisfy NoRedRed (a red-red violation is allowed only at the root)
  2. Balance(c, l, k, r) contract: given ordered, black-balanced children with equal BH, and (if c == B) one side Infra and the other NoRedRed, ensures Contents, BST, BlackBal, BH == BH(l) + (c == B ? 1 : 0), NoRedRed when c == B, and Balance == T(R, l, k, r) when c == R
  3. Ins(t, x) ensures BST, BlackBal, BH unchanged, Contents + {x}, Infra, non-empty, and NoRedRed when t's root is not red
  4. Generalized height lemma: BlackBal && NoRedRed ==> Height(t) <= 2 * BH(t) + (if IsRed(t) then 1 else 0)
- **Notes:** p9 re-run: with the Balance contract, Ins and Insert verify, and the 5 remaining errors are all on Balance's first two rotation cases. The HeightBound path is measured (r8): the generalized lemma with two recursive calls, then a one-line HeightBound, verifies at 5M, and the empty stub fails. Solution path: the Balance contract, then Ins with the infrared ensures, then blacken the root in Insert, then HeightBound via the generalized lemma (about 150 lines).

#### H024 · Binomial heap

`binomial_heap` · hard · 90-120 min

- **Spec:** Given these frozen definitions:
- `datatype BTree = BNode(rank: nat, root: int, kids: seq<BTree>)`;
- `ghost predicate Valid(t)`: |kids| == rank, kids[i] has rank rank - 1 - i, each kid is Valid, and root <= each kid's root;
- `type Heap = seq<BTree>` with `ghost predicate ValidHeap(h)`: all trees Valid, ranks strictly increasing;
- mutual `ghost function`s Elems/ElemsAll (multiset), and ElemsH(h);
- mutual Size/SizeAll, and Pow2.
Implement three functions:
- `Insert(h, x)`: ensures ValidHeap and `ElemsH(Insert(h, x)) == ElemsH(h) + multiset{x}`.
- `Merge(h1, h2)`: ensures ValidHeap and the sum of the multisets.
- `FindMin(h)`: requires ValidHeap(h) && |h| > 0; ensures the result is in ElemsH(h) and is <= every element.
Also prove `lemma SizeOfRank(t) requires Valid(t) ensures Size(t) == Pow2(t.rank)`.
- **Constructs:** nested datatype through seq with a rank-indexed shape invariant, linking equal-rank trees, carry propagation (binary increment) as insertion, merge with a carry, mutual lemmas over seq<BTree>, geometric sum over the kids
- **Milestones:**
  1. Link(a, b) requires both Valid with equal ranks; ensures Valid, rank + 1, and the Elems sum
  2. InsTree(t, h) requires Valid(t), ValidHeap(h) and |h| == 0 || t.rank <= h[0].rank; ensures ValidHeap and a lower bound: every rank in the result is >= t.rank
  3. RootIsMin(t): Valid(t) && y in Elems(t) ==> t.root <= y (mutual with a seq version)
  4. MergeLowerBound: every rank in Merge(h1, h2) is >= the smaller of the first ranks of h1 and h2 (needed when Merge's result is fed to InsTree)
  5. KidsSize(ts, r): for kids of ranks r - 1, ..., 0, SizeAll(ts) == Pow2(r) - 1 (mutual with SizeOfRank)
- **Notes:** p12 re-run: Valid over seq kids and Link verify automatically. Solution path: Link; InsTree by recursion on h with the rank lower bound in its ensures; Merge by recursion on |h1| + |h2| with the same bound; FindMin by recursion on h using RootIsMin; SizeOfRank by mutual induction with KidsSize (about 150 lines). The time is at the top of the hard band. If it measures over 2 h while authoring, move SizeOfRank to an optional milestone; do not cut Merge. DeleteMin (reversing the kids into a heap) is deliberately left out.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Toolchain version | yes | dafny --version: 4.11.0+fcb2042d6d043a2634f0854338c08feeaaaf4ae2 (draft row; every probe below ran with this binary) |
| Absorbed solutions still pass at the strict limit | yes | re-run: dafny verify --resource-limit 5000000 on dafny/solutions/: M21 4 verified, M22 6, M23 8, M34 4, H05 11, H06 8, all 0 errors |
| Nested datatype through seq: mutual Size/SizeAll and Flatten/FlattenAll with `decreases t, 1` / `decreases ts, 0` | yes | p1_rose.dfy re-run: 8 verified, 0 errors |
| Rose-tree map as mutual MapRose/MapAll; a {:induction false} empty-body stub fails | yes | p14_rose.dfy re-run: 12 verified, 1 error (the intended stub) |
| Rose-tree map built with a seq comprehension `seq(\|t.kids\|, i requires ... => MapRose(f, t.kids[i]))` | **no** | p13_rose.dfy re-run: 11 verified, 1 error; SizeMap fails on lambda term identity. Problems use mutual MapAll. |
| Recursive datatype through map values, set comprehension `(set c, w \| c in t.kids && w in Contents(t.kids[c]) :: [c] + w)` and `var c, v :\| ...` elimination | yes | p2_trie.dfy (draft) plus review/r7_trie_client.dfy with `ghost function Contents`: Insert verifies with its two-direction set proof |
| Trie frozen client (insert "to", "tea", "ten"; Contents equality; !Member(t, "te")) discharged from the ensures alone | yes | review/r7b.dfy: Client verifies at 10M with no helper asserts; even `Contents(Empty()) == {}` is automatic (the only error in the file is in my unrelated Member edit) |
| A ghost abstraction blocks the trivial `Contains(t, x) = x in Contents(t)` | yes | review/r15_ghost_block.dfy: 'Error: a call to a ghost function is allowed only in specification contexts'; with a compiled Contents (r15b.dfy) the trivial body verifies (2 verified, 0 errors) |
| Lemma call inside an ensures clause | **no** | Unparenthesized `ensures LenOk(t, d); ...` is a parse error (draft p7). Parenthesized `ensures (Pos(n); F(n) >= 1)` parses (review/r9_ensures_lemma.dfy), but the postcondition is still not proved. So preconditions are stated over \|ToSeq(t)\| and lemmas are called in bodies. |
| Lemma call inside a function body; persistent vector Get/Set including the frozen OffPathShared sharing predicate | yes | review/r11_pvec_full.dfy: `LenOk(l, d - 1);` inside the Get/Set bodies, plus `ensures OffPathShared(t, Set(t, d, i, x), d, i)`: 7 verified, 0 errors at 5M. Without the LenOk calls (p7b): 6 errors. Identity stub `t` (r10_opp.dfy): 3 postcondition errors. |
| Tuple-result Split with destructuring; join-based Union/Intersection is not automatic | yes | p10_union.dfy re-run: 2 verified, 6 errors with bodies and no proofs |
| Okasaki balance: nested constructor patterns on a tuple scrutinee; Ins/Insert verify against the Balance contract | yes | p9_rb.dfy re-run: 8 verified, 5 errors. All 5 are on Balance's first two cases (lines 29-30, `T(R, T(R, a, x, b), y, c1)` and `T(R, a, x, T(R, b, y, c1))`); Ins and Insert have no errors |
| Red-black HeightBound through the generalized lemma | yes | review/r8_rb_height.dfy: Gen (BlackBal && NoRedRed ==> Height <= 2 * BH + (IsRed ? 1 : 0)) with 2 recursive calls, then HeightBound { Gen(t); }: verified at 5M; the empty HeightBound stub fails (9 verified, 1 error) |
| AVL insert: verifies against the Rebalance contract; double rotations need hand proof | yes | p16_avl.dfy re-run: 6 verified, 5 errors, all on the double-rotation line |
| Leftist Merge with LOCAL heap order is fully automatic | yes | review/r1_leftist_local.dfy and r1b_leftist_make_body.dfy: bodies only, default decreases: 6 verified, 0 errors. So the draft's local-order design was trivial and is replaced. |
| Leftist Merge with GLOBAL heap order needs a real step; default decreases suffices | yes | review/r1c_leftist_global.dfy: bodies only, no decreases clause: 5 verified, 1 error (HeapOrd), and no termination error |
| Leftist medium solution path: Merge, Insert, FindMin, DeleteMin, RankBound | yes | review/r2_leftist_full.dfy at 5M: 13 verified, 0 errors. Merge needs `assert forall z :: z in Elems(b) ==> y <= z;` and `assert forall z :: z in Elems(m) ==> x <= z;`. Insert/FindMin/DeleteMin are one-line bodies. RankBound needs 2 recursive calls plus Pow2Mono (auto-induction). The empty RankBound stub fails (r2b: 12 verified, 1 error). |
| Leftist smart constructor easy | yes | review/r14_make.dfy: the swapping Make verifies; the stub T(0, k, a, b) and the no-swap version fail (4 verified, 3 errors) |
| Easy warm-ups: RotR automatic; RootIsMin and FlattenOk stubs fail | yes | p11_easy.dfy re-run: 9 verified, 2 errors (the 2 intended empty stubs) |
| Accumulator generalization is proved by auto-induction once stated | yes | review/r12_acc.dfy: `lemma Gen(t, acc) ensures InorderAcc(t, acc) == Inorder(t) + acc {}` with an empty body, then FlattenOk { Gen(t, []); }: 4 verified, 0 errors. So the problem was retiered from medium to easy. |
| In-order iterator over an explicit stack with a height bound | yes | review/r16_iter.dfy: Start/Next/PushLeft with Rest and stack-height ensures verify with bodies only (7 verified, 0 errors), so it was not used as a medium. The method form (r13_iter.dfy) verifies at 5M but cannot stop a recursive-function bypass. |
| Braun trees: Okasaki's insert/size are automatic; the interleave model is not | yes | p6_braun.dfy re-run: 6 verified, 0 errors with bodies only. p15_braun.dfy re-run: 4 verified, 7 errors (postconditions, a recursive Get precondition, and Cons termination without `decreases t`) |
| Balanced BST from a sorted seq: BST/SizeBalanced need lemmas | yes | p8_fromsorted.dfy re-run: 6 verified, 4 errors (the BST and SizeBalanced ensures) |
| Binomial tree Valid over seq kids, and Link | yes | p12_binom.dfy re-run: 6 verified, 0 errors |
| BST as a finite map: Model with map union and update | yes | review/r6_bstmap.dfy, bodies only: 3 verified, 4 errors (Lookup; Insert's BST/Model on both recursive branches). review/r6b_bstmap_sol.dfy with `lemma Dom(t) ensures Model(t).Keys == Keys(t) {}` (auto-induction) called in the bodies: 6 verified, 0 errors at 5M |
| Segment-tree range query: Sum over slices of a concatenation | yes | review/r17_seg.dfy with all slice reasoning inline: 'Verification out of resource (Query)' at 5M. review/r17b_seg.dfy with lemmas ValidOk, SumConcat and Straddle: Query verifies at 5M; the bodies-only QueryStub fails (postcondition plus function preconditions) |
| Treap: Insert by rotation verifies with only the frozen ensures | yes | review/r4b_treap_frozen.dfy: Insert (BST descent plus one rotation per level) has no errors; Join/Delete without proofs fail (3 errors) |
| Treap: Join/Delete solution path | yes | review/r5_treap_join.dfy: Join with a DistinctPrio precondition and two forall-statement asserts; Delete is automatic after Join: 4 verified, 0 errors at 5M |
| Treap unique representation and its corollaries | yes | review/r3_treap.dfy: Unique proved in about 25 lines at 5M; the empty stub fails. review/r18_treap_all.dfy: Unique, Insert, Join, Delete, DeleteInsert (Delete(Insert(t, k, p), k) == t) and InsertCommutes together: 10 verified, 0 errors at 5M |

**Open questions for the topic pilot:**

- H06 placement: plan/catalog/dafny.md (authoritative old-to-new table) already sends H06 to topic 02 as H017, and topic 02's catalog lists it there. This task told me to absorb it, so it is listed, flagged. Decide once: if it stays in 02, topic 03 has 6 hards, which is acceptable (targets are not caps).
- H05 (absorbed unchanged) has a compiled `function Contents`, so `Contains(t, x) = x in Contents(t)` passes (r15b). Should Phase 1 migration make it a `ghost function`? That changes frozen text of an absorbed problem.
- M34 (Map and filter) works on seq, not on a datatype. It would also fit topic 01.
- LPM was dropped here as a duplicate of Dafny 12 H058. The draft's probes p3/p4 are useful to that author: the key-transform map comprehension is rejected ('key expressions might be referring to the same value'), and the identity-key-over-image-set Prepend works. Should they be passed on?
- The topic has four seq-model tree mediums (FromSorted, persistent vector, segment tree, Braun). Each teaches a different thing, but if it feels heavy, drop Braun first.
- The binomial heap sits at the top of the hard band (90-120 min). Measure it while authoring and move SizeOfRank to a milestone if it runs over.
- The RB and AVL rotation cases may need per-case lemmas to pass at the strict 5M solution limit. Probes measured the contracts, not finished case proofs.
- The segment tree runs out of resource at 5M with inline slice reasoning (measured). Its card must teach factoring into the Straddle/SumConcat lemmas.

<details><summary>Reviewer's changes to the draft</summary>

- Dropped longest_prefix_match_trie (hard): it duplicates Dafny 12 H058 'Longest-prefix match with a binary trie'. Its LPM-only modeling rules (image-set map comprehension, IPv4 reduction) and feature rows were removed.
- Added hard treap_unique_representation. It is new to the topic (history-independent, canonical-form structure: Delete(Insert(t, k, p), k) == t and inserts commute). The whole solution path is probed at 5M (r3, r4b, r5, r18).
- leftist_heap reshaped: with the draft's LOCAL heap order, Merge verifies with no proof (r1, r1b), and the default `decreases a, b` suffices, so the 'learner supplies decreases' lesson was void. Switched to global HeapOrd (one real step, r1c/r2) and folded leftist_rank_bound into it, so the medium is Merge + Insert + FindMin + DeleteMin + RankBound (probed at 5M). Removed the modeling-rule clause about splitting Merge's signature.
- Retiered inorder_with_accumulator from medium to easy (2-3 min): the generalized helper is proved by auto-induction with an empty body (r12). I also tried an explicit-stack iterator as a replacement medium; it verifies with bodies only (r16), and the method form cannot block a recursive bypass, so neither is used.
- Added medium bst_finite_map (Model: map<int, int>, Lookup returning Option, Insert overwrites). It keeps a map abstraction in the topic after LPM was dropped; probed: bodies give 4 errors, the Dom lemma path verifies at 5M.
- Added medium segment_tree_range_sum (cached aggregates, range decomposition); probed: out of resource inline, verifies at 5M with lemmas.
- New modeling rule: abstraction functions are ghost. The draft's persistent vector and Braun ToSeq, the trie Contents and others were compiled or unspecified, which allows `Get = ToSeq(t)[i]` and `Member = w in Contents(t)` (measured with r15/r15b). All statements now say ghost.
- persistent_vector: probed the frozen OffPathShared predicate, which the draft had not (r11: verifies at 5M; the identity stub fails), defined it precisely, and lowered the time to 10-15 min.
- Corrected features_checked: lemma calls in ensures parse when parenthesized, but they do not help prove the postcondition (r9). The RB probe has 5 errors on 2 Balance cases, not '2 errors'. Added a probe of the RB HeightBound path (r8). Re-ran p1, p6, p8, p9, p10, p11, p12, p13, p14, p15, p16 and all six absorbed solutions at 5M.
- heap_root_is_min now prepares the binomial heap's RootIsMin; the leftist medium no longer depends on it.
- binomial_heap: time raised to 90-120 min, and a KidsSize milestone added for SizeOfRank, with guidance on what to cut if it measures over 2 h.
- binary_heap_insert (H06) kept as this task instructs, but its notes and the open questions flag that the plan's authoritative table already moved it to topic 02 as H017.
- Rewrote the termination modeling rule: explicit decreases only where the default parameter tuple fails (Braun Cons `decreases t`, FromSorted `decreases |s|`).
- Final counts: 4 easy, 12 medium (4 absorbed), 7 hard (H05 and H06 absorbed; 6 if H06 stays in topic 02).

</details>

# H019 · Binary search tree: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma **Rn_…**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions, lemmas, `requires`/`ensures`,
sets (`+`, `-`, `in`) and sequences (`+`, `s[i]`, `|s|`). **New here:** an invariant as the
`requires` of a recursive function, rebuilding a path with `ensures` about the contents, tuple
results and helper `ensures` strong enough for the caller, structural induction under
`{:induction false}`, asserting a middle fact so that two `forall` facts chain, and shifting an
index into a concatenation inside a `forall` statement. Also a `ghost function`: a definition for
specifications only, which compiled code cannot call.

The guide's objects: `T` is a binary tree (`Tip` or `Br(left, val, right)`), `Elems(t)` the set of
its values (a `ghost function`, like the exercise's `Contents`), `Heap(t)` says every value below
a node is `<=` the node's value, `Mirror` swaps left and right, and `Flat(t)` is the **preorder**
(the node, then the left subtree, then the right; also a `ghost function`, like `Inorder`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H019` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that branch of the function, what the verifier knows does not imply that `ensures` | a stronger `ensures` on the function called there (R2, R3), or the right branch value |
| … + related location: this proposition could not be proved (a line of `BST` or `Heap`) | the `ensures` is an invariant, and Dafny names the conjunct of its definition that failed | supply that conjunct: usually a bound on a subtree's keys, from a helper's `ensures` (W1) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (for a recursive call: the invariant of the subtree) | keep the invariant in `requires`, so it unfolds (R1), or add it to a helper's `ensures` |
| possible violation of postcondition of forall statement | the body of `forall i \| … ensures Q { … }` does not prove `Q` for some case | a middle-fact assert (R5) or an index shift (R6) in that case |
| assertion might not hold | the asserted fact is not known at that point | the lemma call or step that supplies it (R4) |
| a call to a ghost function is allowed only in specification contexts | a compiled body (a `function` or method code) calls a `ghost function` such as `Contents` or `Inorder` | compute the answer from the data itself (R1); keep the ghost function in `requires`, `ensures` and asserts |

---

## Part 1 · `Contains`

Statement: for a BST `t`, `Contains(t, x)` is true exactly when `x` is one of its keys.
`Contents` and `Inorder` are `ghost function`s, so the body cannot simply return `x in Contents(t)`,
nor `x in Inorder(t)` after an `InorderContents(t);` call: Dafny rejects both before verifying ("a
call to a ghost function is allowed only in specification contexts"). `Contains` is compiled code,
and it computes its answer from the keys in the tree.

### The invariant as `requires`

**R1 · an invariant as the `requires` of a recursive function** changes the **context**. In the
branch `case Br(l, v, r)`, the verifier unfolds `Heap(t)` one level: `Heap(l)`, `Heap(r)` and the
bounds on `Elems(l)` and `Elems(r)` are known there. So the recursive calls' `requires` hold, and a
subtree that cannot hold `x` can be skipped. In the guide, a heap value above the node's value
is in neither subtree. In the exercise, `BST(t)` unfolds the same way: when `x < k`, every key of
`r` is `> k > x`, so only `l` needs to be searched. Placeholders: `t: T`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R1 `requires Heap(t)` | ✗ postcondition `ensures R1_Has(t, x) <==> x in Elems(t)` |
| probe `assert Heap(l) && Heap(r);` | ✓ known |
| probe `assert x !in Elems(l) && x !in Elems(r);` | ✓ known |

## Part 2 · `Insert`

Statement: inserting into a BST gives a BST whose keys are the old keys plus `x`.

### Rebuilding the path

**R2 · rebuilding the path, `Br(F(l, …), v, r)`,** changes the **goal list**: the invariant of the
rebuilt node must be proved from what the recursive call's `ensures` say about `F(l, …)`, and
from nothing else (the verifier unfolds a recursive call only a level or so). In the guide,
`Heap` of the new node needs "every value of `R2_Ins(l, v)` is `<= x`", which follows only from
the set equation `Elems(R2_Ins(l, v)) == Elems(l) + {v}`. An `ensures` about the **contents** is
what makes the invariant provable. In the exercise, `Insert`'s Contents `ensures` plays that role
for `BST(Insert(t, x))`. Placeholders: `t: T`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures Elems(R2_Ins(t, x)) == Elems(t) + {x}` | ✗ postcondition `ensures Heap(R2_Ins(t, x))` |
| probe `assert Elems(R2_Ins(l, v)) == Elems(l) + {v};` | ✓ known |

## Part 3 · `Delete`

Statement: deleting from a BST gives a BST whose keys are the old keys minus `x`. The milestone
`RemoveMin` takes the smallest key out of a non-empty BST.

### Tuple results, and an `ensures` strong enough for the caller

**R3 · a tuple result `function F(…): (A, B)`** changes the **goal list**. Its `ensures` speak about
`F(…).0` and `F(…).1`; a caller unpacks it with `var (q, r) := F(…); e` (an expression: no
`return`, the value is `e`). The caller knows `q` and `r` **only through `F`'s `ensures`**: the body
of a recursive `F` is not unfolded far enough. So an `ensures` must be as strong as the strongest
thing a caller needs. `R3_LastDigit` needs `r < 10`, which only the second `ensures` gives. Inside
`F`'s own body, the recursive call's `ensures` are known (the first probe). Placeholders:
`a b: nat` with `b > 0`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures R3_DivMod(a, b).1 < b` | ✗ postcondition `ensures R3_LastDigit(a) < 10` |
| probe `assert q * b + r == a - b;` | ✓ known |
| probe `assert q * 10 + r == a;` | ✓ known |

In the exercise, `Delete` is `RemoveMin`'s caller: putting `m` in place of `k` needs `m` above
every key of `l` (from `RemoveMin(t).0 in Contents(t)` and the BST bound on `r`), `r'` a BST, and
`m` below every key of `r'` (`RemoveMin`'s last `ensures`). Leave any of them out and `Delete`
fails, not `RemoveMin`.

### Worked combination

**W1 · R2 + R3:** pop a max-heap. `W1_TakeTop` returns the top value and the rest of the heap,
promoting the larger child's top along one path (R2's rebuilding, with a tuple result). Its caller
`W1_DropTop` knows the rest only through `W1_TakeTop`'s `ensures` (R3): that it is a heap, and
which values it kept.

| Experiment | Verifier |
|---|---|
| off W1 `ensures Heap(W1_TakeTop(t).1)` | ✗ postcondition `ensures Heap(W1_DropTop(t))` (4 times, one per conjunct of `Heap`) |
| off W1 `ensures Elems(t) - {t.val} <= Elems(W1_TakeTop(t).1)` | ✗ postcondition `ensures Elems(t) - {t.val} <= Elems(W1_DropTop(t))` |
| probe `assert m == t.val;` | ✓ known |

Both errors appear in the caller, `W1_DropTop`; `W1_TakeTop` itself still verifies without either
`ensures`. The same happens in the exercise with `RemoveMin` and `Delete` (SKELETON checkpoints).

## Part 4 · `InorderSorted`

Statement: in the in-order traversal of a BST, every key is smaller than every key after it.

### Structural induction

**R4 · `match t` and a lemma call on each subtree** changes the **context**. In the branch
`case Br(l, v, r)`, the call `R4_MirrorElems(l);` adds the lemma's `ensures` for `l` (the induction
hypothesis), and the same for `r`. Dafny often does this by itself (automatic induction). The
attribute `{:induction false}` turns that off, so in the guide the calls are what prove the lemma.
A call to another lemma works the same way: `InorderContents(l);` adds "`x in Inorder(l)` exactly
when `x in Contents(l)`". Placeholder: `t: T`.

| Experiment | Verifier |
|---|---|
| probe `assert Elems(Mirror(l)) == Elems(l);` | ✗ unknown |
| off R4 `R4_MirrorElems(l);` | ✗ postcondition `ensures Elems(Mirror(t)) == Elems(t)` |
| off R4 `R4_MirrorElems(r);` | ✗ postcondition `ensures Elems(Mirror(t)) == Elems(t)` |

### Middle facts and index shifts

**R5 · asserting a middle fact, `assert e in E;`,** changes the **context**. Two `forall` facts chain
only when the verifier has the term that links them. "`x in a ==> x in E`" and "`y in E ==> y > 0`"
say nothing about `(a + b)[i]` until `(a + b)[i] in E` is written down. The assert names that term:
it is proved from the first fact, and then the second fires. In the exercise the chain is
"position of `Inorder(l)`" → `InorderContents` → "`in Contents(l)`" → BST's bound, and
`assert s[i] in Contents(l);` is the link. Placeholders: `a b: seq<int>`, `E: set<int>`, `i` an
index of `a`.

| Experiment | Verifier |
|---|---|
| probe `assert (a + b)[i] == a[i];` | ✓ known |
| off R5 `assert (a + b)[i] in E;` | ✗ postcondition `ensures (a + b)[i] > 0` |

**R6 · shifting an index into a concatenation, `assert s[i] == Flat(r)[i - n - 1];`,** changes the
**context**. With `s = [v] + Flat(l) + Flat(r)` and `n = |Flat(l)|`, position `i > n` of `s` is
position `i - n - 1` of `Flat(r)`. A fact about `Flat(r)` at an index (here the `requires`) applies
only once the shifted term is written down. Inside `forall i | … ensures … { … }`, the step is made
for every `i` at once. In the exercise, `s = Inorder(l) + [k] + Inorder(r)`: the root is at `n`,
and `Inorder(r)` starts at `n + 1`. Placeholders: `l r: T`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert s[i] in Flat(r);` | ✓ known |
| off R6 `assert s[i] == Flat(r)[i - n - 1];` | ✗ forall postcondition `ensures s[i] > 0` |

The probe is already known, and asserting it in place of the step also verifies: to prove the
membership, the verifier finds the index `i - n - 1` itself. Either assert works here. The shift is
the direct step, because the hypothesis is about positions: it names the index instead of leaving
the verifier to find it.

### Worked combinations

**W2 · R4 + R6:** every position of the preorder holds a value of the tree. Induction on both
subtrees (R4), then a `forall` statement over the positions of `s = Flat(t)`, split by where `i`
falls: `i == 0` (the node), `0 < i <= n` (inside `Flat(l)`), `i > n` (inside `Flat(r)`, shifted: R6).

| Experiment | Verifier |
|---|---|
| off W2 `W2_FlatIn(l);` | ✗ forall postcondition `ensures s[i] in Elems(t)` |
| off W2 `W2_FlatIn(r);` | ✗ forall postcondition `ensures s[i] in Elems(t)` |
| probe `assert s[i] == Flat(l)[i - 1];` | ✓ known |
| off W2 `assert s[i] == Flat(r)[i - n - 1];` | ✗ forall postcondition `ensures s[i] in Elems(t)` |

The left part needs no shift (the probe): only the part after the inner concatenation does.

**W3 · W2 + R6:** in the preorder of a heap, the first value is the largest. W2 for both subtrees
supplies "every position holds a value of that subtree"; per position, `i == 0` is the node itself,
inside `Flat(r)` the index is shifted (R6), and then `Heap`'s bound applies. This is the shape of
`InorderSorted` with one index instead of two.

| Experiment | Verifier |
|---|---|
| off W3 `W2_FlatIn(l);` | ✗ forall postcondition `ensures s[i] <= s[0]` |
| off W3 `W2_FlatIn(r);` | ✗ forall postcondition `ensures s[i] <= s[0]` |
| probe `assert s[i] in Elems(l);` | ✓ known |
| off W3 `assert s[i] == Flat(r)[i - n - 1];` | ✗ forall postcondition `ensures s[i] <= s[0]` |
| probe `assert s[i] in Elems(r);` | ✓ known |

Here the subtree memberships are known without an R5 step (the probes): `W2_FlatIn` states
membership **at an index**. `InorderContents` states membership **in the sequence** (`x in
Inorder(l)`), which is one more link, so in the exercise the R5 asserts are needed.

## Traps

- **A function's `ensures` is all its callers know.** Make a helper's `ensures` strong enough for
  its caller: `Delete` needs `RemoveMin`'s strict lower bound on the keys it leaves. A missing
  `ensures` shows up as an error in the **caller** (`Delete`), not in the helper (W1).
- **Rebuild the node you changed.** Returning only the recursive call's result drops the node's
  key and its other subtree; build a node from the new subtree, the old key and the other subtree.
  The same goes for `Delete` on the way down and `RemoveMin` on the way back.
- **The root of `Inorder(t)` is at index `|Inorder(l)|`**, and `Inorder(r)` starts one later. The
  shift into `Inorder(r)` is `i - |Inorder(l)| - 1`, not `i - |Inorder(l)|`.
- **Dafny's automatic induction.** `InorderSorted` and `InorderContents` are not marked
  `{:induction false}`, so Dafny inserts their induction hypotheses itself: the recursive calls in
  `InorderSorted` are not required, and `InorderContents` verifies with an empty body. The
  `InorderContents(l);` calls in `InorderSorted` are still required: a lemma's `ensures` is known
  only where it is called.
- **`Contents` and `Inorder` are ghost.** They can appear in `requires`, `ensures`, asserts and
  lemmas, never in the value a compiled function returns. So `Contains` cannot be `x in Contents(t)`
  or `x in Inorder(t)`.
- **The spec of `Contains` does not force the search to use the ordering.** It says what the answer
  is, not how many nodes are visited: a body that searches both subtrees verifies too. Skipping the
  subtree that cannot hold `x` is what makes it a BST search (R1).
- **`match` in `RemoveMin`** needs only the `Node` case: `requires t != Leaf` rules out the other.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a definition for specs only | `ghost function F(t: Tree): set<int>` (not callable from compiled code) | R1 |
| use the invariant to skip a subtree | invariant in `requires`; in `case Node(l, k, r)` it unfolds one level | R1 |
| keep a tree invariant through a recursive function | invariant in `requires` and in `ensures` | R1, R2 |
| prove the invariant of a rebuilt node | an `ensures` on the contents, `Contents(F(t, x)) == Contents(t) + {x}` | R2 |
| return two values | `function F(t: Tree): (int, Tree)`, `ensures F(t).0 …`, `ensures F(t).1 …` | R3 |
| unpack a tuple in an expression | `var (q, r) := F(a); e` (the value is `e`) | R3 |
| a helper the caller can use | every fact the caller needs, as an `ensures` (bounds included) | R3, W1 |
| induction on a tree | `match t case Leaf => case Node(l, k, r) => L(l); L(r);` | R4 |
| turn off automatic induction | `lemma {:induction false} L(t: T)` | R4 |
| link two `forall` facts | `assert e in E;` (name the middle term) | R5 |
| a position inside the right part of `a + [k] + b` | `assert s[j] == b[j - \|a\| - 1];` | R6 |
| prove a fact for all pairs of positions | `forall i, j \| 0 <= i < j < \|s\| ensures … { if … }` | R6, W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

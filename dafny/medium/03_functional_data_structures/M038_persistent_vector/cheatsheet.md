# M038 · Persistent vector on a perfect tree: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or function **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions and lemmas with
`requires`/`ensures`, sequences with `+`, indexing `s[i]` and update `s[i := v]`, and a lemma call
adding the lemma's `ensures` at its arguments. **New here:** a sequence model of a tree that code
may not read (a ghost abstraction), a length lemma by structural induction, a lemma call inside a
function body, splitting an index at a number code can compute, and updating one index by
rebuilding one root-to-leaf path and keeping every other subtree.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M038` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| function precondition could not be proved (+ related location: a `requires` clause) | a function is applied, here a recursive call, where the verifier does not know its `requires`; the related location is the part that fails, here the index bound | the lemma call that supplies the missing fact, placed before the call (R2) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that branch, what the verifier knows does not imply the `ensures` | the missing lemma call or induction hypothesis |
| assertion might not hold | the asserted fact is not known at that point | the call that supplies it, placed before the assert |
| a call to a ghost function is allowed only in specification contexts | compiled code (a function body's result) calls a ghost function such as `ToSeq`; reported before verification | compute the number another way (`Pow2(d - 1)`, `Len(a)`) and prove it equal |

---

## Part 1 · `Get`

Statement: a `PTree` is `Leaf(v)` or `Node(l, r)`. `ToSeq(t)` is the vector it stores: the leaf
values, left to right. `Perfect(t, d)` says every leaf is at depth `d` (the root is at depth 0), so
when `t` is `Node(l, r)` both children are perfect of depth `d - 1`; `Pow2(n)` is `2^n`. Write `Get(t, d, i)` with `Get(t, d, i) == ToSeq(t)[i]` for every index `i` of a
perfect tree of depth `d`. `ToSeq` is ghost, so the body cannot compute `|ToSeq(l)|`; it splits the
index at `Pow2(d - 1)`, the number of values in a perfect left child.

### A length lemma

**R1 · a lemma by structural induction on a tree** changes the **context** of its callers: one call
`R1_len(r)` adds `|Flat(r)| == Len(r)` for that one `r`. Its proof matches on `r`: in the `Cat` case
the calls on the two children are the induction hypotheses, and `Flat` and `Len` unfold one level by
themselves. The guide's lemma carries `{:induction false}` so that the two calls are needed. Without
the attribute Dafny's automatic induction makes both calls itself and an empty body verifies (the
probe lemma), and the same goes for the exercise's length lemma. Placeholders: `r: Rope` (a sequence
stored as a tree of chunks), `Flat(r)` (the sequence, ghost), `Len(r)` (its length, computed).

| Experiment | Verifier |
|---|---|
| off R1 `R1_len(a);` | ✗ postcondition `ensures \|Flat(r)\| == Len(r)` |
| off R1 `R1_len(b);` | ✗ postcondition `ensures \|Flat(r)\| == Len(r)` |
| probe `lemma R1_auto(r: Rope) ensures \|Flat(r)\| == Len(r) { }` | ✓ known |

### Using it inside a function

**R2 · a lemma call inside a function body, `L(x); e`,** changes the **context** of `e`: `L`'s
`ensures` at `x` is known while `e` is checked, both for the preconditions of the calls inside `e`
and for the function's own `ensures`. The guide's `R2_at` splits the index at `Len(a)`, because code
cannot read `Flat`. Its recursive calls need `i < |Flat(a)|`, or `i - Len(a) < |Flat(b)|`, and those
follow only once `Len(a) == |Flat(a)|` is known. Without the call the verifier does not know it (the
probe). Placeholders: `r: Rope`, `i: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Flat(a)\| == Len(a);` | ✗ unknown |
| off R2 `R1_len(a);` | ✗ precondition `requires i < \|Flat(r)\|` · ✗ precondition `requires i < \|Flat(r)\|` · ✗ postcondition `ensures R2_at(r, i) == Flat(r)[i]` |

The two precondition errors are the two recursive calls; the postcondition error is at the call into
`b`. `Get` has the same three errors without its length-lemma call.

### Indexing a concatenation

**R3 · index and update of `a + b`:** nothing to write. The verifier knows by itself where index `i`
of `a + b` lies (in `a` when `i < |a|`, else at `i - |a|` in `b`), and that updating that index
changes only the side it lies in. An entry with probes only. Placeholders: `a b: seq<int>`,
`i j: nat`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert (a + b)[i] == a[i];` | ✓ known |
| probe `assert (a + b)[i := x] == a[i := x] + b;` | ✓ known |
| probe `assert (a + b)[j] == b[j - \|a\|];` | ✓ known |
| probe `assert (a + b)[j := x] == a + b[j - \|a\| := x];` | ✓ known |

So in `Get` and `Set`, once `ToSeq(Node(l, r))` has unfolded to `ToSeq(l) + ToSeq(r)` (it does so by
itself), both index cases and both update cases need no step.

## Part 2 · `Set`

Statement: `Set(t, d, i, x)` is a perfect tree of depth `d` whose vector is `ToSeq(t)` with index `i`
replaced by `x`. The natural body rebuilds the nodes on the path from the root to index `i` and keeps
every other subtree as it is (path copying): the old tree stays valid next to the new one, which is
why the structure is called persistent. The spec does not state the sharing; see the Traps.

### Worked combination

**W1 · R1 + R2 + R3:** write index `i` of a rope. One lemma call before the split (R2); then rebuild
the side the index lies in and keep the other side as it is. The update of `Flat(a) + Flat(b)`
splits by itself (R3), and the recursive call's own `ensures` gives `Flat` of the rebuilt side.
Placeholders: `r: Rope`, `i: nat`, `x: int`.

| Experiment | Verifier |
|---|---|
| off W1 `R1_len(a);` | ✗ precondition `requires i < \|Flat(r)\|` · ✗ postcondition `ensures Flat(W1_put(r, i, x)) == Flat(r)[i := x]` · ✗ precondition `requires i < \|Flat(r)\|` |

`Set` is W1 with `Pow2(d - 1)` for `Len(a)`, the length lemma at depth `d - 1`, and one more
`ensures` (`Perfect`) that the recursive call also supplies by itself. Without the lemma call `Set`
has the same three errors, the postcondition one at the `Node(l, Set(r, …))` branch.

## Traps

- **`ToSeq` is ghost.** `if i < |ToSeq(l)| then …` in `Get` is rejected before verification: "a call
  to a ghost function is allowed only in specification contexts". Split at `Pow2(d - 1)`, and call
  the length lemma so the verifier knows the two agree.
- **Split at `Pow2(d - 1)`, not `Pow2(d)`.** `d` is the depth of the leaves below the node you are
  at, counted from that node; each child holds half of its `Pow2(d)` values. Splitting at `Pow2(d)` gives a "function precondition could
  not be proved" at the call into `l` and a postcondition error at the call into `r`.
- **Call the lemma on the child, at `d - 1`.** `l` has depth `d - 1`, and in the `Node` case
  `Perfect(t, d)` unfolds by itself to `d > 0`, `Perfect(l, d - 1)` and `Perfect(r, d - 1)`, so
  `d - 1` is a `nat` and the lemma's `requires` holds.
- **The length lemma needs no body,** because automatic induction makes the calls on `l` and `r`. If
  you give it `{:induction false}`, write `match t` with both calls in the `Node` case: with an empty
  body the error is at the body's opening brace, and with the call on `l` only, at the `Node` case.
- **No spec can demand path copying.** Datatypes are values with structural equality, so a kept
  subtree and a fresh copy of it are equal, and a perfect tree is fixed by its depth and its vector.
  A body that rebuilds the child it does not enter with that child's own values
  (`Set(r, d - 1, 0, Get(r, d - 1, 0))` in place of `r`) satisfies the spec. The verifier only
  needs one more fact: with `LenOk(l, d - 1)` alone it reports "function precondition could not be
  proved" at that `Get` (it does not know `r` is nonempty); with `LenOk(r, d - 1)` added it
  verifies. Keeping `r` is simply the shortest body, and the one that shares memory when compiled.
- **Set's `Leaf` case is `Leaf(x)`.** Returning `Leaf(v)` gives the postcondition error on the
  `ToSeq` ensures at that case: index 0 of `[v]` was to become `x`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing lemma call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the size of a tree as a fact the verifier knows | a lemma `requires Inv(t, d) ensures \|Abs(t)\| == Size(d)`, empty body (automatic induction) | R1 |
| the same lemma with `{:induction false}` | `match t` and the calls on both children in the node case | R1 |
| a lemma's fact inside a function body | `L(x); e`: the call comes before the expression that needs it | R2 |
| split an index between two children | `if i < n then F(l, i) else F(r, i - n)`, `n` computed by code | R2 |
| index or update `a + b` | nothing: `(a + b)[i]`, `(a + b)[i := x]` split by themselves | R3 |
| change one index, copying one path | rebuild the side the index lies in, keep the other child as it is | W1 |
| state that a subtree is shared | impossible for datatypes: equality is structural, a copy is equal | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

# H037 · Order-statistic tree: select and rank: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `enum` and `match`, `Box`, `spec fn`,
`proof fn`, lemma calls (also inside exec code, in `proof { … }`), recursive spec fns with
`decreases`, `decreases self` on a recursive exec fn, consuming a Box enum by value and rebuilding
it (H036); `Seq`: `s.len()`, `s[i]`, `+`, `seq![x]`; `Set`: `contains`, `union`, `insert`.
**New here:** a cached field kept right by a recursive predicate, positions in a three-way
concatenation, an induction lemma over positions, `assert forall … implies … by`, and
strengthening a recursive function's contract so that its caller's arithmetic fits.

Words used below: an **augmented** tree stores, at every node, a summary of its subtree (here
`size`, the number of keys) next to the data. An **order-statistic tree** is a binary search tree
augmented with sizes, so that it can answer "the i-th smallest key" (`select`) and "how many keys
are below k" (`rank`) by going down one path. A **position** is an index into `inorder()`, the keys
read left to right; `n` below is always the number of keys in the left subtree.

The frozen spec, in words: `keys()` is the same keys as a `Set`. `bst()` says, at every node,
that every key of the left subtree is below the node's key and every key of the right subtree
above it. `sized()` says every cached `size` equals the length of its subtree's `inorder()`.
`select(i)` returns `inorder()[i]`. `rank(k)` returns `r` such that the positions below `r` hold
keys `< k` and the others keys `>= k`; under `bst()` that is the number of keys below `k`.
`insert(k)` consumes the tree and returns one with `bst()` and `sized()` whose keys are the old
keys plus `k`. Running time is not checked: going down one path is the intended plan.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H037` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | for a `forall` over positions: an `assert forall` with the lemma inside (R4, W1); for a lemma: its recursive call (R3) |
| assertion failed, on an `assert forall … by { … }` | the block does not prove the body for an arbitrary position | the lemma call at the right position, inside the block (R4) |
| precondition not satisfied, at a recursive call | the position passed is not inside that subtree, as far as the verifier knows | the shifted position: `n + 1 + j` of the whole is `j` of the right subtree (R2) |
| precondition not satisfied, `failed precondition` in `pervasive.rs` (at `unreached()`) | the arm with `unreached()` is not ruled out | a `requires` that excludes it (R2) |
| possible arithmetic underflow/overflow, on a recomputed size or total | the sum of the new child's cached value and the other's may not fit | an `ensures` on the recursive function that bounds how the child grew (R5) |
| could not prove termination | a recursive call is not on a smaller value | call on a subtree, `*left` / `*right`, not on the whole (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus H037` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus H037`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes a parameter `t` as `old(t)`, `s[j]` as `s.index(j)`, and an argument or
operand it already computed (the result of `nl.size()`) as `tmp%`.

---

## Part 1 · `size`

Statement: for a tree with `sized()`, return the number of its keys, `inorder().len()`.

### A cached field

**R1 · a cached field and the predicate that fixes its meaning** change the **context**. A field
such as `total` (in the exercise, `size`) is just a number; the recursive predicate `tallied()`
(`sized()`) is what says it equals the spec value. `requires self.tallied()` puts that equation for
the root into the context, and one unfolding further, that both sides are tallied too, so a call
on a side may assume it. Reading the field, `*total` (the fields of a `&self` are references), is
then the answer. Placeholders: `self: &Mobile` (the guide's tree of weights), `mass()` (the sum of
its weights).

| Experiment | Verifier |
|---|---|
| off R1 `self.tallied(),` | ✗ postcondition `t == self.mass(),` |
| probe `assert(left.tallied());` | ✓ known |

## Part 2 · `select`

Statement: for a tree with `sized()` and `i < inorder().len()`, return the key at position `i`.

### Positions in a three-way concatenation

**R2 · `a + seq![x] + b`** is indexed by the verifier by itself; it changes nothing, and the probes
show what is known. Position `a.len()` is `x`, and position `a.len() + 1 + j` is `b[j]`. So a
position of the whole tells which part holds it: below `n` the left part at the same index, at `n`
the middle, above `n` the right part at the index minus `n + 1`. The guide's function also shows
`unreached()`, which adds the **goal** "this arm cannot happen": its `requires` rules the `Hook`
arm out. Placeholders: `self: &Mobile` with `self is Bar`, `weights()` (its weights left to
right).

| Experiment | Verifier |
|---|---|
| off R2 `self is Bar,` | ✗ precondition `Mobile::Hook => unreached(),` · ✗ postcondition `w == self.weights()[self->left.weights().len() as int],` |
| probe `assert(self.weights().len() == left.weights().len() + 1 + right.weights().len());` | ✓ known |
| probe `assert(forall\|j: int\| 0 <= j < right.weights().len() ==> self.weights()[left.weights().len() + 1 + j] == #[trigger] right.weights()[j]);` | ✓ known |
| probe `assert(self.weights()[0] == *weight);` | ✗ unknown |

The last probe fails because the left part may be non-empty: position 0 is the bar's own weight
only when `n == 0`. In `select`, `Tree::Leaf => unreached()` is ruled out by `i < inorder().len()`,
so any `u64` would also verify there.

## Part 3 · `rank`

Statement: for a tree with `bst()` and `sized()`, return `r` with every position below `r`
holding a key `< k` and every position from `r` on a key `>= k`. The milestone
`lemma_inorder_in_keys(t, j)` says that position `j` of `t.inorder()` holds a key of `t.keys()`.

### An induction over positions

**R3 · a lemma about one position, by induction on the tree,** adds its recursive calls'
`ensures` to the **context**: `decreases m`, and at a Bar a split of `j` against `n` (R2) with a
call on the side that holds `j`, at that side's position. Position `n` is the Bar's own weight
(in the exercise, the node's key) and needs no call. Placeholders: `m: Mobile`, a bound
`cap: u32`, `light(cap)` (every weight is below `cap`).

| Experiment | Verifier |
|---|---|
| probe `r3_light_at(m, cap, j);` | ✗ termination `r3_light_at(m, cap, j);` |
| off R3 `r3_light_at(*left, cap, j);` | ✗ postcondition `m.weights()[j] < cap,` |
| off R3 `r3_light_at(*right, cap, j - n - 1);` | ✗ postcondition `m.weights()[j] < cap,` |

### Using it at every position

**R4 · `assert forall|j: int| R(j) implies Q(j) by { … }`** changes the **context**: the block proves
`Q(j)` for an arbitrary `j` with `R(j)` known, here by calling the one-position lemma at `j`, and
afterwards `∀ j. R(j) ⟹ Q(j)` is known. This is the usual way to apply a lemma about one
position to all of them (a lemma whose `ensures` is itself a `forall` needs the same per-position
call inside its own proof). Write `implies`, not `==>`: with `==>` the block does not know `R(j)`.
Placeholders: as R3.

| Experiment | Verifier |
|---|---|
| probe `assert(m.weights().len() > 0 ==> m.weights()[0] < cap);` | ✗ unknown |
| off R4 `r3_light_at(m, cap, j);` | ✗ assertion `assert forall\|j: int\| 0 <= j < m.weights().len() implies m.weights()[j] < cap by {` |

The probe asks, before the assert forall, about one position: unknown, since `light` says nothing
about positions until the lemma is applied.

### Worked combination

**W1 · R2 + R3 + R4:** when the left side of a Bar is light, every position of the whole that lies
in the left part holds a light weight. The range is `0 <= j < n`, and there position `j` of the
whole is position `j` of the left side (R2), so the block calls the lemma on the left side at `j`.

| Experiment | Verifier |
|---|---|
| off W1 `r3_light_at(*m->left, cap, j);` | ✗ assertion `assert forall\|j: int\| 0 <= j < m->left.weights().len() implies m.weights()[j] < cap by {` |

`rank` needs this twice. When `k > key` the answer counts the whole left part, so its positions
need W1's assert forall with the milestone lemma on `left`. When `k <= key` the answer comes from
`left.rank(k)`, and the positions of the **right** part need it: work out their range and the
matching position of `right` from R2. In both branches the other positions are covered by the
recursive call's `ensures` and by the node's key; `bst()` bounds the keys of each subtree, and the
lemma is what turns a position into a key.

Inside `match self` on a reference (`&self`), `left` and `right` are `&Box<Tree>`, so the subtree
a lemma takes as a value is `**right` (one `*` for the reference, one for the `Box`). In the
`k <= key` branch the right part is `n < j < self.inorder().len()`, in the node's own terms.

## Part 4 · `insert`

Statement: consume the tree and return one with `bst()` and `sized()` whose keys are the old keys
plus `k`.

### A recursive contract strong enough for its caller

**R5 · one more `ensures` clause on a recursive function** changes the **context** after each
recursive call: the verifier knows the result only through the callee's `ensures`. Rebuilding a Bar
recomputes its cached total from the new side's total, a `u32` sum, which fits only if the
`ensures` says how much the side grew. Placeholders: `self: Mobile` with `tallied()`, a weight
`w: u32` hung at the far left.

| Experiment | Verifier |
|---|---|
| off R5 `r.mass() == self.mass() + w,` | ✗ overflow `let t = nl.r1_total() + weight + right.r1_total();` · ✘ `tmp% + weight < 4294967296` |
| probe `assert(nl.tallied());` | ✓ known |

The `✘` line shows the first `+` of the sum as it is written (here the new side's total and
`weight`), so the same overflow reads ✘ `tmp% + tmp% < …` or ✘ `tmp% + 1 < …` depending on the
order of the operands.

The probe shows that what the `ensures` does say (`tallied()`) is known after the call. In the
exercise the frozen `insert` says nothing about length, and a frozen `ensures` cannot be extended.
So the recursion goes into the milestone `insert_len`, the same function with one more clause
(`r.inorder().len() <= self.inorder().len() + 1`), and `insert` returns `self.insert_len(k)`. The
rest of `insert_len` is H036's `insert` without values, with each rebuilt node's `size` set to the
new child's `size()` + the other child's `size()` + 1. `bst()`, `sized()` and the new key set need
no proof lines: unfolding `keys()` mentions `right.keys().contains(k)`, which makes `bst()`'s
bounds fire.

## Traps

- **`bst()` speaks about keys, `rank`'s ensures about positions.** Nothing connects the two until
  `lemma_inorder_in_keys` is applied, at each position, inside an `assert forall` (R3, R4).
- **Positions in the right part are shifted.** Position `j` of the whole, with `j > n`, is
  position `j - n - 1` of the right subtree, not `j - n` (R2). The wrong shift gives "precondition
  not satisfied" at the call.
- **`**right`, not `*right`, as a lemma argument inside `match self` on `&self`.** The field is a
  reference to a `Box`; `*right` is still a `Box<Tree>`, and the call fails to compile with
  "mismatched types: expected `Tree`, found `Box<Tree>`".
- **`implies`, not `==>`, in `assert forall`.** With `==>` the block does not assume the range, and
  Verus only warns.
- **A recursive call knows only the callee's `ensures`** (R5). The new `size` of a rebuilt node is
  a `u64` sum, so the recursion needs a clause bounding the new length; `insert`'s own frozen
  `ensures` has none. Without it: "possible arithmetic underflow/overflow" on both sums.
- **`select` needs no proof lines.** The verifier indexes `left.inorder() + seq![key] +
  right.inorder()` by itself; the work is choosing the side and the shifted index.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a cached field as the spec value | `requires self.sized()`, then `Tree::Node { size, .. } => *size` | R1 |
| which part holds position `i` | `< n`: left at `i`; `== n`: the key; `> n`: right at `i - n - 1` | R2 |
| an arm that cannot happen | `Tree::Leaf => unreached(),` | R2 |
| a fact about every position, by induction | `proof fn l(t, j) … decreases t`, split `j` against `n`, call on that side | R3 |
| apply a one-position lemma everywhere | `assert forall\|j: int\| R(j) implies Q(j) by { l(t, j); }` | R4 |
| a range of positions inside one subtree | `assert forall\|j: int\| 0 <= j < n implies … by { l(**left, j); }` | W1 |
| the subtree behind a field, matching on `&self` | `**right` (`&Box<Tree>` → `Tree`) | W1 |
| a recursive call that must bound its result | a helper with one more `ensures` clause; the frozen fn calls it | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

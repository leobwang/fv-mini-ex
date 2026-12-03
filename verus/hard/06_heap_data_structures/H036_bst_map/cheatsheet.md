# H036 · BST map: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `enum` and `match`, `Box`, `spec fn`,
`proof fn`, lemma calls (also inside exec code, in `proof { … }`), recursive spec fns with
`decreases`; `Map`: `m.dom().contains(k)`, `m[k]`, `m.insert(k, v)`, `m.remove(k)`, `Map::empty()`.
**New here:** `t is Node` / `t->key` / `unreached()`, recursion on a Box field with
`decreases self`, `union_prefer_right`, quantifier triggers, map extensionality (`=~=`), and
consuming a Box tree by value and rebuilding it.

Words used below: a **binary search tree** (BST) keeps, at every node, all keys of the left subtree
below the node's key and all keys of the right subtree above it; `bst()` says exactly that. The
**view** of a tree is the `Map` it stands for: `as_map()`. A **trigger** is the term written in
`#[trigger]` on a `forall`: the verifier uses the `forall` only at values where it sees that term.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H036` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call (W1), trigger assert (R4) or map equality (R5) that supplies the missing fact |
| assertion failed (on an `assert(x =~= y)`) | the two maps differ at some key, as far as the verifier knows | an earlier assert that makes a bound fire at that key (R4), or a smaller equality first (R5) |
| precondition not satisfied, `failed precondition` in `pervasive.rs` (at `unreached()`) | the arm with `unreached()` is not ruled out | a `requires` (or a test) that excludes that variant (R1) |
| precondition not satisfied (at a recursive call) | the subtree's `requires` (its `bst()`, or that it holds k) is not known | the trigger assert about the other subtree (R4, W2) |
| could not prove termination | a recursive call is not on a smaller value | recurse on a field (`*left`, `*next`), not on `self` (R2) |
| recursive function must have a decreases clause | the `decreases self` line is missing (not a verification error: nothing else is checked) | add `decreases self,` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `m.dom().contains(k)` as `m.dom().to_iset().contains(k)`, `m[k]` as
`m.index(k)`, `r->0` as `r.0`, and a parameter `t` as `old(t)`.

---

## Part 1 · `lookup`

Statement: for a tree with `bst()`, return `Some(v)` exactly when `k` is in the view, with `v` the
view's value at `k`. The milestones `lemma_go_left` and `lemma_go_right` say that below a node's key
the view at `k` is the left subtree's, and above it the right subtree's.

### Variants in specs, and the impossible arm

**R1 · `c is Link`, `c->key`, `unreached()`** change the **goal**. In spec code `c is Link` tests
the variant and `c->key` reads that variant's field (the milestones use `t is Node`, `t->left`).
`unreached()` stands for a value of any type, and its call adds the goal "this point cannot be
reached" (its `requires` is `false`): the `match` arm it sits in must be ruled out by what is known.
Placeholders: `c: &Chain` (the guide's linked list of pairs), `requires c is Link`.

| Experiment | Verifier |
|---|---|
| off R1 `c is Link,` | ✗ precondition `Chain::End => unreached(),` · ✗ postcondition `r == c->key,` |

Without the `requires`, `c` may be `End`: the `unreached()` arm is reachable, and `c->key` has no
meaning there.

### Recursion on a subtree

**R2 · `decreases c` (or `decreases self`) on a Box enum** changes the **goal list**: every recursive
call must be on a structurally smaller value, and a field such as `*next` or `*left` (the value
inside the Box) is. The call then puts its `ensures` for that field, the induction hypothesis, into
the **context**. A recursive exec fn (`left.lookup(k)`) works the same way. Placeholders:
`c: Chain`, a bound `b: u64`, the guide's `all_below(b)` (every key is below `b`).

| Experiment | Verifier |
|---|---|
| probe `r2_below(c, b);` | ✗ termination `r2_below(c, b);` |
| off R2 `r2_below(*next, b);` | ✗ postcondition `!c.to_map().dom().contains(b),` |

`c.to_map()` unfolds one step by itself, to the rest's map with the front pair inserted; that `b`
is not in the rest's map is the hypothesis, which only the call supplies.

### The union: the right map wins

**R3 · `a.union_prefer_right(b)`** changes the **goal**: its keys are those of `a` and `b`, and at
a key in both the value is `b`'s. So `a`'s value at `k` survives only if `b` lacks `k`; that fact
must be in the context. In the exercise `as_map()` of a node is
`left.as_map().union_prefer_right(right.as_map())` plus the node's own pair, so going **left**
needs "right lacks k", while going right needs nothing about the union's value. Placeholders:
`a b: Map<u64, u64>`, `k` in `a`.

| Experiment | Verifier |
|---|---|
| off R3 `!b.dom().contains(k),` | ✗ postcondition `a.union_prefer_right(b)[k] == a[k],` · ✘ `old(a).union_prefer_right(old(b)).index(old(k)) == old(a).index(old(k))` |
| probe `assert(b.dom().contains(k) ==> a.union_prefer_right(b)[k] == b[k]);` | ✓ known |

### Triggers

**R4 · a `forall|j| #[trigger] T(j) ==> P(j)` in the context** is used only at a `j` where the
verifier already sees the term `T(j)`. The guide's `sorted()`, like the exercise's `bst()`, holds
such bounds with the trigger `right.view_map().dom().contains(j)`. Nothing in the lemma below
mentions that term at `k`, so the bound is never applied to `k`, and R3's "right lacks k" stays
unknown. An `assert` that mentions the term makes it fire: it changes the **context**.
Placeholders: `t: Rope` (the guide's tree whose pairs sit in its tips) with `sorted()`,
`t is Join`, `k < t->split`.

| Experiment | Verifier |
|---|---|
| probe `assert(t.view_map()[k] == t->left.view_map()[k]);` | ✗ unknown |
| off R4 `assert(!t->right.view_map().dom().contains(k));` | ✗ postcondition `t.view_map().dom().contains(k) == t->left.view_map().dom().contains(k),` · ✗ postcondition `t.view_map().dom().contains(k) ==> t.view_map()[k] == t->left.view_map()[k],` · ✘ `old(t).left.view_map().dom().to_iset().contains(old(k))` |

The probe asks for the left value before the assert: unknown. After the assert (the step), both
`ensures` follow. The milestones `lemma_go_left` / `lemma_go_right` are this entry on the exercise's
tree, each one assert about the other subtree.

### Worked combination

**W1 · R2 + R4:** look `k` up in a sorted Rope: recurse into the side that can hold `k`, with a
proof block before the call that makes the bound on the other side fire at `k`. Going left that is
a call of `r4_left(*self, k)` (`self` is a reference, so `*self` is the Rope).

| Experiment | Verifier |
|---|---|
| off W1 `proof { r4_left(*self, k); }` | ✗ postcondition `out is Some <==> self.view_map().dom().contains(k),` · ✗ postcondition `out is Some ==> out->0 == self.view_map()[k],` · ✘ `out.0 == old(self).view_map().index(old(k))` |

Going right the guide writes `proof { assert(!left.view_map().dom().contains(k)); }` without a step
marker: there the right map wins anyway (R3), and whether the verifier needs the assert changed
with unrelated edits to the file while it was written. The exercise's `lookup` is W1 with the two
milestones in place of `r4_left` and the assert, plus the case `k == *key`.

## Part 2 · `insert`

Statement: consume the tree and return one with `bst()` whose view is the old view with `k` mapped
to `v`.

### Map equality

**R5 · `assert(m1 =~= m2);`** changes the **context**: the verifier compares the two maps key by key
(same keys, same value at each: extensionality), and afterwards `m1 == m2` is known, so every fact
about `m2` holds for `m1`. Without it, `m.remove(k)` and `m` are two different terms even when they
agree at every key. An `==` between maps written in an `assert` or an `ensures` is proved the same
way, key by key, so `ensures r.as_map() == self.as_map().insert(k, v)` needs no `=~=` of its own;
an explicit `assert(r.as_map() =~= …)` shows where a missing fact bites. Placeholders:
`m: Map<u64, u64>` without `k`, any property `p` of maps (a `spec_fn(Map<u64, u64>) -> bool`).

| Experiment | Verifier |
|---|---|
| probe `assert(m.remove(k).dom().contains(k) == m.dom().contains(k));` | ✓ known |
| off R5 `assert(m.remove(k) =~= m);` | ✗ postcondition `p(m.remove(k)),` |
| probe `assert(m.remove(k) == m);` | ✓ known |

The first probe shows that the maps agree at `k`; that alone does not make them equal. The second
probe is the same equality written with `==`, which an `assert` also proves key by key.

### Consuming and rebuilding a Box tree

`fn insert(self, …)` takes the tree **by value**. `match self { Tree::Node { left, key, val, right }
=> … }` then moves the fields out: `left` and `right` are `Box<Tree>`. `(*left).insert(k, v)` takes
the tree out of the Box and passes it on; `Box::new(nl)` puts the new subtree back in a Box for
`Tree::Node { left: Box::new(nl), key, val, right }`. In `lookup`, which takes `&self`, the fields
are references instead: `*key`, and `left.lookup(k)` calls through the reference.

### Worked combination

**W2 · R3 + R4:** change the value at a key a sorted Rope already holds. The Rope is consumed and
rebuilt as above; before recursing, an assert says that the other side lacks `k` (R4). That gives
the recursive call's `requires` (the side holds `k`) and, going left, the new view through R3.

| Experiment | Verifier |
|---|---|
| off W2 `assert(!right.view_map().dom().contains(k));` | ✗ precondition `let nl = (*left).set(k, v);` · ✗ postcondition `r.view_map() == self.view_map().insert(k, v),` · ✘ `left.view_map().dom().to_iset().contains(k)` |
| off W2 `assert(!left.view_map().dom().contains(k));` | ✗ precondition `let nr = (*right).set(k, v);` · ✘ `right.view_map().dom().to_iset().contains(k)` |

Without the right-hand assert only the precondition fails: going right the new view comes out
anyway (R3). The exercise's `insert` has no such precondition (k need not be present), so there the
only needed assert is the one going left; its new view is the old view with `k` inserted only if
right lacks `k`.

## Part 3 · `delete`

Statement: consume the tree and return one with `bst()` whose view is the old view without `k`.

No new entries. The milestone `remove_min` takes the smallest pair out of a non-empty tree; its
`Leaf` arm is impossible under `self is Node`, which is R1's `unreached()`. When the left subtree is
a `Leaf` the root is the minimum, and the view facts need `left.as_map() =~= Map::empty()` first
(R5); when it recurses into the left subtree, the right one must lack the minimum it passes up
(R4). `delete` recurses into one side and rebuilds (R2, W2) and ends each branch with a map
equality (R5). Unlike `insert`, it needs the assert that the **other** side lacks `k` (R4) in
**both** directions, as W2 does: the new view must lose `k` from its domain, and the untouched side
would keep `k` if it held it. For the root key it either returns `*left` (when `right` is a `Leaf`,
after asserting that right's map is empty and then `left.as_map() =~= self.as_map().remove(k)`) or
puts the minimum `mk` of the right subtree, from `remove_min`, at the root, after asserting that
the left subtree lacks `mk`.

## Traps

- **The bounds in `bst()` fire only on a matching term.** Verus uses the `forall` facts of `bst()`
  only when it sees a term such as `right.as_map().dom().contains(k)` (R4). Going left, write
  `assert(!right.as_map().dom().contains(k));` so that the bound on `right` is applied to `k`.
- **The right map wins `union_prefer_right`** (R3). Going left, the old view at `k` is the left
  subtree's only if the right lacks `k`; going right, nothing about the left is needed for the
  value. That covers `insert` only: `delete` must also make the domain lose `k`, so going right it
  needs `assert(!left.as_map().dom().contains(k));` too.
- **`lookup` takes `&self`, `insert` and `delete` take `self`.** By reference the fields are
  references (`*key`); by value they are moved out (`(*left).insert(k, v)`, then `Box::new(nl)`).
  Use the moved-out fields, not `self`, after the `match`.
- **A fact asserted in one branch can cover another branch.** Verus checks a whole function in one
  query, and a `bst()` bound that fired in one branch is known in all of them. In `delete`, the
  `k > key` branch's `assert(!left.as_map().dom().contains(k));` can be commented out alone without
  an error; commented out together with the root branch's assert about left's map and its assert
  that left lacks `mk`, the `=~=` asserts of both the root branch and the `k > key` branch fail. So
  a branch that verifies may still be missing its own fact: give each branch its own assert.
- **`unreached()` needs a reason.** It verifies only where the arm is ruled out, here by
  `requires self is Node` (R1).
- **`==` between maps is proved key by key in `assert` and `ensures`** (R5), but an intermediate
  equality (an empty subtree's map is `Map::empty()`) still has to be asserted for later steps to
  use it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| test a variant / read its field in spec code | `t is Node`, `t->key` | R1 |
| a `match` arm that cannot happen | `Tree::Leaf => unreached(),` with `requires self is Node` | R1 |
| recurse into a subtree | `decreases self,` and a call on `*left` / `left` | R2 |
| which value a union keeps | `a.union_prefer_right(b)[k] == b[k]` if `b` has `k`, else `a[k]` | R3 |
| apply a `bst()` bound to `k` | `assert(!right.as_map().dom().contains(k));` | R4 |
| two maps are equal | `assert(m1 =~= m2);` (key by key) | R5 |
| a lemma's fact before a recursive call | `proof { lemma_go_left(*self, k); }` | W1 |
| consume a tree and rebuild it | `match self { Tree::Node { left, key, val, right } => { let nl = (*left).f(…); Tree::Node { left: Box::new(nl), key, val, right } } … }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

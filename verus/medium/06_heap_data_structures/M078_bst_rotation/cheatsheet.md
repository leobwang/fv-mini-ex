# M078 · BST rotation preserves order: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn`, `spec fn`, `requires`/`ensures`, `assert`, `Seq` and
`Set`, recursive spec fns with `decreases`; Rust enums, `Box` and `match`; `#[trigger]` on a
`forall` (E027). **New here:** taking a `Box` tree apart by value with nested `match` and
`unreached()`, `(*t->left) is Node` in a `requires`, unfolding a recursive spec fn one more level on
a subtree (as a fact and as a goal), firing a `forall` at one point, `assert forall … implies … by`
to carry a bound from a set to a subset, a case split over the parts of a union, and `==` between
regrouped concatenations.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M078` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r.bst()`, with ✘ `right.bst()` (or `left.bst()`) in the tree | the goal `r.bst()` unfolds one level; the subtree you built is still folded | assert the new subtree's `bst()` before returning (R2 on a goal) |
| postcondition not satisfied, on `r.inorder() == self.inorder()` | a subtree's `inorder()` is not unfolded, so the two sequences cannot be compared element by element | unfold `inorder()` on the old child and on the new subtree (R6) |
| assertion failed, on the `k > x` (or `k < y`) of an `assert forall … implies … by` | inside the block the bound is not known for this `k` | in the block: put `k` in the bigger set whose bound is known (R4), or split `k` by the part it comes from (R5) |
| assertion failed, on `assert(nr.bst())` | a fact about the old child's own parts is missing; with ✘ `k < key` in the tree, it is that `b`'s keys are below `y` | unfold the old child's `bst()` (R2); with ✘ `k < key`, show `b`'s keys are below `y` (R4) |
| precondition not satisfied, at `unreached()` | that arm is not ruled out by what is known | the `requires` that rules it out (R1) |
| expected type to be datatype | `self->left is Node`: the field is a `Box<Tree>`, not a `Tree` | write `(*self->left) is Node` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. After the first failed clause the tree may also mark later clauses (`r.keys() =~= old(self).keys() ✘`) that hold once the first is fixed |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M078` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M078`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `old(self)` for the tree as passed in, `a.add(b)` for `a + b` on
sequences, and `empty().push(x)` for `seq![x]`.

---

## Part 1 · `rotate_right`

Statement: a binary search tree of `u64` keys is a `Tree`: `Leaf` is empty, `Node { left, key, right
}` holds `key` with the subtrees `left` and `right`, each in a `Box`. `keys()` is the set of its
keys, `inorder()` the keys read from left to right (`left.inorder() + seq![key] +
right.inorder()`), and `bst()` says that at every node all keys of `left` are smaller than `key` and
all keys of `right` larger. Writing `(l k r)` for a `Node`, `rotate_right` takes `((a x b) y c)` by
value and returns `(a x (b y c))`. The result's root key is the old left child's key, its right
child's key is the old root's key, the subtrees `a`, `b` and `c` are carried over unchanged
(`*r->left == *self->left->left`, `*r->right->left == *self->left->right`,
`*r->right->right == *self->right`), and it is a `bst` with the same `inorder()` and `keys()`.

The guide's own tree, used as the placeholder in every entry below: a shelf unit
`enum Shelf { Bare, Rack { low: Box<Shelf>, label: u32, high: Box<Shelf> } }`, with `labels(s)`
(the set of its labels), `row(s)` (the labels from the lowest rack to the highest) and `tidy(s)`
(every rack's lower labels are smaller and its upper labels larger). `Shelf` plays the exercise's
`Tree`, `low`/`label`/`high` its `left`/`key`/`right`, `labels` its `keys`, `row` its `inorder`, and
`tidy` its `bst`.

### Taking the tree apart

**R1 · `match s { Shelf::Rack { low, label, high } => match *low { … } }`, and `unreached()`**
change the **context** and the **goal**. On a value taken by value, `match` moves the fields out:
`low` is a `Box<Shelf>`, and `*low` moves the sub-unit out of the `Box` so a second `match` can take
it apart. In each arm the verifier knows `s` is that `Rack` and `*low` the inner one, so
`s->low->label` is the bound `m`. Spec code may still mention `s` after it was moved: there `s` is the
value passed in. `unreached()` adds the goal `false`, so it verifies only in an arm that the
`requires` rule out. In a `requires`, `(*s->low) is Rack` needs the `*` and the parentheses.
Placeholders: `s: Shelf` with `s is Rack` and `(*s->low) is Rack`.

| Experiment | Verifier |
|---|---|
| off R1 `(*s->low) is Rack,` | ✗ precondition `Shelf::Bare => unreached(),` · ✗ postcondition `n == s->low->label,` |
| probe `assert(s->low->label == m);` | ✓ known |

Without the `requires` the inner `Bare` arm can be reached: `unreached()` fails there, and the value
it stands for is not the label the `ensures` asks for.

### One more level of a recursive predicate

**R2 · `assert(tidy(*s->low));`** changes the **context**. A recursive spec fn is unfolded one level
where a line mentions it. `tidy(s)` in the `requires` gives `tidy(*s->low)` and the two `forall`s
about `s`'s sub-units, but `tidy(*s->low)` itself stays folded, so nothing about the sub-unit's own
parts is known. Mentioning it in an assert unfolds it one more level. The same holds for a **goal**:
`tidy(r)` of a rack you build unfolds one level, and if one of its parts is another rack you built,
assert `tidy` of that inner rack first (W1). Placeholders: `s: Shelf` with `tidy(s)`, `s is Rack`,
`(*s->low) is Rack`.

| Experiment | Verifier |
|---|---|
| probe `assert(tidy(*s->low->high));` | ✗ unknown |
| off R2 `assert(tidy(*s->low));` | ✗ postcondition `tidy(*s->low->high),` · ✘ `tidy(high)` |

### A bound at one point

**R3 · `assert(labels(*s->low).contains(s->low->label));`** changes the **context**. `tidy(s)` holds
the `forall|k| #[trigger] labels(*low).contains(k) ==> k < label`, which is used only at terms that
match its trigger. The lower rack's own label is in that set, but no line says so. The assert does
(the verifier proves it by unfolding `labels` once), the `forall` fires at that label, and
`s->low->label < s->label` follows. Placeholders: the same `s`.

| Experiment | Verifier |
|---|---|
| probe `assert(s->low->label < s->label);` | ✗ unknown |
| off R3 `assert(labels(*s->low).contains(s->low->label));` | ✗ postcondition `s->low->label < s->label,` |

### From a set to a subset

**R4 · `assert forall|k: u32| #[trigger] P(k) implies Q(k) by { … }`** changes the **context**: it
proves `Q(k)` for an arbitrary `k` with `P(k)`, and afterwards `forall|k| P(k) ==> Q(k)` is known.
Here `P(k)` is membership in a smaller set (a grandchild's labels) and the bound `Q(k)` is known only
for a bigger set (the sub-unit's labels). Inside the block, one assert that `k` is also in the bigger
set fires the bound there. Placeholders: the same `s`, its grandchild `*s->low->low`.

| Experiment | Verifier |
|---|---|
| probe `assert(k < s->label);` | ✗ unknown |
| off R4 `assert(labels(*s->low).contains(k));` | ✗ assertion `assert forall\|k: u32\| #[trigger] labels(*s->low->low).contains(k) implies k < s->label by {` |

### A case split over the parts

**R5 · `assert(labels(p).contains(k) || labels(q).contains(k) || k == n);`** inside an
`assert forall … by { }` changes the **context**. For a rack `t = (p n q)` you just built,
`labels(t).contains(k)` means `k` is in `labels(p)`, in `labels(q)`, or is `n`, and each case has
its own bound. The verifier does not split the membership into these cases by itself. The
three-way `||` names each part's membership, so the `forall` on every part fires.
Placeholders: `p q: Shelf`, `n m: u32` with `m < n`, `p`'s labels above `m`, `q`'s labels above `n`.

| Experiment | Verifier |
|---|---|
| probe `assert(labels(q).contains(k) ==> k > m);` | ✓ known |
| off R5 `assert(labels(p).contains(k) \|\| labels(q).contains(k) \|\| k == n);` | ✗ assertion `assert forall\|k: u32\| #[trigger] labels(t).contains(k) implies k > m by {` |

The probe shows that each part's bound is available: what is missing without the step is that `k`
lies in one of the parts.

### Regrouped concatenations

**R6 · `assert(row(*s->high) == row(*s->high->low) + seq![s->high->label] + row(*s->high->high));`**
changes the **context**: like R2, it unfolds `row` one more level, here on the upper sub-unit. After
that, an `==` between two concatenations written in an `assert` or `ensures` is proved element by
element, so the grouping of the `+` does not matter and no associativity lemma is needed.
Placeholders: `s: Shelf` with `s is Rack` and `(*s->high) is Rack`.

| Experiment | Verifier |
|---|---|
| probe `assert(row(s) == row(*s->low) + seq![s->label] + row(*s->high));` | ✓ known |
| off R6 `assert(row(*s->high) == row(*s->high->low) + seq![s->high->label] + row(*s->high->high));` | ✗ postcondition `row(s) == row(*s->low) + seq![s->label] + row(*s->high->low) + seq![s->high->label]` |

The probe is the one level that is unfolded by itself.

### Worked combination

**W1 · R5 + R2 (on a goal) + R6:** join three tidy units `p < n1 < q < n2 < u` (all of `p`'s labels
below `n1`, `q`'s between `n1` and `n2`, `u`'s above `n2`) into one two-level unit: the rack
`t = (p n1 q)` below the label `n2`. `t`'s labels are all below `n2` only by a case split (R5): `p`'s
through `n1`, `q`'s directly. Then `tidy(t)` is asserted before the goal `tidy(r)` needs it (R2 on a
goal), and `row(t)` is unfolded for the row postcondition (R6).

| Experiment | Verifier |
|---|---|
| off W1 `assert(labels(p).contains(k) \|\| labels(q).contains(k) \|\| k == n1);` | ✗ assertion `assert forall\|k: u32\| #[trigger] labels(t).contains(k) implies k < n2 by {` |
| off W1 `assert(tidy(t));` | ✗ postcondition `tidy(r),` · ✘ `tidy(r)` · ✘ `tidy(low)` |
| off W1 `assert(row(t) == row(p) + seq![n1] + row(q));` | ✗ postcondition `row(r) == row(p) + seq![n1] + row(q) + seq![n2] + row(u),` |

W1 builds a tree from parts it is given. The exercise first takes the old tree apart (R1), and the
facts about the parts come from the old tree's `bst()` one level down (R2, R3, R4).

## Part 2 · `rotate_left`

Statement: the mirror of `rotate_right`. It takes `(a x (b y c))` by value and returns
`((a x b) y c)`: the old right child's key becomes the root, the old root's key its left child's key,
`a`, `b` and `c` are carried over unchanged, and the result is a `bst` with the same `inorder()` and
`keys()`.

The same entries R1–R6, with `left` and `right` exchanged and every bound turned around: match
`*right`; the old right child is `*self->right`; `b`'s keys must be shown above `x` (R4) and the new
left child's keys below `y` (R5); assert the new left child's `bst()` (R2) and unfold `inorder()` on
the old right child and on the new left child (R6).

## Traps

- **`self->left is Node` is a type error** ("expected type to be datatype"): the field is a
  `Box<Tree>`. The `requires` writes `(*self->left) is Node`.
- **The old left child's `bst()` is folded** (R2). `self.bst()` in `requires` unfolds one level only:
  it says the old left child is a bst, not what that means for `a` and `b`.
- **`r.bst()` unfolds one level only** (R2 on a goal). The new subtree's `bst()` must be asserted
  before the return, or the postcondition fails with ✘ `right.bst()`.
- **A key's bound fires only at a membership term** (R3, R4). `x < y` needs a line saying that `x`
  is a key of the old left child; `b`'s keys below `y` need each `k` placed in the old left child's
  keys.
- **Membership of a union is not split by itself** (R5). Inside the `assert forall` for the new
  subtree, name the three cases in one `||` assert.
- **Spec code can mention a moved value.** After `match self` and `match *left`, `*self->left` in an
  assert is still the old left child; no ghost copy is needed (`let ghost l0 = *left;` before the
  inner `match` also works).
- **No associativity lemma for `inorder()`** (R6). Once the two inner levels are unfolded, the `==`
  in the `ensures` compares element by element.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

`tidy`, `labels`, `row` are the guide's `bst`, `keys`, `inorder`; `s` a unit, `t` one you build.

| Need | Write | Entry |
|---|---|---|
| take a value apart two levels deep | `match s { Shelf::Rack { low, label, high } => match *low { Shelf::Rack { low: a, label: m, high: b } => …, Shelf::Bare => unreached() }, Shelf::Bare => unreached() }` | R1 |
| require the child's variant | `(*s->low) is Rack` | R1 |
| the facts inside a subtree's predicate | `assert(tidy(*s->low));` | R2 |
| prove the predicate of a tree you built | `assert(tidy(t));` before the return | R2, W1 |
| a bound at one key | `assert(labels(*s->low).contains(x));` | R3 |
| a bound for every key of a sub-part | `assert forall\|k: u32\| #[trigger] labels(part).contains(k) implies … by { assert(labels(whole).contains(k)); }` | R4 |
| a bound for every key of a built node | `assert forall\|k: u32\| #[trigger] labels(t).contains(k) implies … by { assert(labels(p).contains(k) \|\| labels(q).contains(k) \|\| k == n); }` | R5 |
| unfold a sequence view one more level | `assert(row(*s->high) == row(*s->high->low) + seq![s->high->label] + row(*s->high->high));` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

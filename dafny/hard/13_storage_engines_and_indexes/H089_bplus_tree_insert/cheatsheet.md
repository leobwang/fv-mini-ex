# H089 · B+-tree insert with splits (fan-out 3): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and lemmas with `requires`/`ensures`, datatypes, maps (`m[k]`,
`k in m`, `m[k := v]`, `a + b`), and M154's entries: a `match` function on a recursive datatype, a
lemma call on a child at the child's own range, `{:induction false}` against automatic induction,
and the KeysInRange lemma that rules a key out of a child. E114's leaf split (copy-up) and the
B-tree split (push-up). **New here:** a result datatype for "fits or splits" and a `match` on a
function's result, a result predicate that carries the height, map updates moved into one part
of a union, and regrouping a union with a lemma called at chosen maps.

**The B+-tree insert.** Inserting goes down one path, as M154's Search does (`k < s1` to the
first child, a key equal to a separator to the right), and the leaf takes the pair. If the leaf now has 3 pairs it is full, so it splits into two leaves, and the parent gets a
separator for the new right leaf. In a B+-tree that separator is the right leaf's first key and it
stays in the leaf as well (**copy-up**): every pair still lives in a leaf. A parent that already
had 3 children now has 4 and splits too, into two Int2 nodes; its middle separator moves up to the
grandparent and is in neither half (**push-up**: inner separators only steer, so nothing is lost).
Splits travel up the path, and when the root splits a new root goes on top. That is the only
place the tree grows taller, so every leaf stays at the same depth (`Balanced`). Database B+-trees
(PostgreSQL's nbtree, SQLite's table b-trees, InnoDB's clustered indexes) grow this way. The
exercise has one inductive step per level: Ins reports `Fit(m)` (the subtree still fits in one
node) or `Split(l, sep, r)` (two nodes of the old height and the separator between them), and the
parent absorbs it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H089` checks that. Entries come in the order
the exercise uses them, not by number: R3 in Part 1, then R4, R1 and R2 in Part 2, then W1.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `case`, an `if` branch) the known facts do not give that `ensures` | the lemma call that path is missing (KeysInRange, an update or regrouping lemma, the induction hypothesis) |
| Related location: this proposition could not be proved | points into a predicate's body (`InRange`, `Balanced`, your `GrowOk`) at the conjunct that fails | supply that conjunct, or add it to `GrowOk` if a parent needs it |
| a precondition for this call could not be proved (+ `requires k !in b`) | a left update lemma is called where `k` is not known to be out of the right part | KeysInRange on the children to the right, at their ranges |
| member Int3 does not exist in type Grow | a `match` without parentheses ends one `case` and took the outer match's next `case` as its own | parentheses around the inner `match` |
| missing case in match expression | a constructor has no `case` | add it |
| a call to a ghost function is allowed only in specification contexts | code (Ins, Insert) calls `Interp`, `InRange`, `Height` … | compare keys and separators instead |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Insert`

Statement: `Insert(t, k, v)` returns the tree with `(k, v)` added, or `k`'s value replaced. It has
no `ensures`; Part 2's `InsertCorrect` checks it. The work is the milestone `Ins(n, k, v): Grow`,
which inserts into a subtree and returns `Fit(m)` or `Split(l, sep, r)`. A leaf with a third key
splits by copy-up; an Int2 absorbs a child's split as an Int3; an Int3 with a split child splits by
push-up; Insert puts a new Int2 root above a split root. `Grow` and `GInterp(g)` (the map a result
stands for) are given outside the spec, so you may change them.

### Matching on a result

**R3 · `match F(x) { case A(..) => … case B(f, m, b) => … }`** changes the **goal list**: one goal
per constructor of the result. In the `B` case the verifier knows `F(x) == B(f, m, b)`, so functions
that `match` on that result unfold, and the fields are names you can pass to a lemma. Before the
`match` it does not know which constructor `F(x)` is. In code (Ins) the same `match` builds the
parent from the child's result; as an expression it needs parentheses when more `case`s of an outer
`match` follow it. In InsMap it names a split's halves `l` and `r` for R2's call. Placeholders: the
guide's `Shelve(t, k, n): Placed`, which `Stays(s)` or `Overflows(front, mark, back)`; `Into(p, cut,
u)`, the result for a bay whose lower side was shelved into.

| Experiment | Verifier |
|---|---|
| probe `assert Shelve(t, k, n).Overflows?;` | ✗ unknown |
| probe `assert Shelve(t, k, n) == Overflows(f, m, b);` | ✓ known |
| off R3 `R2_regroup(Holdings(f), Holdings(b), Holdings(u));` | ✗ postcondition `ensures Held(Into(Shelve(t, k, n), cut, u)) == (Holdings(t) + Holdings(u))[k := n]` |

Only the `Overflows` case needs the step: there the result is grouped differently from the map it
is compared with (R2). The `Stays` case needs none.

---

## Part 2 · `InsertCorrect`

Statement: on a `Valid` tree and a key in `[0, KeyMax)`, `Insert` gives a `Valid` tree, its map is
the old one updated at `k`, and it is at most one level taller. Two milestones split the work: the
shape (`GrowOk`, with `InsShape`) and the map (`InsMap`). Each is an induction over `n` with no
attribute, so automatic induction supplies the hypothesis at the children. `InsertCorrect` then
calls both at the root's range `[0, KeyMax)`.

### What a good result is

**R4 · a result predicate with a height parameter** changes the **context** of everything built
from a result. `PlacedOk(p, h)` in the guide (your `GrowOk(g, lo, hi, h)`) says each piece of the
result is level (balanced) and has depth `h`, the old subtree's height. A parent that puts two
pieces side by side needs **both** depths to be `h`: leave one out and the parent is not known to
be level. With every fact a parent needs, the shape lemma `InsShape` verifies with an empty body by
automatic induction. A split makes the tree taller only where a new node goes on top: at the root.
Placeholders: `p: Placed`, `h: nat`, `Whole(p)` (an overflow joined under one new bay).

| Experiment | Verifier |
|---|---|
| off R4 `&& Depth(b) == h` | ✗ postcondition `ensures Level(Whole(p)) && Depth(Whole(p)) <= h + 1` |
| probe `assert Depth(Whole(p)) == h + 1;` | ✗ unknown |

The probe fails because a `Stays` result keeps depth `h`: the bound is `<= h + 1`, as in the
exercise's height ensures.

### Moving an update into one part of a union

**R1 · `(a + b)[k := v]`** changes the **goal**: the update can be moved onto one part. Onto the
right part it is always `a + b[k := v]`, because the right map wins anyway. Onto the left part it
is `a[k := v] + b` only when `k !in b`; otherwise `b`'s old value at `k` still wins. Both are lemmas
with empty bodies. In the exercise `Interp(Int3(..))` is `(I1 + I2) + I3`: moving the update onto
`I1` or `I2` crosses `+ I3` from the left, so it needs `k` out of `I3` (and, for `I1`, out of `I2`),
which KeysInRange gives from the separators. Placeholders: `a b: map<int, int>`, `k v: int`.

| Experiment | Verifier |
|---|---|
| off R1 `requires k !in b` | ✗ postcondition `ensures (a + b)[k := v] == a[k := v] + b` |
| probe `assert (a + b)[k := v] == a + b[k := v];` | ✓ known |

### Regrouping a union

**R2 · a regrouping lemma called at chosen maps** changes the **context**: its equation, at exactly
those maps. After a split, a result is grouped differently from the map it is compared with: the
parent holds `(a + l) + r`, the goal mentions `a + b` updated, and the induction hypothesis says
`l + r` is `b` updated. The verifier does not regroup by itself. It proves the regrouped equation
when asked (the probe), and `R2_regroup(a, l, r)`, a lemma with an empty body, puts it in the
context. In InsMap the call goes in a `Split` case, on the halves R3 named: once when the split
child is an Int2's right child or an Int3's first child, twice for an Int3's middle child. The
other `Split` cases are already grouped as the goal is. Placeholders: `a b l r:
map<int, int>` with `l + r == b[k := v]`.

| Experiment | Verifier |
|---|---|
| probe `assert (a + l) + r == a + (l + r);` | ✓ known |
| off R2 `R2_regroup(a, l, r);` | ✗ postcondition `ensures (a + l) + r == (a + b)[k := v]` |

### Worked combination

**W1 · R1 + R2 + R3:** `Shelve(t, k, n)` updates the holdings at `k`, on a binary shelf index whose
overflows travel up (the exercise's InsMap with two children instead of 2 or 3). The guide lemma
has `{:induction false}` so every step shows: the induction hypothesis is a call on the side
shelved into, at that side's range. A bay shelved on its lower side needs `k` out of the upper side
(CallsWithin, M154's KeysInRange), because the update crosses `+ Holdings(u)` from the left (R1). A
bay shelved on its upper side needs no such fact. On both sides an overflow is regrouped (R3 names
the pieces, R2 regroups them).

| Experiment | Verifier |
|---|---|
| off W1 `W1_shelve(l, k, n, lo, cut);` | ✗ postcondition `ensures Held(Shelve(t, k, n)) == Holdings(t)[k := n]` |
| off W1 `CallsWithin(u, cut, hi);` | ✗ postcondition `ensures Held(Shelve(t, k, n)) == Holdings(t)[k := n]` |
| off W1 `R2_regroup(Holdings(f), Holdings(b), Holdings(u));` | ✗ postcondition `ensures Held(Shelve(t, k, n)) == Holdings(t)[k := n]` |
| off W1 `W1_shelve(u, k, n, cut, hi);` | ✗ postcondition `ensures Held(Shelve(t, k, n)) == Holdings(t)[k := n]` |
| off W1 `R2_regroup(Holdings(l), Holdings(f), Holdings(b));` | ✗ postcondition `ensures Held(Shelve(t, k, n)) == Holdings(t)[k := n]` |

The exercise's InsMap has no attribute, so the two induction calls are not needed there. It adds
an explicit R1 call per branch (the left update lemma after KeysInRange, or the right one): without
those calls InsMap still verifies, at about 8 times the cost; without them **and** the regrouping
calls (KeysInRange kept) it fails at the first `Split` case, and with the KeysInRange calls deleted
too the error is reported at Int2's `if k < s1 {`.

## Traps

- **A `match` inside a `case` needs parentheses** when more `case`s of the outer `match` follow.
  Without them it takes the next outer `case` as its own: "member Int3 does not exist in type
  Grow", reported at `case Int3(…)`. The last branch of the last `case` happens to parse, so the
  error shows up only in some branches.
- **Copy-up at a leaf, push-up above it.** A leaf split whose separator leaves the right leaf
  drops that pair: InsMap fails at `case Leaf2(_, _, _, _) =>` with "a postcondition could not be
  proved on this return path". At an Int3 the middle separator goes up and is in neither half:
  separators only steer, so nothing is lost.
- **A key equal to a separator goes right.** Testing `k <= s1` sends it into a child whose range
  ends at `s1`: InsShape fails ("Related location: … `InRange(c1, lo, s1)`") and so does InsMap.
- **The left update needs the key out of the right part (R1).** Forgetting KeysInRange gives "a
  precondition for this call could not be proved" at each left update call, related location
  `requires k !in b`. The right update needs nothing.
- **GrowOk must carry both heights of a split** (R4). Without `Height(r) == h`, InsShape fails four
  times (related locations: the height equalities of `Balanced`) and InsertCorrect fails on the
  `Valid` ensures.
- **InsShape proves the height bound too.** Without the InsShape call, InsertCorrect reports 5
  errors at `case Root(n) =>`, the first ones on the `Valid` ensures. Five is Dafny's default
  error limit: `--error-limit 0` shows 19, and the last is on the `TreeHeight` ensures.
- **Count errors on the finished line.** The short `./check` output shows the end of a long
  report in full and one line for each earlier place that has an error, so it can list fewer
  `Error:` lines than "finished with … N errors" counts. `./check -v` lists them all.
- **A split root replaced by one half** (`Root(l)`) fails twice in InsertCorrect, at
  `case Root(n) =>`: on the `Valid` ensures and on the `TInterp` ensures.
- **One lemma for shape and map together is fragile.** With every update and regrouping call it
  verifies, at 1.5 times the cost of the two milestones. Without the update calls it gives
  "Verification out of resource", where the separate InsMap still verifies. Keep them apart.
- **Automatic induction.** InsShape and InsMap have no attribute, so the hypothesis at a child
  comes by itself. If you add `{:induction false}` (or a branch fails anyway), call the lemma on the
  child yourself, at the child's range (W1).
- **Ins and Insert are code.** `if k in Interp(n)` there is rejected before verification: "a call
  to a ghost function is allowed only in specification contexts". Compare keys and separators.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing lemma call, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "fits or splits" as a result | `datatype Grow = Fit(n: Node) \| Split(l: Node, sep: int, r: Node)` | R3 |
| build a parent from a child's result | `(match Ins(c1, k, v) case Fit(m) => … case Split(l, s, r) => …)`, in parentheses | R3 |
| name a result's pieces in a proof | `match Ins(c, k, v) case Fit(_) => case Split(l, _, r) => …` | R3 |
| a good result, carrying the height | `GrowOk(g, lo, hi, h)`: each piece in range, balanced, of height `h` | R4 |
| the shape lemma | `lemma InsShape(…) ensures GrowOk(Ins(n, k, v), lo, hi, Height(n)) {}` (automatic induction) | R4 |
| move an update onto the left part | `UpdLeft(a, b, k, v)`: `requires k !in b`, `(a + b)[k := v] == a[k := v] + b` | R1 |
| move an update onto the right part | `UpdRight(a, b, k, v)`: `(a + b)[k := v] == a + b[k := v]` | R1 |
| `k` out of a child to the right | `KeysInRange(c3, s2, hi);` (M154) | R1 |
| regroup after a split | `Assoc(a, b, c)`: `(a + b) + c == a + (b + c)`, called on the exact maps | R2 |
| the induction hypothesis by hand | `InsMap(c1, k, v, lo, s1);` at the child's range | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

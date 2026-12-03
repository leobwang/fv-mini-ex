# M037 · BST as a finite map: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions with `requires`/`ensures`,
lemmas, sets, `ghost function`, and a lemma call adding the lemma's `ensures` at its arguments.
**New here:** a map-valued abstraction (`map<int, int>`), map union `a + b` (the right map wins)
and update `m[k := v]`, map equality proved key by key, a lemma call inside a function body
(`L(x); e`), and a lemma that links two abstractions of one structure (a set of keys and a map).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M037` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that branch of the function, what the verifier knows does not imply the `ensures`; the error points at the expression returned there | the missing lemma call before that expression, usually the link lemma on a subtree |
| Related location: this proposition could not be proved | points into the body of a predicate used by the failing `ensures` (here a conjunct of `BST`) at the part that does not hold | supply the fact that conjunct needs |
| assertion might not hold | the asserted fact is not known at that point | the call or step that supplies it, placed before the assert |
| a call to a ghost function is allowed only in specification contexts | a function's returned expression (compiled code) calls `Model` or `Keys`; reported before verification (an `assert` or lemma call in the body may use them) | compute the answer from the tree; keep `Model` for specs, lemmas and asserts |

---

## Part 1 · `Lookup`

Statement: a `Tree` stores a value at each key, `Node(left, key, val, right)`. `Keys(t)` is the set
of its keys. `BST(t)` says that at every node the left subtree's keys are `< key` and the right
subtree's keys are `> key`. `Model(t)` reads the tree as a finite map from key to value:
`Model(Leaf)` is the empty map `map[]`, and a node's map is `(Model(l) + Model(r))[k := v]`, the
union of its subtrees' maps updated with its own key. `Option<int>` is `None` or `Some(value)`.
`Lookup(t, k)` must return `Some(Model(t)[k])` when `k` is a key of `Model(t)`, and `None`
otherwise. `Keys` and `Model` are ghost, so the body walks the tree.

### Maps

**R1 · map union `a + b` and update `m[k := v]`** change the **context**. `k in a + b` exactly when
`k` is a key of `a` or of `b`. On a key of both, `a + b` takes `b`'s value: the **right** map wins.
So reading `a`'s value through `a + b` needs `k !in b`. `m[k := v]` has every key of `m` plus `k`,
with value `v` at `k` and `m`'s value elsewhere. `m.Keys` is the set of keys of `m`. Placeholders:
`a b: map<int, int>`, `k: int` with `k in a`.

| Experiment | Verifier |
|---|---|
| off R1 `requires k !in b` | ✗ postcondition `ensures (a + b)[k] == a[k]` |
| probe `assert (map[1 := 10] + map[1 := 20])[1] == 20;` | ✓ known |
| probe `assert k in a + b;` | ✓ known |
| probe `assert (a + b).Keys == a.Keys + b.Keys;` | ✓ known |
| probe `assert a[k := 0].Keys == a.Keys + {k};` | ✓ known |

In the exercise, `Model(t)` is `Model(l) + Model(r)` with the node's key on top. When `k < x`, the
answer is `Model(l)`'s, read through the union, so `k` must not be a key of `Model(r)`.

### The link lemma

**R2 · a lemma call inside a function body, `L(x); e`,** changes the **context**: `L`'s `ensures`
at `x` is known while `e` and the function's own `ensures` are checked. The function's contract is
frozen, so this is where a fact it needs goes. The lemma in the guide, `TableKeys(a)`, links two
abstractions of one list: the keys of the map `Table(a)` are the set `Names(a)`. Without it the
verifier knows `Table(a).Keys` and `Names(a)` only as two unrelated sets, because relating them
needs an induction. `TableKeys` has an empty body: Dafny proves it by an induction of its own
(automatic induction). The probe is the same lemma with `{:induction false}`, which turns that
off. Placeholders: `datatype Assoc = Nil | Entry(name, score, rest)`, `Names(a): set<int>`,
`Table(a): map<int, int>`.

| Experiment | Verifier |
|---|---|
| probe `lemma {:induction false} R2_manual(a: Assoc) ensures Table(a).Keys == Names(a) { }` | ✗ postcondition `ensures Table(a).Keys == Names(a)` |
| off R2 `TableKeys(a);` | ✗ postcondition `ensures Table(R2_push(a, n, s)).Keys == Names(a) + {n}` |

In the exercise the link lemma is yours to write, `Model(t).Keys == Keys(t)`: `BST` speaks of
`Keys`, the `ensures` of `Model`, and this lemma is the bridge.

### Worked combination

**W1 · R1 + R2:** search two lists with disjoint names, seen as one map `Table(a) + Table(b)`. A
hit in `b` is the answer by itself (the right map wins). A hit in `a` is the answer only when `n`
is not a key of `Table(b)`: the names are disjoint (`Names(a) !! Names(b)`), and the link lemma
at `a` and at `b` moves that from `Names` to `Table`.

| Experiment | Verifier |
|---|---|
| probe `assert n in Table(a) ==> n !in Table(b);` | ✗ unknown |
| off W1 `TableKeys(a);` | ✗ postcondition `ensures W1_find_both(a, b, n) == if n in Table(a) + Table(b) then Hit((Table(a) + Table(b))[n]) else Miss` |
| off W1 `TableKeys(b);` | ✗ postcondition `ensures W1_find_both(a, b, n) == if n in Table(a) + Table(b) then Hit((Table(a) + Table(b))[n]) else Miss` |

The probe, placed before the two calls, is the gap: disjoint names say nothing about the maps
until the link lemma is called at both lists. `Lookup` is W1's shape at each node: `BST(t)` plays
the part of the disjointness, and the link lemma goes on `l` and on `r`.

## Part 2 · `Insert`

Statement: `Insert(t, k, v)` keeps `BST` and gives `Model(t)[k := v]`: the map with `k` mapped to
`v`, so an existing value for `k` is overwritten.

### Map equality

**R3 · an equation between two maps** is a **goal** the verifier proves key by key (same keys,
same value at each key) with no step of yours, whenever it is true. When it fails, look for the key
where the two sides differ. Updating the right map of a union is always the same as updating the
union (first probe). Updating the **left** map is the same only when the right map does not have
the key: otherwise the right map's value would win in `a[k := v] + b`. Two updates at different
keys commute, but only when the keys are known to differ (third probe: `k` may be `0`).
Placeholders: `a b: map<int, int>`, `k v: int`.

| Experiment | Verifier |
|---|---|
| off R3 `requires k !in b` | ✗ postcondition `ensures (a + b)[k := v] == a[k := v] + b` |
| probe `assert (a + b)[k := v] == a + b[k := v];` | ✓ known |
| probe `assert a[k := v][k := 0] == a[k := 0];` | ✓ known |
| probe `assert a[k := v][0 := 1] == a[0 := 1][k := v];` | ✗ unknown |

In the exercise, inserting into `l` gives the node map `(Model(l)[k := v] + Model(r))[x := w]`,
which is `Model(t)[k := v]` only when `k !in Model(r)` (and `k != x`, which the branch knows).
Inserting into `r` needs nothing about `Model(l)`.

### Worked combination

**W2 · R2 twice:** carry an invariant stated with `Names` across an operation whose `ensures` speaks
only about `Table`. `Set(a, n, s)` (give `n` the score `s`) ensures `Table(Set(a, n, s)) ==
Table(a)[n := s]`; the invariant `Below(a, b)` says every name in `a` is `< b`. The link lemma at
the new list `a'` and at the old list `a` turns the map equation into `Names(a') == Names(a) + {n}`.
Naming the new list with `var a' := …` lets the lemma call and the result share one term.

| Experiment | Verifier |
|---|---|
| off W2 `TableKeys(a');` | ✗ postcondition `ensures Below(W2_set_below(a, n, s, b), b)` |
| off W2 `TableKeys(a);` | ✗ postcondition `ensures Below(W2_set_below(a, n, s, b), b)` |

`Insert`'s recursive branches are W2's shape: the recursive call's `ensures` gives
`Model(l') == Model(l)[k := v]`, and `BST` at the rebuilt node needs the keys of `l'`, so the link
lemma goes on `l'` and on `l`.

## Traps

- **`Model` and `Keys` are ghost.** `Lookup`'s body `if k in Model(t) then Some(Model(t)[k]) else
  None` is rejected before verification ("a call to a ghost function is allowed only in
  specification contexts"). Walk the tree as a BST search does. An `assert k !in Model(r);` in
  the body is fine: only the returned expression must avoid ghost calls.
- **The right map wins, so the two sides differ.** Inserting into `l` needs the link lemma on `r`
  (or `r`'s value for `k` would win); inserting into `r` needs no call on `l`. Lookup needs both:
  for `k < x`, `k !in Model(r)` lets the answer be `l`'s; for `k > x`, a miss in `r` is a miss in
  the whole map only when `k !in Model(l)`.
- **One link-lemma call is not enough for `BST`.** The recursive call speaks of `Model(l')`, the
  old invariant of `Keys(l)`. Call the lemma on the new subtree and on the old one; without either,
  `ensures BST(Insert(t, k, v))` fails with the related location on the `forall` conjunct of `BST`.
- **The link lemma relies on automatic induction.** With an empty body it verifies because Dafny
  inducts by itself. Write `{:induction false}` on it and the empty body fails at its opening brace;
  then it needs `match t` and its own calls on `l` and `r`.
- **Facts go in the body, not in the contract.** The `ensures` are frozen, so the lemma calls go
  before the expression of each branch (`L(l); L(r); e`). Calling them once at the top of the
  `Node` case, or only in the branch that needs them, both verify.
- **Overwrite on `k == x`.** Returning `t` unchanged when the key is already there fails
  `ensures Model(Insert(t, k, v)) == Model(t)[k := v]`: the value must become `v`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing lemma call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a finite map from keys to values | `map<int, int>`; empty `map[]`; keys `m.Keys`; lookup `m[k]` (needs `k in m`) | R1 |
| union and update | `a + b` (right map wins on shared keys); `m[k := v]` | R1 |
| read the left map through a union | know `k !in b`, then `(a + b)[k] == a[k]` | R1 |
| use a lemma inside a function | `L(x); e` before the returned expression | R2 |
| relate a key set and a map's keys | `lemma L(t) ensures Model(t).Keys == Keys(t) { }` (automatic induction) | R2 |
| prove two maps equal | nothing: key by key, automatically, when it is true | R3 |
| update the left map of a union | needs `k !in b`: `(a + b)[k := v] == a[k := v] + b` | R3 |
| update the right map of a union | always `(a + b)[k := v] == a + b[k := v]` | R3 |
| look up in a union of disjoint parts | the link lemma on both parts, then search one part | W1 |
| keep a key-set invariant across a map update | `var t' := Op(t, …); L(t'); L(t); …` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

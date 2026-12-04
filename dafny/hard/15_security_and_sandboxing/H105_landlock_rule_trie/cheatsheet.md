# H105 · Compile a Landlock ruleset to a trie: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function, method or lemma **Rn**
there. Toggle its step (or uncomment its probes) and watch the same results appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `while` loops with invariants, sequences and slices,
sets, maps, ghost functions; the Landlock model and `LayerAllows` (M175); the done + remaining
invariant for a front fold (M172); lemmas that call themselves under `{:induction false}`.
**New here:** a recursive datatype whose children sit in a map, reading and updating that map,
a `decreases` for a recursion into a child that may be brand new, the prefix test split at the
first element, an induction about one update for every query, a lemma about a front fold stated
for every start value, and a loop that walks down a tree.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

R1 and R3 have no step: what they teach is done by the verifier with no step, so their probes are
the experiment. Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H105` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | in a lemma: the recursive call or the helper-lemma call that supplies the fact; in `FastCheck`: an invariant, or a step after the loop |
| cannot prove termination; try supplying a decreases clause | the recursive call does not shrink the default measure (the parameters in order, the trie first) | `decreases` on the sequence that gets shorter (R2) |
| this invariant could not be proved to be maintained by the loop | one pass of the body does not turn the invariant for `i` into the one for `i + 1` | check the order of the body: collect the node's rights before going down |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | `Lookup(t, [])` is `t.acc`, not `{}`: use the done + remaining form |
| lower bound out of range | a slice `path[i..]` in an invariant where `i <= \|path\|` is not known | add the bound on `i` as an invariant |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | guard it: `if k in m then m[k] else …`, or a loop guard (R1) |
| a call to a ghost function is allowed only in specification contexts | code calls `Lookup` or `Granted` | walk the trie in code; the ghost functions go in invariants and lemma calls |

---

## Part 1 · `Insert`

Statement: **Landlock** is the Linux interface in which a process restricts its own access to
files. This topic models ABI v1, four of its thirteen filesystem rights (`Execute`, `WriteFile`,
`ReadFile`, `ReadDir`) and only `LANDLOCK_RULE_PATH_BENEATH` rules. A **path** is a resolved
absolute path as its list of components: `["usr", "bin"]` is `/usr/bin` and `[]` is `/`. On
sequences `p <= q` is the **prefix** test. `Rule(parent, access)` grants the rights in `access` on
`parent` and on everything beneath it, and `Granted(rules, path)` is the set of rights some rule
grants on `path`:

`set x, i | 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access :: x`

On sets `A <= B` is the **subset** test and `A * B` the intersection. A layer allows a request
`req` when `req * l.handled <= Granted(l.rules, path)` (`LayerAllows`, M175). The kernel does not
scan the rule list on every `open`: `landlock_add_rule` attaches each rule's rights to the
directory's inode (the ruleset keeps them in a red-black tree keyed by that inode), and an access
collects the rights attached to the directories on its path. The kernel walks **up**, from the
accessed file towards `/`, and may stop early once every requested right is granted; the model
walks **down** from `/`. Union does not depend on the order, so both give the same set. The model
is a **trie**: `Node(acc, kids)` holds the rights `acc` attached to one directory and,
in the map `kids`, one child node per next component. `Lookup(t, path)` is the union of `acc`
over the nodes visited walking down from `t` along `path`; the walk stops at the end of the path
or at a missing child. `Build(rules)` starts from the empty trie `Node({}, map[])` and calls
`Insert(t, r.parent, r.access)` for each rule in order (`AddRules`, a front fold). You write
`Insert(t, p, a)`: the trie `t` with the rights `a` attached to the node for `p`, the missing
nodes on the way created empty.

### The trie's children

**R1 · a datatype inside a map, `m.sub[k]` and `m.sub[k := c]`**, changes the **goal** and the
**context**. Reading `m.sub[k]` adds the goal `k in m.sub` ("element might not be in domain"
otherwise). After the update the verifier knows that key `k` holds `c`, and that every other key
keeps its membership and its child, so a walk that takes another key sees the old tree. The
datatype around the map needs no extra step, and a function on a literal tree such as
`Bill(Menu(5, map[]), [1, 2])` evaluates by itself. Placeholders: `Menu(fee, sub)`, a phone-menu
node with a fee and one submenu per key; `Bill(m, keys)`, the fees of the nodes a walk visits.

| Experiment | Verifier |
|---|---|
| probe `assert Menu(m.fee, m.sub[k := c]).sub[k] == c;` | ✓ known |
| probe `assert Bill(Menu(m.fee, m.sub[k := c]), [k]) == m.fee + c.fee;` | ✓ known |
| probe `assert Bill(Menu(m.fee, m.sub[k := c]), [j]) == Bill(m, [j]);` | ✗ unknown |
| probe `assert Bill(Menu(5, map[]), [1, 2]) == 5;` | ✓ known |
| probe `assert m.sub[k].fee == c.fee;` | ✗ unknown |

The lemma's `ensures`, a walk down another key `j != k`, verifies with no step. The third probe
drops `j != k`: `j` may be `k`, whose child changed. The last probe fails twice: `k in m.sub` is
not known ("element might not be in domain"), and nothing links `m.sub[k]` to `c`.

### Recursing into a new child

**R2 · `decreases |ks|` on a recursion into a child that may be fresh** changes the **goal
list**: the termination goal of the recursive call becomes "`|ks[1..]| < |ks|`", which holds.
Without it Dafny's measure is the parameters in order, the tree first. A child read out of
`m.sub` counts as smaller than `m`, but a new node `Menu(0, map[])` is not part of `m`, so the
call on it fails. `Tag(m, ks)` makes the walk along `ks` exist: each missing submenu on the way
is added with fee 0, nothing else changes. Placeholders: `ks: seq<int>`, the keys.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|ks\|` | ✗ termination `Menu(m.fee, m.sub[ks[0] := Tag(c, ks[1..])])` |

`Insert`'s frozen `decreases |p|` is this measure, and so is `InsertLookup`'s. A lemma you add
(the `AddRulesLookup` milestone) recurses on a changed trie too, and its `decreases` is yours to
write.

## Part 2 · `InsertLookup`

Statement: `Lookup(Insert(t, p, a), q) == Lookup(t, q) + (if p <= q then a else {})` for every
trie, directory, rights and query: one `Insert` adds `a` exactly to the queries beneath `p` and
changes nothing else. It is frozen with `decreases |p|` and `{:induction false}`, so its proof is
yours and its recursive call is the induction hypothesis.

### The prefix test, one component at a time

**R3 · the prefix test at the first element** changes the **context**: for nonempty `ks` and `q`,
`ks <= q` holds exactly when `ks[0] == q[0]` and `ks[1..] <= q[1..]`, and the verifier sees both
directions by itself (the lemma's `ensures` needs no step). So a lemma that splits on
`ks[0] == q[0]` and recurses on `ks[1..]` and `q[1..]` moves a prefix test in its statement along
with no step, and `ks[0] != q[0]` rules the prefix out. Placeholders: `ks q: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert ks[0] != q[0] ==> !(ks <= q);` | ✓ known |
| probe `assert (ks <= q) == (ks[1..] <= q[1..]);` | ✗ unknown |
| probe `assert [] <= q;` | ✓ known |

The second probe drops the first components: `[1] <= [2]` is false while `[] <= []` is true.

### Worked combination

**W1 · R1 + R2 + R3:** tagging never changes a bill, `Bill(Tag(m, ks), q) == Bill(m, q)`, for
every walk `q`. Induction on `ks`, so the lemma needs R2's measure. Only when `q` goes down the
same first key as `ks` does `Tag`'s change matter: then call the lemma at the child `Tag` recursed
into (the old one or the new empty one), with `ks[1..]` and `q[1..]`. When `q` is empty or takes
another key, the map update leaves its walk alone (R1). An empty tree's bill is `0` with no step.

| Experiment | Verifier |
|---|---|
| probe `assert Bill(Menu(0, map[]), q) == 0;` | ✓ known |
| off W1 `W1_tagBill(c, ks[1..], q[1..]);` | ✗ postcondition `ensures Bill(Tag(m, ks), q) == Bill(m, q)` |

The exercise is W1 with the rights added at the end of `p`: its right side also gets `a` when `p`
is a prefix of `q`, and R3 carries that test down with the recursive call.

## Part 3 · `BuildCorrect`

Statement: `Lookup(Build(rules), path) == Granted(rules, path)` for every ruleset and every path:
the compiled trie gives each path exactly the rights the flat list grants. The milestone
`AddRulesLookup` says what the whole fold does from any start trie, using `InsertLookup` for each
step.

### A front fold needs a lemma for every start

**R4 · a lemma about a front fold stated for every start value** changes the **context** its
recursive call gives. `Total(start, s)` calls itself on a new start, `start + s[0]`, so the
induction hypothesis is needed at that start: state the lemma for every start and call it
there. A statement about start `0` alone gives a hypothesis about `0` only, which does not fit
the call. The special case is then one call of the general lemma. Placeholders:
`Total(start, s)`, the front fold of `+`; `Sum(s)`, the front-recursive sum.

| Experiment | Verifier |
|---|---|
| off R4 `R4_total(start + s[0], s[1..]);` | ✗ postcondition `ensures Total(start, s) == start + Sum(s)` |
| off R4 `R4_total(0, s);` | ✗ postcondition `ensures Total(0, s) == Sum(s)` |

`AddRules` is such a fold, with `Insert` as its step and the trie as its start: `AddRulesLookup`
is R4 with `Insert` for `+`, and `InsertLookup` for the fact R4 gets from `Total`'s body.
`BuildCorrect` is then R4's one call at the empty trie. `Granted(rules, q)` splits into the part
`rules[0]` grants and `Granted(rules[1..], q)` with no step: `rules[1..][j]` is known to be
`rules[j + 1]`. (A rule appended at the end, `rules + [r]`, is different: there the witness index
needs an `assert`, E121.)

## Part 4 · `FastCheck`

Statement: decide `LayerAllows(Layer(handled, rules), path, req)` from the trie alone. `t` is
`Build(rules)`, but `rules` is a ghost parameter, so the code cannot scan it, and `Lookup` is
ghost, so the code walks the trie itself: one pass down `path`, collecting `acc` on the way. The
milestone `Collect` is that walk alone, `acc == Lookup(t, path)`.

### Walking down a tree

**R5 · a loop that walks down a tree, with the invariant "finishing from here gives the
answer"**, changes the **goal list**. The loop guard stops at the end of the keys or at a
missing child, exactly where the spec function stops, and inside the body the guard makes the
child lookup safe. One pass replaces the node by its child and `i` by `i + 1`;
`Final(node, keys[i..])` unfolds one level by itself, since `keys[i..][1..]` is known to be
`keys[i + 1..]`. After the loop, either way the guard failed, `Final(node, keys[i..])` is the
node itself. Placeholders: `Final(m, keys)`, the node where the walk stops.

| Experiment | Verifier |
|---|---|
| off R5 `invariant Final(node, keys[i..]) == Final(m, keys)` | ✗ postcondition `ensures f == Final(m, keys).fee` |
| probe `assert keys[i..][1..] == keys[i + 1..];` | ✓ known |

The exercise is R5 with a set of collected rights added to the invariant, M172's done + remaining
form: what is collected so far, together with what `Lookup` still gives from the current node on
the rest of the path, is the whole answer. Then a call of your `BuildCorrect` turns
`Lookup(t, path)` into `Granted(rules, path)`, and M175's comparison decides `ok`.

## Traps

- **A new child is not smaller.** A recursion into `Node({}, map[])` with no `decreases`, or with
  the trie as the measure, gives "cannot prove termination; try supplying a decreases clause" at
  the call. `Insert` and `InsertLookup` have theirs frozen; the `AddRulesLookup` milestone comes
  without one, and its trie argument changes at the call, so measure the rules (R2).
- **`{:induction false}` on `InsertLookup`.** Without it Dafny would try an automatic induction,
  and it proves `InsertLookup` with an empty body. The attribute turns that off: a body with no
  recursive call fails with "a postcondition could not be proved on this return path" on its
  `ensures`, and the call you write is the induction hypothesis.
- **The hypothesis at the wrong argument.** In `InsertLookup`, a call on `q` instead of the rest
  of `q`, or at `t` instead of the child `Insert` used; in `AddRulesLookup`, a call at `t` instead
  of the trie after the first `Insert`: each gives the postcondition error on that lemma. Reading
  the child straight out of `t.kids` without testing the key gives "element might not be in
  domain".
- **Only the empty start fails.** Stating the fold lemma for the empty trie alone and inducting
  on it leaves a hypothesis about the empty trie, while the fold continues from a non-empty one:
  the postcondition error on that lemma (R4).
- **The walk is a front fold.** An invariant on the scanned part, "collected == `Lookup` of `t` on
  `path[..i]`", is false before the first pass (`Lookup(t, [])` is `t.acc`): "this loop invariant
  could not be proved on entry", plus "maintained" and the postcondition error.
- **Collect, then descend.** Moving to the child before collecting the node's rights gives "this
  invariant could not be proved to be maintained by the loop". Forgetting the node where the walk
  stopped, after the loop, gives the postcondition error.
- **The ghost parts stay in the specs.** `Lookup(t, path)` or `Granted(rules, path)` in the code
  that computes `ok` is rejected before verification ("a call to a ghost function is allowed only
  in specification contexts"). Anything computed from the ghost parameter `rules` is ghost too,
  so it cannot reach `ok`: the trie is the only input the code can use.
- **Unhandled means allowed.** Comparing the whole request with the collected set fails on the
  postcondition as soon as `req` may hold a right the layer does not handle (M175).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a child | guard first: `if k in m.sub then m.sub[k] else …` | R1 |
| replace one child, keep the others | `Menu(m.fee, m.sub[k := c])` | R1 |
| recurse into a child that may be new | `decreases \|ks\|` on the function and on its lemmas | R2 |
| an empty tree's value on any walk | nothing: one unfold gives it | W1 |
| move a prefix test one component down | nothing, after the case split `ks[0] == q[0]` | R3 |
| a lemma about a front fold | state it for every start; the call at the new start | R4 |
| the special case at the empty start | one call of the general lemma | R4 |
| `Granted` of `rules` vs `rules[1..]` | nothing: slice indices are known | R4 |
| a lemma about one update, for every query | split on whether the query takes the updated key; recurse at the child the update used, with both sequences shortened | W1 |
| a loop that walks down a tree | guard `i < \|keys\| && keys[i] in node.sub`; invariant "the rest of the walk from `node` gives the answer" | R5 |
| a walk that also collects | done + remaining: collected plus the rest from `node` is the whole | R5 |
| unfold one level in the body | nothing: `keys[i..][1..] == keys[i + 1..]` is known | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

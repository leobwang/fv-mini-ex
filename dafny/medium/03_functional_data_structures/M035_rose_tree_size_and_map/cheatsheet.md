# M035 · Rose trees: size, flatten and map: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, recursive functions, lemmas with `requires`/`ensures`,
sequences and slices `s[1..]`, and a lemma call adding the lemma's `ensures` at its arguments.
**New here:** a datatype nested through a sequence (`seq<Rose<T>>`), mutually recursive function
pairs over it, mutually recursive lemma pairs, `{:induction false}`, and the head and tail of a
concatenation (sequence extensionality).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M035` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that branch of the lemma, what the verifier knows does not imply the `ensures` | the missing lemma call (an induction hypothesis, the partner lemma, a helper) or an `assert` step |
| assertion might not hold | the asserted fact is not known at that point | the call or step that supplies it, placed before the assert |
| cannot prove termination; try supplying a decreases clause | a recursive call (also a call to the partner in a mutually recursive pair) is on an argument that is not smaller | call on a part of the argument: `t.kids`, `ts[0]`, `ts[1..]`, never a tree built anew |

---

## Part 1 · `FlattenSize`

Statement: a rose tree `Node(val, kids)` holds a value `val` and a sequence `kids` of any number of
child trees. `Size(t)` counts the nodes, `Flatten(t)` lists the values in preorder (the node's value,
then each child's list in order). Prove `|Flatten(t)| == Size(t)`. Each of `Size` and `Flatten` is a
pair: the tree function calls its partner (`SizeAll`, `FlattenAll`) on `t.kids`, and the partner
calls the tree function on the first tree `ts[0]` and itself on the rest `ts[1..]`.

### Nested datatypes

**R1 · a datatype nested through a sequence** (`datatype Dir = Dir(files: nat, subs: seq<Dir>)`)
changes the **context** of every termination check: an element of `d.subs` is smaller than `d`,
and `ds[0]` and `ds[1..]` are smaller than `ds`. So a function pair (or a lemma pair) that goes
from `d` to `d.subs` and from `ds` to `ds[0]` and `ds[1..]` needs no `decreases` clause. The
functions unfold by themselves: all the way on a concrete value, one level on a symbolic one.
In the first probe, `a < b` between two datatype values is that structural order: `a` occurs
inside `b`, as a field or an element of a sequence field, at any depth. (Between two sequences,
`<` means proper prefix instead.) Placeholders: `d e: Dir`.

| Experiment | Verifier |
|---|---|
| probe `assert \|d.subs\| > 0 ==> d.subs[0] < d;` | ✓ known |
| probe `assert Files(Dir(2, [Dir(3, [])])) == 5;` | ✓ known |
| probe `assert FilesAll([e]) == Files(e);` | ✓ known |

### The lemma pair

**R2 · a mutually recursive pair of lemmas** changes the **context**. A fact about a function pair
needs a lemma pair: a tree lemma (about `Files`) and a partner lemma (about `FilesAll`) that call
each other, as the functions do. In the tree lemma, the call of the partner on `d.subs` adds the
partner's `ensures` at `d.subs`. In the partner, the calls on `ds[0]` and `ds[1..]` add the two
induction hypotheses. Dafny's own induction never supplies the call that crosses to the other
lemma (the last probe), so the tree lemma carries no attribute. On the partner it would supply
the call on `ds[1..]`; `{:induction false}` turns that off, so every hypothesis is a call you
write. A call on a tree built anew, such as `Dir(0, ds)`, is not smaller than `ds`.
Placeholders: `d: Dir`, `ds: seq<Dir>`, the statement `Files(Double(d)) == 2 * Files(d)`.

| Experiment | Verifier |
|---|---|
| probe `assert Files(Double(d)) == 2 * d.files + FilesAll(DoubleAll(d.subs));` | ✓ known |
| probe `assert FilesAll(DoubleAll(d.subs)) == 2 * FilesAll(d.subs);` | ✗ unknown |
| off R2 `R2_all(d.subs);` | ✗ postcondition `ensures Files(Double(d)) == 2 * Files(d)` |
| probe `R2_tree(Dir(0, ds));` | ✗ termination `R2_tree(Dir(0, ds));` |
| off R2 `R2_tree(ds[0]);` | ✗ postcondition `ensures FilesAll(DoubleAll(ds)) == 2 * FilesAll(ds)` |
| off R2 `R2_all(ds[1..]);` | ✗ postcondition `ensures FilesAll(DoubleAll(ds)) == 2 * FilesAll(ds)` |
| probe `lemma R2_auto(ds: seq<Dir>) ensures FilesAll(DoubleAll(ds)) == 2 * FilesAll(ds) { }` | ✗ postcondition `ensures FilesAll(DoubleAll(ds)) == 2 * FilesAll(ds)` |

The first two probes are the point of the tree lemma: `Files(Double(d))` unfolds one level by
itself, but the fact about the subdirectories is known only after the partner's call.
`FlattenSize` is R2's shape: the length of a concatenation is the sum of the lengths, with no step.

## Part 2 · `FlattenMap`

Statement: `MapRose(f, t)` applies `f` to every value and keeps the shape, and `MapSeq(f, s)`
applies `f` to every element of a sequence `s`. Prove `Flatten(MapRose(f, t)) == MapSeq(f,
Flatten(t))`: flattening after mapping is mapping after flattening. `MapRose` is a pair with
`MapAll`, as in Part 1. `MapSeq` peels off the FIRST element, like `Total` in the guide.

### Head and tail of a concatenation

**R3 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**. A function that peels off
the first element unfolds `Total(s + t)` by itself to `(s + t)[0]` and `Total((s + t)[1..])`. To
turn that into a statement about `s[1..] + t`, the verifier needs `(s + t)[1..] == s[1..] + t`,
which it does not see by itself. The assert makes it compare the two sequences element by element
(extensionality). When `s` is empty, `assert s + t == t;` does the same. Placeholders:
`s t: seq<nat>`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s + t) == s[0] + Total((s + t)[1..]);` | ✓ known |
| off R3 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Total(s + t) == s[0] + Total(s[1..] + t)` |
| probe `assert \|s + t\| == \|t\|;` | ✓ known |
| off R3 `assert s + t == t;` | ✗ postcondition `ensures Total(s + t) == Total(t)` |

### Worked combinations

**W1 · R3 + induction on a sequence:** `Total(s + t) == Total(s) + Total(t)`, by induction on
`s`. Empty `s`: the concatenation is `t` (R3). Nonempty `s`: the tail step (R3), then the lemma on
`s[1..]`, which adds its `ensures` for the shorter sequence.

| Experiment | Verifier |
|---|---|
| off W1 `assert s + t == t;` | ✗ postcondition `ensures Total(s + t) == Total(s) + Total(t)` |
| off W1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Total(s + t) == Total(s) + Total(t)` |
| off W1 `W1_concat(s[1..], t);` | ✗ postcondition `ensures Total(s + t) == Total(s) + Total(t)` |

**W2 · R2 + W1:** a function pair that builds a sequence (`Counts`, `CountsAll`) meets a sequence
function (`Total`): `Total(Counts(d)) == Files(d)`. The tree lemma calls its partner on `d.subs`;
`Total([d.files] + …)` unfolds by itself. In the partner, the tree lemma on `ds[0]` and the partner
on `ds[1..]` give the two parts, and W1 at exactly those two sequences splits
`Total(Counts(ds[0]) + CountsAll(ds[1..]))` into them.

| Experiment | Verifier |
|---|---|
| off W2 `W2_all(d.subs);` | ✗ postcondition `ensures Total(Counts(d)) == Files(d)` |
| off W2 `W2_tree(ds[0]);` | ✗ postcondition `ensures Total(CountsAll(ds)) == FilesAll(ds)` |
| off W2 `W2_all(ds[1..]);` | ✗ postcondition `ensures Total(CountsAll(ds)) == FilesAll(ds)` |
| probe `assert Total(CountsAll(ds)) == Total(Counts(ds[0])) + Total(CountsAll(ds[1..]));` | ✗ unknown |
| off W2 `W1_concat(Counts(ds[0]), CountsAll(ds[1..]));` | ✗ postcondition `ensures Total(CountsAll(ds)) == FilesAll(ds)` |

The probe before the W1 call is the gap: the two hypotheses are known, but `Total` of the
concatenation is not yet the sum of the two totals. The exercise's second companion is W2's
partner with `MapSeq` for `Total`.

## Traps

- **Where `{:induction false}` matters.** Dafny's automatic induction assumes a lemma's own
  `ensures` at smaller arguments. That never proves `FlattenSize` or `FlattenMap`, whose step needs
  the partner lemma on `t.kids`, so the spec lemmas carry no attribute and their empty stubs fail.
  On a partner over a sequence it does supply the call on `ts[1..]`: without the attribute,
  `FlattenAllSize` verifies with only `FlattenSize(ts[0]);`. Give the two companions and the
  `MapSeq` helper the attribute, so that every induction hypothesis is a call you write; the call
  on `ts[0]` is always yours.
- **A sequence helper without `{:induction false}`** (such as W1's) verifies without its call on
  `s[1..]`, because automatic induction supplies it. It still needs both R3 asserts.
- **Call on parts, never on a tree built anew.** `FlattenSize(Node(ts[0].val, ts))` in the
  companion is "cannot prove termination": that tree is not smaller than `ts`. Use `t.kids`,
  `ts[0]`, `ts[1..]`. No `decreases` clause is needed anywhere.
- **Call the concatenation helper at the terms in the goal.** The unfolded `FlattenAll(ts)` is
  `Flatten(ts[0]) + FlattenAll(ts[1..])`, in that order; the helper called with the two arguments
  swapped leaves the postcondition error.
- **Size, Flatten and MapSeq are ghost.** They may appear in lemmas and specs, not in compiled code.
  Nothing in this exercise is compiled code, so this only matters if you write a method.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive call through a nested datatype | on `t.kids`, `ts[0]`, `ts[1..]`; no `decreases` | R1 |
| a lemma about a function pair `F` / `FAll` | a lemma pair `L(t)` / `LAll(ts)` that call each other; `{:induction false}` on `LAll` | R2 |
| the tree lemma's proof | `LAll(t.kids);` | R2 |
| the partner's proof | `if \|ts\| > 0 { L(ts[0]); LAll(ts[1..]); }` | R2 |
| unfold a first-element function on `s + t` | `assert (s + t)[1..] == s[1..] + t;` | R3 |
| the same when `s` is empty | `assert s + t == t;` | R3 |
| `G(s + t)` from `G(s)` and `G(t)` | a helper by induction on `s`, steps R3 plus the call on `s[1..]` | W1 |
| split a concatenation in the partner | the helper at `L`'s and `LAll`'s terms: `H(F(ts[0]), FAll(ts[1..]));` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

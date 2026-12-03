# H024 · Binomial heap: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma **Rn…**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, recursive functions with `requires`/`ensures`, lemmas,
sequences and slices `s[1..]`, multisets. From M035: a datatype nested through a sequence, function
pairs `F` / `FAll` and lemma pairs `L` / `LAll` over it, and `{:induction false}`.
**New here:** putting an element in front of a sequence (`[x] + s`), a `decreases` clause when
another argument grows, a stronger `ensures` on a helper for its callers, a value built in place
met through an `ensures`, a partner lemma with an extra parameter (a bound, a rank), a lemma call
inside a function body, and an indexed `requires` passed on to the tail.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H024` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that branch, what the verifier knows does not imply that `ensures` | the missing lemma call (an induction hypothesis, the partner lemma), a stronger `ensures` on a helper, or an `assert` |
| Related location: this proposition could not be proved | the failing goal is a predicate (`Valid`, `ValidHeap`, a `requires`); this is the conjunct inside it that does not hold | look at that conjunct: a kid order, a rank order, a bound |
| function precondition could not be proved | a function is applied where its `requires` (the related location) is not known | a stronger `ensures` on whatever produced the argument (R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not lower the default measure (the parameters in order), or is on a value built anew | `decreases` on the argument that shrinks (R2); call on parts (`ts[0]`, `ts[1..]`, `t.kids`) |
| assertion might not hold | the asserted fact is not known at that point | the call or ensures that supplies it, placed before the assert |

---

## Part 1 · `Insert`

Statement: a binomial tree `BNode(rank, root, kids)` holds a key and a sequence of subtrees.
`Valid(t)`: `t` has exactly `t.rank` kids, kid `i` has rank `t.rank - 1 - i` (ranks `r - 1, …, 0`),
every kid is `Valid`, and the root is `<=` each kid's root. A heap is a sequence of `Valid` trees
with strictly increasing ranks (`ValidHeap`). `Elems(t)` / `ElemsAll(ts)` are the multisets of keys.
`Insert(h, x)` returns a `ValidHeap` whose keys are `h`'s plus `x`. Two milestones do the work:
`Link` joins two trees of equal rank `r` into one of rank `r + 1`, and `InsTree` adds one tree to a
heap, linking equal ranks as carries.

### Putting a tree in front

**R1 · where a new element goes** changes the **goal list**. In front, `[x] + s`, there is
nothing to prove: the tail `([x] + s)[1..] == s`, the shifted elements `([x] + s)[i + 1] == s[i]`, and
a partner function on it (`CountsAll([d] + ds)`, which unfolds through the tail) are known by
themselves (the probes in `R1_front`). At the back, `ds + [d]`, they are not: `CountsAll(ds + [d])`
peels `ds[0]` first, and splitting it is a lemma by induction, `R1_back`, whose tail
`(ds + [d])[1..] == ds[1..] + [d]` is not known by itself either and needs an assert. So `Link` puts
the new kid in front, which is also where the rank order wants it, and `InsTree` and `Merge` put a
tree in front of a heap. Placeholders: `x: nat`, `s: seq<nat>`, `d: Dir`, `ds: seq<Dir>`.

| Experiment | Verifier |
|---|---|
| probe `assert ([x] + s)[1..] == s;` | ✓ known |
| probe `assert forall i :: 0 <= i < \|s\| ==> ([x] + s)[i + 1] == s[i];` | ✓ known |
| probe `assert CountsAll([d] + ds) == Counts(d) + CountsAll(ds);` | ✓ known |
| probe `assert CountsAll(ds + [d]) == CountsAll(ds) + Counts(d);` | ✗ unknown |
| off R1 `assert (ds + [d])[1..] == ds[1..] + [d];` | ✗ postcondition `ensures CountsAll(ds + [d]) == CountsAll(ds) + Counts(d)` |
| off R1 `R1_back(ds[1..], d);` | ✗ postcondition `ensures CountsAll(ds + [d]) == CountsAll(ds) + Counts(d)` |

### The carry's measure

**R2 · `decreases s`** changes the **goal list** of a recursive function: every recursive call must
make `s` smaller, and nothing else. Without it the measure is the parameters in order, `(acc, s)`,
and a call whose first argument grows (`acc + s[0]`) does not lower that tuple even though `s`
shrinks. `InsTree(Link(t, h[0]), h[1..])` is that shape: the linked tree is bigger than `t`.
Placeholders: an accumulator `acc: nat`, `s: seq<nat>`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases s` | ✗ termination `if \|s\| == 0 then acc else R2_sum(acc + s[0], s[1..])` |

### What the callers need

**R3 · a stronger `ensures` on a helper** changes the **context** at every call of it: a caller
knows of the result only what the `ensures` say. `R3_from(p, s)` drops the elements below `p` from
the front of a strictly increasing `s`. Its own body does not need the lower bound "the result is
empty or its first element is `>= p`", but a caller that puts a smaller element in front of the
result does (`R3_push`). `InsTree`'s last `ensures` is this kind of bound, and `Merge` is its caller.
Placeholders: `p q: nat`, `s: seq<nat>` with `Incr(s)` (strictly increasing).

| Experiment | Verifier |
|---|---|
| off R3 `ensures \|R3_from(p, s)\| == 0 \|\| p <= R3_from(p, s)[0]` | ✗ postcondition `ensures Incr(R3_push(q, p, s))` |

### A value built in place

**R4 · `assert CountsAll([]) == multiset{};`** changes the **context**. `R4_put`'s `ensures`
speaks of `Counts(d)` at `d = Dir(n, [])`. `Counts(Dir(n, []))` unfolds to
`multiset{n} + CountsAll([])`, but a term that arrives inside an `ensures` is unfolded less deeply
than one you write, and `CountsAll([])` stays unknown. Mentioning it makes it unfold to the empty
multiset. Asserting the whole value, `assert Counts(Dir(n, [])) == multiset{n};`, works as well.
`Insert` meets exactly this with `BNode(0, x, [])` through `InsTree`'s `ensures`.
Placeholders: `n: nat`, `ds: seq<Dir>`.

| Experiment | Verifier |
|---|---|
| off R4 `assert CountsAll([]) == multiset{};` | ✗ postcondition `ensures CountsAll(R4_leaf(n, ds)) == CountsAll(ds) + multiset{n}` |

## Part 2 · `Merge`

Statement: `Merge(h1, h2)` returns a `ValidHeap` holding the keys of both. It is binary addition:
walk both heaps from the smallest rank, put the smaller first tree in front, and link two trees of
equal rank into a carry that `InsTree` adds to the merge of the rests.

### Worked combination

**W1 · R1 + R4:** the union of two strictly increasing sequences, a value in both kept once. The
smaller first element goes in front of the union of the rest (R1). Putting `a[0]` in front of the
recursive result `m` keeps `Incr` only if `m`'s first element is above `a[0]`. Of `m` the verifier
knows only `W1_union`'s `ensures`; as in R4, mentioning the term in an assert makes it unfold
`W1_union` at `m` one level and read off the first element. The equal case names its result `n`.

| Experiment | Verifier |
|---|---|
| off W1 `assert \|m\| == 0 \|\| a[0] < m[0];` | ✗ postcondition `ensures Incr(W1_union(a, b))` |
| off W1 `assert \|m\| == 0 \|\| b[0] < m[0];` | ✗ postcondition `ensures Incr(W1_union(a, b))` |
| off W1 `assert \|n\| == 0 \|\| a[0] < n[0];` | ✗ postcondition `ensures Incr(W1_union(a, b))` |

`Merge` differs from W1 in two ways. Equal first ranks do not merge into one tree: they link into a
carry of the next rank, which `InsTree` adds to the merge of the two rests, and that call's
`requires` needs the merged rest's first rank to be high enough (R3 is where that comes from). And
`Merge` has the Elems `ensures` besides, which changes one thing: with it, the verifier unfolds the
recursive call by itself, and `Merge` needs no assert of W1's kind (measured: drop the Elems
`ensures` and the same body fails where it puts `h1[0]` in front). If your `Merge` reports
`ValidHeap` at such a branch, add W1's assert.

## Part 3 · `FindMin`

Statement: for a nonempty `ValidHeap`, `FindMin(h)` is one of its keys and `<=` all of them.
`ElemsAll` is ghost, so the body computes from the roots. Each root is the minimum of its tree, by
the milestone `RootIsMin`, whose partner `RootIsMinAll(ts, r)` carries a bound `r`.

### A partner with a bound

**R5 · a lemma pair whose partner carries a bound** changes the **context**. `R5_low(d)` says the
top count of a `Fewer` directory is below every count in it. The partner cannot speak of "the top"
(a sequence has none), so it takes the bound `b` as a parameter, with a `requires` that every
directory in `ds` starts at or above `b`. The tree lemma calls the partner with `b := d.files`,
which `Fewer(d)` makes true. As in M035, each call adds its `ensures` there, and the partner has
`{:induction false}` so that both of its calls are yours. Placeholders: `d: Dir`, `ds: seq<Dir>`,
`b: nat`.

| Experiment | Verifier |
|---|---|
| off R5 `R5_lowAll(d.subs, d.files);` | ✗ postcondition `ensures forall y :: y in Counts(d) ==> d.files <= y` |
| off R5 `R5_low(ds[0]);` | ✗ postcondition `ensures forall y :: y in CountsAll(ds) ==> b <= y` |
| off R5 `R5_lowAll(ds[1..], b);` | ✗ postcondition `ensures forall y :: y in CountsAll(ds) ==> b <= y` |

### A lemma call in a function

**R6 · `L(x); e` in a function body** changes the **context** of `e` and of the function's own
`ensures`: `L`'s `ensures` at `x` are known there. A function body is an expression, so the call
comes first, then `;` and the result. Placeholders: `d: Dir` with `Fewer(d)`.

| Experiment | Verifier |
|---|---|
| off R6 `R5_low(d);` | ✗ postcondition `ensures forall y :: y in Counts(d) ==> R6_top(d) <= y` |

### Worked combination

**W2 · R5 + R6:** the smaller of the top counts of two `Fewer` directories is below every count
in either. Each top count is below its own directory's counts (`R5_low`, called in the body), and
the comparison does the rest. Both calls are needed whichever top is returned: the one returned is
compared with the other directory's counts through that directory's top.
Placeholders: `d e: Dir` with `Fewer(d)` and `Fewer(e)`.

| Experiment | Verifier |
|---|---|
| off W2 `R5_low(d);` | ✗ postcondition `ensures forall y :: y in Counts(d) + Counts(e) ==> W2_least(d, e) <= y` |
| off W2 `R5_low(e);` | ✗ postcondition `ensures forall y :: y in Counts(d) + Counts(e) ==> W2_least(d, e) <= y` |

## Part 4 · `SizeOfRank`

Statement: `Size(t)` counts the nodes of `t` (`Size` / `SizeAll` are a pair, as in M035) and
`Pow2(n) = 2^n`. Prove that a `Valid` tree of rank `r` has `2^r` nodes. The partner is about the
kids: ranks `r - 1, …, 0`, so it takes the rank `r` as its extra parameter and says
`SizeAll(ts) == Pow2(r) - 1`.

### The tail of a countdown

**R7 · an indexed `requires` passed on to the tail** needs no step: "`s` counts down from `r - 1` to
`0`", `s[i] == r - 1 - i`, holds for `s[1..]` with `r - 1` in place of `r` by itself (the probe), so a
recursive call on `(s[1..], r - 1)` has its `requires`. The call itself changes the **context**: it
adds the hypothesis. `Tri(n)` is `0 + 1 + … + (n - 1)`. Placeholders: `s: seq<nat>`, `r: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < \|s[1..]\| ==> s[1..][i] == (r - 1) - 1 - i;` | ✓ known |
| off R7 `R7_down(s[1..], r - 1);` | ✗ postcondition `ensures Total(s) == Tri(r)` |

`SizeOfRankAll` is R7's shape with a second call, `SizeOfRank(ts[0])`, for the first kid; the sum
`Pow2(r - 1) + (Pow2(r - 1) - 1) == Pow2(r) - 1` needs no step.

## Traps

- **Where `{:induction false}` matters.** Dafny's automatic induction assumes a lemma's own
  `ensures` at smaller arguments. It never makes the call from `SizeOfRank` to its partner, so the
  spec lemma `SizeOfRank` carries no attribute and its empty body fails. On the partners it does
  more: without the attribute, `RootIsMinAll` verifies without its call on `ts[1..]` (not without
  the call on `ts[0]`), and `SizeOfRankAll` verifies with an empty body. In the guide, R7's lemma
  verifies empty without it, and `R1_back` verifies with its assert and no call. The milestones
  carry the attribute so that every hypothesis is a call you write.
- **The new kid goes in front.** `Link` with `a.kids + [b]` fails twice: `Valid` (kid `i` must have
  rank `r - 1 - i`, so the biggest kid is kid 0) and `Elems` (`ElemsAll(s + [b])` does not split by
  itself, R1).
- **Link keeps the smaller root.** Always keeping `a`'s root fails `Valid`'s heap-order conjunct when
  `b.root < a.root`.
- **`InsTree` needs `decreases h`.** The default measure is `(t, h)`, and the carry call's
  `Link(t, h[0])` is not smaller than `t` (R2).
- **A helper's `ensures` is all a caller knows.** Without `InsTree`'s lower bound, `Merge` fails
  twice: `ValidHeap` where a tree goes in front, and `InsTree`'s `requires` at the carry (R3).
- **`Merge` gets one fact for free.** The merged rest's first rank is found by unfolding the
  recursive call one level, which the verifier does here only because of the Elems `ensures`.
  W1's assert is the fix if your variant reports `ValidHeap` at a branch that puts a tree in front.
- **`Insert` needs one assert** about the one-node tree (R4), even though `Elems(BNode(0, x, []))`
  is "obviously" `multiset{x}`: that term arrives through `InsTree`'s `ensures`.
- **Call on parts, never on a tree built anew.** `SizeOfRank(BNode(r, 0, ts))` in the partner is
  "cannot prove termination". Use `t.kids`, `ts[0]`, `ts[1..]`; no lemma needs a `decreases`.
- **`Elems`, `ElemsAll`, `Valid`, `Size` and `Pow2` are ghost.** `FindMin`, `Link`, `InsTree` and
  `Merge` are compiled, so they compute from `rank` and `root` only. `BTree` has one constructor, so
  `t.rank`, `t.root` and `t.kids` need no guard.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing call, `ensures` or `decreases`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| put a tree in front of a sequence | `[t] + h`; tail, indices and `ElemsAll` follow by themselves | R1 |
| split a partner at the back (avoid it) | a lemma by induction: `assert (ts + [t])[1..] == ts[1..] + [t];` and the call on `ts[1..]` | R1 |
| link two trees of rank `r` | smaller root on top, the other as kid 0: `[b] + a.kids`, rank `r + 1` | R1 |
| a recursion whose first argument grows | `decreases h` on the argument that shrinks | R2 |
| a fact the callers need about a result | an extra `ensures` on the helper: `\|F(t, h)\| > 0 && t.rank <= F(t, h)[0].rank` | R3 |
| a built value met through an `ensures` | `assert ElemsAll([]) == multiset{};` (or assert the value's `Elems`) | R4 |
| a partner lemma that needs a bound | `LAll(ts, r)` with `requires forall i :: … r <= ts[i].root`; call `LAll(t.kids, t.root)` | R5 |
| the partner's proof | `if \|ts\| > 0 { L(ts[0]); LAll(ts[1..], r); }` with `{:induction false}` | R5 |
| a lemma's fact inside a function | `L(x); e` at the start of the body | R6 |
| the minimum of two roots | `L(a); L(b); if a.root <= b.root then a.root else b.root` | W2 |
| a countdown `requires` on the tail | nothing: call `LAll(ts[1..], r - 1)` | R7 |
| the merged rest's first element (if needed) | `assert \|m\| == 0 \|\| h1[0].rank < m[0].rank;` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

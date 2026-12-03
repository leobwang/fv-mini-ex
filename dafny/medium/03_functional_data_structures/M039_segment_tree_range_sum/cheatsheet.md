# M039 · Segment tree: range-sum query: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions, lemmas with
`requires`/`ensures`, sequences and slices `s[lo..hi]`, and a lemma call adding the lemma's `ensures`
at its arguments. **New here:** a cached field checked by a ghost invariant and the lemma that ties
it to the abstraction, `{:induction false}` on helpers, a lemma about a given recursive function
whose induction hypotheses come from automatic induction, the slices of a concatenation, and
keeping sequence equations out of a large proof by giving them a lemma of their own.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M039` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that branch, what the verifier knows does not imply the `ensures`. Pointing at an `if` keyword, it is the path that skips the `if` | the missing lemma call (cache lemma, slicing lemma, Sum helper, an induction hypothesis) or an `assert` step |
| upper bound below lower bound or above length of sequence / lower bound out of range | a slice `s[lo..hi]` whose bounds are not known to fit `s` | the cache lemma, which turns `Size(l)` into `\|ToSeq(l)\|`, or a guard such as `lo < m < hi` |
| assertion might not hold | the asserted fact is not known at that point | the call or step that supplies it, placed before the assert |
| Verification out of resource | the verifier gave up at the resource limit | split the goal: bare sequence equations in a small lemma, the function around them elsewhere |

---

## Part 1 · `QueryOk`

Statement: a segment tree stores a sequence of ints in its leaves. `Leaf(v)` holds one value;
`Node(l, r, size, sum)` holds two subtrees and caches two numbers about them. `Size(t)` and
`Total(t)` read the cache (1 and `v` for a leaf). `ToSeq(t)` is the sequence of leaves, left to
right, and `Sum(s)` adds up `s`, peeling off the FIRST element. `Valid(t)` says the cache is right at
every node: `size == Size(l) + Size(r)` and `sum == Total(l) + Total(r)`. `Query(t, lo, hi)` is
given and frozen, the textbook range-sum query: with `m = Size(l)`, a range covering the whole node
returns the cached `Total(t)`, a range inside `l` or inside `r` goes down into that child (shifted by
`m` for `r`), and a range across `m` is split into `Query(l, lo, m) + Query(r, 0, hi - m)`. Prove
`QueryOk`: on a valid tree, for `lo <= hi <= |ToSeq(t)|`, `Query(t, lo, hi) == Sum(ToSeq(t)[lo..hi])`,
the sum of positions `lo` to `hi - 1`.

### Head and tail of a concatenation

**R1 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**. A function that peels off
the first element unfolds `Pos(s + t)` by itself to `(s + t)[0]` and `Pos((s + t)[1..])`. To turn
that into a statement about `s[1..] + t`, the verifier needs `(s + t)[1..] == s[1..] + t`, which it
does not see by itself. The assert makes it compare the two sequences element by element
(extensionality). When `s` is empty, `assert s + t == t;` does the same. Placeholders:
`s t: seq<int>`, `Pos(s)` = how many elements of `s` are positive.

| Experiment | Verifier |
|---|---|
| probe `assert Pos(s + t) == (if s[0] > 0 then 1 else 0) + Pos((s + t)[1..]);` | ✓ known |
| off R1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Pos(s + t) == (if s[0] > 0 then 1 else 0) + Pos(s[1..] + t)` |
| off R1 `assert s + t == t;` | ✗ postcondition `ensures Pos(s + t) == Pos(t)` |

### The cache lemma

**R2 · a cache lemma** changes the **context**. An invariant such as `Cached(s)` says each cached
field agrees with the fields one level down (`s.len == Len(s.tail) + 1`); it says nothing about the
abstraction (`Items(s)`). The link `Len(s) == |Items(s)|` holds at every cell, so it is an induction:
the call on `s.tail` adds the lemma's `ensures` one cell down. With `{:induction false}` Dafny makes
no such call by itself, so the call is the step. Placeholders: `CList = Nil | Cons(len, head,
tail)`, `Len(s)` the cached length (0 for `Nil`), `Items(s): seq<int>`, `Cached(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert Len(s) == Len(s.tail) + 1;` | ✓ known |
| probe `assert Len(s.tail) == \|Items(s.tail)\|;` | ✗ unknown |
| off R2 `R2_len(s.tail);` | ✗ postcondition `ensures Len(s) == \|Items(s)\|` |

The two probes are the point: the invariant gives the cache one level down, and only the call gives
what the cache means. The exercise's cache lemma is the same on a tree, with two caches: `Size` is
the length of `ToSeq`, and `Total` is its `Sum`.

### Sequence equations under a function

**R3 · `assert X == Y;` for sequences, under a function** changes the **context**. `Pos` of a slice
of a concatenation is not rewritten by itself, even in a tiny lemma: the verifier first has to know
the two sequences are equal, which the assert proves element by element. Afterwards `Pos(X) ==
Pos(Y)` follows. The bare equation, in a lemma of its own, needs no body at all (first probe). With
`Pos` around a slice and an empty body, the verifier does not just fail: it gives up at the resource
limit (second probe). Placeholders: `s t: seq<int>`, `lo hi: nat` with `lo <= hi <= |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `assert (s + t)[lo..hi] == s[lo..hi];` | ✗ postcondition `ensures Pos((s + t)[lo..hi]) == Pos(s[lo..hi])` |
| probe `lemma R3_bare(s: seq<int>, t: seq<int>, lo: nat, hi: nat) requires lo <= hi <= \|s\| ensures (s + t)[lo..hi] == s[lo..hi] { }` | ✓ known |
| probe `lemma R3_whole(s: seq<int>, t: seq<int>) ensures Pos((s + t)[0..\|s\| + \|t\|]) == Pos(s + t) { }` | ✗ out of resource `lemma R3_whole(s: seq<int>, t: seq<int>)` |

This is why the exercise's slicing lemma states bare equations about plain sequences `a` and `b`,
each asserted under its case condition, and leaves `Sum` out: `QueryOk` then gets `Sum` of equal
sequences for free.

### Automatic induction on a lemma about a recursive function

**R4 · automatic induction** changes the **context**. For a lemma without `{:induction false}`,
Dafny adds the lemma itself at smaller arguments, in particular at the arguments of the recursive
calls of the function the lemma is about: the induction hypothesis comes without a call. With the
attribute, that call is the step (as in R2). The probe is the same lemma without the attribute and
with an empty body: it verifies. Placeholders: the `CList` of R2, the compiled `Last(s)` = the last
value of a nonempty list, found by walking down to the final cell.

| Experiment | Verifier |
|---|---|
| off R4 `R4_last(s.tail);` | ✗ postcondition `ensures Last(s) == Items(s)[\|Items(s)\| - 1]` |
| probe `lemma R4_auto(s: CList) requires s.Cons? ensures Last(s) == Items(s)[\|Items(s)\| - 1] { }` | ✓ known |

The exercise's `QueryOk` has no `{:induction false}` (its empty body already fails), so the facts
about `Query` on the children come this way. What automatic induction does not supply is everything
else: the cache lemma, the slice equations and the Sum helper.

### Worked combinations

**W1 · R1 + induction on a sequence:** `Pos(s + t) == Pos(s) + Pos(t)`, by induction on `s`. Empty
`s`: the concatenation is `t` (R1). Nonempty `s`: the tail step (R1), then the lemma on `s[1..]`.

| Experiment | Verifier |
|---|---|
| off W1 `assert s + t == t;` | ✗ postcondition `ensures Pos(s + t) == Pos(s) + Pos(t)` |
| off W1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Pos(s + t) == Pos(s) + Pos(t)` |
| off W1 `W1_concat(s[1..], t);` | ✗ postcondition `ensures Pos(s + t) == Pos(s) + Pos(t)` |

**W2 · R2's shape on a tree + W1:** for a `Rope` (a sequence stored as a tree of chunks, `Flat(r)`
read left to right), what the tree adds up along its nodes, `PosR(r)`, is `Pos(Flat(r))`. A `Cat`
needs the lemma on both halves, then W1 at exactly the two sequences `Flat(r)` unfolds to.

| Experiment | Verifier |
|---|---|
| off W2 `W2_tree(a);` | ✗ postcondition `ensures Pos(Flat(r)) == PosR(r)` |
| off W2 `W2_tree(b);` | ✗ postcondition `ensures Pos(Flat(r)) == PosR(r)` |
| probe `assert Pos(Flat(r)) == Pos(Flat(a)) + Pos(Flat(b));` | ✗ unknown |
| off W2 `W1_concat(Flat(a), Flat(b));` | ✗ postcondition `ensures Pos(Flat(r)) == PosR(r)` |

The probe before the W1 call is the gap: both halves are known, but `Pos` of the concatenation is
not yet the sum of the two.

**W3 · R3 + R4:** a lemma about a recursive function whose `ensures` is about a slice,
`From(s, lo) == Pos(Items(s)[lo..])`, where the compiled `From(s, lo)` counts the positive values at
positions `lo` and after. The slice equation goes, bare, into a lemma with an empty body (R3's first
probe), called at the sequences the unfolding produces: `Items(s)` is `[s.head] + Items(s.tail)`.
The lemma on `s.tail`, at `From`'s recursive call, is already known from automatic induction (R4):
the probe.

| Experiment | Verifier |
|---|---|
| probe `assert From(s.tail, lo - 1) == Pos(Items(s.tail)[lo - 1..]);` | ✓ known |
| off W3 `W3_drop(s.head, Items(s.tail), lo);` | ✗ postcondition `ensures From(s, lo) == Pos(Items(s)[lo..])` |

`QueryOk` combines all of them: the cache lemma on `l` (W2's shape, with two caches) for the bounds,
the slicing lemma (W3) at `ToSeq(l)`, `ToSeq(r)`, and in the across case the Sum helper (W1) at the
two slices `Query`'s calls are about; the facts about `Query` on the children come from R4.

## Traps

- **`{:induction false}` on your helpers.** Dafny's automatic induction would make the calls on the
  children in the cache lemma by itself (measured: it then verifies with only the Sum-helper call),
  and the call on `a[1..]` in the Sum helper. Put the attribute on both, so every induction
  hypothesis is a call you write. The Sum-helper call in the cache lemma, and the two R1 steps in
  the Sum helper, are needed either way.
- **`QueryOk` itself has no `{:induction false}`.** Its empty body fails anyway, so the attribute is
  not needed to make the stub fail; automatic induction then supplies `QueryOk` on the children at
  each recursive call of `Query` (R4). You may still write those calls.
- **`Query` is given.** It is the algorithm, frozen: it answers a whole node from the cache and
  splits a range at `Size(l)`. Only the proof is yours. A proof cannot change what `Query` computes,
  so the cache and the range decomposition are part of every solution.
- **The cache lemma is needed for the bounds, not only for the sums.** The code knows `m = Size(l)`;
  the slices `ToSeq(l)[lo..m]` and `ToSeq(r)[0..hi - m]` need `m == |ToSeq(l)|`. Without the cache
  lemma on `l`, they are out of range.
- **Guard the Sum-helper call with `lo < m < hi`.** Outside the across case its slices are out of
  range. The whole node satisfies the guard too, since each child holds at least one leaf, so it
  needs no case of its own.
- **Assert the slice equations in the slicing lemma's body.** With an empty body, the three
  equations verify on the default run but fail under one solver seed in 32 (`--boogie
  /randomSeed:30`); with one `if <condition> { assert …; }` per equation they pass on all 32. Asserted
  inside `QueryOk` instead, one per case of `Query`, next to everything else it knows, they run out
  of resource.
- **Write the slices the way `Query`'s calls produce them.** `Query(l, lo, m)` is about
  `ToSeq(l)[lo..m]` and `Query(r, 0, hi - m)` about `ToSeq(r)[0..hi - m]`. With the across equation
  written `a[lo..] + b[..hi - |a|]`, the lemma verifies but `QueryOk` fails: `s[lo..|s|]` and
  `s[lo..]` are different terms to the verifier.
- **Never put `Sum` around a slice in a lemma with an empty body** (R3's second probe: out of
  resource). State bare sequence equations; `Sum` of equal sequences is free.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a first-element function on `s + t` | `assert (s + t)[1..] == s[1..] + t;` (empty `s`: `assert s + t == t;`) | R1 |
| `G(s + t)` from `G(s)` and `G(t)` | a helper by induction on `s` with `{:induction false}`: the R1 steps plus the call on `s[1..]` | W1 |
| the meaning of a cached field | a lemma `requires Inv(t) ensures Cache(t) == F(Abs(t))`, calling itself on each child | R2 |
| a cache lemma on a tree whose abstraction is `Abs(l) + Abs(r)` | the lemma on `l` and on `r`, then the concatenation helper at `Abs(l)`, `Abs(r)` | W2 |
| `F` of a slice from `F` of an equal sequence | `assert X == Y;` first, or a lemma that gives `X == Y` | R3 |
| slices of `a + b` | a lemma with bare equations, each asserted under its condition: inside `a`, inside `b` (shift by `\|a\|`), across `a[lo..\|a\|] + b[0..hi - \|a\|]` | R3, W3 |
| the lemma on smaller arguments, for a lemma about a recursive function | nothing: automatic induction adds it (no `{:induction false}`) | R4 |
| a slice lemma about a recursive function | the bare slice lemma at the terms the unfolding produces | W3 |
| the across case of a range split at `m` | `if lo < m < hi { Concat(s[lo..m], u[0..hi - m]); }` | W1, W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

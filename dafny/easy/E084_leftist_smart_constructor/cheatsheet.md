# E084 · Leftist smart constructor: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, a `datatype` with named fields
(`datatype D = A | B(x: int, …)`, read as `d.x`), discriminators `d.B?`, `match`, and multisets
(`multiset{x}`, `m1 + m2`). **New here:** a datatype that caches a value in a field, a
representation invariant (a ghost predicate) that checks the cache, a smart constructor that
fills the cache, and an `if-then-else` that picks the order of two children.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E084` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value built on that path (one branch of an `if`) breaks that `ensures` | fix that branch, or add the `requires` the `ensures` depends on |
| Related location: this proposition could not be proved | points into the body of a predicate (`Valid`, `Leftist`) at the conjunct that fails for the value built | change the value so that conjunct holds: the other child order, or the right cached number |
| destructor 'len' can only be applied to datatype values constructed by 'Cons' | a field `s.len` is read where `s` may be the other constructor (`Nil`, `E`) | read it through the total function (`Len(s)`, `Rank(h)`), or guard it with `s.Cons?` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Make`

Statement: `datatype Heap = E | T(rank: nat, key: int, left: Heap, right: Heap)` is a binary tree
whose nodes cache their **rank**, the number of nodes on the right spine (go right until `E`).
`Rank(h)` reads the cache (`0` for `E`). The invariant `Leftist(h)` checks at every node that
`Rank(right) <= Rank(left)` and that the cached rank is `Rank(right) + 1`. `Elems(h)` is the
multiset of keys. `Make(k, a, b)` must return a node with key `k` and children `a` and `b`, in the
order that keeps `Leftist`, with the right rank cached, given that `a` and `b` are `Leftist`.
The `ensures` on
`(left, right)` says that the children are `a` and `b` themselves, in one of the two orders; which
order is your choice. Keys are not ordered in this problem.

### Reading the cache

**R1 · reading a cached field through a total function** changes the **goal list**. The
destructor `s.len` adds the goal `s.Cons?`: `Nil` has no `len` field. A function that may be given
`Nil` reads the cache through `Len(s)`, which answers `0` for `Nil` (as `Rank(h)` answers `0` for
`E`). `Len` returns whatever number is stored. It does not count, so on a cell whose cache is
wrong it gives the wrong number. Placeholders: the counted list
`datatype CList = Nil | Cons(len: nat, head: int, tail: CList)`, and `R1_Two(s) = Len(s) + 2`.

| Experiment | Verifier |
|---|---|
| probe `assert s.len >= 0;` | ✗ "destructor 'len' can only be applied to datatype values constructed by 'Cons'" |
| probe `assert Len(Cons(5, 1, Nil)) == 5;` | ✓ known |

The second probe: a one-cell list whose cache says 5 has `Len` 5. Nothing about the type stops a
wrong cache; that is the invariant's job (R2).

### The invariant that checks the cache

**R2 · a representation invariant** (a `ghost predicate` that checks the cache) changes the
**context**. `Valid(s)` holds when every cell's cache is the cache below it plus 1:
`s.len == Len(s.tail) + 1`, all the way down. Under `requires Valid(s)` the verifier may use that
fact at `s`, and `Valid(s.tail)` for the cells below. A value with a wrong cache is still a
`CList`, but not a `Valid` one. Placeholders: a lemma `R2_cache(s)` for a `Cons` cell `s`.

| Experiment | Verifier |
|---|---|
| off R2 `requires Valid(s)` | ✗ postcondition `ensures Len(s) == Len(s.tail) + 1` |
| probe `assert Valid(Cons(1, 7, Nil));` | ✓ known |
| probe `assert Valid(Cons(5, 7, Nil));` | ✗ unknown |

`Leftist` is the same kind of predicate with two checks per node: the cache (`n == Rank(r) + 1`)
and a shape condition (`Rank(r) <= Rank(l)`).

### Building a node

**R3 · a smart constructor** changes the **goal list** of its callers. Instead of building a cell
with `Cons(n, x, s)` and proving `n` right each time, they call a function that computes the
cache, and its `ensures Valid(…)` is all they need. Its own goals: the new cell's cache must be
what `Valid` checks, `Len(s) + 1`, and the rest of the list must be `Valid` already, which is the
`requires`. Placeholders: `R3_Push(x, s)` puts `x` in front of `s`.

| Experiment | Verifier |
|---|---|
| off R3 `requires Valid(s)` | ✗ postcondition `ensures Valid(R3_Push(x, s))` |
| probe `assert Valid(Cons(Len(s), x, s));` | ✗ unknown |
| probe `assert Valid(Cons(Len(s) + 1, x, s));` | ✓ known |

The first probe caches the old length: a stale cache, and `Valid` fails. The cache must be
computed from the part that is already right.

### Choosing the order

**R4 · `if c then e1 else e2`** in a function body changes the **context** of each branch: `c` is
known in `e1` and `!c` in `e2`, and each branch is proved against every `ensures` on its own. That
is how a function picks an order: compare first, then build the result in the order the `ensures`
wants. A multiset ignores order, so a swapped branch keeps a multiset `ensures` with no step.
Placeholders: `R4_Sort2(x, y)`, the pair `(x, y)` in increasing order.

| Experiment | Verifier |
|---|---|
| probe `assert multiset{y, x} == multiset{x, y};` | ✓ known |
| off R4 `if y < x then (y, x) else` | ✗ postcondition `ensures R4_Sort2(x, y).0 <= R4_Sort2(x, y).1` |
| probe `assert x <= y;` | ✓ known |

The last probe sits in the `else` branch: `!(y < x)`, so `x <= y`, is known there. Without the
step only `(x, y)` is left, and the order `ensures` fails when `y < x`.

### Worked combinations

**W1 · R1 + R3 + R4:** a `Pair(long, short)` of counted lists with the invariant `PairOk`: both
lists `Valid`, and `Len(short) <= Len(long)` (compared through the caches, R1). Its smart
constructor `W1_MkPair(s, t)` (R3) compares the two cached lengths and puts the lists in the order
`PairOk` wants (R4). The multiset `ensures` holds in both orders with no step.

| Experiment | Verifier |
|---|---|
| off W1 `requires Valid(s) && Valid(t)` | ✗ postcondition `ensures PairOk(W1_MkPair(s, t))` |
| off W1 `if Len(s) < Len(t) then Pair(t, s) else` | ✗ postcondition `ensures PairOk(W1_MkPair(s, t))` |

Without the `requires`, both branches fail (the parts may have wrong caches). Without the `if`,
only `Pair(s, t)` is left and the length condition fails. `Make` is W1 for a tree node: the
comparison decides which child goes right, and the node also caches a number (R3), computed from
the right child.

## Traps

- **`.rank` on a child fails.** A child may be `E`, which has no `rank` field: "destructor 'rank'
  can only be applied to datatype values constructed by 'T'". Use `Rank(a)`.
- **The cache comes from the RIGHT child, after the choice.** `Leftist` checks
  `n == Rank(r) + 1` for the child that ends up on the right. Caching the left child's rank gives
  "a postcondition could not be proved" with the related location `n == Rank(r) + 1`.
- **Never swapping fails.** `T(Rank(b) + 1, k, a, b)` is right only when `Rank(b) <= Rank(a)`;
  otherwise the related location is `Rank(r) <= Rank(l)`.
- **A node with a wrong cache is still a `Heap`.** `T(0, k, a, b)` type-checks; only `Leftist`
  rejects it. `Rank` trusts the stored number (R1).
- **Ties go either way.** When `Rank(a) == Rank(b)` both orders keep `Leftist`; comparing with
  `<=` or `<` both verify.
- **The checker cannot see running time.** `Make` is constant-time because `Rank` reads the cache;
  that is the point of caching. A body that recomputes ranks by walking the right spine would be
  slower, and would also need a lemma to connect it to `Rank`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a cached field that may be absent | a total function `if s.Nil? then 0 else s.len`; here `Rank(h)` | R1 |
| check the cache | a `ghost predicate` with `n == Rank(r) + 1` at every node | R2 |
| use the invariant of the parts | `requires Valid(s)` (here `Leftist(a) && Leftist(b)`) | R2, R3 |
| build a node with the right cache | `T(Rank(r) + 1, k, l, r)`: the cache from the right child | R3 |
| pick the order of two children | `if <compare the ranks> then T(…, a, b) else T(…, b, a)` | R4 |
| a multiset in either order | nothing: `multiset{k} + Elems(b) + Elems(a)` equals it with `a`, `b` swapped | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` (in a function body: `assert F; e`) | |

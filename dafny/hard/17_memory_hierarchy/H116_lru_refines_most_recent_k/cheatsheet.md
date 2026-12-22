# H116 · LRU refines most-recent-k: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with several results, `requires`/`ensures`, datatypes with
ghost fields (E062), sequences and slices `s[..k]`, sets and maps (`m[k := v]`, `m - {k}`,
`m.Keys`), lemmas by induction with `{:induction false}` (E017), and M201's LRU cache with its
`Without` helper. **New here:** a refinement proved in two layers through a ghost replay
function, a representation invariant you design (the spec only says what it must imply), set
extensionality for sets of sequence elements, the size of such a set, splitting a recursive
function at a slice, keeping "no duplicates" through a filter, moving a membership through a set equality, and forall statements that
prove a set equality member by member.

**The model.** An **LRU** (least recently used) cache with room for `cap` entries keeps the
`cap` keys used most recently; when a new key arrives and the cache is full, it **evicts** (drops)
the key whose last use is oldest. A **hit** is a Get of a cached key, a **miss** a Get of a key
that is not cached. The implementation keeps `data` (key to value) and the **recency list**
`order` (the cached keys, most recently used first, so the victim is its last key). The ghost
field `trace` lists every key touched by a Get hit or a Put, oldest first; `latest` maps each key
to the value last Put under it. The spec has no list in it:

- `Elems(s)`: the set of elements of the sequence `s`.
- `LastUse(t, k)` (for `k in t`): the index of the last `k` in `t`; its ensures say so.
- `MostRecent(t, cap)`: the keys `k` of `t` with `|Elems(t[LastUse(t, k) + 1..])| < cap`, that
  is, fewer than `cap` **different** keys used after `k`'s last use.
- `Refines(c)`: `c.data.Keys == MostRecent(c.trace, c.cap)`, and each cached value is
  `c.latest`'s value.

An example with `cap = 2` and trace `[1, 2, 1, 3]`. After the last 3 no key is used (0 < 2);
after the last 1, only 3 (1 < 2); after the last 2, the keys 1 and 3 (2, not < 2). So
`MostRecent = {3, 1}`. The replayed list (the given function `Recency`) is `[3, 1, 2]`, and its first
two keys are `{3, 1}`: that agreement is the bridge (milestone 5).

**The two layers.** Layer 1: `Recency(t)` replays the trace with M201's move-to-front
(`Recency(t + [k]) == [k] + Without(Recency(t), k)`), and Valid says `order` is its first `cap`
keys, `Top(Recency(trace), cap)`. Get and Put move `k` to the front of the *cut* list, and
TopCommutes says that cutting first changes nothing. Layer 2: the position of `k` in
`Recency(t)` is the number of different keys used after its last use (BeforeRecency and
DistinctCard), so "among the first `cap`" is exactly MostRecent's condition (TopIsMostRecent).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H116` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path the known facts do not give that `ensures` | the lemma call, recursive call or `assert` that supplies the missing fact |
| Related location: this proposition could not be proved | points into `Valid`, `Refines` or `NoDup` at the line that fails | the step that supplies that line (a TopCommutes or TopIsMostRecent call, a missing Valid line) |
| a precondition for this call could not be proved | a lemma's `requires` is not known at the call (`n > 0`, `NoDup(r)`, `k in s`) | a Valid line (`cap > 0`), a RecencyFacts call, or an R6 assert before the call |
| value does not satisfy the subset constraints of 'nat' | an `int` (here `c.cap`) is passed where a `nat` is expected (`Top`, `TopIsMostRecent`) | a fact `c.cap > 0` known before that point: Valid's first line |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q` does not prove `Q` for an arbitrary element | a lemma call or an R6 assert inside the body |
| Verification out of resource (Get) | the verifier gave up within the limit; here, it searched for a fact that is not there | the missing Valid line or lemma call (Traps) |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | a method body (here Get's, as in the stub) returns without giving the out-parameter a value; it comes with the postcondition errors | assign every out-parameter on every path (`r := None;` on a miss) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` on a ghost field (`trace`, `latest`) made its branches ghost | branch on `data` and `order` only |

---

## Part 1 · `Valid` (milestones `WithoutFacts`, `RecencyFacts`, `TopCommutes`, `BeforeRecency`, `DistinctCard`, `TopIsMostRecent`)

Statement: none of its own. `Valid` is the representation invariant: the spec requires it of every
input and ensures it of every output, and `New` must establish it. It must say enough about
`order` that Get and Put can be proved to keep `Refines`, while every compiled value comes from
`cap`, `data` and `order`. The milestones are optional lemmas over it; your own helpers (the
SKELETON names three) go next to them.

### Induction on the prefix

**R1 · a recursive call at the prefix, `L(t[..|t| - 1]);`** changes the **context**: the lemma's
`ensures` at the prefix (the induction hypothesis) becomes known. With `{:induction false}` the
verifier assumes nothing about smaller arguments until you make the call. RecencyFacts and
BeforeRecency peel off the trace's last key this way, because `Recency` does. Placeholders:
`t: seq<int>`, the guide's `Rev`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Rev(t[..\|t\| - 1])\| == \|t\| - 1;` | ✗ unknown |
| off R1 `R1_len(t[..\|t\| - 1]);` | ✗ postcondition `ensures \|Rev(t)\| == \|t\|` |

**R2 · `assert Vals(t) == Vals(p) + {x};`** changes the **context**. For `p` the prefix and `x`
the last element, the verifier knows `t == p + [x]` and that `x` is a member, but it does not
split the *set* of elements by itself. The assert makes it compare the two sets member by member
(set extensionality); afterwards the hypothesis about `p` carries over to `t`. RecencyFacts needs
it for `Elems(t)`, BeforeRecency for the keys after `k`'s last use. Placeholders: `Vals` for
`Elems`, `p, x` the prefix and last element.

| Experiment | Verifier |
|---|---|
| probe `assert t == p + [x];` | ✓ known |
| probe `assert x in Vals(t);` | ✓ known |
| off R2 `assert Vals(t) == Vals(p) + {x};` | ✗ postcondition `ensures Vals(Rev(t)) == Vals(t)` |

### Splitting at a slice

**R3 · `assert s[1..][..n - 1] == s[..n][1..];`** changes the **context**. To split a function
that peels off the first element (`Pos` here, `Without` in the exercise) at `n`, the recursive
call gives the split of `s[1..]` at `n - 1`, while the goal unfolds `s[..n]` by one element. The
assert tells the verifier that `s[1..]` cut at `n - 1` is `s[..n]` without its first element
(sequence extensionality). The other half, `s[1..][n - 1..] == s[n..]`, it sees by itself.
TopCommutes needs this split of `Without` when the list is longer than `n`. Placeholders:
`s: seq<int>`, `n <= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert s[1..][n - 1..] == s[n..];` | ✓ known |
| off R3 `assert s[1..][..n - 1] == s[..n][1..];` | ✗ postcondition `ensures Pos(s) == Pos(s[..n]) + Pos(s[n..])` |

### Counting the elements

**R4 · `assert Vals(s) == {s[0]} + Vals(s[1..]);`** changes the **context**, and with it the size.
The size of a set is known only for set expressions the verifier sees (ANNOTATION_EFFECTS:
`|S + {x}| == |S| + 1` for `x !in S`). Once `Vals(s)` is written as `{s[0]}` plus the tail's set,
and `s[0]` is not in the tail, `|Vals(s)|` is one more than the tail's. DistinctCard is this with
`NoDup` for `Inc`. Placeholders: `s` strictly increasing.

| Experiment | Verifier |
|---|---|
| probe `assert s[0] !in Vals(s[1..]);` | ✓ known |
| off R4 `assert Vals(s) == {s[0]} + Vals(s[1..]);` | ✗ postcondition `ensures \|Vals(s)\| == \|s\|` |

### Proving a set equality member by member

**R5 · `forall x | R(x) ensures Q(x) { L(x); }`** changes the **context**: it proves `Q(x)` for an
arbitrary `x` (the body calls a per-element lemma at that `x`), then `forall x :: R(x) ==> Q(x)`
is known, and a set equality follows member by member. TopIsMostRecent uses two: one over
`k in t` (MostRecent's `LastUse(t, k)` needs `k in t`) and one over the members of the cut list.
Placeholders: `PosMem`, a per-element lemma about `Pos`.

| Experiment | Verifier |
|---|---|
| off R5 `PosMem(s, x);` | ✗ forall postcondition `ensures x in Pos(s) <==> x in s && x > 0` |

**R6 · `assert x in Vals(b);`** changes the **context**. From `Vals(a) == Vals(b)` and `x in b`
the verifier does not conclude `x in a` by itself: the set equality is used only at terms already
in the proof. Writing the term `x in Vals(b)` (or `x in Vals(a)`) puts it in. TopIsMostRecent
needs it twice, in each direction of `Elems(Recency(t)) == Elems(t)`. Placeholders:
`a b: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert x in Vals(a);` | ✓ known |
| off R6 `assert x in Vals(b);` | ✗ postcondition `ensures x in a` |

### No duplicates through a filter

**R8 · `assert s[0] !in s[1..];`** changes the **context**. A filter that peels off the first
element (`Pos` here, `Without` in the exercise) builds `[s[0]] + (filtered tail)`. The recursive
call at the tail gives that the filtered tail has no duplicates and which values it holds, and
the tail `s[1..]` itself having no duplicates is known as well. What the verifier does not find
is that the head is not in the tail; once asserted, the membership line at the tail says it is
not in the filtered tail either, and "no duplicates" survives the cons. WithoutFacts' `NoDup`
line needs it, under `if NoDup(s)`. Asserting `NoDup(s[1..])` instead fixes nothing: that is
already known (the first probe). Placeholders: `Distinct` for `NoDup`, `Pos` for `Without`.

| Experiment | Verifier |
|---|---|
| probe `assert Distinct(s[1..]);` | ✓ known |
| probe `assert s[0] !in Pos(s[1..]);` | ✓ known |
| off R8 `assert s[0] !in s[1..];` | ✗ postcondition `ensures Distinct(s) ==> Distinct(Pos(s))` |

### Worked combination

**W1 · R2 + R4:** two layers bridged by lemma calls. The set of values of `Rev(t)` has `|t|`
members: R2's lemma moves from `Rev(t)` to `t`, R4's counts `t`. TopIsMostRecent bridges the
same way, calling RecencyFacts, BeforeRecency and DistinctCard.

| Experiment | Verifier |
|---|---|
| off W1 `R2_vals(t);` | ✗ postcondition `ensures \|Vals(Rev(t))\| == \|t\|` |
| off W1 `R4_card(t);` | ✗ postcondition `ensures \|Vals(Rev(t))\| == \|t\|` |

## Part 2 · `New`

Statement: return an empty cache of capacity `cap` with an empty trace and an empty `latest` map,
satisfying Valid and Refines. No new construct: with `Valid` written, the one-line body verifies
(`Recency([])` is `[]`, and `MostRecent([], cap)` has no member). New is in the spec so that
`Valid` cannot be `false`: some cache must satisfy it.

## Part 3 · `Get`

Statement: on a hit, return `Some(c.data[k])`, append `k` to the trace and keep `latest`; on a
miss, return `None` and `c` itself (ghost fields included). Both keep Valid and ensure Refines.

**R7 · a lemma call in a method, after building a datatype with a ghost field,** changes the
**context**: the lemma's `ensures` at the new value become known. Compiled code may write a ghost
field (`seen` here, `trace` and `latest` in the exercise) but never read it, and a lemma call is
ghost, so it may mention the ghost fields. Get calls TopIsMostRecent at the old state (for the
miss) and at the new one (for the hit). Placeholders: `Hist(newest, seen)`, a compiled list and a
ghost list.

| Experiment | Verifier |
|---|---|
| off R7 `R1_len(h'.seen);` | ✗ postcondition `ensures h'.newest == Rev(h'.seen) && \|h'.newest\| == \|h'.seen\|` |

## Part 4 · `Put`

Statement: store `v` under `k`, append `k` to the trace and set `latest[k := v]`, evicting the
least recently used key when `k` is new and the cache is full. Keeps Valid and ensures Refines.

### Worked combination

**W2 · R7 with a branch:** both branches build a new value, and one lemma call after the `if`, at
the new value, serves both. Put calls RecencyFacts, TopCommutes and WithoutFacts before its `if`
(at the old state) and TopIsMostRecent after it (at the new one).

| Experiment | Verifier |
|---|---|
| off W2 `R2_vals(h'.seen);` | ✗ postcondition `ensures h'.newest == Rev(h'.seen) && Vals(h'.newest) == Vals(h'.seen)` |

## Traps

- **`{:induction false}`.** The inductive milestones carry it (TopIsMostRecent is not inductive), which turns off Dafny's automatic induction:
  each induction hypothesis is a recursive call you write (R1). A helper of your own without it
  may be proved by Dafny's own induction: the Before-commutes-with-Without helper and the index
  helper verify with empty bodies then. The Without split and DistinctCard still fail with
  empty bodies.
- **Valid's first line goes first.** `Top` takes a `nat`, and each line of a predicate is checked
  assuming only the lines above it. Without `c.cap > 0` above the order line, that line reports
  "value does not satisfy the subset constraints of 'nat'".
- **Out of resource means a missing fact here.** Without Valid's values line, or Get without its
  second TopIsMostRecent call or its WithoutFacts call, the verifier reports no error but
  "Verification out of resource": it searches for a proof that does not exist with what it knows.
  Look for the missing line before raising any limit.
- **Refines(c) is not in the requires.** Only Valid(c) is. The miss path returns `c`, so Get
  calls the bridge at the old state too.
- **A miss changes nothing.** Recording the miss in the trace (`c.(trace := c.trace + [k])`) gives
  one error, at Get's `Valid(c')` (related location: Valid's order line). The `c' == c` clause
  below it is false too, but a failed `ensures` is assumed afterwards, so only the first one is
  reported.
- **No `if` on a ghost field.** Choosing the branch by `|c.trace|` instead of `|c.order|` makes
  the branches ghost: "assignment to non-ghost variable is not allowed in this context, because
  the statement is in a ghost context".
- **The verifier does not split or count sets of sequence elements by itself** (R2, R4), and a
  set equality moves a membership only at a term it has seen (R6).
- **`order` is yours.** The spec constrains only `data`, `trace` and `latest`. Keeping the whole
  trace in `order` and recomputing the cached keys from it would be correct but would grow
  without bound, and would need its own proof against MostRecent: the spec cannot forbid it.
  Keep the recency list.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the prefix | `if \|t\| > 0 { L(t[..\|t\| - 1]); … }` with `{:induction false}` | R1 |
| the elements of `p + [x]` | `assert Elems(t) == Elems(p) + {x};` | R2 |
| split a front-peeling function at `n` | recursive call at `s[1..], n - 1`, then `assert s[1..][..n - 1] == s[..n][1..];` | R3 |
| size of a duplicate-free sequence's set | recursive call at `s[1..]`, then `assert Elems(s) == {s[0]} + Elems(s[1..]);` | R4 |
| a fact for every member | `forall k \| k in t ensures Q(k) { L(k); }` | R5 |
| move `x in b` across `Elems(a) == Elems(b)` | `assert x in Elems(b);` | R6 |
| no duplicates after a front-peeling filter | recursive call at `s[1..]`, then `if NoDup(s) { assert s[0] !in s[1..]; }` | R8 |
| a lemma about the new state | build `c' := Cache(…)`, then `L(c'.trace, …);` | R7 |
| one call serving both branches | the lemma call after the `if`, at the new state | W2 |
| the replayed recency list | `Recency(t + [k]) == [k] + Without(Recency(t), k)` (unfolds by itself) | |
| induction on the tail | `if \|s\| > 0 { L(s[1..]); … }` with `{:induction false}` (Without, Before peel the front) | |
| the representation invariant | four lines: their roles are in Valid's SKELETON, the lines themselves in hint H3 at the end of `problem.dfy` | |
| try a checkpoint | copy the file, undo one step, `tools/check-file <copy>` | |

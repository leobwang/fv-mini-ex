# M110 · A sharding functor over any map implementation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the line marked `// ◀ Rn` (or the
lemma **Rn**) there; R1, R2, R3 and R6 all live in the functor `TwoCounters`. Toggle its step and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E102 (abstract module, `refines`, bodiless functions with `ensures`, a refining
declaration repeats the signature with the same parameter names), M105 (a hidden predicate passed
as a token) and Dafny basics: functions, lemmas, sequences (`s[i]`, `s[i := x]`, `[a, b]`) and maps
(`m[k]`, `m[k := v]`, `m - {k}`, `m.Keys`, `k in m`). **New here:** an abstract import
`import B : Spec` (a module parameter), a functor (an abstract module that implements a spec on top
of such a parameter), a bodiless function as a further parameter, instantiating a functor
(`import B = Impl`) and nesting it, guarding the indexing in a function that has no `requires`,
and a map comprehension with a finite domain.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M110` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: an `ensures` in `MapSpec`) | one of your bodies in `Sharded4` does not meet the `MapSpec` contract it inherits | fix that body, or `Inv`/`Interp` if every body looks right |
| a postcondition could not be proved on this return path (at a frozen lemma's `{}`) | `Locality` or `Placement` fails: an operation touches the wrong shard; or `Authority` fails: `Interp` does not take key `k` from shard `H(k)` alone | fix the operation the clause mentions, or `Interp` for `Authority` |
| function precondition could not be proved (related location: `requires Inv(m)` in `MapSpec`) | a call `B.Put`, `B.Remove` or `B.Get` needs `B.Inv` of the shard, and your `Inv` does not give it (R1, R2) | add "every shard satisfies `B.Inv`" to `Inv` |
| index out of range | an `m[i]` that the verifier cannot show is in range for every `m` | the length in `Inv`, or a guard to the left of the indexing (R6) |
| element might not be in domain | a map lookup `M[k]` with `k in M` not known | put `k in M` as a conjunct before the lookup |
| the result of a map comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'k' (resolution error) | no condition on `k` in the comprehension bounds it by a fixed finite set (R7) | add the conjunct `k in Keys(m)`, a union of key sets |
| Related location: refining module (after a resolution error) | the same error, found again while Dafny builds `ShardedBox` from `Sharded4` | fix the one line it points to |
| a refining function is not allowed to add preconditions | a `requires` added after `// END SPEC`, between a frozen signature and its body | delete it; guard inside the body instead (R6) |

---

## Part 1 · `Inv`

Statement: `Inv(m)` is the invariant of a sharded map `m`, a sequence of `B.M` values (the shards).
`MapSpec` requires it of every operation and makes every operation preserve it. Every operation
reads `m[H(k)]`, and `B`'s operations have their own invariant `B.Inv`.

### A module parameter

**R1 · `import Base : ParitySpec` inside an abstract module** changes the **context**. `Base` is a
module **parameter**: it stands for any module that refines `ParitySpec`, chosen later. Inside the
functor, `Base.P` is a type with no description at all, and `Base`'s functions are known only by
their contracts. So every fact about `Base` comes from an `ensures`, and every call must meet
`Base`'s `requires`: `Base.Ok` is a token, as `Ok` was in M105. Only an abstract module may have
such an import. Placeholders: `ParitySpec` with `Ok`, `Even`, `Start` (`ensures Ok(Start()) &&
Even(Start())`) and `Tick` (`requires Ok(p)`, `ensures Ok(Tick(p)) && Even(Tick(p)) == !Even(p)`).

| Experiment | Verifier |
|---|---|
| off R1 `requires Base.Ok(q)` | ✗ precondition `ensures Base.Even(Base.Tick(Base.Tick(q))) == Base.Even(q)` |
| probe `assert Base.Even(Base.Start());` | ✓ known |
| probe `assert Base.Even(q);` | ✗ unknown |

In the exercise `B` is `Base`: inside `Sharded4` you do not know that `B.M` is a map, and `B.Put`,
`B.Remove` and `B.Get` each `requires B.Inv` of the shard you pass.

### A functor

**R2 · `abstract module TwoCounters refines ParitySpec` with bodies that call `Base`** changes the
**goal list**: each body is checked against the `ensures` it inherits from `ParitySpec`, using only
`Base`'s contracts. `Base`'s `requires` become goals inside those bodies, at every call, and the
only thing that can supply them is the functor's own invariant. So `Ok` must say that every `Base`
counter it holds satisfies `Base.Ok`. Placeholders: `TwoCounters` with `type P = seq<Base.P>` (two
counters), `Even(p)` (the sum of the two counts is even), `Start()` (two `Base.Start()`s) and
`Tick(p)` (tick the counter in lane `Lane()`).

| Experiment | Verifier |
|---|---|
| off R2 `&& forall i :: 0 <= i < 2 ==> Base.Ok(p[i])` | ✗ precondition `p[Lane() := Base.Tick(p[Lane()])]` |

The error points at the call `Base.Tick(…)` in `Tick`'s body, with the related location `requires
Ok(p)` in `ParitySpec`: that is `Base`'s `requires`, reached through the parameter. In the exercise
the same error appears at `B.Put`, `B.Remove` and `B.Get` (three errors) when `Inv` gives only the
length.

### A function as a parameter

**R3 · a bodiless `function Lane(): nat ensures Lane() < 2` in the functor** changes the **context**
of every body there: `Lane()` is known only by its `ensures`, exactly like a function of `Base`.
Each instance gives it a body, which is checked against that `ensures` (R4).

| Experiment | Verifier |
|---|---|
| off R3 `ensures Lane() < 2` | ✗ index `p[Lane() := Base.Tick(p[Lane()])]` |

In the exercise `H(k)` is `Lane()`: `ensures H(k) < 4` is all `Sharded4` knows about it, so `m[H(k)]`
is in range only when `Inv` gives `|m| == 4`.

## Part 2 · `Interp`

Statement: `Interp(m)` is the abstraction function: the one map from keys to values that the four
shards together stand for. `MapSpec`'s contracts are stated with it, so it decides what every
operation must do. It has no `requires` and cannot get one.

### Guarding the indexing in a total function

**R6 · a function with no `requires` that indexes a sequence** changes the **goal list**: `p[0]`
must be in range for **every** `p`, not only for the ones that satisfy `Ok`. A refining function
cannot add a `requires`, so the guard is a conjunct to the **left** of the indexing: `A && B` is
checked with `A` assumed while checking `B`. (`if |p| == 2 then … else …` works the same way.)

| Experiment | Verifier |
|---|---|
| off R6 `&& \|p\| == 2` | ✗ index `&& Base.Even(p[0]) == Base.Even(p[1])` |

That row is two errors on the same line, one for `p[0]` and one for `p[1]`.

### A map comprehension with a finite domain

**R7 · `map k | k in a.Keys + b.Keys && … :: e`** changes the **goal list**. A `map` comprehension
must have a finite domain, and Dafny accepts it only when the conditions on `k` bound `k` by a
finite collection that does not itself depend on `k`. `k in Pick(a, b, k)` does depend on `k`, so on
its own it is rejected before verification; adding `k in a.Keys + b.Keys` (the union of the two key
sets) bounds it. Then a key is in the result exactly when all the conditions hold, so a key that
sits in the "wrong" map is simply not there. Placeholders: `Pick(a, b, k)` is `a` when `k` is a
multiple of 3, else `b`; `R7_Split(a, b)` takes the multiples of 3 from `a` and the rest from `b`.

| Experiment | Verifier |
|---|---|
| probe `ghost function R7_Unbounded(a: map<int, int>, b: map<int, int>): map<int, int> { map k \| k in Pick(a, b, k) :: Pick(a, b, k)[k] }` | ✗ unknown: rejected before verification, "the result of a map comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'k'" |
| probe `ghost function R7_Swapped(a: map<int, int>, b: map<int, int>): map<int, int> { map k \| k in Pick(a, b, k) && k in a.Keys + b.Keys :: Pick(a, b, k)[k] }` | ✓ known: the bounding conjunct may come second |
| probe `assert 3 in R7_Split(map[], map[3 := 7]);` | ✗ unknown |
| probe `assert 4 in R7_Split(map[4 := 40], map[]);` | ✗ unknown |

The two failing asserts are false, not merely unknown: 3 is a multiple of 3, so only `a` counts for
it, and 4 is not, so only `b` does. `R7_lookup` shows the whole map on a concrete pair.

In the exercise the "two maps" are the four shards' maps `B.Interp(m[i])`, and the choice is
`H(k)`. The finite bound is a helper `Keys(m)`, the union of the four key sets; because it indexes
`m[0] … m[3]` and has no `requires`, it guards itself with `|m| == 4` (R6). The order of the
conjuncts does not matter for finiteness (`R7_Swapped`), but it matters for the index: putting
`k in Keys(m)` first also guards the `m[H(k)]` after it, since `Keys(m)` is `{}` unless `|m| == 4`.
Swapped, `k in B.Interp(m[H(k)]) && k in Keys(m)` gives one "index out of range" at `m[H(k)]`.

The frozen lemma `Authority` says what `Interp` must be: for **every** `m` with 4 shards (it
requires only `|m| == 4`, not `Inv`), `k` is in `Interp(m)` exactly when it is in shard `H(k)`'s
map, with that shard's value. So a key that another shard also holds must not show up through that
shard, and that is the job of the conjunct `k in B.Interp(m[H(k)])`.

## Part 3 · `Empty`

Statement: a map with four empty shards. Inside `Sharded4` the only `B.M` values you can make come
from `B`'s operations (R1), and `B.Empty()`'s `ensures` gives both `B.Inv` and an empty
`B.Interp`. Nothing new to learn here.

## Part 4 · `Put`

Statement: `Put(m, k, v)` stores `v` under `k`. Only shard `H(k)` changes (the frozen `Locality`
checks it), and it changes by `B.Put`: a sequence update `m[H(k) := …]`, as `TwoCounters`' `Tick`
updates its lane (R2, R3). The frozen `Placement` lemma checks the same thing in `Sharded16`, where
it can compute: key 6 goes to outer shard `6 / 4 % 4 == 1` and inner shard `6 % 4 == 2`.

### Instantiating a functor

**R4 · `module NatPair refines TwoCounters { import Base = NatParity … }`** instantiates the
functor and changes the **context** inside `NatPair`: `Base` is now `NatParity`, whose bodies are
visible, so the verifier can compute `Start()` and `Tick(Start())` there. The instance must give
`Lane` a body, and that body is checked against the functor's `ensures`. The functor's own bodies
are not proved again in the instance: they were proved once, for every possible `Base`.

| Experiment | Verifier |
|---|---|
| probe `1 +` | ✗ postcondition `ensures Lane() < 2` |
| probe `assert Base.Start() == 0;` | ✓ known |
| probe `assert Tick(Start()) == [1, 0];` | ✗ unknown |

The `1 +` probe joins the line below it, making `Lane()` return 2. In the exercise `ShardedBox` is
`NatPair`: `B = MapBox`, and `H(k) { k % 4 }` is checked against `ensures H(k) < 4`.

### Nesting a functor

**R5 · `import Base = NatPair`** nests the functor: the parameter is itself an instance of it, so a
state is a sequence of two sequences of two counters. This changes the **context** only through
unfolding: the verifier opens a nested function call only a level or so deep by itself, so a fact
two instances down needs its inner step named with an `assert`.

| Experiment | Verifier |
|---|---|
| off R5 `assert Base.Tick(Base.Start()) == [0, 1];` | ✗ postcondition `ensures Tick(Start()) == [[0, 1], [0, 0]]` |
| probe `assert !Even(Tick(Start()));` | ✓ known |

The probe needs no unfolding at all: it follows from the inherited `ensures` of `Start` and
`Tick`. In the exercise `Sharded16` is `PairOfPairs` (`B = ShardedBox`, so 4 × 4 = 16 shards), and
its `Placement` lemma verifies with `{}` once `Empty` and `Put` are right.

## Part 5 · `Remove`

Statement: `Remove(m, k)` deletes `k`: shard `H(k)` becomes `B.Remove` of itself, the others stay.
`Locality` checks the others. Nothing new to learn here.

## Part 6 · `Get`

Statement: `Get(m, k)` asks shard `H(k)`. `B.Get` already returns an `Opt.Option<int>`: `Option`
is declared in its own module `Opt`, which `MapSpec` imports, so `B`'s `Option` and `Sharded4`'s
are the same type. Nothing new to learn here.

### Worked combination

**W1 · R6 + R7:** merging two sparse vectors (maps from index to value), `a`'s value winning when
both have the index. The domain is the union of the key sets (R7). The lookup `b[k]` is guarded by
`if k in a … else`, and together with the domain condition that puts `k` in `b` (R6). Dafny's own
map union `+` keeps the **right** map's value when both maps have the key, so `W1_Merged(a, b)` is
`b + a`, and the lemma `W1_union` proves that with no steps.

| Experiment | Verifier |
|---|---|
| probe `assert W1_Merged(a, b) == a + b;` | ✗ unknown |
| probe `assert W1_Merged(map[1 := 10], map[1 := 20]) == map[1 := 20] + map[1 := 10];` | ✓ known |

`Interp` has W1's shape with four maps and the choice made by `H(k)`. Writing `Interp` as
`if |m| == 4 then B.Interp(m[0]) + … + B.Interp(m[3]) else map[]` instead goes wrong exactly where
W1 says: a later shard's value for `k` overrides shard `H(k)`'s, and nothing stops other shards
from holding `k`. With the reference `Inv` (four shards, each with `B.Inv`) that gives six
postcondition errors: `Put`, `Remove`, `Get` once per side of its `&&`, and `Authority` once per
`ensures`. Strengthening `Inv` so that every key sits in its own shard
(`forall i, k :: 0 <= i < 4 && k in B.Interp(m[i]) ==> H(k) == i`) removes the first four, but
`Authority` still gives its two: it is stated for every `m` with 4 shards, not only for those that
satisfy `Inv`.

Once `Inv` and `Interp` are right, every frozen `ensures` and lemma verifies with no proof and no
`assert`. For `Put`, the verifier proves the map equation `Interp(Put(m, k, v)) == Interp(m)[k := v]`
key by key: membership of a key `j` in the comprehension unfolds to `j in Keys(…)` and
`j in B.Interp(shard H(j))`; for `H(j) == H(k)` the shard is `B.Put(m[H(k)], k, v)`, whose `ensures`
gives its `B.Interp`, and for any other `j` the sequence update left shard `H(j)` unchanged.

## Traps

- **`Locality`, `Authority` and `Placement` are frozen tests with `{}` bodies.** `MapSpec`'s
  contracts alone would accept a "sharded" map that keeps every key in shard 0; `Locality` rules
  that out for `Put` and `Remove`, and `Authority` pins `Interp` to shard `H(k)`. If one fails, fix
  the body its clause mentions (for `Authority`, `Interp`), not the lemma.
- **Nothing checks which shards `Get` reads.** Under an `Inv` that keeps every key in its own shard,
  a `Get` that scans all four shards gives the same answers as `B.Get(m[H(k)], k)`, so no lemma can
  tell them apart. In a real store it would take every shard's lock; ask shard `H(k)` only.
- **One wrong body can make other tests pass.** A function's `ensures` is assumed wherever the
  function is used, even while its own body fails it. With `Put` still the stub `m`, the only error
  is at `Put`'s body: `Placement` does not fail. The body `m` and the assumed `ensures` together say
  `Interp(Empty()) == Interp(Empty())[6 := 60]`, a contradiction, and from it anything follows.
  Read the errors from the top, and run the file again after each fix.
- **The functor's bodies are proved once, in `Sharded4`.** An error in one of them is reported once,
  at that body, not once per instance. A wrong `Inv` breaks almost everything (the stub `true`
  gives twelve errors); fix `Inv` first.
- **Add no `requires` after `// END SPEC`.** The signatures are frozen, but a `requires` written
  between `// END SPEC` and the body still attaches to the function: `requires Inv(m)` on `Interp`
  gives "a refining function is not allowed to add preconditions". Guard inside the body (R6).
- **`Option` lives in module `Opt` on purpose.** A datatype declared inside `MapSpec` would be copied
  into every refinement as a different type, and `Get`'s body `B.Get(…)` would be rejected with
  "Function body type mismatch (expected Sharded4.Option, got Sharded4.B.Abs.Option)".
- **Helpers go inside `Sharded4`, outside the spec regions.** `Keys` uses `B`, which exists only
  inside `Sharded4`. A helper written there is inherited by both instances, like your bodies.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a module parameter: any implementation of a spec | `import B : Spec` (in an abstract module) | R1 |
| implement a spec on top of the parameter | `abstract module F refines Spec { import B : Spec  type M = seq<B.M> … }` | R2 |
| meet the parameter's `requires` | put `forall i :: 0 <= i < n ==> B.Inv(m[i])` in your own invariant | R2 |
| a function as a parameter | `function H(k: int): nat ensures H(k) < 4` with no body | R3 |
| instantiate the functor | `module X refines F { import B = Impl  function H(k: int): nat { k % 4 } }` | R4 |
| nest it | `module Y refines F { import B = X … }`; name inner steps with `assert` | R5 |
| index safely with no `requires` | `\|s\| == 4 && … s[i] …` (guard to the left) or `if \|s\| == 4 then … else …` | R6 |
| a map built by a rule | `map k \| k in A.Keys + B.Keys && P(k) :: e` (one conjunct bounds `k`; any position) | R7 |
| union of key sets | `m0.Keys + m1.Keys + m2.Keys + m3.Keys` | R7 |
| replace one element of a sequence | `s[i := x]` | |
| right-biased map union | `a + b` (b wins on shared keys) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

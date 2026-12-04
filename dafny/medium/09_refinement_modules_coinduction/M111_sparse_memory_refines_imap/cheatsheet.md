# M111 · Sparse memory refines total memory: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is entry **Rn** there (R1 is the
abstract module `ParitySpec`, R2 the module `NatParity`, the others are lemmas and functions).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E102 (abstract module, `refines`, bodiless functions with `ensures`, redeclaring with
the same parameter names), E103 (`iset`, `imap`, their comprehensions, `m[k := v]` on an imap), and
Dafny basics: `map<K, V>`, `k in m`, `m[k]`, `m[k := v]`, lemmas. **New here:** a bodiless
**lemma** in an abstract module that each refinement must prove, a **canonical-form** invariant
(one stored value per meaning), removing a key from a map (`m - {k}`), a filtered map
comprehension, map extensionality, and a `forall` statement that proves a fact for every address.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M111` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: an `ensures` of `MemorySpec`) | the body in `SparseMemory` does not meet the inherited contract the related location names | fix the body the error points at; the contract is frozen |
| Related location: this proposition could not be proved (pointing into your `Inv`) | the result of `Write`/`ZeroRange` (or `Empty()`) breaks that part of your `Inv` | store nothing `Inv` forbids, or change `Inv` |
| possible violation of postcondition of forall statement | the body of a `forall a: nat ensures Q(a) { … }` does not prove `Q(a)` | the assert that brings in the missing term (R6) |
| element might not be in domain | a lookup `m[a]` / `Abs(m1)[a]` without `a in m` known; for an `imap<nat, int>`, often an `a` of type `int` | guard with `if a in m`, or type the bound variable `a: nat` |
| the result of a map comprehension must be finite… (resolution error) | a `map a \| … :: …` whose range does not bound `a` by a finite set | start the range with `a in m` (R4) |
| a refining function is not allowed to add preconditions | a `requires` on a redeclaration in `SparseMemory` | delete it: the contract comes from `MemorySpec` |
| there is a difference in name of in-parameter 0 ('x' versus 'm1') … | a redeclaration renamed a parameter | use `MemorySpec`'s names |

---

## Part 1 · `Inv`

Statement: `Abs(m)` reads a missing address as `0`, so one meaning has many maps: `map[]` and
`map[5 := 0]` both mean "every address reads 0". `MemorySpec` asks for `Canon`: two memories
that satisfy `Inv` and have the same meaning are equal. So `Inv` has to choose one map per
meaning. It is pinned from both sides: `Canon` fails if it is too weak, and the frozen
`Empty()` (`map[]`) fails if it is too strong; `Write` must also keep it for every `v`.

### A lemma the interface states and the implementation proves

**R1 · a bodiless lemma in an abstract module** changes the **context** of its callers there and
the **goal list** of every refinement. In the abstract module, after `Same(x, y);` the lemma's
`ensures` at `x, y` is known: a lemma such as `TickTwice` is proved once from the contracts. A
refining module redeclares the lemma with the same signature and gives it a body; the inherited
`requires`/`ensures` are what that body must prove. Placeholders: `ParitySpec` with `Inv`, `Even`,
`Start`, `Tick`, and `Same(p1, p2)` (`requires Inv(p1) && Inv(p2) && Even(p1) == Even(p2)`,
`ensures p1 == p2`).

| Experiment | Verifier |
|---|---|
| probe `assert Even(Tick(Tick(p))) == Even(p);` | ✓ known |
| probe `assert Tick(Tick(p)) == p;` | ✗ unknown |
| off R1 `Same(Tick(Tick(p)), p);` | ✗ postcondition `ensures Tick(Tick(p)) == p` |

The two probes are the point: the contracts give the same **meaning** after two ticks, but not the
same stored **value**. `Same` turns one into the other. In the exercise `Canon` is `Same`, and
`UndoWrite` is `TickTwice`: `Write(Write(m, a, v), a, 0)` and `m` both satisfy `Inv` (`Write`'s
`ensures`, twice) and mean the same imap (`Abs(m)[a := v][a := 0]` is `Abs(m)`, because
`Abs(m)[a] == Read(m, a) == 0`; the verifier compares imaps point by point by itself), so
`Canon` makes them equal. Without the call, `UndoWrite` fails at `==`.

### A canonical-form invariant

**R2 · a canonical-form invariant** changes the **goal list** from both sides. Many stored values
can mean the same thing (every even `nat` has `Even` true). `Inv` keeps exactly one per meaning,
which is what `Same` asks for. Too weak, and `Same` fails; too strong, and `Start()` cannot meet
it. Every operation must also return the canonical value, not just one with the right meaning.
Placeholders: `NatParity` with `P = nat`, `Even(p) = p % 2 == 0`, `Inv(p)` = `p < 2`.

| Experiment | Verifier |
|---|---|
| off R2 `&& p < 2` | ✗ postcondition `ensures p1 == p2` |
| probe `&& p == 7` | ✗ postcondition `ensures Inv(Start()) && Even(Start())` |
| probe `2 +` | ✗ postcondition `ensures Inv(Tick(p)) && Even(Tick(p)) == !Even(p)` |

The three rows are the three ways `Inv` and the bodies can disagree: too weak (`Same` fails), too
strong (`Start` fails; the related location points at `p == 7`), and a body whose result has the
right meaning but is not canonical (`2 + …` is `2` or `3`; the related location points at
`p < 2`). In the exercise the same three show up at `Canon`, at the frozen `Empty()`, and at
`Write` or `ZeroRange`. Ask which stored entries `Abs` could do without.

## Part 2 · `Read`

Statement: `Read(m, a)` must equal `Abs(m)[a]`, and `Abs` reads a missing address as `0`. Nothing
new to learn here. A bare `m[a]` is "element might not be in domain": `a` need not be a key.

## Part 3 · `Write`

Statement: after `Write(m, a, v)`, address `a` reads `v` and every other address keeps its value:
`Abs(m)[a := v]` (E103's imap update). The result must also satisfy your `Inv`.

### Removing a key

**R3 · `f - {k}`** (a map minus a set of keys) changes the **context**: `k` is not a key of the
result, and every other key of `f` is still a key with the same value. It removes keys and
changes no value. Placeholders: `f: map<nat, bool>`, keys `k`, `j`.

| Experiment | Verifier |
|---|---|
| off R3 `requires j != k` | ✗ postcondition `ensures j in f - {k} && (f - {k})[j] == f[j]` |
| probe `assert (f - {k}).Keys == f.Keys - {k};` | ✓ known |
| probe `assert \|f - {k}\| < \|f\|;` | ✗ unknown |

(The last probe fails because `k` need not be a key of `f`.) In the exercise, R3 is for the
values of `v` that your `Inv` does not let you store: with no key `a`, address `a` reads what
`Abs` gives a missing address. Every other `v` is stored with `m[a := v]`. Once the body is
right, both `ensures` verify with no assert: the imap equation is checked point by point, and
at each address `b` the comprehension of `Abs` unfolds on both sides (`b in m - {a}` is known from R3, `b in m[a := v]` from the map update).

## Part 4 · `ZeroRange`

Statement: every address `a` with `lo <= a < hi` reads `0` afterwards; every other address keeps
its value. The result must satisfy your `Inv` too: for the addresses in the range, store
nothing it forbids.

### Keeping some keys of a map

**R4 · `map k | k in f && P(k) :: f[k]`** changes the **context**: its keys are exactly the keys
of `f` that satisfy `P`, each with `f`'s value. `k in f` comes first: it makes the map finite (a
`map`, unlike an `imap`, must be), and it makes the lookup `f[k]` safe. Placeholders:
`f: map<nat, bool>`, `P(k)` = `k % 3 == 0`.

| Experiment | Verifier |
|---|---|
| off R4 `&& k % 3 == 0` | ✗ postcondition `ensures forall k :: k in R4_Thirds(f) <==> k in f && k % 3 == 0` |

In the exercise `P(a)` says `a` is outside `lo <= a < hi`. `m - (set a | a in m && lo <= a < hi)`
(R3 with a set comprehension) also verifies.

## Part 5 · `Canon`

Statement: `Canon` is `MemorySpec`'s bodiless lemma (R1); the redeclaration in `SparseMemory`
needs a body that proves `m1 == m2` for two maps that satisfy your `Inv` and have the same `Abs`.

### When two maps are equal

**R5 · map extensionality** changes the **goal**: to prove `f1 == f2` for two `map`s, the verifier
needs the same keys **and** the same value at every key, both as facts it knows. Given those two
foralls, `==` follows by itself. Placeholders: `f1 f2: map<nat, bool>`.

| Experiment | Verifier |
|---|---|
| off R5 `requires forall k :: k in f1 ==> f1[k] == f2[k]` | ✗ postcondition `ensures f1 == f2` |

### Proving a fact at every address

**R6 · `forall a: nat ensures Q(a) { … }`** (a forall statement) changes the **context**: after
it, `forall a: nat :: Q(a)` is known. Inside, `a` is one arbitrary value, and asserts there are
about that `a`. An equation between two isets or imaps (`Up(f1) == Up(f2)`) is used one point at
a time, and only at a term that appears: the assert mentions `a in Up(f1)`, so the verifier
unfolds `Up` at `a` and the equation applies there. Placeholders: `Up(f)`, the iset of flags that
are on (`iset a: nat | a in f && f[a]`).

| Experiment | Verifier |
|---|---|
| off R6 `assert a in Up(f1) <==> a in Up(f2);` | ✗ forall postcondition `ensures a in f1 && f1[a] ==> a in f2 && f2[a]` |

Without the assert, two errors appear at that `ensures`, one per conjunct after `==>`. A
top-level `assert forall a: nat :: …` is not a substitute: in the exercise,
`assert forall a: nat :: Abs(m1)[a] == Abs(m2)[a];` verifies but leaves `m1 == m2` unproved,
because nothing then names the keys of `m1` and `m2`.

### Worked combination

**W1 · R2 + R5 + R6:** a flag table `f: map<nat, bool>` that stores no flag that is off
(`FInv(f)`, the canonical form) is fixed by `Up(f)`. The forall statement (R6) gives the same
keys, with one assert at `a`. `FInv` makes every stored value `true`, so the values agree, and
map extensionality (R5) closes `f1 == f2`.

| Experiment | Verifier |
|---|---|
| off W1 `assert a in Up(f1) <==> a in Up(f2);` | ✗ forall postcondition `ensures a in f1 <==> a in f2` |

`Canon` has W1's shape, with `Abs` in place of `Up`. What changes is left to you: the values
are `int`s, not all `true`, so ask what R5 needs that W1's keys-only `ensures` does not give,
and which term of the imap equation the assert must name (R6). Once that term appears, each side
unfolds to `if a in m then m[a] else 0`, and your `Inv` has to rule out the stored entries that
this unfolding cannot tell apart from a missing key.

## Traps

- **The whole of `MemorySpec`, and `SparseMemory`'s `Abs` and `Empty`, are frozen.** They are the
  tests of your bodies. When an error's related location is an `ensures` of `MemorySpec`, change
  the body the error points at, not the contract.
- **`Inv := true` makes everything but `Canon` verify.** `map[]` and `map[5 := 0]` then both
  satisfy `Inv` with the same meaning. `Inv := false` fails at the frozen `Empty()`.
- **The right meaning is not enough.** A `Write` or `ZeroRange` body whose result means the right
  imap but stores an entry your `Inv` forbids fails at that body, with a related location inside
  your `Inv` (R2's third row).
- **Type the forall variable `a: nat`.** `forall a` (inferred as `int`) or `forall a: int` gives
  "element might not be in domain" at `Abs(m1)[a]` and `Abs(m2)[a]`: an `imap<nat, int>` has
  only the `nat`s as keys.
- **Keys alone do not make two maps equal** (R5). The forall's `ensures` needs the values too.
- **Same parameter names, no new `requires`** in `SparseMemory`: a renamed parameter or an added
  `requires` is rejected before verification (see *Reading the verifier output*).
- **One probe at a time.** A passing `assert` is a known fact for the lines after it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an interface lemma each implementation proves | bodiless `lemma L(x: C) requires … ensures …` in the abstract module; `lemma L(x: C) { … }` in the refinement | R1 |
| stored equality from equal meanings | call the canonical-form lemma: `Same(x, y);` | R1 |
| one stored value per meaning | an `Inv` that excludes every representation the abstraction ignores | R2 |
| remove a key | `m - {k}` | R3 |
| keep only some keys | `map k \| k in m && P(k) :: m[k]` | R4 |
| prove `m1 == m2` for maps | same keys and same values at every key | R5 |
| a fact at every address | `forall a: nat ensures Q(a) { assert …; }` | R6 |
| use `I1 == I2` (imaps) at `a` | write a term `I1[a]`: `assert I1[a] == I2[a];` | R6 |
| canonical sparse map is fixed by its meaning | R6's forall with keys (and values) in its `ensures`, one assert at `a` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

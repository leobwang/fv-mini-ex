# M108 · Association list refines a map spec: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the module or lemma marked **Rn**
there (R1 is `FlagParity`, with its step in `ParitySpec`; R2 and R3 are `LogParity`). Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E102 (an interface as an `abstract module`, `refines`, bodiless functions, the
abstraction function), M107 (an abstraction function plus a data invariant, without modules) and
Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices, sets and maps.
**New here:** an interface whose ghost invariant `Inv` the implementation designs, recursion inside
a refining module (it goes in a helper over the concrete type), a recursive helper whose `ensures`
ties it to the abstraction function, the size of a map's key set by an induction lemma, and a
lemma call inside a function body.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Some probes here are not asserts but a piece of a wrong body (`true ||`, `if x in s then [x] + s
else`): uncommented, the piece joins the line below it and the body is wrong on purpose.

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M108` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at a body in `AssocList` (+ related location: an `ensures` in `MapSpec`) | that body does not satisfy the contract it inherited | fix the body, or give the helper it calls an `ensures` (R3) |
| … + related location: this proposition could not be proved (in your predicate) | the `Inv` half of the contract fails: the result may repeat a key | see which conjunct the location points into; usually a duplicate (W2) |
| a postcondition could not be proved on this return path, at your own helper or lemma | the helper's `ensures` (or the lemma's) does not follow from its body | a missing `ensures` that its recursive call needs (W1), or the lemma's recursive call (R4) |
| function precondition could not be proved (related location: a helper's `requires`) | a function is applied where its `requires` is not known, often because `Inv` does not give it | make `Inv` say it, or keep the result's invariant in the helper's `ensures` |
| a precondition for this call could not be proved | a lemma is called where its `requires` is not known | the same |
| decreases clause might not decrease | a refined function calls itself on an argument of the abstract type (R2) | move the recursion into a helper over `seq<(int, int)>` |
| decreases clause on refining function not supported | a resolution error: a `decreases` on `Get`, `Size`, … | the same: a helper instead |
| a refining function is not allowed to add preconditions | a resolution error: a `requires` on a redeclared function | remove it; `Inv(m)` is already required by `MapSpec` |
| there is a difference in name of parameter 0 ('x' versus 'm') of function Get compared to corresponding function in the module it refines | a resolution error: a redeclaration renamed a parameter | use `MapSpec`'s names: `m`, `k`, `v` |
| a compiled function cannot be changed into a ghost function in a refining module: Empty | a resolution error: `ghost function` where `MapSpec` has `function` | keep plain `function`; only `Interp` and `Inv` are ghost |

---

## Part 1 · `Inv`

Statement: `MapSpec` is the interface of a finite map from `int` keys to `int` values. `type M` is
how a map is stored, left open. `Interp(m)` is the Dafny `map<int, int>` that `m` stands for (the
**abstraction function**) and `Inv(m)` is an invariant. Every operation requires `Inv` of its
argument and ensures it of its result, and `Empty()` ensures it outright. `AssocList` stores a map
as `seq<(int, int)>`, a list of (key, value) pairs, and its `Interp` is given: `ToMap(s)` reads the
list front to back, and the first pair with a key gives that key's value
(`ToMap(s[1..])[s[0].0 := s[0].1]`: the rest's map, then the first pair overwrites). You choose
`Inv`, but not freely: `AssocList` also freezes the lemma `SizeIsLength`, `requires Inv(m)
ensures |Interp(m).Keys| == |m|` (`.Keys` is a map's set of keys, `|A|` a set's size). Under
`Inv` the list must have exactly one pair per key, so `Inv` says that no key appears twice.
`Size` then has the cheap answer `|m|`.

### An invariant the implementation designs

**R1 · a ghost `Inv` that every operation requires and ensures** changes the **goal list** of each
body in a refinement: the body may assume `Inv` of its argument and must give `Inv` of its result.
The refining module writes `Inv`'s body, and that is a design choice: strong enough for the bodies
that need it (`Agrees` reads only the cached flag), and true of `Start()`. Because `Start` ensures
`Inv(Start())`, `Inv := false` fails there; a too-weak `Inv := true` fails at the body that relied
on it. The step is `ParitySpec`'s `requires Inv(p)` on `Agrees`: without it the body may not assume
the flag is right. Placeholders: `ParitySpec` with `Even(p)` (ghost abstraction), `Inv(p)`,
`Start()`, `Tick(p)`, `Agrees(p, e)` (`ensures Agrees(p, e) == (Even(p) == e)`), implemented by
`FlagParity` with `P = (nat, bool)`, a tick count and a cached flag.

| Experiment | Verifier |
|---|---|
| off R1 `requires Inv(p)` | ✗ postcondition `ensures Agrees(p, e) == (Even(p) == e)` |
| probe `true \|\|` | ✗ postcondition `ensures Agrees(p, e) == (Even(p) == e)` |
| probe `false &&` | ✗ postcondition `ensures Inv(Start()) && Even(Start())` |

The two probes are the two ways to get `Inv` wrong: too weak, and the body that needed it fails;
too strong, and the start state fails.

### Recursion inside a refining module

**R2 · a recursive call in a refined function** changes the **goal list**: the call adds a
termination goal. When a function of the interface has a parameter of the interface's abstract
type (`p: P`, and in the exercise `m: M`), Dafny leaves that parameter out of the default measure,
so the measure is the other parameters alone (`e`, and in the exercise `k`), and
`Agrees(p[1..], e)` does not shrink it. A refining function may not add a `decreases` either. So
the recursion goes in a helper declared in the refining module over the concrete type
(`seq<bool>`, in the exercise `seq<(int, int)>`): there the default measure is the sequence, and
`s[1..]` is part of `s`. The same holds for `Inv`: write the recursion in a helper predicate and
let `Inv` call it. Placeholders: `LogParity` with `P = seq<bool>`, an event log whose parity is that
of its number of `true`s, `Ones(s)` (ghost count) and `Flips(s)` (compiled, odd parity).

| Experiment | Verifier |
|---|---|
| probe `if \|p\| > 0 && !p[0] then Agrees(p[1..], e) else` | ✗ termination `if \|p\| > 0 && !p[0] then Agrees(p[1..], e) else` |

In the exercise, the helper predicate follows `ToMap`'s shape: the empty list has no repeated key;
otherwise the first key is not a key of the rest (`!in ToMap(s[1..])`) and the rest has none.

## Part 2 · `Empty`

Statement: a stored map with no keys, satisfying `Inv`. Nothing new to learn here.

## Part 3 · `Get`

Statement: `Get(m, k)` is `Some(v)` when `k` is a key of `Interp(m)` with value `v` and `None`
otherwise (`Option` lives in module `Opt`, which `MapSpec` imports, so `AssocList` sees it too).
`Get` cannot recurse on `m` (R2): scan the list in a helper, first match wins, like `ToMap`.

### A helper tied to the abstraction

**R3 · an `ensures` on a recursive helper function** changes the **goal list** of the helper and
the **context** of every caller. Dafny proves the `ensures` by induction by itself: at the helper's
own recursive call it assumes the `ensures` at the smaller argument. Every use `Flips(t)` then
knows the `ensures` at `t`. Without it a caller knows only the helper's body, unfolded one or two
levels, which never reaches `Ones(p)` for a whole `p`. The step is `Flips`'s `ensures`.
Placeholders: `Flips(s)` with `ensures Flips(s) == (Ones(s) % 2 == 1)`, called by
`LogParity.Agrees`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures Flips(s) == (Ones(s) % 2 == 1)` | ✗ postcondition `ensures Agrees(p, e) == (Even(p) == e)` |

In the exercise the helper's `ensures` are `Get`'s two clauses with `ToMap(s)` for `Interp(m)`;
`Get`'s body is then one call.

## Part 4 · `Remove`

Statement: `Remove(m, k)` leaves `Inv` true and stands for `Interp(m) - {k}`, the map without the
key `k`. A helper over `seq<(int, int)>` leaves out the pairs with key `k`. It needs the
no-repeats predicate of its argument (`requires`) and must keep it (`ensures`), together with what
it does to `ToMap`.

### Worked combination

**W1 · R2 + R3 + R4:** remove `x` from a list of ints without repeats. `Elems(s)` is the list's
set of elements and `NoDup(s)` says no element repeats, written front to back. The helper
`W1_without` requires `NoDup(s)` and has two `ensures`, each used at its own recursive call: the
`Elems` clause says `s[0]` is not in what remains of the rest, which the `NoDup` clause needs at
the next level. A client then uses the `NoDup` clause to call `R4_size` on the result; `W2_insert`
(below) uses both.

| Experiment | Verifier |
|---|---|
| off W1 `ensures NoDup(W1_without(s, x))` | ✗ precondition `R4_size(W1_without(s, 7));` · ✗ postcondition `ensures NoDup(W2_insert(s, x)) && Elems(W2_insert(s, x)) == Elems(s) + {x}` |
| off W1 `ensures Elems(W1_without(s, x)) == Elems(s) - {x}` | ✗ postcondition `ensures NoDup(W1_without(s, x))` · ✗ postcondition `ensures NoDup(W2_insert(s, x)) && Elems(W2_insert(s, x)) == Elems(s) + {x}` · ✗ postcondition `ensures NoDup(W2_insert(s, x)) && Elems(W2_insert(s, x)) == Elems(s) + {x}` |

The second row: without the `Elems` clause the helper's own `NoDup` clause fails (the related
location points into `NoDup`'s body), and `W2_insert` fails twice, once per half of its `ensures`.
In the exercise, `ToMap(…) == ToMap(s) - {k}` plays the role of the `Elems` clause.

## Part 5 · `Put`

Statement: `Put(m, k, v)` leaves `Inv` true and stands for `Interp(m)[k := v]`, the map with `k`
set to `v` (added or overwritten). Prepending `(k, v)` is right for `ToMap` (the first pair wins),
but if `k` is already a key it leaves a second pair for `k`, and `Inv` breaks.

### Worked combination

**W2 · W1 + R1:** insert `x` into a list without repeats. Prepending `x` alone repeats it when it is
already there (the probe). Remove it first with `W1_without`, then prepend: `W1_without`'s
`ensures` say everything the body needs, `NoDup` of the rest and `x` not in it.

| Experiment | Verifier |
|---|---|
| probe `if x in s then [x] + s else` | ✗ postcondition `ensures NoDup(W2_insert(s, x)) && Elems(W2_insert(s, x)) == Elems(s) + {x}` |

The verifier also knows, with no step, that `(m - {k})[k := v]` and `m[k := v]` have the same keys
(R4's probes), so `Put` built on `Remove` needs no lemma.

## Part 6 · `SizeIsLength`

Statement: frozen, `requires Inv(m) ensures |Interp(m).Keys| == |m|`: under the invariant, the
number of keys is the number of pairs. You write the proof. It is the test of your `Inv`: with
`Inv := true` (or any `Inv` that allows a repeated key) it is false, since `[(1, 10), (1, 20)]` has
two pairs and one key. Dafny does not prove it by itself: the empty body fails.

### A lemma by induction, and set sizes

**R4 · a lemma whose step is a call on `s[1..]`** changes the **context**: the lemma's `ensures`
at `s[1..]` (the induction hypothesis) becomes known. In the guide, `{:induction false}` turns off
Dafny's own induction, so the call is the step (without the attribute Dafny inducts by itself on
`R4_size`, and an empty body verifies). On `SizeIsLength` Dafny's own induction does not succeed,
with no attribute, so there the call is needed anyway. The sizes of sets and key sets need no
step: `|A + {x}| == |A| + 1` is known when `x !in A`, and a map update `m[k := v]` has key set
`m.Keys + {k}`. Placeholders: `Elems(s)`, `NoDup(s)`, a map `m: map<int, int>` with `k !in m`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Elems(s)\| == \|Elems(s[1..])\| + 1;` | ✓ known |
| off R4 `R4_size(s[1..]);` | ✗ postcondition `ensures \|Elems(s)\| == \|s\|` |
| probe `assert m[k := v].Keys == m.Keys + {k};` | ✓ known |
| probe `assert \|m[k := v].Keys\| == \|m.Keys\| + 1;` | ✓ known |
| probe `assert \|(m - {k})[k := v].Keys\| == \|m.Keys\| + 1;` | ✓ known |

The first probe holds before the recursive call: one level of `Elems` and the set-size fact are
enough. What the call adds is `|Elems(s[1..])| == |s[1..]|`. In the exercise the call is
`SizeIsLength(m[1..])`, under `if |m| > 0`. Its `requires Inv(m[1..])` is one unfolding of your
predicate at `m` (the rest has no repeats). Then one level of `ToMap` gives `Interp(m).Keys ==
ToMap(m[1..]).Keys + {m[0].0}`, your predicate gives `m[0].0` not in it, and the set-size fact
adds one.

## Part 7 · `Size`

Statement: `Size(m)` is the number of keys, `|Interp(m).Keys|`. `Interp` is ghost, so the body
cannot compute it; under `Inv` it is `|m|`, and `SizeIsLength` says so.

### A lemma call in a function body

**R5 · `L(x); e` inside a function body** changes the **context** while the function's `ensures`
is checked: `L`'s `requires` at `x` become a goal and its `ensures` at `x` are known. A function
cannot run a loop or a proof, but it can call a lemma this way; the call is erased from the
compiled code. Placeholders: `R5_count(s)` with `requires NoDup(s)` and
`ensures R5_count(s) == |Elems(s)|`, body `|s|`.

| Experiment | Verifier |
|---|---|
| off R5 `R4_size(s);` | ✗ postcondition `ensures R5_count(s) == \|Elems(s)\|` |

In the exercise the body is `SizeIsLength(m); |m|`: `Size`'s `requires Inv(m)` (inherited) is
the lemma's `requires`, and the lemma's `ensures` is `Size`'s `ensures` with `|m|` for `Size(m)`.

## Traps

- **`Interp`, `ToMap`, the `MapSpec` contracts and `SizeIsLength`'s statement are frozen, and so
  is `OverwriteKeepsSize`.** That lemma is proved in `MapSpec` from the contracts alone and shows
  what `Size` means: setting key 1 twice leaves one key. If an `AssocList` body fails, change the
  body (or the helper the error points into), not a contract.
- **`SizeIsLength` is the test of `Inv`.** It says the list has one pair per key, so an `Inv` that
  lets a key repeat makes it false and no proof exists. That is what rules out the easy way
  around the exercise (`Inv := true`, `Put` by prepend, `Size` counting the distinct keys).
- **Recursion on `m` itself fails** (R2): `Get(m[1..], k)` gives "decreases clause might not
  decrease", and a `decreases` on `Get` is "not supported". Put every recursion, `Inv`'s included,
  in a helper over `seq<(int, int)>`. (A function whose only parameter has the abstract type
  happens to be accepted, because then that parameter is the measure; `Get`, `Remove`, `Put` all
  have a second parameter.) This applies to the declarations `MapSpec` gives; `SizeIsLength` is
  declared in `AssocList` alone, so its own call on `m[1..]` is fine.
- **Same parameter names, no new `requires`.** The redeclarations keep `MapSpec`'s `m`, `k`, `v`
  and inherit `requires Inv(m)`; anything a body needs beyond that must come from `Inv`. A helper
  is a new function, so it may have its own `requires` and `ensures`.
- **Pick the recursive form of `Inv`.** `forall i, j :: 0 <= i < j < |s| ==> s[i].0 != s[j].0` says
  the same thing, but its facts do not line up with `ToMap`'s: with the same helpers and lemma,
  three postconditions fail (the remove helper's no-repeats `ensures`, `Put`'s, the size
  lemma's). It would need extra lemmas linking `k in ToMap(s)` to the indices of `s`. The
  front-to-back form with `!in ToMap(s[1..])` needs none.
- **Prepending alone breaks `Inv`** (W2): `[(k, v)] + m` is right for `Interp`, since the first pair
  wins, but leaves the old pair for `k` behind, and `Size` would count it twice.
- **A helper's `ensures` is all its callers know** (R3). A helper with no `ensures` makes the
  refined body fail even when the helper is right.
- **Dafny does not do `SizeIsLength`'s induction for you.** No `{:induction false}` is needed for
  the empty body to fail: Dafny's own induction does not succeed on it. A helper lemma over
  `seq<(int, int)>` with `requires` your predicate and the same `ensures` is proved by Dafny's own
  induction with an empty body, and calling it from `SizeIsLength` also works. Either way you
  state the induction; the one recursive call `SizeIsLength(m[1..])` is shorter.
- **One probe at a time.** A passing `assert` is a known fact for the lines after it.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows; look for the missing `ensures` or lemma call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant the implementation designs | `ghost predicate Inv(m: M) { Helper(m) }` in the refining module | R1 |
| recursion in a refining module | a helper over the concrete type: `function F(s: seq<(int, int)>, …)` | R2 |
| a recursive invariant | `ghost predicate P(s) { \|s\| == 0 \|\| (Q(s[0], s[1..]) && P(s[1..])) }` | R2 |
| tie a helper to the abstraction | `ensures F(s, k) == … ToMap(s) …` on the helper; Dafny inducts on its call | R3 |
| a helper that needs and keeps the invariant | `requires P(s) ensures P(F(s, k)) && ToMap(F(s, k)) == …` | W1 |
| keep a list free of repeats on insert | remove the key first, then prepend | W2 |
| an induction lemma | `lemma L(m) … { if \|m\| > 0 { L(m[1..]); } }` (`{:induction false}` to stop Dafny's own) | R4 |
| size of a set or key set after adding a new element | known: `\|A + {x}\| == \|A\| + 1` for `x !in A`; `m[k := v].Keys == m.Keys + {k}` | R4 |
| use a lemma inside a function | `function F(m: M): nat { L(m); \|m\| }` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

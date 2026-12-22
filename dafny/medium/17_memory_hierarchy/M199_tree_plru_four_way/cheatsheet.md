# M199 · Tree-PLRU, 4 ways: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_update`, R2 `R2_tests`, R3 `R3_loud`, R4 `R4_behind`, W1 `W1_reach`, W2
`W2_undo`). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, `if` expressions,
subset types. **New here:** datatype update with several fields `d.(f := v, g := u)`; frozen
lemmas with empty bodies as tests of a function you write (the verifier unfolds non-recursive
functions); witnesses for an `exists` goal, concrete and built from a parameter; a concrete
counterexample with several binders.

**Symbols.** A **set-associative cache** splits its lines into sets; an address can live only in
its own set, in any of the set's **ways** (slots). This problem models one set of a 4-way cache:
`Way` is the subset type of ints `0..3`. When a new line must come in and the set is full, the
**replacement policy** picks a **victim** way, whose line is evicted. **True LRU** (least recently
used) evicts the way accessed longest ago; it needs the full recency order of the 4 ways.
**Tree-PLRU** (pseudo-LRU) keeps 3 bits instead, as the inner nodes of a binary tree whose leaves
are the ways:

```
            b0            false: go left ({0,1}),  true: go right ({2,3})
          /    \
        b1      b2        b1 false: way 0, true: way 1;  b2 false: way 2, true: way 3
       /  \    /  \
      0    1  2    3
```

`P(b0, b1, b2)` is the state; `Victim(p)` follows the bits from the root. On each access to way
`w`, the two bits on `w`'s path (the root, and `b1` or `b2` for `w`'s half) are set to point
**away** from `w`; the third bit is unchanged. `w / 2` is `w`'s half (0 for ways 0, 1; 1 for ways
2, 3), and `w`'s **sibling** is the other way of its half. The policy guarantees that the last 2
ways accessed are never the victim (`ProtectsLastTwo`), but not the last 3: true LRU in a 4-way
set never evicts any of the last 3 different ways accessed (it evicts the fourth), so `NotLRU`
shows tree-PLRU is only an approximation. No timing and no addresses appear: this is the
replacement state of one set.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M199` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: a frozen test's `ensures`) | your `Access` does not satisfy that test | read which test, work out that case by hand, fix the bit it gets wrong |
| a postcondition could not be proved on this return path (+ related location: `ensures exists …`) | no witness was found: the verifier tries only terms already in the proof | an `assert` of the `exists` body at your witnesses (R3, R4) |
| assertion might not hold | the asserted fact is false, or not known there: for a witness assert, the witness is wrong | try another witness; work out the bits by hand |
| value does not satisfy the subset constraints of 'Way' | a value given type `Way` may lie outside `0..3` | a case split that keeps it in range |

A failed `ensures` is assumed afterwards, so with several wrong clauses only the first ones may be
reported. Fix those and check again.

---

## Part 1 · `Access`

Statement: write the body of `function Access(p: P, w: Way): P`, the state after an access to `w`,
so that the frozen lemmas verify **with their empty bodies**: `AccessLocal` (the bit off `w`'s path
is unchanged), `AccessAway` (`Victim(Access(p, w)) / 2 != w / 2`: right after `w` is accessed the
victim is in the other half), `Sweeps` (four access orders, from every `p`, give a known victim),
and `ProtectsLastTwo` (`Victim(Access(Access(p, a), b))` is neither `a` nor `b`). Together these pin
`Access` down: only one function satisfies them all.

### Changing some fields of a datatype

**R1 · `d.(f := v, g := u)`** (datatype update) changes the **context**: the result has `f == v`
and `g == u`, and every field it does not name equals `d`'s. Several fields go in one update,
separated by commas. A constructor call `Fan(…, …, …)` has to give every field: it keeps a field
only if you repeat `d`'s value there (`Fan(true, 2, f.swing)`, the second probe); a constant such as
`false` in that place loses it. `R1_update` starts `g` as such a constructor call, and the step
replaces it with an update. In the guide, `Press` is an `if` chain with one update per branch.
Placeholders: `f: Fan` with fields `on`, `speed`, `swing`.

| Experiment | Verifier |
|---|---|
| probe `assert f.(on := true, speed := 2).swing == f.swing;` | ✓ known |
| probe `assert f.(on := true, speed := 2) == Fan(true, 2, f.swing);` | ✓ known |
| probe `assert f.(on := true) == f;` | ✗ unknown |
| off R1 `g := f.(on := true, speed := 2);` | ✗ postcondition `ensures g.on && g.speed == 2 && g.swing == f.swing` |

### Tests with empty bodies

**R2 · applying a non-recursive function** changes the **context**: the verifier knows the
function's body at those arguments, nested calls included, and compares datatype values field by
field. So a lemma whose `ensures` are facts about calls needs no proof steps; `R2_tests` has an
empty body, as do the problem's frozen lemmas. A wrong claim fails at its own line. Placeholders:
`f: Fan`; `Press(f, k)` for keys `k` in `0..2`, `Noise(f)` the fan's loudness.

| Experiment | Verifier |
|---|---|
| probe `assert Press(f, 1) == f;` | ✗ unknown |
| probe `assert Press(Press(f, 2), 1) == Press(f, 2);` | ✗ unknown |

`Press(Press(f, 1), 2) == Press(f, 2)` (an `ensures` of `R2_tests`) holds but the reverse order in
the second probe does not: the later press wins. The frozen `Sweeps` are such facts about four
nested `Access` calls.

## Part 2 · `EveryWayEvictable`

Statement: for every state `p` and way `w`, `exists a: Way, b: Way :: Victim(Access(Access(p, a),
b)) == w`: two accesses can make any way the victim, so no line is stuck in the cache.

### A concrete witness

**R3 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness: it tries only terms already in the proof. The assert puts the term in, and
the `exists` follows. The witness must be right; a wrong one fails the assert. Placeholders:
`Noise(f)` and the target loudness 35.

| Experiment | Verifier |
|---|---|
| probe `assert Noise(Fan(true, 3, false)) == 35;` | ✗ unknown |
| off R3 `assert Noise(Fan(true, 3, true)) == 35;` | ✗ postcondition `ensures exists f: Fan :: Noise(f) == 35` |

### A witness built from a parameter

**R4 · `var t: Seat := if … then … else …;` then `assert P(t);`** changes the **context**. When
the claim is "for this `s` there is a `t`", the witness depends on `s`. Name it with a `var` (the
verifier checks the value lies in the subset type), then assert the property at it, as in R3. The
`var` alone puts no term in that the `exists` can use. Placeholders: `s: Seat` (6 seats in two
rows of 3: front `0..2`, back `3..5`), `Col(s) = s % 3`, the seat's column.

| Experiment | Verifier |
|---|---|
| probe `assert exists t: Seat :: t != s && Col(t) == Col(s);` | ✗ unknown |
| probe `assert t != s;` | ✓ known |
| off R4 `assert Col(t) == Col(s);` | ✗ postcondition `ensures exists t: Seat :: t != s && Col(t) == Col(s)` |

The first probe sits above the `var`: before the witness is named, the `exists` is not known.

### Worked combination

**W1 · R1 + R2 + R4:** from any fan, two presses reach "on, at speed 3". Two binders; the first
witness depends on `f` (switch it on only if it is off, else press 2 once more), the second is 2.
One assert at the two witnesses; the verifier unfolds both presses (R2).

| Experiment | Verifier |
|---|---|
| off W1 `assert Press(Press(f, a), 2).on && Press(Press(f, a), 2).speed == 3;` | ✗ postcondition `ensures exists a: Key, b: Key :: Press(Press(f, a), b).on && Press(Press(f, a), b).speed == 3` |

`EveryWayEvictable` has the same shape: two `var`s computed from `w`, then one assert.

## Part 3 · `NotLRU`

Statement: `exists p: P, a: Way, b: Way, c: Way :: a != b && b != c && a != c &&
Victim(Access(Access(Access(p, a), b), c)) == a`: three different ways accessed in order, and the
oldest of them is evicted, which true LRU never does in a 4-way set.

### Worked combination

**W2 · R2 + R3:** a concrete counterexample with several binders. "Two different presses always
change the fan" is false: some `f` and keys `a != b` give `Press(Press(f, a), b) == f`. All
witnesses are literals, so one assert of the composition supplies them, and the inequalities are
checked on the literals.

| Experiment | Verifier |
|---|---|
| off W2 `assert Press(Press(Fan(true, 3, true), 1), 2) == Fan(true, 3, true);` | ✗ postcondition `ensures exists f: Fan, a: Key, b: Key :: a != b && Press(Press(f, a), b) == f` |

For `NotLRU`, find the literals on paper first: by `ProtectsLastTwo`, `b` and `c` are safe, so ask
what the bit of `a`'s half and the root point to after `b` and `c`.

## Traps

- **A constructor call with a constant resets the third bit.** In the lower half, a call
  `P(…, …, false)` gives `b2` the value `false` instead of `p.b2`; `AccessLocal` fails. Pass the
  third bit through, or (simpler) use an update that names only the two bits on the path.
- **`AccessAway` checks only the root.** The bit of `w`'s half can be wrong and `AccessAway` still
  passes; `Sweeps` and `ProtectsLastTwo` then fail. Work out by hand what the next access in the
  other half does to the root, and what `Victim` picks after it.
- **A failed `ensures` is assumed afterwards.** With a wrong `Access`, only the first failing
  clauses of `Sweeps` are reported; the later ones can appear after you fix those.
- **The verifier never invents a witness.** An `exists` goal needs an `assert` at the witness (or
  another fact mentioning it); naming the witness with `var` is not enough.
- **A wrong witness fails the assert, not the `exists`.** After a failed assert the verifier
  assumes it, so the `ensures exists` shows no error then; the assert's error is the real one.
- **The witness must lie in the subset type.** `var a: Way := w + 1;` gives "value does not
  satisfy the subset constraints of 'Way'" (`w + 1` is 4 when `w = 3`). Build it with a case split
  whose every branch stays in `0..3` (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change some fields, keep the rest | `d.(f := v, g := u)` | R1 |
| one update per case | `if c then d.(f := v) else d.(g := u)` | R1 |
| a test lemma about a non-recursive function | `ensures F(F(x, 1), 2) == …` with an empty body | R2 |
| prove `exists x :: P(x)` | `assert P(t);` for a concrete `t` | R3 |
| a witness that depends on a parameter | `var t: T := if … then … else …; assert P(t);` | R4 |
| several binders | one assert with all witnesses: `assert P(t1, t2);` | W1, W2 |
| a counterexample to "always" | `exists` over literals, one assert of the composition | W2 |
| tree-PLRU victim | follow the bits from the root (false: left) | |
| tree-PLRU access to `w` | point the 2 bits on `w`'s path away from `w`, keep the third | |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

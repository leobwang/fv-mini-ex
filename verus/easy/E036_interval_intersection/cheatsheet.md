# E036 · Interval intersection: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R2 is the
method `shifted` with its caller `r2_caller`, R4 the method `open`, W1 the method `order`). Toggle its step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `i64`, `spec fn`, `assert`. E002
(*Max of two*): an `if` expression, and what the verifier knows in each branch. **New here:**
structs and struct literals, `impl` blocks with spec methods and exec methods on `&self`, and a
`forall` with `<==>` in `ensures`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E036` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the fields of the value returned do not satisfy that clause | fix the field values in the struct literal (R3) |
| postcondition not satisfied on a `forall … <==>` clause | for some `t`, one direction of the `<==>` fails. The ✔/✘ tree may put `✘` on a direction that holds: in this exercise it marks `r.contains(x) ==>` whatever the body | before `r` is returned, probe each direction: `assert(forall\|x: int\| r.contains(x) ==> …);` fails: too large; `assert(forall\|x: int\| … ==> r.contains(x));` fails: too small (R4) |
| assertion failed (in a caller of a method) | the method's `ensures` do not give the fact: a caller knows nothing else about the result | add the missing clause to the method's `ensures` (R2) |
| possible arithmetic underflow/overflow | an exec `+ -` on fields may leave the type's range | a bound on the fields in `requires` (R1, R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved, but may also mark parts that hold | use it as a hint; confirm a part with an `assert` probe |

In the trees Verus writes `self` and the other parameters as `old(self)`, `old(other)` (their values
at the start of the method), `a <==> b` as `a == b` followed by its two directions `a ==>` and
`b ==>`, `t != s` as `!(t == s)`, and a chain `lo <= x <= hi` with `let tmp%% = …` lines.

---

## Part 1 · `intersect`

Statement: an `Interval` holds `lo, hi: i64` and contains the integers `x` with `lo <= x <= hi`
(none when `lo > hi`). `a.intersect(&b)` returns an interval `r` that contains `x` exactly when
both `a` and `b` contain it, for every integer `x`.

### Reading the spec

**R1 · a spec method `spec fn m(&self, …) -> bool { body }`** inside `impl S { … }` is a spec fn
whose first argument is written in front: `p.m(…)` is `body` with `self` replaced by `p`. It is not
recursive, so the verifier unfolds it wherever it appears (`requires`, `ensures`, `assert`). It
changes the **context**: knowing `p.on_diagonal()` is knowing `p.x == p.y`. So `r.contains(x)` in the
exercise means `r.lo <= x <= r.hi`. Placeholders: `p: &Point` with `on_diagonal()` meaning
`p.x == p.y`.

| Experiment | Verifier |
|---|---|
| off R1 `p.on_diagonal(),` | ✗ postcondition `d == 2 * p.x,` · ✗ overflow `p.x + p.y` |
| probe `assert(p.x == p.y);` | ✓ known |

Without the `requires` the verifier knows nothing about `p.y`: the result may differ from `2 * p.x`,
and `p.x + p.y` may overflow, since only `p.x` is bounded.

### Methods on `&self`

**R2 · an exec method `fn m(&self, o: &S) -> (r: S)`** takes its receiver by reference; inside it,
`self.f` and `o.f` read the fields. A caller writes `p.m(&q)` (the borrow of `p` is automatic). It
changes the caller's **context** by the method's `ensures` only: the body is not looked at, so a fact
about the result that is not in the `ensures` is not known. Placeholders: `p.shifted(&d)` adds the
coordinates of `d` to those of `p`; `r2_caller` shifts `(3, 4)` by `(10, 20)`.

| Experiment | Verifier |
|---|---|
| off R2 `r.y == self.y + d.y,` | ✗ assertion `assert(r.y == 24);` |
| probe `assert(r.x == 13);` | ✓ known |

The body still computes `self.y + d.y`, but the caller sees only the `ensures`. In the exercise
`intersect` is such a method: it reads `self.lo`, `other.lo`, `self.hi`, `other.hi`.

### Building the result

**R3 · a struct literal `S { f: e1, g: e2 }`** builds a value of `S`. It changes the **context**: the
verifier knows each field of the new value, `p.f == e1` and `p.g == e2`, and nothing else is needed
to reason about it. Assigning a new literal to the same variable replaces every field.
Placeholders: `Point { x, y }`, `a, b: i64`.

| Experiment | Verifier |
|---|---|
| probe `assert(p.x == a && p.y == b);` | ✓ known |
| off R3 `p = Point { x: p.y, y: p.x };` | ✗ postcondition `p.x == b,` · ✗ postcondition `p.y == a,` · ✘ `p.x == old(b)` |

A field initializer may be any exec expression of the right type, including an `if` expression
(E002): `Point { x: if a >= 0 { a } else { 0 }, y: b }`.

### The `forall … <==>` postcondition

**R4 · `ensures forall|t: int| A(t) <==> B(t)`** changes the **goal list**: for an arbitrary `t` the
verifier proves two implications, `A(t) ==> B(t)` and `B(t) ==> A(t)`. With `A(t)` = "the result
contains `t`", the first says the result is not too large, the second that it is not too small. The
✔/✘ tree under a failure shows both directions, but its `✘` marks are not reliable here: it may mark
a direction, or a part, that holds. To learn which direction fails, probe each one with an
`assert(forall|t: int| …)` before the result is returned, as the two probes below do. Placeholders:
`Ray { start }` reaches every `t` with `start <= t`; `self.open()` must reach the same points except
`self.start` itself.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|t: int\| self.reaches(t) && t != self.start ==> r.reaches(t));` | ✓ known |
| probe `assert(forall\|t: int\| r.reaches(t) ==> self.reaches(t) && t != self.start);` | ✗ unknown |
| off R4 `r = Ray { start: self.start + 1 };` | ✗ postcondition `forall\|t: int\| r.reaches(t) <==> self.reaches(t) && t != self.start,` · ✘ `old(self).reaches(t)` · ✘ `!(t == old(self).start)` |

The probes run before the step, while `r` still starts at `self.start`: it reaches every point it
should (the `<==` direction is known) and one too many (the `==>` direction fails at
`t == self.start`). Without the step the tree marks `old(self).reaches(t)` with `✘` under
`r.reaches(t) ==>`, although `r` and `self` reach the same points then and that part holds; only
`!(t == old(self).start)` really fails. The probes say which direction fails; the tree does not
say it reliably.

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** put a `Pair { a, b }` in order. The method reads both fields of `self`
(R2) and builds its result with a literal (R3). Its `ensures` uses two spec methods (R1): `r` is
sorted, and `r` holds exactly the values `self` holds, a `forall` with `<==>` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `r = Pair { a: self.b, b: self.a };` | ✗ postcondition `r.sorted(),` · ✘ `r.sorted()` |
| probe `r = Pair { a: self.a, b: self.a };` | ✗ postcondition `forall\|v: int\| r.has(v) <==> self.has(v),` · ✘ `r.has(v) == old(self).has(v)` |

The probe returns a sorted pair that has lost `self.b`: the `<==>` fails. Here the tree marks both
directions `✘`, although `r.has(v) ==> self.has(v)` holds: `r` has nothing `self` lacks, but misses
`self.b`. Probe each direction with an `assert(forall|v: int| …)` to see which one fails.

The exercise is R3 with an `if` expression in each field, checked against R4's two directions.

## Traps

- **An empty interval needs no special case.** `lo > hi` already contains nothing, and the spec's
  `<==>` asks for exactly that when the inputs do not overlap. Returning a fixed empty interval
  such as `Interval { lo: 1, hi: 0 }` is also correct, but adds a branch for nothing.
- **`<==>` is two goals.** A result that contains every point it should can still fail by
  containing one more, and the reverse (R4).
- **The ✔/✘ tree may mark with `✘` a direction that holds.** For `intersect` it puts `✘` under
  `r.contains(x) ==>` whatever the body: also for a result that is too small, such as an empty
  interval returned when the inputs overlap, where that direction holds and the other one fails
  unmarked. Bind the result, `let r = Interval { … };`, and probe each direction before returning
  `r`: `assert(forall|x: int| r.contains(x) ==> self.contains(x) && other.contains(x));` (fails:
  too large) and `assert(forall|x: int| self.contains(x) && other.contains(x) ==> r.contains(x));`
  (fails: too small).
- **The lower end is the larger one, the upper end the smaller one.** Swapping max and min gives
  "postcondition not satisfied"; the probe on `r.contains(x) ==> …` fails: the result is too large.
- **No overflow here:** the result's ends are copies of the inputs' fields, so no arithmetic is
  done. Adding or subtracting fields (as in R1, R2) would need bounds.
- **A caller knows only the `ensures`** (R2), never the body of an exec method.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a spec method | `p.m(a)` is the body of `m` with `self` := `p`, unfolded automatically | R1 |
| a fact the spec method gives | put `p.m(a)` in `requires`; inside, its body is known | R1 |
| read the fields in an exec method | `self.f`, `other.f` (with `&self`, `other: &S`) | R2 |
| call a method | `p.m(&q)`; the caller knows only its `ensures` | R2 |
| build a struct value | `S { f: e1, g: e2 }` | R3 |
| a field chosen by a condition | `S { f: if c { e1 } else { e2 }, g: e3 }` | R3 |
| "the result holds exactly these points" | `ensures forall\|t: int\| r.p(t) <==> A(t)` (two directions) | R4 |
| which direction failed | probe each before returning `r`: `assert(forall\|t: int\| r.p(t) ==> A(t));` fails: too large; `assert(forall\|t: int\| A(t) ==> r.p(t));` fails: too small (the tree's `✘` may mark a direction that holds) | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

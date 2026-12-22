# E146 · Turning in 90-degree steps: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `ensures`, `spec fn`, enums, `int`, and pairs with their
components `v.0` and `v.1`. **New here:** an exec `match` whose value is an enum, `ensures` clauses
about pair-valued spec fns, a spec fn applied to the result (`f(r) == x`), and the topic's
`Heading` enum with `dir` and `rot_ccw`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E146` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`), with the whole `match` marked `at the end of the function body` | at least one arm returns the wrong value; the error does not say which arm | check one arm at a time with a probe above the `match`, such as `assert(dir(Heading::…) == rot_ccw(dir(Heading::E)));` with your answer for `…` (R2) |
| error[E0004]: non-exhaustive patterns: `Heading::S` not covered | rustc, before any verification: the `match` has no arm for that variant | add the arm |
| in the tree, `p =~= q` split into `p.0 =~= q.0` and `p.1 =~= q.1` | an `==` between two pairs, one line per component (R2) | see the note below on its marks |
| cannot call function `…::dir` with mode spec | a `spec fn` was called in exec code | use it only in `ensures` and `assert`; in the body, `match` on the enum |

In the ✔/✘ tree `old(h)` is the parameter `h` as passed in. The parts of a pair are checked in
order, and `.1` is checked with `.0` already assumed equal. So a `✔` on `.1` below a `✘` on `.0`
does not say that `.1` is right.

---

## Part 1 · `turn_left`

Statement: a grid robot faces one of four headings, the enum `Heading` with the variants `E`, `N`,
`W`, `S` (east, north, west, south). `dir(h)` is the unit step of heading `h` as a pair `(x, y)` of
integers, with x pointing east and y pointing north, the axes of ROS REP 103 (the coordinate
convention of the Robot Operating System). `rot_ccw(v)` is `v` turned 90 degrees counterclockwise,
`(-v.1, v.0)`. Return the heading `r` with `dir(r) == rot_ccw(dir(h))`.

This is the heading model of the whole topic: four values and one integer rotation, so no sine or
cosine appears. `Heading` derives `Clone` and `Copy`, so later problems can store it in a pose and
read it out of a `Vec`.

### A match that returns an enum

**R1 · an exec `match x { V1 => e1, …, _ => e }`** changes the **context**: each arm knows which
variant `x` is, and `_` knows that no earlier arm matched. The `match` is an expression, so the value
of the chosen arm is the value returned, and the `ensures` is checked for every arm. Placeholders:
the enum `Gear` (`Reverse`, `Neutral`, `Forward`), and `push(g)`, its sign `-1`, `0` or `1`.

| Experiment | Verifier |
|---|---|
| off R1 `Gear::Reverse => Gear::Forward,` | ✗ postcondition `push(r) == -push(g),` |
| off R1 `Gear::Forward => Gear::Reverse,` | ✗ postcondition `push(r) == -push(g),` |
| probe `assert(g == Gear::Neutral);` | ✓ known |

With an arm commented out, its variant falls through to `_ => g`, which returns the gear unchanged.
That is right only for `Neutral`.

### Spec functions on pairs

**R2 · a call of a non-recursive `spec fn`** (`unit(a)`, `swap(u)`) changes the **context**: its body
is known wherever the call appears, so no step unfolds it. An `==` between two pairs is a **goal**
with two parts, `.0` and `.1`. Placeholders: the enum `Axis` (`X`, `Y`), its unit vector `unit(a)`,
and `swap(u)`, which exchanges the components of the pair `u`. `0nat` is the literal 0 of type `nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(swap(unit(Axis::X)) == (0nat, 1nat));` | ✓ known |
| probe `assert(swap(unit(a)).0 == unit(a).1);` | ✓ known |
| probe `assert(unit(a).0 == 1);` | ✗ unknown |
| off R2 `Axis::X => Axis::Y,` | ✗ postcondition `unit(r) == swap(unit(a)),` · ✘ `unit(r).0 =~= swap(unit(old(a))).0` |

The third probe fails because `a` may be `Y`: before the `match`, the verifier knows only that `a`
is one of the two. The first probe is a way to check your paper calculation for one arm.

---

## Part 2 · `turn_right`

Statement: return the heading `r` with `rot_ccw(dir(r)) == dir(h)`: a left turn from `r` leads to
`h`, so `r` is `h` after a right turn. No clockwise rotation needs to be defined.

### A spec function applied to the result

**R3 · `ensures f(r) == x`** changes the **goal**: the body must return an `r` that `f` sends to `x`.
Read each arm backwards: for a given `x`, which `r` leads to it? Placeholders: the enum `Phase`, the
three coils `A`, `B`, `C` of a motor, and `next(p)`, the coil switched on after `p` (after `C` comes
`A`).

| Experiment | Verifier |
|---|---|
| probe `return match p { Phase::A => Phase::B, Phase::B => Phase::C, Phase::C => Phase::A };` | ✗ postcondition `next(r) == p,` |
| off R3 `Phase::A => Phase::C,` | ✗ postcondition `next(r) == p,` |
| off R3 `Phase::B => Phase::A,` | ✗ postcondition `next(r) == p,` |

The probe returns the phase after `p` instead of the one before it, and fails.

### Worked combination

**W1 · R1 + R2 + R3:** the corner on the other side of a robot's square footprint. `at(c)` is the
position of corner `c`, with x forward and y to the left, and `mirror(u, Axis::X)` reflects `u` in the
x axis: `y` changes sign. The first `ensures` computes `r` from `c` (R2); the second asks which `r` is
mirrored onto `c` (R3). Mirroring twice changes nothing, so the same `r` answers both.

| Experiment | Verifier |
|---|---|
| probe `assert(mirror(mirror(at(c), Axis::X), Axis::X) == at(c));` | ✓ known |
| off W1 `Corner::FrontLeft => Corner::FrontRight,` | ✗ postcondition `at(r) == mirror(at(c), Axis::X),` · ✗ postcondition `mirror(at(r), Axis::X) == at(c),` |
| off W1 `Corner::FrontRight => Corner::FrontLeft,` | ✗ postcondition `at(r) == mirror(at(c), Axis::X),` · ✗ postcondition `mirror(at(r), Axis::X) == at(c),` |
| off W1 `Corner::BackLeft => Corner::BackRight,` | ✗ postcondition `at(r) == mirror(at(c), Axis::X),` · ✗ postcondition `mirror(at(r), Axis::X) == at(c),` |

The exercise has the same two forms of `ensures`, one per function. Two quarter turns make a half
turn, not the start, so there the two forms have different answers.

## Traps

- **`turn_right` is not `turn_left`.** Its `ensures` looks almost the same, but `rot_ccw` is on the
  result's side (R3). Copying the four arms, or returning `turn_left(h)`, fails the postcondition.
- **`y` points north.** With image or matrix rows, `y` grows downwards and the same formula
  `(-y, x)` looks clockwise on screen. Here `N` is `(0, 1)`.
- **A `_` arm hides a forgotten heading.** With all four variants written out, rustc reports a
  missing one (E0004). With `_ => h` the file compiles and only the postcondition fails.
- **`dir` and `rot_ccw` are spec fns.** Exec code cannot call them; it can only `match` on `h`.
- **`h is E` is spec only** ("cannot test variant in exec mode"), and exec `h == Heading::E` is
  rejected by rustc (E0369), since `Heading` does not derive `PartialEq`. Use `match`.
- **Three left turns are a right turn.** `turn_left(turn_left(turn_left(h)))` also verifies as the
  body of `turn_right`, from `turn_left`'s `ensures` alone. The `match` does the work of one turn.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| return one enum value per case | `match x { T::A => T::B, T::B => T::A }` as the last expression | R1 |
| what an arm knows | the variant of `x`; in `_`, that no earlier arm matched | R1 |
| a unit vector per heading | a `spec fn` from the enum to `(int, int)` | R2 |
| a 90-degree turn without trigonometry | `(-v.1, v.0)` counterclockwise | R2 |
| check one case of a paper calculation | `assert(f(T::A) == (0int, 1int));` | R2 |
| `ensures f(r) == x` | return the `r` that `f` sends to `x` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

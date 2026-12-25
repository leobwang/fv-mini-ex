# M004 · Mutual recursion: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or function **Rn_…**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and predicates, lemmas with `requires`/`ensures`, `if`,
recursion on `nat`. **New here:** a mutually recursive group of functions and its termination
check, `{:induction false}` with an explicit recursive lemma call, and lemmas that call each other.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M004` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | the lemma call that supplies the fact at `n - 1` (R2, R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call (inside the group) is not shown to shrink the measure; it appears when the caller or the callee falls back to Dafny's default measure, the parameters in order | call on a smaller argument (`n - 1`, not `n`), or a `decreases` clause on every member of the group (R1) |
| decreases clause might not decrease | a call does not make the given measure smaller, compared with the callee's measure | the same measure on caller and callee (R1) |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 1` may be negative where a `nat` is expected | put the call under `if n > 0` (or in the `else` of `if n == 0`) |
| assertion might not hold | the asserted fact is not known there | the lemma call that would supply it |

---

## Part 1 · `IsEven`

Statement: `IsEven(n)` holds exactly for the even `n`, defined without `%`, through `IsOdd`.

### A mutually recursive group

**R1 · a mutually recursive group** (`F` calls `G`, `G` calls `F`) changes the **goal list**: every
call inside the group gets a termination goal, and the caller's measure is compared with the
callee's. Dafny's default measure is the parameters in order. When every call goes from `n` to
`n - 1` the default works and you write nothing: `IsEven`/`IsOdd` in the exercise, and in the guide
`Tick`/`Tock`, where `Tick(n) = if n == 0 then 0 else Tock(n - 1) + 1` and `Tock(n) = if n == 0
then 0 else Tick(n - 1) + 1` (the mirror), so both equal `n`. When it does not shrink, as when `i` counts up to `n`, give every member the same measure:
`decreases n - i`. Removing it from one member breaks the calls in both directions. Placeholders:
`R1_Ping(i, n)` and `R1_Pong(j, n)`, each counting up to `n` and calling the other.

| Experiment | Verifier |
|---|---|
| off R1 `decreases n - i` | ✗ termination `R1_Pong(i + 1, n)` · ✗ termination `R1_Ping(j + 1, n)` |
| off R1 `decreases n - j` | ✗ termination `R1_Pong(i + 1, n)` · ✗ termination `R1_Ping(j + 1, n)` |

A function of the group unfolds from its definition like any other, a level or two at a time. A
fact for every `n` needs a lemma (R3). Placeholders: `Tick` and `Tock` as defined above (each one
calls the other at `n - 1`, both equal `n`), and `n: nat` with `n >= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert Tick(n) == Tock(n - 1) + 1;` | ✓ known |
| probe `assert Tick(n) == Tick(n - 2) + 2;` | ✓ known |
| probe `assert Tick(n) == n;` | ✗ unknown |

## Part 2 · `IsOdd`

Statement: `IsOdd(n)` holds exactly for the odd `n`, defined through `IsEven`. The same entry R1:
base case at `0`, otherwise the other predicate at `n - 1`. `IsEven` and `IsOdd` form the group, and
each call goes from `n` to `n - 1`, so no `decreases` clause is needed.

## Part 3 · `EvenMod`

Statement: `IsEven(n)` agrees with `n % 2 == 0`, for every `n`. The lemma is `{:induction false}`.

### Induction you write yourself

**R2 · `lemma {:induction false}` plus a recursive call** changes the **context**. Without the
attribute, Dafny tries induction on its own and proves a simple lemma like `R2_auto` with an empty
body. With it, nothing is automatic: the call `L(n - 1);` (`L` is the lemma being proved) puts the lemma's own statement at `n - 1`
(the induction hypothesis) into the context, and the unfolded definition does the rest. The call
must be on a smaller argument, under `if n > 0`. Placeholders: `Double(n) = 2 * n`, defined one step
back at a time.

| Experiment | Verifier |
|---|---|
| probe `assert Double(n - 1) == 2 * (n - 1);` | ✗ unknown |
| off R2 `R2_double(n - 1);` | ✗ postcondition `ensures Double(n) == 2 * n` |

The probe sits just before the call: the fact at `n - 1` is not known until the call adds it.

### Lemmas that call each other

**R3 · mutually recursive lemmas** change the **context**. `Tick(n)` unfolds to `Tock(n - 1) + 1`,
so a fact about `Tick` at `n` needs the matching fact about `Tock` at `n - 1`, and the other way
round. Two lemmas that call EACH OTHER on `n - 1` supply exactly that: each call puts the other
lemma's `ensures` at `n - 1` into the context. They terminate for the same reason the functions do.
Placeholders: `R3_tick` (`Tick(n) == n`) and `R3_tock` (`Tock(n) == n`).

| Experiment | Verifier |
|---|---|
| probe `assert Tock(n - 1) == n - 1;` | ✗ unknown |
| off R3 `R3_tock(n - 1);` | ✗ postcondition `ensures Tick(n) == n` |
| off R3 `R3_tick(n - 1);` | ✗ postcondition `ensures Tock(n) == n` |

Turning one call off breaks only that lemma: the other still verifies, because a call relies on the
callee's `ensures`, not on its proof.

## Part 4 · `OddMod`

Statement: `IsOdd(n)` agrees with `n % 2 == 1`. The mirror of Part 3 (R2, R3): `IsOdd(n)` unfolds to
`IsEven(n - 1)`, so the call goes to `EvenMod(n - 1)`.

### Worked combination

**W1 · R1 + R2 + R3:** `R1_Ping(i, n)` and `R1_Pong(j, n)` both equal `n - i` (resp. `n - j`) when
`i <= n` (resp. `j <= n`), the precondition of the W1 lemmas; past `n` they return `0`. Two
`{:induction false}` lemmas call each other on `i + 1` (R2, R3); since `i` counts up, they need the
group's measure `decreases n - i` as well (R1).

| Experiment | Verifier |
|---|---|
| off W1 `decreases n - i` | ✗ termination `W1_pong(i + 1, n);` · ✗ termination `W1_ping(j + 1, n);` |
| off W1 `W1_pong(i + 1, n);` | ✗ postcondition `ensures R1_Ping(i, n) == n - i` |

The exercise is the count-down case: the same two calls, on `n - 1`, with no `decreases` at all.

## Traps

- **`%` and `/` are banned outside the spec.** The body `n % 2 == 0` makes both lemmas verify with
  nothing to prove. `./check` reports `%` as "banned for this problem", also in an assert of yours;
  the frozen `ensures` may use it.
- **`{:induction false}` on the spec lemmas** (why it is there): it turns off Dafny's automatic
  induction, so each proof writes its own recursive call (R2). Dropping it would not help here: with
  empty bodies the two lemmas fail without the attribute too. Automatic induction offers a lemma
  only its own statement at smaller arguments, and each lemma here needs the *other* one.
- **Call the other lemma, not the same one.** `EvenMod(n - 1)` inside `EvenMod` gives the same
  "a postcondition could not be proved" error as an empty body: `IsEven(n)` unfolds to
  `IsOdd(n - 1)`, which only `OddMod(n - 1)` talks about.
- **`n - 1` on a `nat`.** A call `IsOdd(n - 1)` or `OddMod(n - 1)` not guarded by `n > 0` gives
  "value does not satisfy the subset constraints of 'nat'".
- **A wrong base case shows up in the lemma, not the predicate.** `IsOdd(0) == true` verifies as a
  definition; `OddMod` then fails with a postcondition error.
- **Calling `IsOdd(n)` instead of `IsOdd(n - 1)`** gives "cannot prove termination": the group's
  measure must shrink on every call.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| two predicates defined through each other | `predicate F(n: nat) { if n == 0 then … else G(n - 1) }` and `G` calling `F` | R1 |
| termination of a group counting down | nothing: the default measure `n` covers every call `n → n - 1` | R1 |
| termination of a group counting up | `decreases n - i` on every member of the group | R1 |
| induction by hand on a `{:induction false}` lemma `L` | `if n > 0 { L(n - 1); }` (`L` is the lemma being proved) | R2 |
| a fact about `F` that needs one about `G` | two lemmas, each calling the other on `n - 1` under `if n > 0` | R3 |
| mutual lemmas whose argument counts up | the calls on `i + 1` plus `decreases n - i` on each lemma | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

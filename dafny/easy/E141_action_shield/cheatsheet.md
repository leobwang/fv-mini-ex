# E141 · A safe-RL shield: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and methods, `requires`/`ensures`, sequences and indexing
`s[i]`. **New here:** what a function's `requires` gives its body and costs its callers, the
`if c then e1 else e2` expression, and a minimal-interference postcondition, on the one-step shield
of safe reinforcement learning.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E141` checks that. A probe that is not an
`assert` (R1's `var y := R1_at(s, 3);`) is a broken alternative: its row lists what it breaks.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: `ensures Shield(safe, a, fallback) < \|safe\| && safe[…]`) | on some path the returned action may be unsafe (or out of range) | return the proposal only when the test says it is safe, and `fallback` otherwise |
| a postcondition could not be proved on this return path (+ related location: `ensures safe[a] ==> …`) | the shield overrides a proposal that was already safe | pass `a` through on the safe branch |
| index out of range | `s[i]` with `i` not known to be below `\|s\|` | a `requires` (R1) or a guarding test (R2) |
| function precondition could not be proved (+ related location: the `requires`) | an application `F(t)` whose argument does not meet `F`'s `requires` | prove the `requires` at that argument first |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Shield`

Statement: shielded reinforcement learning (Alshiekh et al., 2018) puts a **shield** between a
learning agent and the robot. At each discrete decision step the agent proposes an action `a`, and
the shield decides what is executed. The model here is one step:

| Name | Meaning |
|---|---|
| action | a `nat` index `0 .. \|safe\| - 1` |
| `safe: seq<bool>` | the safe set for the current state: `safe[i]` says action `i` is safe. It is computed elsewhere (by a safety game, for example); the shield only reads it |
| `a` | the agent's proposed action, `a < \|safe\|` |
| `fallback` | an action known to be safe: `fallback < \|safe\|` and `safe[fallback]` |
| `Shield(safe, a, fallback)` | the executed action |

The two `ensures` are the two duties of a shield. **Safety:** the executed action is valid and safe.
**Minimal interference:** when the proposal is safe, it is executed unchanged, so the shield never
overrides the agent without reason. The second clause rules out the trivial shield that always
returns `fallback`; the first rules out passing everything through. In the `requires`,
`fallback < |safe|` comes before `safe[fallback]`: `&&` checks left to right, so the index is known
to be in range when it is read. The first `ensures` is ordered the same way.

`Shield` is a **function**, not a method: specs and lemmas can apply it, and its body is known
wherever it is applied (R1's first probe). Later problems in this topic prove facts about a shield
inside lemmas, which a method cannot appear in.

### The precondition

**R1 · `requires i < |s|` on a function** changes the **context**: the `requires` is known in the
body (and in the `ensures`), so the body may index `s[i]`. In exchange, every application `F(t, j)`,
in code or in specs, gets the **goal** `j < |t|`. A function's body is also known where it is
applied: a caller learns `R1_at(s, 2) == s[2]` with no `ensures` saying so. In the exercise the
`requires` is what lets the body read `safe[a]`. Placeholders: `s: seq<int>`, `i: nat`; the caller
knows `|s| == 3`.

| Experiment | Verifier |
|---|---|
| off R1 `requires i < \|s\|` | ✗ index `s[i]` |
| probe `assert x == s[2];` | ✓ known |
| probe `var y := R1_at(s, 3);` | ✗ precondition `var y := R1_at(s, 3);` |

### Choosing between two answers

**R2 · `if c then e1 else e2`** (the expression form, for function bodies) changes the **context**:
`c` is known while `e1` is checked, and `!c` while `e2` is. A test can therefore guard what a branch
needs: in the guide the `else` branch knows `i < |s|` and may index `s[i]`. Every `ensures` is
checked on each branch separately, so each branch must satisfy all of them. Placeholders:
`s: seq<int>`, `i: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `if i >= \|s\| then 0 else` | ✗ index `s[i]` |
| probe `assert i < \|s\|;` | ✓ known |

The probe sits in the `else` branch: `assert F; e` is an expression too, and it shows what the
branch knows.

### Worked combinations

**W1 · R1 + R2:** a speed governor. In gear `g` the driver asks for speed `v`; `limit[g]` is the top
speed in that gear. The governor passes `v` when `v <= limit[g]` and returns `limit[g]` otherwise.
Safety: the result never exceeds the limit. Minimal interference: a request within the limit is
left alone. The `requires` lets the `ensures` and the body read `limit[g]` (R1); the
if-then-else picks the branch (R2).

| Experiment | Verifier |
|---|---|
| off W1 `requires g < \|limit\|` | ✗ index `ensures W1_govern(limit, g, v) <= limit[g]` · ✗ index `if v <= limit[g] then v else` |
| off W1 `if v <= limit[g] then v else` | ✗ postcondition `ensures v <= limit[g] ==> W1_govern(limit, g, v) == v` |

Without the `requires`, the second `ensures` reads `limit[g]` too, but Dafny reports an index error
once and then assumes it, so only the first `ensures` and the body are flagged. Without the test,
the governor always returns the limit: always safe, never minimal. That is the "always fallback"
shield, and the exercise's second `ensures` rejects it the same way.

## Traps

- **Always returning `fallback` is safe but wrong.** The body `fallback` fails the
  minimal-interference `ensures` (`safe[a] ==> …`): a shield must not override a safe proposal.
- **Always returning `a` is no shield.** The body `a` fails the first `ensures`: an unsafe proposal
  would be executed.
- **Substitute the action you know is safe.** `if safe[a] then a else 0` fails the first `ensures`
  on the `else` branch: nothing says action `0` is safe. Only `fallback` comes with `safe[fallback]`.
- **Reading `safe[a]` needs `a < |safe|`.** The `requires` supplies it (R1). Without such a fact,
  every index is an "index out of range" error.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| let a function body index `s[i]` | `requires i < \|s\|` | R1 |
| use a function at an argument | prove its `requires` there first; its body is then known at that argument | R1 |
| a function body with two cases | `if c then e1 else e2` | R2 |
| guard an index inside an expression | `if i >= \|s\| then d else s[i]` | R2 |
| ask what a branch of an expression knows | `assert F; e` in that branch | R2 |
| "the result is always safe" | `ensures Safe(F(x))` | W1 |
| "a safe request is left alone" (minimal interference) | `ensures Safe(x) ==> F(x) == x` | W1 |
| a one-step shield | pass the proposal if it is safe, else a known-safe fallback | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

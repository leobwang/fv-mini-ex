# M267 · STRIPS plan validator: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, datatypes, sequences and slices
`s[..k]`, `for` loops with invariants, early `return i` from a loop (M263). **New here:** set
operators and subset, recursive definitions that peel off the last element and the
extensionality step that unfolds them on a prefix, returning a datatype value, and a lemma proved
by induction on a sequence and called before an early return.

**The domain in one paragraph.** STRIPS (Fikes and Nilsson, 1971) is the classic model of task
planning, and PDDL, the input language of today's planners, keeps its core. The world is
described by facts, propositions such as "gripper empty" or "door 3 open"; a state is the set of
facts that are true. An action has a precondition `pre` (facts that must be true before it runs),
a delete list `del` and an add list `add`. Running it removes `del` and then adds `add`, so a fact
in both lists ends up true. A plan is a sequence of actions; it is valid from a start state when
every action's precondition holds in the state it runs in and the goal facts are all true at the
end. A robot's executive validates a plan before running it, and on failure tells the planner
where it breaks: the first action that cannot run, or "the goal is not reached". The model:
facts are `nat`, states are `set<Fact>`, actions are ground (no parameters or typed objects).
No definitions are shared with earlier problems: `Fact`, `Action`, `Apply`, `Final`,
`Executable`, `Valid` and `Verdict` are fixed here. Not modelled: negative preconditions,
conditional effects, action costs and durations, and the planner itself.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M267` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return`, what the verifier knows does not imply that `ensures`. Each failing `ensures` is reported once, at one return path | a missing invariant, lemma call or extensionality step |
| Related location: this proposition could not be proved | points into the body of a recursive definition (here the `\|plan\| == 0 \|\|` line of `Executable`): the verifier unfolded it once and could not prove the unfolded body | the extensionality step that makes the body's slice match (R2), or a lemma (R4) |
| this invariant could not be proved to be maintained by the loop | one pass of the body can reach its end without the invariant holding for `i + 1` | the R2 step first in the body, or the early return on a bad element |
| a precondition for this call could not be proved | a lemma's `requires` is not known at the call | state the lemma as an implication in its `ensures` instead |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| a call to a ghost predicate is allowed only in specification contexts | compiled code calls `Valid` (or `Executable`) | run the plan in code; keep the ghost predicates for invariants |
| return statement is not allowed in this context (because it is guarded by a specification-only expression), together with assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` whose condition calls a ghost function (`if !(plan[i].pre <= Final(s0, plan[..i])) { return …; }`): the whole `if` is ghost | test against the state variable `s` instead |

---

## Part 1 · `Check`

Statement: run `plan` from `s0` and return `Pass` exactly when it is `Valid`. Otherwise return
`StepFails(k)`, where the first `k` actions run (`Executable(s0, plan[..k])`) and action `k`'s
precondition is not a subset of the state it would run in, or `GoalUnmet`, where every action
runs and the goal is not a subset of the final state. Together the three `ensures` pin the
answer down: `StepFails(k)` names the first failing action, and `GoalUnmet` is the only answer
left for an executable plan that misses the goal. `Final`, `Executable` and `Valid` are ghost,
so the code keeps the current state in a variable and applies `Apply`, which is not ghost.

The invariants here talk about the prefix `plan[..i]`, not about indices `j < i`. The rule is
the one from M263: an invariant is the postcondition's fact with `k` replaced by `i`. In M263
that fact was "every element before `k`"; here `Final` and `Executable` take a whole sequence, so
the fact is about `plan[..k]`, and the invariant about `plan[..i]`.

### Sets

**R1 · `A - B`, `A + B`, `A <= B`** change the **context**: membership in the result is known
element by element, with no step, and `A <= B` (subset) means every element of `A` is in `B`.
In code `<=` on sets is an ordinary test, so `if !(a.pre <= s)` compiles. Placeholders: a tool
rack `rack: set<nat>`, `taken`, `back`, and `t := (rack - taken) + back`.

| Experiment | Verifier |
|---|---|
| probe `assert back <= t;` | ✓ known |
| probe `assert rack - taken <= t;` | ✓ known |
| probe `assert rack <= t;` | ✗ unknown |
| probe `assert forall x :: x in taken && x in back ==> x in t;` | ✓ known |
| probe `assert forall x :: x in taken && x !in back ==> x !in t;` | ✓ known |

The fourth probe is "delete, then add" in `Apply`: a fact in both `del` and `add` ends up true.

### Unfolding on a prefix

**R2 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. `Final` and `Executable`
peel off the last action: `Final(s, plan)` is defined from `Final(s, plan[..|plan| - 1])`. On
`plan[..i + 1]` that is `plan[..i + 1][..i]`, which the verifier does not see as `plan[..i]`
by itself. The assert makes it compare the two element by element (extensionality); afterwards
the definitions unfold one action, from `plan[..i + 1]` to `plan[..i]` (this is M020's R3, for a
predicate as well as a function). Placeholders: the battery `Charge(c0, ds)`, `Powered(c0, ds)`.

| Experiment | Verifier |
|---|---|
| off R2 `assert ds[..k + 1][..k] == ds[..k];` | ✗ postcondition `ensures Powered(c0, ds[..k + 1]) <==> Powered(c0, ds[..k]) && 0 <= Charge(c0, ds[..k]) + ds[k]` |

### A datatype answer

**R3 · `o := Stalled(i);`** changes the **context**: afterwards `o.Stalled?` and `o.at == i` are
known, and so is "`o` is no other constructor" (`!o.Done?`, `!o.Short?`). An `ensures` such as
`o.Stalled? ==> o.at == i` may read the field `o.at` because the guard `o.Stalled?` comes first.
No step is needed; the probes show what is known. Placeholders: `Outcome = Done | Stalled(at) |
Short`.

| Experiment | Verifier |
|---|---|
| probe `assert o.Stalled? && o.at == i;` | ✓ known |
| probe `assert !o.Short?;` | ✓ known |

In the exercise, `return StepFails(i);` makes the second `ensures` a goal with `v.k = i`, and
the first and third `ensures` reduce to `!Valid(s0, plan, goal)` and nothing.

### Induction on a prefix

**R4 · a recursive lemma call `R4_prefix(s[..|s| - 1], k);`** changes the **context**: the call
on the shorter sequence is the induction hypothesis, and its `ensures` becomes known there.
`{:induction false}` turns off Dafny's own induction, so the call is needed. Two slice steps
connect the hypothesis to the goal: "the first `k` of `s[..|s| - 1]` are the first `k` of `s`"
when `k < |s|`, and "`s[..k]` is `s`" when `k == |s|`. The `ensures` is an implication
(`AllPos(s) ==> …`) rather than a `requires AllPos(s)`, so the lemma can be called where
`AllPos(s)` is not known: that is the case W2 needs. Placeholders: `AllPos(s)` (every element of
`s` is positive, peeling off the last element), `k <= |s|`.

| Experiment | Verifier |
|---|---|
| off R4 `assert s[..\|s\| - 1][..k] == s[..k];` | ✗ postcondition `ensures AllPos(s) ==> AllPos(s[..k])` |
| off R4 `R4_prefix(s[..\|s\| - 1], k);` | ✗ postcondition `ensures AllPos(s) ==> AllPos(s[..k])` |
| off R4 `assert s[..k] == s;` | ✗ postcondition `ensures AllPos(s) ==> AllPos(s[..k])` |

Each error also has the related location `|s| == 0 || …` in `AllPos`'s body.

### Worked combinations

**W1 · R2 + a scan:** the first step where the battery runs out. The charge is carried in a
variable `c`, since code may not call the ghost `Charge`. Invariants: `c` is the charge after
`ds[..i]`, and `ds[..i]` is `Powered`. Body: the R2 step first, then return `i` if step `i`
would drain more than `c`. The early return needs nothing else: the invariants give the prefix
facts, the failed test the bad step.

| Experiment | Verifier |
|---|---|
| off W1 `invariant c == Charge(c0, ds[..i])` | ✗ invariant maintained `invariant Powered(c0, ds[..i])` · ✗ postcondition `ensures k < \|ds\| ==> Charge(c0, ds[..k]) + ds[k] < 0` |
| off W1 `invariant Powered(c0, ds[..i])` | ✗ postcondition `ensures Powered(c0, ds[..k])` |
| off W1 `assert ds[..i + 1][..i] == ds[..i];` | ✗ invariant maintained `invariant c == Charge(c0, ds[..i])` · ✗ invariant maintained `invariant Powered(c0, ds[..i])` |

Without the charge invariant, the verifier no longer knows `c` is the charge, so the `Powered`
invariant also breaks: one invariant can depend on another.

**W2 · R2 + R4:** decide `AllPos(s)` with a scan, `ok <==> AllPos(s)`. At the early return the
verifier knows `s[..i + 1]` is not `AllPos`, but the `ensures` needs "`s` is not `AllPos`".
R4 at `k = i + 1` bridges that: if `s` were `AllPos`, so would `s[..i + 1]` be. After the loop
the invariant is about `s[..|s|]`, and one more extensionality step makes that `s`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant AllPos(s[..i])` | ✗ postcondition `return true;` |
| off W2 `assert s[..i + 1][..i] == s[..i];` | ✗ invariant maintained `invariant AllPos(s[..i])` |
| probe `assert !AllPos(s[..i + 1]);` | ✓ known |
| probe `assert !AllPos(s);` | ✗ unknown |
| off W2 `R4_prefix(s, i + 1);` | ✗ postcondition `return false;` |
| probe `assert AllPos(s[..\|s\|]);` | ✓ known |
| probe `assert AllPos(s);` | ✗ unknown |
| off W2 `assert s[..\|s\|] == s;` | ✗ postcondition `return true;` |

The exercise is W1 and W2 together: W1's scan with a state variable and two prefix invariants,
returning `StepFails(i)` at the first bad action, and W2's lemma call before that return and
extensionality step after the loop. The lemma itself is R4 with `Executable` for `AllPos`.

## Traps

- **`Final`, `Executable` and `Valid` are ghost.** `v := if Valid(s0, plan, goal) then Pass
  else GoalUnmet;` is rejected before verification: "a call to a ghost predicate is allowed only
  in specification contexts". `if !(plan[i].pre <= Final(s0, plan[..i])) { return StepFails(i); }`
  gives "return statement is not allowed in this context (because it is guarded by a
  specification-only expression)" and "assignment to non-ghost variable is not allowed in this
  context, because the statement is in a ghost context": the ghost call makes the whole `if`
  ghost. Test against the state variable `s`.
- **`StepFails` needs the lemma; the other answers do not.** Without the lemma call, the only
  error is "a postcondition could not be proved on this return path" at `return StepFails(i)`,
  for the first `ensures` (`v.Pass? <==> …`). The diagnostic facts themselves come from the
  invariants and the failed test.
- **`requires` or implication.** A lemma stated with `requires k <= |p| && Executable(s, p)`
  cannot be called unconditionally before `return StepFails(i)`: "a precondition for this call
  could not be proved", since at that point the plan does not run. Put the implication in the
  `ensures` (R4), or call it as `if Executable(s0, plan) { … }`, which also verifies: the
  branch is then impossible, so after it `!Executable(s0, plan)` is known.
- **Your lemma has no `{:induction false}`, so Dafny inducts by itself.** Deleting the recursive
  call from the lemma still verifies, unlike R4 in the guide. The two slice steps are needed
  either way: without `p[..|p| - 1][..k] == p[..k]` the error is "a postcondition could not be
  proved on this return path" at `if k < |p|`, and without `p[..k] == p` the same error at the
  `else`. An empty lemma body fails.
- **Two extensionality steps in `Check`.** The one in the body unfolds the definitions on
  `plan[..i + 1]` (without it both invariants are "not maintained"); the one after the loop turns
  `plan[..|plan|]` into `plan` (without it, postcondition errors at `return Pass` and
  `return GoalUnmet`).
- **Delete before add.** `Apply(s, a)` is `(s - a.del) + a.add`, so a fact in both `del` and
  `add` stays true. That is fixed by the spec; the code only calls `Apply`.
- **Dafny reports each failing `ensures` once, at one return path.** Dropping the `Executable`
  invariant gives three errors, one per `ensures`, at three different returns.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "every fact of `A` is in `B`" | `A <= B` (also a test in code); its negation `!(A <= B)` | R1 |
| unfold a last-element recursive definition on `s[..i + 1]` | `assert s[..i + 1][..i] == s[..i];`, first in the loop body | R2 |
| return a datatype answer | `return C(i);` then `v.C?` and the field are known | R3 |
| "every prefix of a good sequence is good" | `lemma L(s, k) requires k <= \|s\| ensures P(s) ==> P(s[..k])`, recursive call on `s[..\|s\| - 1]` plus the two slice steps | R4 |
| carry the state of a ghost fold | `var s := s0;`, `invariant s == F(s0, plan[..i])`, update with the compiled step | W1 |
| "the whole sequence is not good" at an early return | call the prefix lemma at `k = i + 1` before `return` | W2 |
| turn `s[..\|s\|]` into `s` after the loop | `assert s[..\|s\|] == s;` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

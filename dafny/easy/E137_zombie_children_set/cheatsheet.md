# E137 · Zombie children of a process: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, sequences, datatypes, `set<T>`
and `in`. **New here:** a set comprehension over the indices of a sequence, discriminators
(`d.C?`) as guards for field reads, a `ghost function` whose result is a set, and the
process-table model that this topic's process problems share: the table is a sequence of slots
indexed by PID (`seq<Slot>`, or `array<Slot>` in methods), a slot is `Free` or
`Used(parent, status)`, and a status is `Running` or `Zombie(code)`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the message it fails with |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E137` checks that. To try a SKELETON
checkpoint, edit a copy of `problem.dfy` and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing at the body (+ related location: the `ensures`) | the set the body builds differs from the `ensures` for some table: a member too many or too few | compare the comprehension's tests with the `ensures`, one by one |
| destructor 'parent' can only be applied to datatype values constructed by 'Used' | a field `s[c].parent` (or `s[c].status`) is read where `s[c].Used?` is not known | put `s[c].Used? &&` to the left of the read (R2) |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'c' | rejected before verification: nothing bounds `c` | start with the range `0 <= c < \|s\| &&` (R1) |
| index out of range | `s[c]` is read where `0 <= c < \|s\|` is not known | the range must come before the tests, not after (R1) |
| wrong number of arguments (got 0, but datatype constructor 'Zombie' expects 1: (code: int)) | rejected before verification: `Zombie` alone is not a value, it needs its exit code | ask the discriminator `s[c].status.Zombie?` (R2) |

---

## Part 1 · `ZombieChildren`

Statement: the process table `s: seq<Slot>` is indexed by PID: `s[c]` is the slot of process
`c`. A slot is `Free`, or `Used(parent, status)` by a process whose parent has PID `parent`. Its
status is `Running` or `Zombie(code)`: a **zombie** has exited with exit code `code`, but its
parent has not collected it with `wait()` yet, so its slot stays `Used` until then.
`ZombieChildren(s, p)` is the set of PIDs `c` with a `Used` slot, parent `p` and a `Zombie`
status: the children that `wait()` by `p` may reap now. It is a `ghost function`: specifications
may use it, compiled code may not. The `ensures` gives every member in both directions:
`c in r` exactly when `c` passes all four tests.

### Building the set

**R1 · `set k | 0 <= k < |s| && P(k)`** (a set comprehension over indices) changes the
**context**: `y` is a member exactly when `0 <= y < |s|` and `P(y)` hold, so a membership
`ensures` that says the same needs no step. The range comes first: it bounds `k` (a comprehension
whose variable nothing bounds is rejected before verification) and it guards the index `s[k]` in
the tests after it, since `&&` checks its right side knowing its left side. The size of the set is
not known. Placeholders: `s: seq<int>`, the test `P(k)` is `s[k] > 0`, in `R1_Positive(s)` (the
places of the positive numbers in `s`) and the lemma `R1_use(s)`.

| Experiment | Verifier |
|---|---|
| off R1 `&& s[k] > 0` | ✗ postcondition `ensures forall k :: k in r <==> (0 <= k < \|s\| && s[k] > 0)` |
| probe `assert 0 in R1_Positive([5, -1]);` | ✓ known |
| probe `assert 1 !in R1_Positive([5, -1]);` | ✓ known |
| probe `assert \|R1_Positive(s)\| <= \|s\|;` | ✗ unknown |
| probe `var bad := set k \| s[k] > 0;` | ✗ "the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'k'" |
| probe `var bad := set k \| s[k] > 0 && 0 <= k < \|s\|;` | ✗ index `var bad := set k \| s[k] > 0 && 0 <= k < \|s\|;` |

Without the step the comprehension is every index of `s`, and the error points at the body, with
the `ensures` as related location: the error the stub `{}` gives in the exercise. The last two
probes are the range left out and the range put last.

### Testing the constructor before reading a field

**R2 · a discriminator `d.C?` before a destructor `d.f`** changes the **goal**: reading the field
`f` of `d` (`d.student`, `d.grade`) adds the goal `d.C?` for the constructor `C` that has `f`, and
`d.C? && …` (or `if d.C? then … else …`) supplies it to everything to its right. A discriminator
of a field, `d.grade.Fail?`, reads `d.grade` first, so it needs `d.Marked?` too. A discriminator
alone adds no goal, and it is the way to ask "built by `C`?" of a constructor with fields (`Fail`
alone is not a value). Every value is built by exactly one constructor, so ruling one out decides
the other. Placeholders: the guide's `datatype Grade = Pass | Fail(points: int)` and
`datatype Paper = Blank | Marked(student: int, grade: Grade)` (an exam paper: blank, or handed
in by a student and marked), and the lemma `R2_use(x)` with `x: Paper`.

| Experiment | Verifier |
|---|---|
| probe `var n := x.student;` | ✗ "destructor 'student' can only be applied to datatype values constructed by 'Marked'" |
| probe `var n := if x.Marked? then x.student else -1;` | ✓ known |
| probe `var b := x.grade.Fail?;` | ✗ "destructor 'grade' can only be applied to datatype values constructed by 'Marked'" |
| probe `var b := x.Marked? && x.grade.Fail?;` | ✓ known |
| probe `var b := x.Marked? && x.grade == Fail;` | ✗ "wrong number of arguments (got 0, but datatype constructor 'Fail' expects 1: (points: int))" |
| probe `var b := x.student == 3 && x.Marked?;` | ✗ "destructor 'student' can only be applied to datatype values constructed by 'Marked'" |
| probe `assert !x.Blank? ==> x.Marked?;` | ✓ known |

The `var` probes ask only whether an expression is accepted. The fifth probe compares with a
constructor that has a field, which is not a value without it. The sixth: a guard to the right of
the read comes too late. In the exercise the slot plays `x`'s part
(`s[c].Used?` before `s[c].parent` and `s[c].status`) and the status plays `grade`'s.

### Worked combination

**W1 · R1 + R2:** the places of the borderline papers in a pile `s: seq<Paper>`: the failed ones
that scored at least 45 points. One comprehension over the places `k` (R1); the tests on `s[k]`
in guard order, `Marked?` before `.grade` and `Fail?` before `.points` (R2). The test lemma
checks it on one pile, where only place 1 holds a borderline paper.

| Experiment | Verifier |
|---|---|
| off W1 `&& s[k].grade.points >= 45` | ✗ postcondition `ensures W1_Borderline([Marked(7, Fail(40)), Marked(8, Fail(47)), Blank, Marked(9, Pass)]) == {1}` |
| probe `assert 0 !in W1_Borderline([Marked(7, Fail(40)), Marked(8, Fail(47)), Blank, Marked(9, Pass)]);` | ✓ known |

Without the step every failed paper counts, and place 0 (40 points) joins the set. The probe
shows that, with the step, the verifier rules place 0 out by itself. The exercise
is the same shape with an equality test (`s[c].parent == p`) and a discriminator as the last test.
A comprehension with no `:: e` part collects its variable itself: here the places, in the
exercise the PIDs.

## Traps

- **The range first.** `set c | s[c].Used? && …` is rejected before verification: nothing bounds
  `c`. With the range at the end instead, `s[c]` is read before `0 <= c < |s|` is known: "index
  out of range".
- **The constructor test before the field.** `s[c].parent == p && s[c].Used?` fails with
  "destructor 'parent' can only be applied to datatype values constructed by 'Used'". `&&` is
  checked left to right, and only the left side is known while the right side is checked.
- **`s[c].status.Zombie?` is the zombie test.** `s[c].status == Zombie` is rejected before
  verification ("wrong number of arguments"): `Zombie` needs its exit code. The discriminator
  asks the question for every code at once.
- **Every test in the `ensures` matters.** Leaving out the parent test or the zombie test still
  verifies as Dafny code, but the `ensures` fails: "a postcondition could not be proved on this
  return path".
- **`ZombieChildren` is ghost.** Specifications may call it, compiled code may not. A method that
  reaps a child has to find it with a loop; that is a later problem of this topic.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the indices of `s` that pass a test | `set k \| 0 <= k < \|s\| && P(k)` | R1 |
| a membership spec of a set result | `ensures forall k :: k in r <==> (…)` (holds with no step for R1's form) | R1 |
| is `d` built by constructor `C`? | `d.C?` | R2 |
| read a field `f` of `C` | `d.C? && … d.f …`, or `if d.C? then … d.f … else …` | R2 |
| a test on a field's constructor | `d.C? && d.f.D?` | R2 |
| several tests on one element | `s[k].C? && s[k].f == v && s[k].g.D?`, guards to the left | W1 |
| the PIDs of a process table with a property | `set c \| 0 <= c < \|s\| && …` over the slots | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

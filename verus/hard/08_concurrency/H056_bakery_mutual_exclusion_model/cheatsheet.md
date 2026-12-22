# H056 · Lamport's bakery for three threads: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `requires`/`ensures`, structs with `..s`, `int`, `nat` and `bool`,
`spec fn`, `proof fn`, lists of `&&&` lines, `Seq` (`s[i]`, `len`, `update`) and reading a `forall`
with `#[trigger]`. No knowledge of threads or locks in Verus is needed. **New here:** an invariant
that you find yourself for a real mutual exclusion algorithm, facts about ordered pairs of threads,
a loop counter as part of an invariant, a value that has been computed but not stored yet, the
choice of a trigger, and induction over a run.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H056` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in `inv_init` | some start state does not satisfy `inv` | a fact in `inv` is too strong. `k` and `m` start with arbitrary values, so state facts about them only for threads that are not outside |
| postcondition not satisfied, in `inv_step` | from some old state that `inv` allows, a step leads to a state that `inv` forbids; the `✘` lines are the facts that break | if a run can reach that old state, the ✘ fact is false: weaken it, for example with a condition. If no run can, add the fact that rules it out (R1), or check the triggers (R5) |
| postcondition not satisfied, in `inv_safe` | `inv` allows a state that is not safe, or its facts are not used because of their triggers | a missing pair fact (R2), or `#[trigger] s.pc[i]` (R5) |
| precondition not satisfied, at a lemma call | the `requires` of the lemma are not known there | call the lemma that supplies them first (W3) |
| could not prove termination | a recursive call is not on a smaller `n` | put it under `if n > 0` or in the `else` of `if n == 0` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its facts; `✘` is one that was not proved | look at the `✘` lines only |
| note: recommendation not met | an index is not known to be inside its sequence; printed only beside a real error | the lengths (W2) |

In the trees Verus writes `s.pc[i]` as `old(s).pc.index(i)`, and a chain such as `0 <= i < 3` or
`1 <= x <= 2` as `tmp%% <= tmp%%`. `old(t)` is just the parameter `t`, not an earlier state. A failed
`before(…)` shows `✘` on its parts `a == b` and `i < j`; the failed fact is the whole `before`.

---

## Part 1 · `inv`

Statement: write `inv(s)`, a fact about one state of the bakery that holds in every state of a run.
`choosing[i]` is a flag, up while thread `i` chooses its number. `num[i]` is its number, 0 for
none. `pc[i]` says where thread `i` is: 0 outside, 1 reading the numbers of all threads, 2 has stored
its number, 3 waiting for the flag of thread `k[i]` (or, when `k[i] == 3`, done with the second loop
and about to enter), 4 waiting for the number of thread `k[i]`, 5 critical. `k[i]` is its loop counter, and `m[i]` the largest number it has read so far.
`before(a, i, b, j)` says that number `a` of thread `i` goes before number `b` of thread `j`.

**R1 · an invariant of a transition system, and strengthening it** change the **goal list**. There
are two goals: the invariant holds at the start, and every step keeps it. In the second one the
verifier knows of the old state only what the invariant says. So a fact can be true in every state
that a run reaches and still fail. The repair is a second fact that rules out the bad old state,
which no run reaches. Placeholders: `s t: Duo` with fields `x` and `y`, which start at 0 and 1; a
move turns `(x, y)` into `(y, x + y)`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& s.x >= 0` | ✗ postcondition `r1_positive(t)` |
| probe `assert(!(s.x == -5 && s.y == 1));` | ✓ known |

**R2 · a fact about every ordered pair, `forall|i: int, j: int| … ==> …`,** when a step changes the
entry of one member `w`. The **goal** is the same `forall` about the new state. Verus splits it by
itself into the pairs in which `w` is first, the pairs in which `w` is second, and the pairs without
`w`. The old fact gives only the last kind. The other two are two different things to know. In the
exercise ask both questions about each action of a thread: what does it do to the pairs in which that
thread is `i`, and to those in which it is `j`? Placeholders: `h[i]` is the height of person `i` in a
row ordered by height; person `w` is replaced by one of height `v`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|i: int, j: int\| 0 <= i < j < h.len() ==> #[trigger] h[i] <= #[trigger] h[j],` | ✗ postcondition `0 <= i < j < h.len() ==> #[trigger] h.update(w, v)[i] <= #[trigger] h.update(w, v)[j]` |
| off R2 `forall\|j: int\| w < j < h.len() ==> v <= #[trigger] h[j],` | ✗ postcondition `0 <= i < j < h.len() ==> #[trigger] h.update(w, v)[i] <= #[trigger] h.update(w, v)[j]` |
| off R2 `forall\|i: int\| 0 <= i < w ==> #[trigger] h[i] <= v,` | ✗ postcondition `0 <= i < j < h.len() ==> #[trigger] h.update(w, v)[i] <= #[trigger] h.update(w, v)[j]` |

**R3 · a loop counter in a fact, `forall|x: int| 0 <= x < k ==> …`,** changes the **goal**: only the
entries that the loop has already read are covered, and one pass adds one entry. When others can
change the table during the loop, the fact about an entry read earlier can be lost (second probe). It
survives a change that keeps the entry at most `best` (third probe). So say in the fact, or prove in
another fact, why the entry is not changed in a bad way. Placeholders: a table `a`, the counter `k`,
the largest value so far `best`, and somebody who writes `v` into entry `w < k`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|x: int\| 0 <= x < k ==> #[trigger] a[x] <= best,` | ✗ postcondition `forall\|x: int\| 0 <= x < k + 1 ==> #[trigger] a[x] <= (if a[k] > best { a[k] } else { best })` |
| probe `assert(a[k] <= best);` | ✗ unknown |
| probe `assert(forall\|x: int\| 0 <= x < k ==> #[trigger] a.update(w, v)[x] <= best);` | ✗ unknown |
| probe `assert(v <= best ==> forall\|x: int\| 0 <= x < k ==> #[trigger] a.update(w, v)[x] <= best);` | ✓ known |

**R4 · an order on pairs `(day, number)`, where the number decides between equal days.** It needs no
step: Verus unfolds the spec fn. For two different numbers exactly one of the two goes first. So
"the other one does not go first" gives "this one goes first", and "both go first" is `false`.
The numbers must be known to be different. Placeholders: `sooner(d1, s1, d2, s2)`: train `s1` on
day `d1` goes before train `s2` on day `d2`.

| Experiment | Verifier |
|---|---|
| off R4 `s1 != s2,` | ✗ postcondition `sooner(d1, s1, d2, s2)` · ✘ `old(s1) < old(s2)` |
| probe `assert(d1 < d2);` | ✗ unknown |
| probe `assert(!(sooner(d1, s1, d2, s2) && sooner(d2, s2, d1, s1)));` | ✓ known |

**R5 · the choice of the trigger** changes the **context**: the verifier uses a `forall` fact only at
terms that match its trigger. After a step the goal is about entries of the new state, such as
`pos.update(w, …)[i]`, and these lead the verifier to the old entries `pos[i]`. So a fact whose
triggers are entries is used. A fact whose trigger is a named condition, `#[trigger] behind(pos, i, d)`,
is not: nothing mentions the condition about the old state. When you write no `#[trigger]`, Verus
picks the named condition by itself. Placeholders: `doors_named` and `doors_raw` say the same,
"every door behind a guard is locked", with those two triggers.

| Experiment | Verifier |
|---|---|
| off R5 `doors_raw(pos, locked),` | ✗ postcondition `doors_raw(pos.update(w, pos[w] + 1), locked)` |
| probe `assert(doors_named(pos.update(w, pos[w] + 1), locked));` | ✓ known |

In the first row `doors_named(pos, locked)` is still a `requires`, and it does not help. The probe
shows that the other direction is no problem: the goal may have any trigger, only the known fact
needs the right one. In `inv` every fact is both.

**W1 · R1, with a value that is computed and not stored yet:** `lowest <= price` is not kept by the
action that stores the private copy as the new price. So the invariant also speaks about the copy,
while the editor is between the two actions. The manager keeps that second fact only by looking at
the flag `busy` before changing `lowest`. Placeholders: `s: Board`; `draft` computes the copy and
puts the flag up, `post` stores the copy and takes it down, `set_lowest` changes `lowest`.

| Experiment | Verifier |
|---|---|
| off W1 `&&& !s.busy` | ✗ postcondition `w1_good(t)` · ✘ `old(t).lowest <= old(t).copy` |
| off W1 `&&& s.busy ==> s.lowest <= s.copy` | ✗ postcondition `w1_good(t)` |

**W2 · R2 + R3 + R5:** a complete invariant for several guards with loop counters, whose check takes
two actions. A guard sees that the door is locked, and walks on one action later. In between, only
`at[i] == 1` remembers what was seen, so the invariant says what it means. Placeholders: `s: Hall`;
`pos[i]` is the door in front of guard `i`, `at[i]` is 1 when the guard has seen that it is locked.

| Experiment | Verifier |
|---|---|
| off W2 `&&& s.pos.len() == s.at.len()` | ✗ postcondition `w2_good(t)` |
| off W2 `&&& forall\|i: int\| 0 <= i < s.at.len() ==> 0 <= #[trigger] s.pos[i] <= s.locked.len()` | ✗ postcondition `w2_good(t)` · ✘ `old(t).locked.index(old(t).pos.index(i))` |
| off W2 `&&& forall\|i: int\| 0 <= i < s.at.len() && #[trigger] s.at[i] == 1 ==> s.pos[i] < s.locked.len() && s.locked[s.pos[i]]` | ✗ postcondition `w2_good(t)` · ✘ `doors_raw(old(t).pos, old(t).locked)` |

A locked door stays locked. In the exercise that is different: what thread `i` saw of thread `j` can
change afterwards, because `j` can start again. Which fact about `j` is still true then?

## Part 2 · `bakery_safe`

Statement: in the last state of every run at most one thread is critical.

**R6 · induction over a run** changes the **context**: the recursive call at `n - 1` adds the fact
about the previous state. The step from there to state `n` is one instance of the `forall` in the
definition of a run. The verifier uses it only when its trigger term, here `by[n - 1]`, is written
somewhere, so assert the step or call a lemma that mentions it. Placeholders: `tank(vs, by)`: the
water levels `vs` start at 0, and `by[n] >= 0` is poured in between `vs[n]` and `vs[n + 1]`.

| Experiment | Verifier |
|---|---|
| off R6 `r6_never_empty(vs, by, n - 1);` | ✗ postcondition `vs[n] >= 0` |
| off R6 `assert(poured(vs[n - 1], vs[n], by[n - 1]));` | ✗ postcondition `vs[n] >= 0` |
| probe `assert(vs[n] >= vs[n - 1]);` | ✗ unknown |

**W3 · R6 + W2:** the invariant of the hall holds at every index of a run: the call at `n - 1`, then
the step lemma for the step in between. The step lemma's arguments mention `by[n - 1]`, so no
`assert` is needed.

| Experiment | Verifier |
|---|---|
| off W3 `w3_good_at(hs, by, n - 1);` | ✗ precondition `w2_good(s)` |
| off W3 `w2_keeps(hs[n - 1], hs[n], by[n - 1]);` | ✗ postcondition `w2_good(hs[n])` |

## Traps

- **True is not enough.** `inv_step` starts from any state that `inv` allows, also one that no run
  reaches. `safe` is true in every state of a run, and as `inv` it fails there (R1).
- **Two threads can have the same number.** Both may read the old numbers before either stores its
  own. With `num[i] < num[j]` in place of `before(…)` the invariant is false, and with `<=` it is too
  weak for `inv_safe`.
- **`num[j] == 0` does not mean that `j` is harmless.** `j` may have read `num[i]` before `i` stored it,
  and be about to store a small number. That is why the code waits for `choosing[j]` first. Without
  that wait two threads can be critical: threads 0 and 1 both read three zeros; 1 stores the number
  1, finds `num[0] == 0` and goes in; 0 stores the number 1 too, and goes in because of its smaller id.
- **A fact that supports another one is needed earlier.** Fact 5 stated only for an `i` that is done
  with `j` fails in `inv_step`. Ask what `i` relies on in the very step that makes it done with `j`.
- **After `i` is done with `j`, `j` can leave and come back.** Then `j` has no number, or a new one. So
  every pair fact must also say where `j` is.
- **A named condition is a bad trigger** (R5). Without `#[trigger] s.pc[i]` and `#[trigger] s.pc[j]` a
  correct invariant whose conditions are spec fns fails in `inv_step` and in `inv_safe`. The call
  `before(…)` alone is enough to break `inv_safe`. Only when every condition is written out, `before`
  too, does Verus pick triggers that work, and then you can leave the two marks out.
- **Ranges for `k` are true but not needed.** If you do write `0 <= s.k[i] <= 3` for `pc[i] >= 1`, you
  also need `s.k[i] < 3` at `pc[i] == 4`, or `inv_step` fails. For a thread outside it is false: `k`
  starts with an arbitrary value.
- **A model, not a lock you can ship.** On real hardware the loads and stores must be sequentially
  consistent; with weaker ones (acquire/release or relaxed) the algorithm is wrong. Numbers grow without
  bound. That a waiting thread gets in at all is not proved.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a true fact that a step does not keep | add the fact that rules the bad old state out | R1 |
| a fact for every two different threads | `forall\|i: int, j: int\| 0 <= i < 3 && 0 <= j < 3 && i != j && … ==> …` | R2 |
| "the loop of `i` has gone past `j`" | `j < s.k[i]`, together with the places `pc[i]` where it counts | R3 |
| "`j` does not go first" becomes "`i` goes first" | nothing, but `i != j` must be known | R4 |
| a pair fact that Verus uses after a step | `#[trigger] s.pc[i] … && #[trigger] s.pc[j] …` | R5 |
| a number that is about to be stored | a fact about the private copy, for the places in between | W1 |
| what a finished check has shown | say what the `pc` value after it means | W2 |
| the entry that `update` writes is known | the lengths as a fact of `inv` | W2 |
| a fact in every state of a run | induction on `n`: the call at `n - 1`, then the step lemma | R6, W3 |

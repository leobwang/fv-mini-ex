# M105 · Peterson's algorithm: find the invariant: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `requires`/`ensures`, structs, `int` and `bool`, `spec fn`, `proof fn`,
lists of `&&&` lines, `Seq` (`s[i]`, `len`, `seq![..]`) and reading a `forall`. No knowledge of
threads or locks in Verus is needed. **New here:** a transition system (states, start states and
steps written as `spec fn`s), an invariant of it, strengthening, `Seq::update` in a step, and a
`forall` over two threads with `#[trigger]`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M105` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in `inv_init` | some start state does not satisfy `inv` | a fact in `inv` is too strong, or false |
| postcondition not satisfied, in `inv_step` | from some old state that `inv` allows, a step leads to a state that `inv` forbids; the ✘ line is the fact that breaks | if a run can reach that old state, the ✘ fact is false: weaken it. If no run can, add the fact that rules the old state out (R3, R5) |
| postcondition not satisfied, in `mutex` | `inv` allows a state with both threads critical | a fact is missing (R3), or the fact is there but its trigger is on `s.pc[1 - i]`: mark `s.pc[i]` (R4) |
| Could not automatically infer triggers for this quantifier | Verus found no term to mark by itself, and stopped before proving anything | write `#[trigger]` before `s.pc[i]` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed `ensures` split into its facts; `✘` is one that was not proved | look at the `✘` line only |
| note: recommendation not met (at `s.pc[0]`) | an index is not known to be inside its sequence; printed only beside a real error | the lengths in `inv` (R2) |

In the trees Verus writes `s.pc[k]` as `old(s).pc.index(k)`, `!(A && B)` as `A ==> !(B)`, and
`0 <= i < 2` as a chain of `let tmp%%`. `old(t)` is just the parameter `t`, not an earlier state.

---

## Part 1 · `inv`

Statement: write `inv(s)`, a statement about one state of Peterson's algorithm, so that three frozen
theorems verify: every start state satisfies it (`inv_init`), every action of either thread keeps it
(`inv_step`), and it implies that `pc[0]` and `pc[1]` are not both 3 (`mutex`). `flag[i]` says that
thread `i` wants to go in, `turn` is the thread that goes first if both want to, and `pc[i]` is how
far thread `i` has got: 0 outside, 1 flag raised, 2 waiting, 3 critical.

### Reading a step

**R1 · `t == S { x: e, ..s }`** changes the **context**. A step relation has to say what happens to
every field: a field it does not mention is unknown afterwards, not unchanged. The struct update
`..s` says that all fields not named are those of `s`. Placeholders: `s t u: Slot`, a struct with the
fields `x` and `y`; `t` is described field by field, `u` by `bump`, which uses `..s`.

| Experiment | Verifier |
|---|---|
| off R1 `t.y == s.y,` | ✗ postcondition `t == u` · ✘ `old(t).y == old(u).y` |
| probe `assert(u.x == s.x);` | ✗ unknown |

**R2 · `p.update(i, v)`** changes the **context**: it is `p` with entry `i` replaced by `v`. The
length and the other entries are known to be unchanged without any condition. That entry `i` is `v`
is known only for an `i` inside `p`, so the length of `p` must be known. In an invariant, nothing
else supplies it: the length has to be one of the facts. Placeholders: `p q: Seq<int>`, `i` is 0
or 1.

| Experiment | Verifier |
|---|---|
| off R2 `p.len() == 2,` | ✗ postcondition `q[i] == 7` · ✘ `old(q).index(old(i)) == 7` |
| probe `assert(q.len() == 2);` | ✓ known |

### Finding the invariant

**R3 · an invariant of a transition system, and strengthening it** change the **goal list**. There
are two goals: the invariant holds at the start, and every step keeps it. In the second one the
verifier knows of the old state only what the invariant says. So a fact can be true in every
reachable state and still fail. In the guide a number starts at 0 and each step adds 2. `a != 7` is
always true, but it allows `a == 5`, and from there the step reaches 7. The repair is a second fact
that is kept as well and that rules 5 out. A larger invariant is a larger goal, but also a larger
assumption. Placeholders: `walk(a, b)`, a step from `a` to `b`.

| Experiment | Verifier |
|---|---|
| off R3 `&&& a % 2 == 0` | ✗ postcondition `r3_good(b)` |
| probe `assert(a != 5);` | ✓ known |

**R4 · `forall|i: int| 0 <= i < 2 && #[trigger] p[i] == 5 ==> p[1 - i] == 0`** changes the
**context**: one fact for both indices, with `1 - i` for the other one. The verifier uses it only at
terms that look like the marked one, so every `p[k]` that appears gives the fact for `i = k`. When
the body reads the same sequence at `i` and at `1 - i`, Verus does not choose a trigger by itself,
and the mark is required. Put it on the term with the plain index, `p[i]`. A mark on `p[1 - i]` is
accepted, but a later `p[0]` does not match it, because the verifier does not solve `1 - i == 0`
for `i`: the fact is then true, written down, and never used. Two lines without `forall`, one for index 0 and one for index 1, say the
same and need no trigger. Placeholders: `p: Seq<int>`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|i: int\| 0 <= i < 2 && #[trigger] p[i] == 5 ==> p[1 - i] == 0,` | ✗ postcondition `p[0] == 0` |
| probe `assert(forall\|i: int\| 0 <= i < 2 && p[i] == 5 ==> p[1 - i] == 0);` | ✗ unknown |

The probe is not a false statement: the error is "Could not automatically infer triggers for this
quantifier".

**R5 · one more `requires` in your own copy of a failing step proof** changes the **context**: it
leaves fewer old states. If the copy verifies, the states you excluded were the only trouble. Then
ask why no run reaches them; the answer is the fact to add (R3). For a protocol, pick one action at
a time. The copy is only for looking: delete it afterwards. Placeholders: `r5_weak(a)`, which is
`a != 7` alone.

| Experiment | Verifier |
|---|---|
| off R5 `a != 5,` | ✗ postcondition `r5_weak(b)` |
| probe `assert(a % 2 == 0);` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** two runners and one baton. Runner `i` starts only when `baton == i`, and
hands the baton over when it stops. The useful fact is not "never both running" but the reason for
it: a runner that runs has the baton. Two running runners would need `baton == 0` and `baton == 1`.

| Experiment | Verifier |
|---|---|
| off W1 `&&& s.at.len() == 2` | ✗ postcondition `w1_good(t)` |
| off W1 `&&& forall\|i: int\| 0 <= i < 2 && #[trigger] s.at[i] == 1 ==> s.baton == i` | ✗ postcondition `s.at[0] != 1 \|\| s.at[1] != 1` |

Without the baton fact the step proof still verifies: the length alone is kept. It is just too weak
to give the property.

**W2 · R2 + R3 + R4:** a room with one bit `busy`. A person goes in only when `busy` is false. Here
"not both inside" is itself one of the facts, and it needs a second one that ties the shared bit to
where each person is. Each of the two needs the other.

| Experiment | Verifier |
|---|---|
| off W2 `&&& s.at[0] != 1 \|\| s.at[1] != 1` | ✗ postcondition `w2_good(t)` · ✘ `old(t).busy` |
| off W2 `&&& forall\|i: int\| 0 <= i < 2 && #[trigger] s.at[i] == 1 ==> s.busy` | ✗ postcondition `w2_good(t)` · ✘ `!(old(t).at.index(1) == 1)` |
| probe `assert(s.at[1 - i] != 1);` | ✓ known |

The exercise has both kinds of shared variable: flags that follow a thread's position, as `busy`
does, and a turn that decides between the two, as `baton` does.

## Traps

- **The wait is one step that reads two variables.** Real code reads `flag[1 - i]` and `turn` one
  after the other. The model loses no run by this: one good read is enough to go in, and a bad one
  changes no shared variable. A test that needs *both* reads to be good could not be merged this way.
- **True is not enough.** `inv_step` starts from any state that `inv` allows, also one that no run
  reaches. "Not both critical" is true, and fails there (R3).
- **A fact about thread `i` must also survive the steps of thread `1 - i`.** A critical thread stands
  still while the other one raises its flag and writes `turn`.
- **`turn == i` does not hold in every state where thread `i` is critical.** It may have got in
  because the other flag was down. Say what the other thread must have done for the fact to hold.
- **`turn = 1 - i` gives way.** Thread `i` writes the *other* thread's number, and may pass when
  `turn == i`.
- **The two writes are in this order for a reason.** If a thread wrote `turn` first and raised its
  flag second, both could end up critical.
- **The three theorems are frozen, with empty bodies.** An `assert` cannot be put inside them: put it
  in your own copy below the last spec region (R5).
- **`inv = false` passes `inv_step` and `mutex`.** Only `inv_init` rejects it, so read which theorem
  fails, not how many.
- **A model, not a lock you can ship.** Real CPUs may let a thread read the other flag before its own
  write is visible, so real code needs sequentially consistent atomics.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "only these fields change" | `t == State { turn: e, ..s }` | R1 |
| the entry that `update` writes is known | the length as a fact of `inv`: `s.pc.len() == 2` | R2 |
| a true fact that a step does not keep | add the fact that rules the bad old state out | R3 |
| one fact for both threads | `forall\|i: int\| 0 <= i < 2 && #[trigger] s.pc[i] == … ==> …` | R4 |
| the other thread | `1 - i`, as in `s.pc[1 - i]` | R4 |
| find the action that breaks `inv` | a copy of the step theorem with `s.pc[i] == k` in `requires` | R5 |
| a shared variable decides who is in | tie it to the thread that is in | W1 |
| a shared bit follows a thread's position | tie it to that position, and keep both facts | W2 |
| one fact per line | `&&& A ==> B`; `&&&` binds weakest, so no parentheses are needed | |

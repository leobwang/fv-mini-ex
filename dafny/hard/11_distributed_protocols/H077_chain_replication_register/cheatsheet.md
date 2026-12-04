# H077 · Chain replication refines a register: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R3 is the
function `R3_lastSeen`; W1 is the function `Unread` and the lemma `W1_append`). Toggle its step and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M127 and M129: a protocol as a ghost state machine (`Init`, named steps, `Next`), the
default channel model, an invariant and its obligations, an abstraction function with
`requires Inv(s)`, a spec step as a goal. E108: a behavior as a `seq<State>`. E109: a
counterexample to induction. Dafny basics: lemmas, datatypes, sequences and slices. **New here:**
steps with labels and label-matching refinement (an `Internal` step is a spec stutter); designing
both `Inv` and `Abs`; the sequence prefix `<=`; induction along the chain; a lemma call inside a
function body; a `forall` statement that turns a lemma into a fact about every index; building a
witness sequence with `seq(n, …)`; trace inclusion over whole behaviors.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the part of a predicate that failed. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H077` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location a conjunct of your `Inv`, through `Inv(c, s')` or `Inv(c, b[i])`) | that conjunct is not kept by some step: `Inv` is not inductive yet | find the counterexample to induction (E109): which step, from which state? Strengthen `Inv` |
| a postcondition could not be proved on this return path (+ related location a case of `SpecNext`, e.g. `a' == a.(pending := …)`) | the chain step does not map to the spec step with its label: a fact about `Abs` of one of the two states is missing | the lemma that gives it (W1), or a better `Abs` |
| lower bound out of range (at a slice `t[k..]`) | `k <= \|t\|` is not known where the slice is written | a lemma call before it, even inside a function body (R3) |
| index out of range | the same for an index `t[k]`, or an index written before the guard that bounds it | a lemma call (R3); in a predicate, put the bound first |
| index out of range (at a milestone's `ensures`, e.g. `s.hist[j] <= s.hist[0]` of `ChainPrefix`, or in `Abs`), while `Inv` has no sizes conjunct | `\|s.hist\| == c.n` is not known, so no index into `hist` is in range; the stub's first error is this one | add the sizes role (`WF`) to `Inv` |
| function precondition could not be proved (+ related location `requires Inv(c, s)` of `Abs`) | `Abs(c, t)` is written where `Inv(c, t)` is not known, e.g. inside `seq(…)` | a `forall` statement that proves `Inv` at every index first (R4, R5) |
| a precondition for this call could not be proved | the same for a lemma call (`RefinesStep(…)`) | the same |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | call the lemma at the bound variable in the body (R4) |
| out-parameter 'a', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub's main lemma never assigns `a` | `a := seq(…);` |

---

## Part 1 · `Inv`

Statement: yours to design. `Inv` must hold at `Init`, be kept by every step, and be strong enough
for `Abs` and for every spec step. It has three roles: the sizes, the chain is ordered (a server
has applied only what the server before it applied, in the same order), and messages tell the
truth (what a message says about its sender is so). With the stub `true`, `BehaviorInv` holds by
itself, but nothing else does: the first error is "index out of range" in `ChainPrefix`'s
statement (and in your `Abs` once it indexes `hist`), since without the sizes no index into `hist`
is in range. `false` would fail at `Init`.

**R1 · `a <= b` on sequences (a is a prefix of b)** changes the **context**: `|a| <= |b|` and
`a[k] == b[k]` for every `k < |a|` are known, and prefix is transitive with no step. Extending a
prefix by one element, `a + [x] <= b`, needs exactly that the next element of `b` is `x`: the
exercise's `Apply` step does that, and the message's truth supplies `x`. Placeholders:
`a b c: seq<int>`, an index `k < |a|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|a\| <= \|c\|;` | ✓ known |
| probe `assert a[k] == c[k];` | ✓ known |
| probe `assert a <= c;` | ✓ known |
| probe `assert b <= a;` | ✗ unknown |
| off R1 `requires a <= b` | ✗ postcondition `ensures a + [x] <= b` |

## Part 2 · `ChainPrefix` (milestone)

Statement: under `Inv`, every server's history is a prefix of the head's. With `Inv` stating the
order for neighbours, that is an induction along the chain.

**R2 · a recursive lemma call at `j - 1`** changes the **context**: the lemma's `ensures` at
`j - 1` becomes known (the induction hypothesis). `{:induction false}` turns off Dafny's own
induction, so the call is the only source of the hypothesis. Placeholders: `pos: seq<nat>`,
bookmarks of readers in one log; `Desc(pos)`: every entry is at most the one before it
(`forall i :: 0 < i < |pos| ==> pos[i] <= pos[i - 1]`); `R2_first(pos, j)`: `pos[j] <= pos[0]`.

| Experiment | Verifier |
|---|---|
| probe `assert pos[j] <= pos[j - 1];` | ✓ known |
| probe `assert pos[j - 1] <= pos[0];` | ✗ unknown |
| off R2 `R2_first(pos, j - 1);` | ✗ postcondition `ensures pos[j] <= pos[0]` |

The neighbour fact is known by itself (Desc at `j`); the fact about `j - 1` and the head is what
the call adds. In the exercise the same shape gives `s.hist[j] <= s.hist[0]` from the chain
conjunct.

## Part 3 · `Abs`

Statement: yours to design: the spec state a chain state stands for, assuming `Inv`. A chain
`Read(v)` must be a register `Read(v)`, and `pending` must hold exactly the writes submitted and
not yet committed, oldest first. Which servers see a write first and last?

**R3 · a lemma call inside a function body, `L(x); e`,** changes the **context** for `e`: `L`'s
`ensures` is known while `e` is checked. An index or a slice in `e` must be in range, and when
that needs induction, a lemma supplies it. Placeholders: `R3_lastSeen(pos, log)`, the log entry
at the last reader's position, given `Desc(pos)` and `pos[0] < |log|`.

| Experiment | Verifier |
|---|---|
| off R3 `R2_first(pos, \|pos\| - 1);` | ✗ index `log[pos[\|pos\| - 1]]` |

In the exercise the bound is a slice's lower bound, and the message is "lower bound out of
range" at the slice.

## Part 4 · `RefinesStep` (milestone)

Statement: from `Inv(c, s)` and one step with label `l`, prove `Inv(c, s')` and
`SpecNext(Abs(c, s), Abs(c, s'), l)`. `SpecNext` is a `match` on the label, and so is `Next`: the
verifier splits the goal by the label by itself, so no `match` is needed in the proof. An
`Internal` step must leave `Abs` unchanged (a stutter). With the right `Inv`, `Inv(c, s')` and the
`Read` and `Internal` cases need no step.

### Worked combination

**W1 · R2 + R3: a slice of an append.** `Unread(pos, log)` is what the last reader has not read
yet, `log[pos[|pos| - 1]..]`, well-formed by R3's move. When the log grows by `v`, the unread part
grows by `v`. `(log + [v])[p..] == log[p..] + [v]` is automatic, but only when `p <= |log|` is
known, and the definition of `Unread` does not export that: the lemma call inside a function body
helps only the body. Call the lemma again in the proof.

| Experiment | Verifier |
|---|---|
| probe `assert pos[\|pos\| - 1] <= \|log\|;` | ✗ unknown |
| off W1 `R2_first(pos, \|pos\| - 1);` | ✗ postcondition `ensures Unread(pos, log + [v]) == Unread(pos, log) + [v]` |

In the exercise this is the `Submit(v)` case, when `Abs`'s `pending` is a slice of a history
that grows by `v`. The `Commit` case needs more: the message the tail applies carries its
sender's entry, and the register needs the first pending write. A milestone fact relating the
two servers' histories closes it.

## Part 5 · `BehaviorInv` (milestone)

Statement: `Inv` holds at every state `b[i]` of a behavior.

**W2 · R2 along a run.** `Ok` holds at every state of a run of the guide's meter: the recursive
call gives `Ok` one state earlier, and the move from there keeps it with no further step (the
verifier unfolds `Move` by the label). Placeholders: the meter `M(lo, hi)` with labels `Put(d)`,
`Look(v)`, `Shift`; `IsRun(r, acts)`: `r[0]` starts at `M(0, 0)` and `r[i]` moves to `r[i + 1]`
with label `acts[i]`; `Ok(m)`: `m.lo <= m.hi`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_runOk(r, acts, i - 1);` | ✗ postcondition `ensures Ok(r[i])` |

In the exercise the same shape needs no call to `RefinesStep`: once `Inv` is right, one step keeps
it by itself.

## Part 6 · `ChainRefinesRegister`

Statement: for every behavior `b` with labels `ls`, return a run `a` of the spec machine with the
same labels. That is **trace inclusion**: what an observer sees of the chain (submits, commits,
reads) is something the one register could also show. The run is `Abs` at every state.

**R4 · `forall j | R(j) ensures Q(j) { L(j); }`** changes the **context**: it proves `Q(j)` for an
arbitrary `j`, with the body's lemma call at that `j`, and afterwards
`forall j :: R(j) ==> Q(j)` is known. One lemma becomes a fact about every index. Placeholders:
`pos` with `Desc(pos)` and `|pos| > 0`; the claim `pos[j] <= pos[0]` for all `j`.

| Experiment | Verifier |
|---|---|
| probe `assert pos[\|pos\| - 1] <= pos[0];` | ✗ unknown |
| off R4 `R2_first(pos, j);` | ✗ forall postcondition `forall j \| 0 <= j < \|pos\| ensures pos[j] <= pos[0] {` |

**R5 · `seq(n, j requires 0 <= j < n => F(j))`** changes the **context**: afterwards the length
`n` and every element are known. The lambda's body is checked with the facts known before the
line, so a function with a `requires` can be used inside it when a `forall` fact (R4) supplies
that `requires` at every `j`. Placeholders: `Room(top, p)`, `top - p` as a `nat`, with
`requires p <= top`; `room[j] == Room(pos[0], pos[j])`.

| Experiment | Verifier |
|---|---|
| off R5 `R4_all(pos);` | ✗ precondition `room := seq(\|pos\|, j requires 0 <= j < \|pos\| => Room(pos[0], pos[j]));` |
| probe `assert room[\|pos\| - 1] == pos[0] - pos[\|pos\| - 1];` | ✓ known |

### Worked combination

**W3 · R4 + R5 + W2: every run of the meter is a run of its spec.** The spec machine is one number
`g`, the gap `hi - lo` (`Gap`, recursive, with `requires Ok(m)`); `SpecMove(g, g', a)` is a
`match` on the label, and `Shift` is a stutter. The spec run is `Gap` at every state: first `Ok`
everywhere (R4 with W2), then the sequence (R5), then each spec step (R4 with the given `MoveOk`,
the meter's `RefinesStep`). `g[0] == 0` needs no step.

| Experiment | Verifier |
|---|---|
| off W3 `forall i \| 0 <= i < \|r\| ensures Ok(r[i]) { W2_runOk(r, acts, i); }` | ✗ precondition `g := seq(\|r\|, i requires 0 <= i < \|r\| => Gap(r[i]));` · ✗ precondition `MoveOk(r[i], r[i + 1], acts[i]);` |
| off W3 `forall i \| 0 <= i < \|acts\| ensures SpecMove(g[i], g[i + 1], acts[i]) { MoveOk(r[i], r[i + 1], acts[i]); }` | ✗ postcondition `ensures IsSpecRun(g, acts)` |

The exercise is W3 with `Inv` for `Ok`, `Abs` for `Gap`, `BehaviorInv` for `W2_runOk` and
`RefinesStep` for `MoveOk`.

## Traps

- **`Abs`'s lemma call helps only its body.** Inside `Abs`, a lemma call can make a slice
  well-formed. Elsewhere `Abs(c, s)` unfolds to its value, but the bound the call gave is not known
  with it. `RefinesStep`'s `Submit` case needs it again (W1).
- **`Commit` needs the first pending write, not just the sender's entry.** The message the tail
  applies says what its sender has at that index. A fact about the tail alone leaves both halves
  of `SpecNext`'s `Commit` case unproved.
- **The `Commit` message needs no name.** `Next`'s `Commit` case is `exists m: Msg :: …`, and the
  verifier uses it by itself: the milestone call alone closes the case. To name the message anyway,
  write the type, `var m: Msg :| m.dst == c.n - 1 && Apply(c, s, s', m);`, inside
  `if l.Commit? { … }`. Without `: Msg`, Dafny stops before verifying with "type of the receiver is
  not fully determined at this program point" (the field access `m.dst` does not fix `m`'s type).
  Outside the `if`, the `exists` is not known: "cannot establish the existence of LHS values".
- **Milestones are optional.** They are written for the chain conjunct stated server by server,
  as the protocol copies. If your `Inv` states the order differently, change or delete the
  milestones that no longer fit.
- **Order inside a conjunct.** `&&` and `==>` are checked left to right: an index whose bound
  comes later in the same conjunct makes the predicate itself fail with "index out of range".
  Write the bound first.
- **Until `Inv` has the sizes, the statements fail.** With the stub `true`, the first error is
  "index out of range" at `ChainPrefix`'s `ensures s.hist[j] <= s.hist[0]`, in a statement you did
  not write. It is `Inv` that is missing something (the sizes role), not the milestone.
- **A missing messages conjunct shows up as the chain breaking.** Without it, an `Apply` may append
  any value, so the chain conjunct fails in `RefinesStep` and `BehaviorInv` (and the `Commit`
  case). That is the counterexample to induction: a message whose value is not the sender's entry.
- **`{:induction false}` on the milestones.** It turns off Dafny's automatic induction so the
  recursive call is the proof. Keep it on any recursive lemma you add.
- **No `match` on the label is needed.** `Next` and `SpecNext` are `match`es on `l`; the verifier
  splits by the label by itself. A `match l { … }` in `RefinesStep` also works.
- **The stub's `a` is unassigned.** The empty main lemma also reports "out-parameter 'a' … might be
  uninitialized"; it goes away with `a := seq(…);`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: a missing `Inv` conjunct, a missing lemma call, or a missing `forall` statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "a is a prefix of b" | `a <= b` (gives `\|a\| <= \|b\|`, `a[k] == b[k]`; transitive) | R1 |
| extend a prefix by one | `a + [x] <= b` holds when `a <= b`, `\|a\| < \|b\|`, `b[\|a\|] == x` | R1 |
| a fact along an index | `lemma {:induction false} L(j) … { if j > 0 { L(j - 1); } }` | R2 |
| an index or slice that needs a lemma, in a function | `L(x); t[k..]` in the function body | R3 |
| a slice of an append | `(t + [v])[k..] == t[k..] + [v]` once `k <= \|t\|` is known | W1 |
| a lemma at every index | `forall i \| 0 <= i < n ensures Q(i) { L(i); }` | R4 |
| a witness sequence | `a := seq(n, i requires 0 <= i < n => F(i));` after the facts `F` needs | R5 |
| an invariant at every state of a run | induction on the index, recursive call at `i - 1` | W2 |
| trace inclusion | `Inv` everywhere (R4), `Abs` mapped (R5), each spec step (R4 + the step lemma) | W3 |
| labelled refinement | `Next` and `SpecNext` are `match`es on the label; `Internal` is `a' == a` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

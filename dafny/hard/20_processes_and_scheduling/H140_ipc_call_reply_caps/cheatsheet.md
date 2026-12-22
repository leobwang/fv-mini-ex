# H140 · IPC Call/ReplyRecv with one-shot reply capabilities: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R2, R3 and R5
have two lemmas each). Toggle its step and watch the same errors appear. Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, discriminators `d.C?`, sequences and sequence update `s[k := v]`, `exists` and
`forall`; a protocol as a ghost state machine (`Init`, named steps, `Next`, `IsTrace`), the
obligations of an inductive invariant, and the trace induction of the topic's mediums (M243,
M245). **New here:** designing the inductive invariant yourself from counterexamples to
induction; a one-shot (uniqueness) conjunct; proving `x in s` after a sequence update from a
witness index, and naming that index with `:|`; a forall statement with `ensures` whose body
picks a witness per element; naming a step's parameters with `:|`; a step in two halves proved
by two lemmas that meet at the state in between.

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
related location. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny H140` checks that. To try a SKELETON checkpoint, copy `problem.dfy`
(or your solution) anywhere and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in a step lemma (+ related locations `ensures Inv(s')`, then a line of `Inv` or of `Safety`, S1-S6) | from a state your `Inv` allows, that step breaks that line, or a forall fact needed a witness the verifier did not find | a conjunct that rules out the bad old state (R1), or a forall statement that supplies the witness (R2, R3) |
| possible violation of postcondition of forall statement | the body of the forall statement does not prove its `ensures` for an arbitrary element | the missing witness: an assert at the slot that holds it (R2), or a lemma call (R3) |
| a precondition for this call could not be proved (+ related location at a `requires`) | the lemma's `requires` is not known at the call, e.g. `cs[k] != x` for KeepIn, or `Inv` for a lemma called before the one that gives it | the conjunct of `Inv` that implies it, or the lemma call that gives it first (R4, R5) |
| assertion might not hold | the asserted fact is not known there, e.g. a witness at the wrong index | the right index (W1) |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a forall statement with a body of several statements and no `ensures` | add `ensures Q(t)` (R3) |
| Warning: Could not find a trigger for this quantifier | a forall statement with an empty body, or an `exists` with nothing to match on | put the lemma call in the body (R5), or name the body as a predicate |
| five errors, and more after fixing them | Dafny lists at most five errors per lemma | fix those, re-run, read the next ones |

---

## Part 1 · `Inv`

Statement: `Inv(s)` is yours (its body is `true` in the stub). `Safety` holds on every run, but
the steps do not keep it by themselves: from a state that `Safety` allows but no run reaches, a
step can break it. `Inv` is `Safety` plus the facts that rule such states out. The `Inv` SKELETON
lists the five roles of the solution and what each missing role does to the milestones.

**R1 · a one-shot conjunct ("no two slots hold a tag for the same guest")** changes the
**context** of a step lemma: it may be assumed of the old state, and must be proved again of the
new one. In the guide's cloakroom, `Honest` (every tag is for a coat that hangs here) is true on
every run, but `Hand` (hand back a coat and tear up its tag) does not keep it alone: a room with two
tags for guest 0 is `Honest` (the first probe), and handing back slot 0's coat leaves slot 1's
tag for a coat that is gone (the second probe computes the room after it). No run makes that room;
the conjunct says so. Placeholders: `w: Room`, a slot `k`.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall i, j :: 0 <= i < 3 && 0 <= j < 3 && i != j && w.tags[i].For? ==> w.tags[i] != w.tags[j]` | ✗ postcondition `ensures Honest(Hand(w, k))` |
| probe `assert Honest(Room([true, false, false], [For(0), For(0), Blank]));` | ✓ known |
| probe `assert Hand(Room([true, false, false], [For(0), For(0), Blank]), 0) == Room([false, false, false], [Blank, For(0), Blank]);` | ✓ known |

This is how the roles of `Inv` are found: a failing step lemma names a line of `Safety`; build the
bad old state in your head (or as a probe, as here), and write the fact that excludes it. Two cases
look different. An S6 error from an empty body is a missing witness, not a missing conjunct: the
body supplies it (R2, R3). And one conjunct shows up only once ClientInv's forall statement is
written, as the precondition `cs[k] != x` of its KeepIn call.

**Stop here to design `Inv` yourself.** The rest of Part 1, Part 3, the Traps and the final table
name the solution's roles. Come back when you are stuck or want to compare.

The protocol's argument, which `Inv` must capture. A reply cap is used up when it is used: the
answer empties its slot. That is not enough for S5 (every cap names a waiting caller) if a second
slot could name the same thread, because the answered thread now runs. So no two slots ever name
the same thread, the one-shot property. The kernel writes the caller slot in two places, a Call
into a waiting server and a Receive of a call. Both must find it empty: a Receive does, because
ReplyRecv empties it in its first half, and a Call into a waiting server does only if a server
waiting in `RecvQ` has an empty caller slot. And a dequeued thread must not still be queued: no
thread in the send queue twice, and the receive queue holds just the server.

The caller-slot fact (role 4 in the SKELETON) may say "waits" by the server's thread state
(`BlockedRecv`) or by the endpoint's kind (`RecvQ`): both verify.

## Part 2 · `ClientInv`

Statement: Send and Call keep `Inv`. Most of it is automatic. The one hard line is S6, "every
`BlockedReply` thread is named by some cap": it is a `forall` whose body is a sequence membership
`ReplyCap(t) in s'.caps`, and each thread's membership needs its own witness index.

**R2 · `assert ts[k := v][j] == x;`** changes the **context**: afterwards `x in ts[k := v]` is
known. Dafny proves a goal `x in s` only from an index that holds `x`. After an update it knows
the losing direction by itself (a member of `ts[k := v]` is `v` or was in `ts`: the first probe),
but not the keeping one, not even for the value just written. For the new value, the index is `k`
(`R2_new`). For an old member `x`, `var j :| 0 <= j < |ts| && ts[j] == x;` names an index of `x` in
`ts` (allowed, because `x in ts` is known), and `ts[k] != x` makes it differ from `k` (`R2_keep`).
Placeholders: `ts: seq<Tag>`, a slot `k`, values `v`, `x`.

| Experiment | Verifier |
|---|---|
| probe `assert forall y :: y in ts[k := v] ==> y in ts \|\| y == v;` | ✓ known |
| off R2 `assert ts[k := v][k] == v;` | ✗ postcondition `ensures v in ts[k := v]` |
| probe `assert x in ts[k := v];` | ✗ unknown |
| off R2 `assert ts[k := v][j] == x;` | ✗ postcondition `ensures x in ts[k := v]` |

In the exercise, `R2_keep` is your helper KeepIn, over `seq<Cap>`.

**R3 · `forall h | R(h) ensures Q(h) { … }`** changes the **context**: it proves `Q(h)` for an
arbitrary `h` with `R(h)`, then knows `forall h :: R(h) ==> Q(h)`. A line such as `Covered` (or
S6) of the new state is such a forall, and each element needs its own witness, so the body proves
it for one element and may split cases: for an old tag, a call to `R2_keep` (`R3_hand`, and the
second case of `R3_take`); for the tag just written, an assert at its slot. The old fact
`For(h) in w.tags` is known inside the body (the probe): the gap is only the new index. Write
the `ensures`: with a body of more than one statement and no `ensures`, Dafny warns that the body's
conclusion is lost. Placeholders: `w, w': Room`, a guest `g`, a slot `k`.

| Experiment | Verifier |
|---|---|
| probe `assert For(h) in w.tags;` | ✓ known |
| off R3 `R2_keep(w.tags, k, Blank, For(h));` | ✗ forall postcondition `ensures For(h) in w'.tags` |
| off R3 `assert w'.tags[0] == For(h);` | ✗ forall postcondition `ensures For(h) in w'.tags` |
| off R3 `R2_keep(w.tags, 0, For(g), For(h));` | ✗ forall postcondition `ensures For(h) in w'.tags` |

`R3_take` is the shape of ClientInv's Call into a waiting server, with the caller `c` for the guest
`g` and the caller slot for slot 0.

## Part 3 · `ReplyHalf`, `RecvHalf` and `NextInv`

Statement: ReplyHalf keeps `Inv` across an answer through slot `k`; RecvHalf keeps it across a
Receive, from a state where the server runs and the caller slot is empty; NextInv keeps it across
every step. ReplyHalf and RecvHalf reuse R2 and R3: ReplyHalf is `R3_hand` (the answered slot
empties, every other waiting thread keeps its cap), RecvHalf is `R3_take` with the head of the
send queue as the new caller.

**R4 · `var g :| Swap(w, w', g);` (or `if g :| Swap(w, w', g) { … }`)** changes the **context**:
it names the parameter of a step that the `requires` (or `Next`) only says exists, so the step's
lemmas can be called at it. A step in two halves, like ReplyRecv, is then two lemma calls that
meet at the state in between (`Hand(w, 0)` in the guide, `AfterReply(s, CALLER, r)` in the
exercise): the first gives the facts about it that the second requires. Facts that follow from
the definition of the first half need no lemma: Dafny unfolds `Hand` at the call (the first probe),
and the same goes for `AfterReply` (the server still runs, the caller slot is empty). The
invariant's forall lines of the state in between are what the first lemma adds (the second probe).
Placeholders: `w, w': Room`, `SwapStep(w, w')`.

| Experiment | Verifier |
|---|---|
| probe `assert Hand(w, 0).tags[0] == Blank;` | ✓ known |
| probe `assert Good(Hand(w, 0));` | ✗ unknown |
| off R4 `R3_hand(w, 0);` | ✗ precondition `requires Good(w) && Take(w, w', g)` |
| off R4 `R3_take(Hand(w, 0), w', g);` | ✗ postcondition `ensures Covered(w')` |

In NextInv, one `if … :| …` per step kind names its parameters, chained:

```dafny
if c, m :| Call(s, s', c, m) {
  …
} else if r :| ReplyRecv(s, s', r) {
  …
}   // and so on; no final else
```

Send needs no case: Dafny keeps `Inv` across it with no step. End the chain without an `else`, and
Send is the case that falls through.

### Worked combination

**W1 · R2 + R3:** a move. The attendant moves the tag in slot 0 into the blank slot `k`. Each tag
is still in the drawer, at a new index if it was the one moved. In the forall statement, `:|`
names guest `h`'s old index `j` (R2), and the assert names the new one. The old index alone is
wrong for the tag that moved (the probe). This is NextInv's SaveCaller case, with the caller slot
for slot 0.

| Experiment | Verifier |
|---|---|
| probe `assert w'.tags[j] == For(h);` | ✗ unknown |
| off W1 `assert w'.tags[if j == 0 then k else j] == For(h);` | ✗ forall postcondition `ensures For(h) in w'.tags` |

## Part 4 · `TraceInv` and `Safe`

Statement: `Inv` holds at every index of a trace (TraceInv), so `Safety` does (Safe).

**R5 · a recursive lemma call on `k - 1`, then the step lemma**, change the **context**. The
recursive call is the induction hypothesis, the invariant at `r[k - 1]`; the run predicate links
`r[k - 1]` to `r[k]` by a step, and the step lemma moves the invariant across. At `k == 0` the
start state gives it with no step. `R5_all` has the shape of Safe: a forall statement whose body
is one lemma call, so it needs no `ensures`. Placeholders: `r: seq<Room>` with `SwapRun(r)`,
`k: nat`.

| Experiment | Verifier |
|---|---|
| off R5 `R5_at(r, k - 1);` | ✗ precondition `requires Good(w) && SwapStep(w, w')` |
| off R5 `SwapGood(r[k - 1], r[k]);` | ✗ postcondition `ensures Good(r[k])` |
| off R5 `R5_at(r, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|r\| ==> Covered(r[k])` |

## Traps

- **Safety is not inductive.** Starting with `Inv := Safety(s)` and every other body empty gives 17
  errors: eleven in the four step lemmas, five in TraceInv, one in Safe. In the step lemmas, an
  error that names S2, S4 or S5 asks for a conjunct: read the step and build the state it starts
  from. Every role of `Inv` is a fact about the OLD state. With every other body from the solution,
  seven errors are left: six name S2, S4 or S5, and one is KeepIn's precondition in ClientInv.
- **An S6 error from an empty body is not a missing conjunct.** Each of the four step lemmas reports
  S6 while its body is empty, even with the solution's `Inv`. It needs the witness proof (R2, R3).
- **The one-shot role is the lesson.** Without "no two slots hold the same reply cap", ReplyHalf
  fails on S5: an answer through one slot leaves a second cap naming a thread that now runs. If
  SaveCaller copied the cap instead of moving it (`s.caps[k := s.caps[CALLER]]` without
  `[CALLER := NullCap]`), the protocol itself would break that role: on a copy of the solution,
  NextInv's SaveCaller case fails with related location role 5, and a ReplyRecv after the copy
  would wake the caller while the saved copy still names it, so no Inv can save S5.
- **Why there is no seL4_Recv step.** In non-MCS seL4, a plain receive first deletes whatever
  reply cap is in the caller slot. A caller whose cap is deleted waits forever, so S6 would be
  false. ReplyRecv avoids that by answering first; SaveCaller lets the server keep a cap aside.
- **`x in s[k := v]` needs a witness.** Dafny proves sequence membership only from an index that
  holds the value, even for `v in s[k := v]` (R2). The losing direction (`y in s[k := v]` gives
  `y in s || y == v`) is automatic.
- **KeepIn needs `cs[k] != x`: the written slot did not hold the cap to keep.** In ClientInv that is
  role 4: the caller slot was empty. In RecvHalf it is the `requires` that the caller slot is empty.
  In ReplyHalf it needs no role: `AfterReply` makes the thread that slot `k` names run, and `t` still
  waits. Role 5 is not used at any KeepIn call; it is what keeps S5 in ReplyHalf.
- **A forall statement with several statements needs `ensures`.** Without it Dafny warns that the
  body's conclusion is not known outside, and warnings fail the checker.
- **The witness moves with the cap.** In SaveCaller, the old index `j` is wrong for the cap that
  moved: `assert s'.caps[j] == ReplyCap(t)` fails with "assertion might not hold" (W1).
- **ReplyHalf needs no extra ensures.** RecvHalf requires that the server runs and the caller
  slot is empty in the state in between. Dafny unfolds `AfterReply` at the call in NextInv and
  gets both from `Inv(s)` (S5 says the slot names a client, not the server).
- **`q` exists only in SendQ and RecvQ.** A role that reads `s.ep.q` must sit under
  `s.ep.SendQ? ==>` or `s.ep.RecvQ? ==>` (or `!s.ep.Idle?`). Without the guard, Dafny reports
  "destructor 'q' can only be applied to datatype values constructed by 'SendQ' or 'RecvQ'" on
  that line, and most lemmas that ensure Inv fail with it (all but ReplyHalf, whose step leaves
  the endpoint unchanged).
- **TraceInv without the recursive call** gives five precondition errors at the NextInv call, one
  per conjunct of `Inv(tr[k - 1])` it could not get. Dafny lists at most five per lemma. With the
  solution's `Inv` they are the two conjuncts of S1, then S2, role 2 and role 3; the rest are cut.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find a missing conjunct of Inv | read the line of Safety the step lemma names (S6 with an empty body: a witness, R2, R3); build the old state that breaks it; add the fact that excludes it | R1 |
| one-shot: no two slots name the same thread | `forall i, j :: 0 <= i < j < N && cs[i].C? ==> cs[i] != cs[j]` | R1 |
| `v in s[k := v]` | `assert s[k := v][k] == v;` | R2 |
| `x in s[k := v]` from `x in s`, `s[k] != x` | `var j :\| 0 <= j < \|s\| && s[j] == x; assert s[k := v][j] == x;` | R2 |
| a forall line of the new state, element by element | `forall t \| R(t) ensures Q(t) { … }` | R3 |
| name an existential step's parameters | `if c, m :\| Call(s, s', c, m) { L(s, s', c, m); }`, next step kind: `else if r :\| ReplyRecv(s, s', r) { … }` | R4 |
| a step in two halves | first-half lemma at `s`, second-half lemma at `F(s)` (the state in between) | R4 |
| a moved value's witness | `assert s'[if j == FROM then TO else j] == x;` | W1 |
| invariant at every index of a trace | `if k > 0 { L(tr, k - 1); NextInv(tr[k - 1], tr[k]); }` | R5 |
| Safety at every index | `forall i \| 0 <= i < \|tr\| { TraceInv(tr, i); }` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

# H101 · ARIES-lite: redo then undo: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, datatypes with discriminators
(`r.Upd?`), sequences and slices, maps and map comprehensions, set comprehensions, recursive
functions, `forall`/`exists` in specifications, and a helper lemma called from another.
**New here:** a recovery proof split page by page; an induction over a function that recurses
FORWARD (generalize the start, `decreases |L| - i`); an induction from the back, whose recursive
call automatic induction makes for you; when automatic induction is enough; a lemma that returns
a value (a first position); the case split `if x :| P(x)`; `forall` statements for a quantified
postcondition and for map equality; slices of slices; a corollary that calls the main theorem.

**ARIES-lite.** ARIES is the recovery algorithm of most disk-based databases (DB2, SQL Server,
and others). Its buffer policy is **steal** (a page changed by a transaction may be written to
disk before that transaction commits) and **no-force** (a commit does not write the transaction's
pages). So after a crash the disk may hold changes of transactions that never committed, and miss
changes of transactions that did. Recovery fixes both from the **write-ahead log** (WAL): records
`Upd(t, p, before, after)` (transaction `t` changed page `p` from `before` to `after`) and
`Commit(t)`. The **LSN** (log sequence number) of `log[i]` is `i`. Only the prefix
`log[..flushed]` is durable: the frozen `Crash(s)` keeps it, the disk and `acked` (the
transactions the client was told committed), and resets the cache to the disk (`Recover` reads
only the disk, so the cache plays no part). `Val(L, p)` is page `p`'s value
after every `Upd` of `L` in order, from an all-zero disk.

Each disk page is a `Page(val, n)` with a **pageLSN** `n`: it reflects exactly its own records in
`L[..n]` (`Reflects`), so `n` is one **past** the last LSN the page shows. Real ARIES stores that
last LSN itself and redoes a record when `pageLSN < LSN`; here the same test reads `n <= LSN`, and
a page no record has reached has `n = 0` (no `-1` sentinel). The WAL rule makes `n <= flushed` for
every disk page: a page goes to disk only after the log records it reflects. Every page the
durable log updates is on the disk, perhaps still as `Page(0, 0)`, so "every disk page" covers
every page the log touches. Recovery has three passes: **analysis** (find the
**losers**, `Losers(L)`: transactions with an `Upd` and no `Commit` in the durable log), **redo**
(`RedoFrom`: replay every `Upd` of `p` whose LSN is `>= n`, setting `n` past it; records the page
already shows are skipped), and **undo** (`UndoPage`: newest record first, put back the `before` of
every loser's `Upd` of `p`). The target is `CommittedState(L, pages)`: each page's value after the
committed transactions' `Upd`s only (`CVal` at `Committed(L)`). Two frozen facts about the log make
undo right. **Faithful**: each `before` is the page's value just before that record. **Strict**:
when another transaction updates a page after `t` did, `t`'s `Commit` comes in between (strict
two-phase locking guarantees it). Real ARIES also logs its undo steps as compensation records
(CLRs) so that a crash during undo is safe; a later problem adds them. Here undo writes
nothing.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H101` checks that. To try a SKELETON
checkpoint, copy `problem.dfy` with your proof in it and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that point of the lemma (an `if` branch, or the opening `{`), what is known does not give that `ensures` | the missing lemma call, or the slice step that lets a function unfold |
| a precondition for this call could not be proved (+ related location: the `requires`, sometimes inside a predicate's body) | a lemma is called where its `requires` is not known | prove that `requires` first: another lemma call, or a slice step |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q { … }` does not prove `Q` for its arbitrary variable | the lemma call or the assert the body is missing (R1, R8) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order) | `decreases \|L\| - i` for a call that counts up (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| upper bound below lower bound or above length of sequence | a slice `s[..k]` in a `requires` or body with `k <= \|s\|` not known (in the redo helper: the slice up to the larger of `i` and `n` without `n <= \|s\|`); it comes with the postcondition error at `if i == \|L\|` | add the bound in a `requires` before the slice (a later one does not count) |
| Verification out of resource | the verifier gave up within the resource limit | a missing helper call: give it the fact instead of making it search |

---

## Part 1 · `RecoverCorrect`

Statement: for every state `s` with `AtCrash(s)` (the log is faithful and strict, the WAL rule
held for the disk, the disk holds every page the durable log updates, every acknowledged
transaction has a durable `Commit`), recovery from
`Crash(s)` gives exactly `CommittedState` of the durable log on every disk page (every page
the durable log updates is one). `Recover` is frozen and works page by page, so the proof
is about one page `p` with its disk copy `pg`, and a `forall` statement lifts it to the map. The
five milestones follow the SKELETON: the crash cut, redo, undo, the committed value, one page.

### The crash cut (FaithfulPrefix)

**R1 · `forall i | R(i) ensures Q(i) { … }`** changes the **context**: the body proves `Q(i)`
for one arbitrary `i` with `R(i)`, and afterwards `forall i :: R(i) ==> Q(i)` is known. A
quantified postcondition about a prefix `s[..k]` mentions `s[..k][..i]`, a prefix of a prefix;
the verifier knows each element of it, but not that it is the same sequence as `s[..i]` until
an extensionality assert in the body says so. The crash cuts the log to `L[..f]`, and
`Faithful(L[..f])` needs exactly this. Placeholders: `s: seq<int>`, `k <= |s|`, `Rising(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert s[i] >= Big(s[..i]);` | ✓ known |
| off R1 `assert s[..k][..i] == s[..i];` | ✗ forall postcondition `forall i \| 0 <= i < k ensures s[i] >= Big(s[..k][..i]) {` |

The probe shows the fact is known about `s[..i]`; the step moves it to `s[..k][..i]`.

### Redo from any page (RedoReplay)

**R2 · `assert s[..i + 1][..i] == s[..i];`** changes the **context**. A spec function that peels
off the last element (`Big` in the guide; `Val` and `CVal` in the exercise) unfolds on
`s[..i + 1]` only when the verifier sees that `s[..i + 1]` without its last element is `s[..i]`.
Its last element `s[..i + 1][i]` is known to be `s[i]` with no step. Placeholders:
`s: seq<int>`, `i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert s[..i + 1][i] == s[i];` | ✓ known |
| probe `assert Big(s[..i + 1]) == (if s[i] > 9 then s[i] else Big(s[..i]));` | ✗ unknown |
| off R2 `assert s[..i + 1][..i] == s[..i];` | ✗ postcondition `ensures Big(s[..i + 1]) == (if s[i] > 9 then s[i] else Big(s[..i]))` |

**R3 · `assert s[..|s|] == s;`** changes the **context**. A forward scan that reaches `i == |s|`
knows a fact about `s[..|s|]`; the verifier treats it as a fact about `s` only after this
assert. The same holds for `L[..f] == L` when `f == |L|`.

| Experiment | Verifier |
|---|---|
| off R3 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures Big(s[..\|s\|]) == Big(s)` |

**R4 · `decreases |s| - i`** changes the **goal list**. A lemma whose recursive call goes UP
(`i + 1`) gets the termination goal "the measure goes down"; the default measure (the parameters
in order) grows with `i`. `|s| - i` shrinks and stays `>= 0` because `i <= |s|`. The guide lemma
has `{:induction false}`, so its recursive call is a step too. Placeholders: `s: seq<int>`,
`i <= |s|`, no element above 9 from `i` on, `cur: int`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases \|s\| - i` | ✗ termination `R4_sweep_keeps(s, i + 1, cur);` |
| off R4 `R4_sweep_keeps(s, i + 1, cur);` | ✗ postcondition `ensures Sweep(s, i, cur) == cur` |

**W1 · R2 + R3 + R4: generalize the start.** `Sweep(s, i, cur)` scans forward, like
`RedoFrom`. The fact wanted is about `i = 0`, but an induction on `Sweep` moves `i` and `cur` at
every call, so the lemma is stated for EVERY `i`, with a hypothesis saying what `cur` holds there
(the latest element above 9 before `i`). Then the `i = 0` fact is one call. In the exercise the
page also carries a pageLSN `n` that may be AHEAD of `i`: records below `n` are skipped, so the
hypothesis must say what the page reflects at the larger of `i` and `n`. Dafny has no built-in
`max`; write the slice as `s[..if i < n then n else i]`, and put `n <= |s|` in a `requires`
BEFORE it, or the slice is not well formed: "upper bound below lower bound or above length of
sequence" at it (measured on the exercise's redo helper, also when the bound comes in a later
`requires`).

| Experiment | Verifier |
|---|---|
| off W1 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures Sweep(s, i, cur) == Big(s)` |
| off W1 `assert s[..i + 1][..i] == s[..i];` | ✗ precondition `requires i <= \|s\| && cur == Big(s[..i])` |
| off W1 `W1_sweep(s, i + 1, if s[i] > 9 then s[i] else cur);` | ✗ postcondition `ensures Sweep(s, i, cur) == Big(s)` |
| probe `assert Big(s[..0]) == 0;` | ✓ known |
| off W1 `W1_sweep(s, 0, 0);` | ✗ postcondition `ensures Sweep(s, 0, 0) == Big(s)` |

Without the R2 step the failure is the recursive call's precondition: the hypothesis at `i + 1`
is a fact about `s[..i + 1]`, which the verifier cannot unfold.

### Undo from the back (UndoFirst)

**R5 · a recursive lemma call on the prefix, `L(s[..|s| - 1]);`** changes the **context**: the
lemma's own `ensures` becomes known for the shorter sequence (the induction hypothesis). Its
termination goal is met by `decreases |s|`. `UndoPage` peels off the last record, like `Rewind`,
so its lemmas induct this way. The guide lemma has `{:induction false}` so that the call is a
step you can toggle. Your exercise helpers have no attribute, and there Dafny's automatic
induction makes this call by itself: in `UndoFirst` and `Skip` (and the redo helper) the
recursive call is optional, and what you write are the base cases and slice steps around it
(see Traps). Placeholders: `v: int`, `s: seq<int>` with no negative element.

| Experiment | Verifier |
|---|---|
| probe `assert Rewind(v, s) == Rewind(v, s[..\|s\| - 1]);` | ✓ known |
| off R5 `R5_rewind_none(v, s[..\|s\| - 1]);` | ✗ postcondition `ensures Rewind(v, s) == v` |

The probe is one unfolding, which the verifier does by itself; the rest of the way down is the
induction.

### The committed value (CommittedSplit)

No new entry. `Agree` and `Skip` are R5's induction on `CVal` (Agree with an empty body), and
`Skip` needs R2's step at `L[..|L| - 1][..f]` and R3's at `L[..f] == L`.

### One page (PageRecovers)

**R6 · `if j :| P(j) { A } else { B }`** changes the **context**: in `A`, `j` names a value with
`P(j)`; in `B` no such value exists, so `forall j :: !P(j)` is known. It is a case split on an
`exists` that also names the witness. Placeholders: `s: seq<int>`, `P(j)` is "s[j] is negative".

| Experiment | Verifier |
|---|---|
| probe `assert s[j] < 0;` | ✓ known |
| probe `assert forall k :: 0 <= k < \|s\| ==> s[k] >= 0;` | ✓ known |
| off R6 `R5_rewind_none(4, s);` | ✗ postcondition `ensures Rewind(4, s) == 4 \|\| exists j :: 0 <= j < \|s\| && s[j] < 0` |

The `j` that `:|` picks is SOME witness, not the first one: R7 turns it into the first.

**R7 · a lemma with `returns (f: nat)`** changes the **context** of its caller:
`var f := L(..);` names the value the lemma produced, and its `ensures` about `f` become known.
Inside, the recursive call is an induction on `g` (the default measure: `g` goes down). Here: from
any negative position `g`, the first negative position `f <= g`.

| Experiment | Verifier |
|---|---|
| off R7 `f := R7_first_neg(s, j);` | ✗ postcondition `ensures f <= g && s[f] < 0 && forall j :: 0 <= j < f ==> s[j] >= 0` |
| probe `assert f <= j;` | ✓ known |

**W2 · R6 + R7: the first one, or the end.** Start from `f := |s|` (no negative position), split
with R6, and in the case that names some `g` call R7. The two outcomes are one statement:
`f <= |s|`, nothing negative before `f`, and `s[f]` negative when `f < |s|`. The exercise's
`CommittedSplit` takes `f = |L|` in the same way when no record is undone.

| Experiment | Verifier |
|---|---|
| off W2 `f := R7_first_neg(s, g);` | ✗ postcondition `ensures f <= \|s\| && forall j :: 0 <= j < f ==> s[j] >= 0` |

### Every disk page (RecoverCorrect)

**R8 · `forall k | k in m ensures A[k] == B[k] { L(k); }`** changes the **context**: the equation
is known at every key. When `A` and `B` are map comprehensions over the same keys (`Recover` and
`CommittedState` both range over the disk pages), that is all map equality needs: the key sets
agree with no step. Placeholders: `m: map<nat, seq<int>>`, `R3_whole` as the lemma per key.

| Experiment | Verifier |
|---|---|
| probe `assert BigsOfWhole(m).Keys == Bigs(m).Keys;` | ✓ known |
| off R8 `R3_whole(m[k]);` | ✗ forall postcondition `forall k \| k in m ensures BigsOfWhole(m)[k] == Bigs(m)[k] {` |

In the exercise the body of this `forall` also carries the disk page's `Reflects` from `s.log`
to the durable log: `L` is `s.log[..s.flushed]`, so `L[..n]` is a prefix of a prefix, as in R1.

---

## Part 2 · `AckedDurable`

Statement: for every `s` with `AtCrash(s)`, and every position `i` of the durable log `L` with
`LastWin(L, i)` (`L[i]` is an `Upd`, and every later `Upd` of its page is a loser's) whose
transaction is acknowledged, recovery leaves `L[i].after` on page `L[i].p`. This is durability
(the D of ACID): what the client was told is committed survives the crash, even when a loser's
later value of the page had reached the disk (steal) and must be undone.

No new entry. It is a corollary: call `RecoverCorrect(s)` first, and `Recover` becomes `CVal`
on every disk page (`L[i].p` is one, by `AtCrash`). Then an R1 `forall` statement over those
positions, whose body is one call of your `Skip` (step 4 of the first SKELETON) at `f = i + 1`:
no committed `Upd` of the page comes after `i`, so `CVal` stops at `L[..i + 1]`, whose last record
is `L[i]`. Both memberships it needs are known with no step: `L[i].t` is in `Committed(L)` (acked
means a durable `Commit`), and a loser is not.

The SKELETON's checkpoints for it (try them on a copy with `tools/check-file <copy>`): without
the `RecoverCorrect(s);` call, or without the `Skip` call, "possible violation of postcondition of
forall statement" at the `forall` line; `Skip` at `i` instead of `i + 1`, "a precondition for this
call could not be proved", related location `Skip`'s `requires` about the positions from `f` on.

## Traps

- **Generalizing redo at `L[..i]` is too weak.** A page whose pageLSN `n` is ahead of `i` shows
  the records before `n`, and redo skips the records below `n`. Written with `L[..i]`, the helper
  cannot be called at `i = 0` (a page with `n > 0` is not `Val(L[..0], p)`), and its own skip case
  fails. Adding `pg.n <= i` makes the skip case pass, but the call at `0` then fails on both
  conjuncts: two precondition errors there, one related to `Val(L[..i], p)` and one to
  `pg.n <= i`. The hypothesis is about the larger of `i` and `n`: the slice
  `L[..if i < pg.n then pg.n else i]`, with `pg.n <= |L|` also in the `requires` (W1).
- **`if g :| …` gives SOME undone record, not the first.** `UndoFirst` at that `g` fails its
  "nothing before f is undone" precondition. Name the first one with a lemma that returns it (R7).
- **Automatic induction.** With no attribute, Dafny tries an induction on a lemma's parameters by
  itself. In this exercise it proves `UndoNone` and `Agree` with empty bodies, and it makes the
  recursive calls of the redo helper, `UndoFirst` and `Skip` for you: the SKELETON marks them
  optional, and deleting one changes nothing. So `UndoFirst` needs one written step (the
  `UndoNone` call when `|L| - 1 == f`). It cannot do the generalization, the `decreases |L| - i`
  of the redo helper (without it the helper fails at its `else` even with no call written), the
  first-position lemma, the base cases or the slice steps. The milestones carry no
  `{:induction false}`: none of them verifies with an empty body. The guide puts
  `{:induction false}` on its lemmas so that each recursive call is a step you can toggle.
- **Redo does not matter on a page a loser touched.** Undo there ends at a `before` from the log
  whatever value redo left, so without the `RedoReplay` call the postcondition fails only in the
  case where nothing is undone. The redo value counts only on pages no loser touched.
- **Losers are judged by the durable log.** A transaction whose `Commit` record was not flushed is
  a loser after the crash, even if it committed before it. A disk page may hold its change
  (steal), and undo removes it. It was never acknowledged: `AtCrash` says every acked transaction
  has a durable `Commit`, which is why `AckedDurable` needs no step to put it in `Committed(L)`.
- **`Skip` from `i + 1`, not from `i`.** In `AckedDurable` the record at `i` is the acked one, so it
  IS committed; `Skip(L, Committed(L), L[i].p, i)` fails its precondition (no committed `Upd` of the
  page from `f` on). Start the skipped part right after it.
- **Strict and the cut.** `Strict` on the durable log, and its use in `PageRecovers` (every `Upd`
  of `p` from the first undone record on is by a loser: another transaction there would need the
  loser's `Commit` in between), need no step: the verifier takes the `Commit` from `Strict`'s
  `exists` by itself. `Faithful` does need `FaithfulPrefix`: without it the `PageRecovers` call
  fails its precondition, related location `Faithful(L)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a quantified postcondition about a prefix | `forall i \| R(i) ensures Q(i) { assert s[..k][..i] == s[..i]; }` | R1 |
| unfold a last-element function on `s[..i + 1]` | `assert s[..i + 1][..i] == s[..i];` | R2 |
| turn a fact about `s[..\|s\|]` into one about `s` | `assert s[..\|s\|] == s;` | R3 |
| a lemma that recurses upward on `i` | `decreases \|s\| - i` | R4 |
| an induction over a forward recursion | state it for every start `i`, with what the accumulator holds at `i`; call it at `0` | W1 |
| a slice up to the larger of two positions | `s[..if i < n then n else i]`, with `i <= \|s\| && n <= \|s\|` in an earlier `requires` | W1 |
| an induction from the back | `L(s[..\|s\| - 1]);` in the case `\|s\| > 0` (automatic with no `{:induction false}`) | R5 |
| a case split that names a witness | `if j :\| P(j) { … } else { … }` | R6 |
| a lemma that produces a value | `lemma L(..) returns (f: nat) ensures …`, then `var f := L(..);` | R7 |
| the first position from any position | `f := g; if j :\| 0 <= j < g && P(j) { f := L(s, j); }` | R7 |
| the first position, or the end | `f := \|s\|;` then R6 + R7 | W2 |
| map equality of two comprehensions | `forall k \| k in m ensures A[k] == B[k] { … }` | R8 |
| a corollary of a proved lemma | call that lemma first, then prove the rest from its `ensures` | Part 2 |
| try a checkpoint | `tools/check-file <copy of problem.dfy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

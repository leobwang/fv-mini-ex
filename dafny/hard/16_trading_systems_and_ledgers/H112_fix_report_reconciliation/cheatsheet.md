# H112 · Order-state reconciliation under reordered reports: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, `match`, functions and predicates, lemmas with
`requires`/`ensures`, sequences, slices `s[1..]` and `s[..k]`, concatenation `a + b`, membership
`x in s`. From M185: the order machine `Step` (E125's), an induction written as a recursive lemma
call under `{:induction false}`, and the split lemma `RunSplit` with its two extensionality steps.
**New here:** designing a two-key order on states so that every step moves forward, naming the
index of a member with `var i :|`, a `forall` statement over the members of a sequence, a fold
lemma stated at **any** start value with `requires` the fold keeps (a generalized induction
hypothesis), and moving facts across a channel model that keeps members but not order or count.

**The order model** (the conventions of this topic). Quantities are integer lots (`nat`); there
are no floats. One order is `Ord(qty, cum, st)`: its size `qty`, the lots executed so far `cum`
(FIX CumQty; FIX is the message protocol between brokers and exchanges; CumQty is cumulative, the
total so far, not the size of the last fill) and its status `st` (FIX OrdStatus): `PendingNew`,
`New`, `PartiallyFilled`, and the terminal `Filled`, `Canceled`, `Rejected`. `Step(o, e)` is the
frozen exchange semantics from E125; an event the exchange would not act on leaves the order
unchanged. `Run(o, es)` applies the events front first. After each event the exchange sends an
**execution report** carrying the whole new state, so its log is

| | definition | in words |
|---|---|---|
| `Reports(o, es)` | `seq(\|es\|, i requires 0 <= i < \|es\| => Run(o, es[..i + 1]))` | report `i` is the state after the first `i + 1` events |
| `Run(o, es)` | `o` for no events, else `Run(Step(o, es[0]), es[1..])` | the final state, which is the last report when `es` is nonempty |

**Channel model: reorder + duplicate with no loss.** The client receives `rx` with
`forall r :: r in rx <==> r in Reports(o, es)`: no report is made up or corrupted (left to
right), none is lost (right to left), and order and count are free. The client's view starts at
`o`, the order it sent, and `Apply(v, rx)` folds your `Merge` over `rx`, front first.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H112` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that point (an `if` branch's `{`, the body's `{`, or a test lemma's `{}`) the context does not give that `ensures`. In a test lemma only the **first** failing `ensures` is reported | the missing recursive call or lemma call; for a test lemma, fix `Newer`/`Merge` |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not give one of its `ensures` for the arbitrary value | the missing call or extensionality step inside the body |
| a precondition for this call could not be proved (+ related location: a `requires`) | a lemma is called where that `requires` is not known at the arguments | the lemma call that supplies it, or a stronger carried `requires` (R6) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (often an extensionality step, R4) |
| index out of range | `s[i]` with `i` not known to be below `\|s\|` | a guard such as `if \|es\| > 0` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the condition after `var i :\|` is not known to hold for any `i` | write the condition membership gives: `0 <= i < \|s\| && s[i] == x` (R2) |
| Warning: the conclusion of the body of this forall statement will not be known | a `forall` statement with several statements and no `ensures` | add the `ensures` lines (W1) |
| Ambiguous use of && and \|\|. Use parentheses to disambiguate. | a parse error in a body such as `a \|\| b && c` | parenthesize: `a \|\| (b && c)` |
| Warning: this branch is redundant | an earlier `case` already matches everything, usually a misspelled constructor that became a variable | spell the constructor exactly; warnings fail the checker |

---

## Part 1 · `Newer` and `Merge`

Statement: `Newer(r, v)` is yours, "state `r` comes after state `v`": a precedence of states of
your own (not FIX's OrdStatus precedence table, which ranks statuses for another purpose).
`Merge(v, r)` is the view after report `r` arrives at view `v`. The tests `LateReports` and
`NewerReports` pin `Merge` on the classic races: a late `PartiallyFilled` report after the
`Canceled` one, a stale fill report after a newer one, a late `PendingNew` after the `New`, and
the other way round. The design rule: **every `Step` that changes the order must make it
`Newer`**. A `Fill` raises `cum`. `Ack`, `Reject` and `Cancel` keep `cum` and change only the
status, so `cum` alone cannot order them: a second key decides at equal `cum`. A status is not a
number, so that key is a rank you write with a `match`. One run never reaches two terminal
statuses (they absorb every event), so those may share a rank.

**R1 · a two-key (lexicographic) order** changes the **context**: the predicate unfolds wherever
it is used, so transitivity, asymmetry and strictness are known with no step, and so is "the first
key never goes down". The second key is what sees a move that leaves the first key alone.
Placeholders: software releases `Rel(major, minor)` and the order `Supersedes`.

| Experiment | Verifier |
|---|---|
| probe `assert Supersedes(a, b) && Supersedes(b, c) ==> Supersedes(a, c);` | ✓ known |
| probe `assert !(Supersedes(a, b) && Supersedes(b, a));` | ✓ known |
| probe `assert !Supersedes(a, a);` | ✓ known |
| probe `assert Supersedes(a, b) ==> a.major >= b.major;` | ✓ known |
| probe `assert a == b \|\| Supersedes(a, b) \|\| Supersedes(b, a);` | ✓ known |
| probe `assert a.major == b.major ==> !Supersedes(a, b);` | ✗ unknown |

The last probe is the one-key mistake: a minor release at the same major number still
supersedes. The fifth (totality) holds only because the two keys are **all** of `Rel`'s fields.
`Ord` has a third field, `qty`, and your rank gives the three terminal statuses one value, so
your `Newer` is not total on all states, only on the states of one run. The exercise never needs
totality: it compares states only with the final one.

In the exercise, `Newer` by `cum` alone fails twice: at `NewerReports`' `{}` (the cancel of a
partial fill, at equal `cum`) and at `Forward`'s `if |es| > 0 {` (its first `ensures`: a `Step`
that changes the order without making it `Newer`). A rank with `PendingNew` and `New` equal (the
`Ack`) or with `Canceled` equal to `PartiallyFilled` gives the same two. Keep `Newer` strict: with
`>=` on the rank, your fold lemma's recursive call fails on its "target still to come" `requires`.
That is not about duplicates (`Merge` keeps the view on a copy either way) and not a wrong
`Merge` (the frozen tests still pass): the fold lemma ranges over all states, where two different
states can tie, for example `Filled` and `Canceled` at equal `cum`.
`Merge` is then one line: the report replaces the view only when it is `Newer`.

## Part 2 · the exchange's log: `RunSplit`, `Forward`, `LogUpTo`

Statement: `RunSplit` is M185's lemma. `Forward`: the final state is `o` or `Newer` than `o`, and a
terminal `o` is final; one induction at the next state, as in M185. `LogUpTo`: every report is the
final state or older, and a terminal report **is** the final state. `LogUpTo` is not an induction:
report `i` is a state on the way, and the rest of the stream runs from it.

**R2 · `var i :| P(i);`** changes the **context**. Membership in a sequence is an `exists` over its
indices, and the such-that statement names one such index, so a lemma can be called at it. The
other direction, proving `x in s`, needs the term `s[k]` in the proof: assert the element at `k`,
and membership follows. Placeholders: the coin ladder `Ladder(n)`, square `i` holding `Pow2(i)`
coins, and the helper `Pow2Pos(i)`: `Pow2(i) >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert exists i :: 0 <= i < n && Ladder(n)[i] == x;` | ✓ known |
| probe `assert x >= 1;` | ✗ unknown |
| off R2 `var i :\| 0 <= i < n && Ladder(n)[i] == x; Pow2Pos(i);` | ✗ postcondition `ensures x >= 1` |
| off R2 `assert Ladder(n)[k] == Pow2(k);` | ✗ postcondition `ensures Pow2(k) in Ladder(n)` |

The `exists` is known, but no lemma can be called on it until the index has a name. The second
step is the one `Reconcile` needs for the last report.

**R3 · a `forall` statement** changes the **context**: it proves its `ensures` for one arbitrary
value, where the body may call a lemma, and then the whole `forall` is known. Placeholders as R2.

| Experiment | Verifier |
|---|---|
| off R3 `forall i \| 0 <= i < n ensures Ladder(n)[i] >= 1 { Pow2Pos(i); }` | ✗ postcondition `ensures forall i :: 0 <= i < n ==> Ladder(n)[i] >= 1` |
| probe `assert forall x :: x in Ladder(n) ==> x >= 1;` | ✓ known |

Over the indices, the same fact about the members follows with no step (the probe).

**R4 · `assert s == t;` on sequences** changes the **context**. The verifier knows the length and
the elements of every slice, but it does not rewrite `F(s[..k] + s[k..])` or `F(s[..|s|])` into
`F(s)` until the two sequences are asserted equal. Placeholders: `Score(s)`, the till's sum of the
amounts `s`, front first.

| Experiment | Verifier |
|---|---|
| off R4 `assert s[..k] + s[k..] == s;` | ✗ postcondition `ensures Score(s[..k] + s[k..]) == Score(s)` |
| off R4 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures Score(s[..\|s\|]) == Score(s)` |

In the exercise the glued form appears the other way round: `RunSplit` speaks of
`Run(o, a + b)`, and you want `Run(o, es)`, so assert `es` equal to the two slices at the split
point first.

### Worked combination

**W1 · R2 + R3:** a `forall` over the **members**, with the index named inside the body. With
several statements in its body, a `forall` statement needs its `ensures` lines written out.

| Experiment | Verifier |
|---|---|
| off W1 `Pow2Pos(i);` | ✗ forall postcondition `ensures x >= 1` |

`LogUpTo` is W1 with both of its `ensures` on the `forall` statement. Report `i` is the state after
`i + 1` events, so the rest of the stream starts at `i + 1`. In the exercise, without the
extensionality step, without `RunSplit`, or without `Forward` at the report (or with `Forward` at
`o`): two "possible violation of postcondition of forall statement" errors, one per `ensures` of
the `forall` statement.

## Part 3 · the client's fold: `ApplySplit`, `ApplyIn`

Statement: `ApplySplit` is `RunSplit` for `Apply`, with the same two extensionality steps (R4) and
the call at the next view `Merge(v, a[0])`. `ApplyIn`: the fold ends at its start view or at one of
the values it read, and it is that view or `Newer`. One induction at the next view; the members
facts it needs are R7's and come with no step. Without the call, or with it at the old view:
two postcondition errors at `if |rs| > 0 {`, one per `ensures`.

## Part 4 · `Reconcile`

Statement: after all of `rx` the view is the exchange's final state, `Apply(o, rx) == Run(o, es)`,
whatever the order and the copies. An induction on `rx` does not work as stated: after one
`Merge` the view is no longer `o`, the start of `es`. The proof is a lemma of **your own** about
`Apply` alone, then one call to it.

**R5 · a lemma about the fold at any start value** changes the **context** at the recursive
call. A fold that carries a value unfolds to a call at a **different** value, so a lemma stated
only for one start value has no useful hypothesis. State it for every start value, call it at the
next one, and get the case you want from it. Placeholders: `Tally(acc, s)`, the till's total
starting from the opening balance `acc` already in the drawer.

| Experiment | Verifier |
|---|---|
| off R5 `R5_any_start(acc + s[0], s[1..]);` | ✗ postcondition `ensures Tally(acc, s) == acc + Score(s)` |
| probe `assert \|s\| > 0 ==> Tally(0, s) == Tally(s[0], s[1..]);` | ✓ known |
| off R5 `R5_any_start(0, s);` | ✗ postcondition `ensures Tally(0, s) == Score(s)` |

The probe is the unfolding: from `0` the fold moves on at `s[0]`, not at `0`.

**R6 · a `requires` the induction carries** changes the **context** (it is known in the body) and
the **goal list** (at the recursive call it is a goal at the **next** start value). Each carried
fact must survive one step of the fold, and that step may need another carried fact.
Placeholders: `R6_floor`, "the till never drops below `lo`".

| Experiment | Verifier |
|---|---|
| off R6 `requires acc >= lo` | ✗ postcondition `ensures Tally(acc, s) >= lo` |
| off R6 `requires forall i :: 0 <= i < \|s\| ==> s[i] >= 0` | ✗ precondition `requires acc >= lo` |
| probe `assert acc + s[0] >= lo;` | ✓ known |

Without the first `requires` the base case (`acc` itself) fails. Without the second, the next
start value `acc + s[0]` is not known to stay above `lo`, so the call's first `requires` fails.

**R7 · membership `x in s`** changes the **context**. Its facts on a concatenation, on `s[1..]`
and on a prefix `s[..k]` are known with no step, and a `forall` over the members of one sequence
moves to another sequence with the same members, also with no step. Same members is not same
length: copies count. Placeholders: `s t: seq<int>`, `0 < k <= |s|`; in `R7_same_members`, `a`
and `b` with the same members.

| Experiment | Verifier |
|---|---|
| probe `assert x in [a] + t ==> x == a \|\| x in t;` | ✓ known |
| probe `assert x in s[1..] ==> x in s;` | ✓ known |
| probe `assert x in s && x != s[0] ==> x in s[1..];` | ✓ known |
| probe `assert x in s[..k] ==> x in s;` | ✓ known |
| probe `assert x in s ==> x in s[..k];` | ✗ unknown |
| probe `assert \|a\| == \|b\|;` | ✗ unknown |

`R7_same_members` verifies with an empty body: that is the channel model at work. The third probe
is what keeps "the target is still to come" alive when the fold reads a value that is not the
target.

Putting Part 4 together. Your lemma takes any view `v`, any received sequence `rs` and any target
`f`, ensures `Apply(v, rs) == f`, and carries three facts (R5, R6): the view is `f` or older;
every member of `rs` is `f` or older; `f` is the view already or still to come in `rs`. Each holds
again at the next view with no step (R7, and `Merge` returns one of its arguments). Dafny's
automatic induction does not prove it: the recursive call is needed even without
`{:induction false}`. Then `Reconcile` supplies the three at `o`, `rx`, `Run(o, es)`: `Forward`
and `LogUpTo` give the first two (the channel `requires` moves the second from the log to `rx`);
for the third, a nonempty `es` has `Run(o, es)` as its last report (R4 for `es[..|es|]`, R2 for
the index `|es| - 1`). Measured in the exercise: without `LogUpTo`, one precondition error at your
lemma's call on the members `requires`; without `Forward`, on the view `requires`; without the
index step, on the "still to come" `requires`; without the R4 step, "assertion might not hold" on
the index step; the index step unguarded, "index out of range" and "assertion might not hold".

## Part 5 · `PrefixView` and `ViewMonotone`

Statement: `PrefixView`: at every point `k` on the way, the view `Apply(o, rx[..k])` is `o` or a
report the exchange sent, never shows more `cum` than the final state, and is the final state
once it is terminal. `ViewMonotone`: for any `rx`, the view's `cum` never goes down. No induction
and no new entry: milestone calls. `PrefixView`: `ApplyIn` on the **prefix** `rx[..k]` (R7 moves
its members to `rx`, the channel model to the log), then `LogUpTo` and `Forward`. They give
`v == Run(o, es) || Newer(Run(o, es), v)` for the view `v`, not "v is not newer" (`Newer` is not
total); with `Newer`'s first key `cum`, either case gives "`cum` at most the final state's" with
no step (R1). Without `ApplyIn`, or with it on `rx`, one postcondition error on the first
`ensures`; without `LogUpTo`, or without `Forward`, two, on the second and third.
`ViewMonotone`: write `rx[..k]` as `rx[..j] + rx[j..k]` (R4), `ApplySplit` there, then `ApplyIn`
from the view after `j`. Without any one of the three lines, one postcondition error.

## Traps

- **`{:induction false}` is why the empty bodies of `RunSplit`, `Forward`, `ApplySplit` and
  `ApplyIn` fail.** Without it Dafny proves `Forward` and `ApplyIn` by itself and the split lemmas
  with only their extensionality steps. With it, the recursive call is the only induction
  hypothesis. Deleting the attribute is allowed and skips only those calls; `LogUpTo`, your fold
  lemma and `Reconcile` need their steps either way.
- **`cum` alone is not a precedence.** `Ack`, `Reject` and `Cancel` keep `cum`. A view kept by
  `cum` alone shows `PartiallyFilled` after the cancel report if that report arrives second at
  the same `cum`: `NewerReports` fails at its `{}` and `Forward` at its first `ensures`.
- **"Last report wins" is wrong under reordering.** The late `PartiallyFilled` report after
  `Canceled` would bring the order back to life: `LateReports` fails on its first `ensures`,
  `ApplyIn` on its second, and your fold lemma's call on the "still to come" `requires`.
- **`Newer` must be strict for the proof, not for the spec.** With `>=` on the rank, two
  different states of equal rank (`Filled` and `Canceled` at equal `cum`) replace each other, and
  your fold lemma's call fails. The frozen tests still pass: within one run no two different
  states share `cum` and rank, so `>=` blocks the suggested proof, not the spec. Taking `r` on a
  tie in `Merge` passes the tests but breaks `ApplyIn`'s second `ensures`; keep the view on a
  tie, or change that milestone.
- **Report `i` is after `i + 1` events.** Splitting `es` at `i` instead of `i + 1` in `LogUpTo`
  gives both "possible violation of postcondition of forall statement" errors.
- **A `forall` statement with a long body needs its `ensures`.** Without them: "Warning: the
  conclusion of the body of this forall statement will not be known", which fails the checker,
  and both `ensures` of the lemma fail.
- **The such-that condition must be one that is known to hold.** `var i :| 0 <= i < |es| &&
  Reports(o, es)[i + 1] == r;` gives four errors: "cannot establish the existence of LHS values
  that satisfy the such-that predicate" and "index out of range" on that line, and both
  "possible violation of postcondition of forall statement" errors on the `forall`'s `ensures`.
  Copy the form membership gives: `0 <= i < |s| && s[i] == x`.
- **A misspelled constructor in `Rank` matches everything left.** `case Cancelled => 3` is a
  variable pattern; the next `case Rejected` is then "Warning: this branch is redundant", which
  fails the checker. Misspelled in the **last** case (`case Rejectd => 3`) there is no warning at
  all, and the rank is silently right or wrong depending on its value (`=> 0` breaks
  `NewerReports` and `Forward`). Write every constructor exactly, and no `case _`.
- **Parenthesize the second key.** `r.cum > v.cum || r.cum == v.cum && …` is rejected before
  verification: "Ambiguous use of && and ||. Use parentheses to disambiguate."
- **The hypothesis is about the next view.** Your fold lemma called at the old view on `rs[1..]`
  gives a postcondition error and a precondition error on "still to come".
- **Do not count or index `rx`.** The channel keeps members only; `rx` may be longer than the log
  (copies) or shorter (the log repeats a state after an ignored event). Every step goes through
  `in`.
- **`PrefixView` is about the prefix.** Call `ApplyIn` on `rx[..k]`, not on `rx`.
- **In a test lemma only the first failing `ensures` is reported.** Fix it, and the next one may
  appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an order on states with two keys | `first key greater, or first key equal and second key greater`; a key that is an enum gets a rank function by `match`, every constructor, no `case _` | R1 |
| strict order, so a fold lemma over all states never swaps two different states of equal rank | compare with `>`, never `>=`, on the last key | R1 |
| check the order against the step | the one-step fact `Step(o, e) == o \|\| Newer(Step(o, e), o)` verifies with `{}` when the order is right; `Forward`'s induction uses it | R1 |
| use a member of a sequence | `var i :\| 0 <= i < \|s\| && s[i] == x;` then lemmas at `i` | R2 |
| prove a member of a sequence | `assert s[k] == x;` (any true fact with the term `s[k]`) | R2 |
| prove a fact for every member | `forall x \| x in s ensures Q(x) { … }`, its `ensures` written out | R3, W1 |
| rewrite `F(s[..k] + s[k..])`, `F(s[..\|s\|])`, `F(s[..j] + s[j..k])` | `assert` the sequences equal first | R4 |
| a fold lemma that the natural statement cannot prove | state it at any start value, call it at the next one | R5 |
| a fact the fold keeps at every step | a `requires` on that lemma, re-proved at the next value by the call | R6 |
| membership in `[a] + t`, `s[1..]`, `s[..k]` | no step | R7 |
| move a fact across the channel | no step: `forall r :: r in rx <==> r in Reports(o, es)` does it | R7 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

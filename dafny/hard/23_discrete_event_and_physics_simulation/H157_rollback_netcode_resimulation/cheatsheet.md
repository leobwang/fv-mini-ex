# H157 · Rollback netcode: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M277's moves: unfolding a front-recursive function on `xs + ys`, a recursive lemma
call at a changed start value, writing a longer prefix as a shorter one plus an element. E107's
induction over a run. **New here:** a function that walks through two lists at once; a ring
buffer, where a slot belongs to different frames at different times; a lemma about a recursive
function that writes a ring, which must also say what is not written; and designing the
inductive invariant of a state machine whose current state rests on guesses.

**Rollback netcode.** Two players run the same deterministic game on two machines and send each
other only their inputs. Waiting for the other player's input would add the network delay to
every frame. So each machine guesses it (the last known input, repeated), shows the result at
once, and keeps snapshots. When the true input arrives and the guess was wrong, it restores the
snapshot taken before that input was used and simulates again from there, before the next picture
is shown. The *authoritative* state is the one computed from the true inputs only. The exercise is
about one machine: inputs arrive in order and none is lost.

**Frames and steps.** *Frame* `n` is the state after `n` inputs; frame 0 is the start state. *Step*
`n` uses the inputs number `n` (counted from 0) and leads from frame `n` to frame `n + 1`. So a
rollback restores frame `c`, redoes the steps `c .. f - 1`, and saves the frames `c + 1 .. f`
again.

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
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H157` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: one conjunct of your `Inv`) | after this action, that conjunct is not known | a list written the way the lemma or `Inv` has it (R1, R7), or a missing lemma call. If the claim is false from some state that `Inv` allows, `Inv` lacks a fact (W2) |
| the same, reported at an `if` or `} else {` line | that branch ends without the fact | the step for that branch |
| possible violation of postcondition of forall statement | the body does not prove the `ensures` for every value | a case that is not covered, or an assert about the prefix in one case (R6, R2) |
| a precondition for this call could not be proved (at `ResimOK(…)`) | the number of steps to redo is not known to be at most `MAXPRED`, or the slot of frame `c` is not known to hold the state you pass | the distance conjunct of `Inv`; `p.ring[Slot(p.c)]` as the state |
| the same (at `InvSafe(…)`, `AdvanceInv(…)`, `ConfirmInv(…)`), up to five times | `Inv` of that state is not known. One error per part of `Inv` (`WF` counts as five parts), but Dafny shows at most five errors per lemma | the `InvAt` call before it (W3) |
| cannot establish the existence of LHS values that satisfy the such-that predicate (at `var a :\| …`; a note about a missing trigger follows) | the verifier did not find that some action leads from the one state to the other, although `IsBehavior` says so | `assert Next(step, b[k - 1], b[k]);` just before the `:\|` (W3) |
| index out of range | `ls[0]` where `ls` may be empty | the case distinction `ls != []` |
| Verification out of resource | too many facts to try at once | split the goal: a `forall` statement with cases instead of a bare quantified goal (R5) |

---

## Part 1 · `RollbackSafe` and its milestones

Statement: every state of every run is safe. A run starts in `Init` and each state follows from
the one before by an enabled `Advance` or `Confirm`, with any input. `Safety` says that the
snapshot of frame `c` is authoritative, and `cur` too when nothing is unconfirmed. The milestones
are the parts of the proof: two lemmas about the simulation (`SimAppend`, `ResimOK`), your `Inv`
with its obligations (`InitInv`, `AdvanceInv`, `ConfirmInv`, `InvSafe`), and `InvAt`, which
carries `Inv` along the run.

### Two lists at once

**R1 · one extensionality assert per list** changes the **context**. A front-recursive function on
`bs + cs` and `ss + ts` goes on with the slices `(bs + cs)[1..]` and `(ss + ts)[1..]`. The
verifier does not see by itself that these are `bs[1..] + cs` and `ss[1..] + ts`; an assert makes
it compare one pair element by element. One of the two is not enough. Placeholders: lists
`bs`, `ss`, `cs`, `ts`, and `f`, any function of two lists (two calls agree only when both
arguments are known to be the same lists).

| Experiment | Verifier |
|---|---|
| probe `assert (bs + cs)[0] == bs[0];` | ✓ known |
| off R1 `assert (bs + cs)[1..] == bs[1..] + cs;` | ✗ postcondition `ensures f((bs + cs)[1..], (ss + ts)[1..]) == f(bs[1..] + cs, ss[1..] + ts)` |
| off R1 `assert (ss + ts)[1..] == ss[1..] + ts;` | ✗ postcondition `ensures f((bs + cs)[1..], (ss + ts)[1..]) == f(bs[1..] + cs, ss[1..] + ts)` |

**R2 · `assert s[..j][1..] == s[1..][..j - 1];`** changes the **context**. The same for a prefix:
cut to `j` elements and drop the first, or drop the first and cut to `j - 1`. The function
unfolds to the left form; an induction hypothesis about `s[1..]` speaks about the right one.
Placeholders: `Day(w, b, s)`, a bakery's stock after one day (`w` loaves at the start, `b` baked,
`s` ordered); `Stock(w, bs, ss)`, the stock after a list of days.

| Experiment | Verifier |
|---|---|
| probe `assert bs[..j][0] == bs[0];` | ✓ known |
| off R2 `assert bs[..j][1..] == bs[1..][..j - 1];` | ✗ postcondition `ensures Stock(w, bs[..j], ss[..j]) == Stock(Day(w, bs[0], ss[0]), bs[1..][..j - 1], ss[1..][..j - 1])` |
| off R2 `assert ss[..j][1..] == ss[1..][..j - 1];` | ✗ postcondition `ensures Stock(w, bs[..j], ss[..j]) == Stock(Day(w, bs[0], ss[0]), bs[1..][..j - 1], ss[1..][..j - 1])` |

**W1 · R1 + a recursive call at a changed start.** What happened on the days `bs`/`ss` before does
not matter for this bound: the days `cs`/`ts` leave at least what they would leave in a bakery
that started them with nothing. Induction on the first piece. If it is empty, say what the glued
lists are and use the lemma `More` (more stock at the start, no less at the end). Otherwise
unfold one day off both lists (R1) and call the lemma at the stock after that day.

| Experiment | Verifier |
|---|---|
| off W1 `assert bs + cs == cs && ss + ts == ts;` | ✗ postcondition `ensures Stock(0, cs, ts) <= Stock(w, bs + cs, ss + ts)` |
| off W1 `More(0, w, cs, ts);` | ✗ postcondition `ensures Stock(0, cs, ts) <= Stock(w, bs + cs, ss + ts)` |
| off W1 `assert (bs + cs)[1..] == bs[1..] + cs;` | ✗ postcondition `ensures Stock(0, cs, ts) <= Stock(w, bs + cs, ss + ts)` |
| off W1 `assert (ss + ts)[1..] == ss[1..] + ts;` | ✗ postcondition `ensures Stock(0, cs, ts) <= Stock(w, bs + cs, ss + ts)` |
| off W1 `W1_after(Day(w, bs[0], ss[0]), bs[1..], ss[1..], cs, ts);` | ✗ postcondition `ensures Stock(0, cs, ts) <= Stock(w, bs + cs, ss + ts)` |

`SimAppend` has the same plan with an equality instead of a bound.

### The ring

**R3 · a window shorter than the ring** changes the **context**. The guide's ring is a wall with 7
hooks; the note of day `n` hangs on `Hook(n)`, that is `n % 7`. The note of day `hi + 1` takes the
hook of day `hi - 6`. If the days you still need are `lo .. hi` with `hi - lo < 6`, that day is
before `lo` and nothing needed is lost. The verifier does the arithmetic with the constant 7 by
itself, but it needs the bound. Placeholders: `wall`, a list of 7 numbers; the note of day `n`
says `10 * n`.

| Experiment | Verifier |
|---|---|
| probe `assert Hook(lo) != Hook(hi + 1);` | ✓ known |
| off R3 `requires hi - lo < 6` | ✗ postcondition `ensures forall n :: lo <= n <= hi + 1 ==> wall[Hook(hi + 1) := 10 * (hi + 1)][Hook(n)] == 10 * n` |

**R4 · `assert Hook(d) == Hook(d + 7);`** changes the **context**. A known `forall n` about
`Hook(n)` is used only at numbers `n` for which the proof mentions `Hook(n)`. The fact in the
guide covers the days `d + 1 .. d + 7`, so it does not cover day `d`, but day `d + 7` has the same
hook. The assert mentions that day. Placeholders: `later`, the wall some days later.

| Experiment | Verifier |
|---|---|
| probe `assert later[Hook(d)] == wall[Hook(d)];` | ✗ unknown |
| off R4 `assert Hook(d) == Hook(d + 7);` | ✗ postcondition `ensures later[Hook(d)] == wall[Hook(d)]` |

**R5 · a second `ensures` about what is not written** changes the **context** of the induction.
`HangAll(wall, d, m)` hangs the notes of the days `d + 1 .. d + m`, one per recursive call. The
note of day `d + 1` is hung first; the induction hypothesis speaks about the calls after that. It
says that the later notes hang, and only its second half says that the first note is still there.
So the half you did not ask for is what makes the other one provable. The last step is R4's
assert, one day later. Placeholders: `d`, `m` with `m <= 6`.

| Experiment | Verifier |
|---|---|
| off R5 `ensures forall n :: d + m < n <= d + 7 ==> HangAll(wall, d, m)[Hook(n)] == wall[Hook(n)]` | ✗ forall postcondition `forall n \| d < n <= d + m ensures HangAll(wall, d, m)[Hook(n)] == 10 * n {` |
| off R5 `R5_kept(wall', d + 1, m - 1);` | ✗ postcondition `ensures forall n :: d + m < n <= d + 7 ==> HangAll(wall, d, m)[Hook(n)] == wall[Hook(n)]` · ✗ forall postcondition `forall n \| d < n <= d + m ensures HangAll(wall, d, m)[Hook(n)] == 10 * n {` |
| off R5 `assert Hook(d + 1) == Hook(d + 1 + 7);` | ✗ forall postcondition `forall n \| d < n <= d + m ensures HangAll(wall, d, m)[Hook(n)] == 10 * n {` |

`ResimOK` has both halves in its statement. Its first half also includes frame `k`, the one
`Resim` starts from and does not write.

### Lists written the way a lemma wants them

**R6 · a `forall` statement with a case split** changes the **context**. A table `t` holds
`f(s[..k])` for every `k`, and `s` gets one more element `x`, `t` one more entry. For an old `k`
the verifier must be told that the prefix is the old one, for the new `k` that the prefix is the
whole list. Placeholders: `f`, any function on lists.

| Experiment | Verifier |
|---|---|
| probe `assert (t + [f(s + [x])])[k] == f(s[..k]);` | ✓ known |
| off R6 `assert (s + [x])[..k] == s[..k];` | ✗ forall postcondition `ensures (t + [f(s + [x])])[k] == f((s + [x])[..k])` |
| off R6 `assert (s + [x])[..k] == s + [x];` | ✗ forall postcondition `ensures (t + [f(s + [x])])[k] == f((s + [x])[..k])` |

**R7 · regrouping a list** changes the **context**. Two shapes: a prefix of `a + b` that reaches
past the end of `a` is `a` plus a prefix of `b`; and moving the first element of `b` over to `a`
leaves `a + b` the same list. A lemma about `u + v` applies only to a list written as a sum, so
write it as one before the call. Placeholders: `a`, `b`, and `j` with `1 <= j <= |b|`.

| Experiment | Verifier |
|---|---|
| off R7 `assert (a + b)[..\|a\| + j] == a + b[..j];` | ✗ postcondition `ensures f((a + b)[..\|a\| + j]) == f(a + b[..j])` |
| off R7 `assert (a + [b[0]]) + b[1..] == a + b;` | ✗ postcondition `ensures f((a + [b[0]]) + b[1..]) == f(a + b)` |

### The invariant

**W2 · designing an invariant.** A shop has a list of unpaid bills (`tab`) and a running `total`.
Its promise `Settled` speaks about one moment only: with no bill open, the total is 0. That is
not kept by a deed on its own. With one bill of 5 open and a total of 8, `Settled` holds (a bill
is open, so it promises nothing), and paying the bill leaves an empty tab and a total of 3.
`Books` adds what is true at **every** moment: the total is the sum of the open bills. To find
such a conjunct, take the promise at its special moment, step back one action, and ask what must
have been true there. Buying puts the bill at the end while `Owed` adds from the front, so that
case needs a lemma by induction (`OwedAt`). Placeholders: `Shop(tab, total)`, the deeds `Buy(n)`
and `Pay`.

| Experiment | Verifier |
|---|---|
| off W2 `&& s.total == Owed(s.tab)` | ✗ postcondition `case Pay =>` |
| off W2 `OwedAt(s.tab, n);` | ✗ postcondition `&& s.total == Owed(s.tab)` |
| probe `assert s.total == s.tab[0] + Owed(s.tab[1..]);` | ✓ known |

In the exercise, `Safety` has two such special moments: `cur` when `c == f`, and the one snapshot
of frame `c`. `PredictedRight` adds a special case: `cur` when every prediction in `P` is right.

**W3 · from one deed to a whole run.** Name the deed between two states with `:|`, call the lemma
about one deed (W2), and carry `Books` along the run by induction on the index. A `forall`
statement turns it into the promise at every index. `:|` first has to prove that such a deed
exists. `Later(s, s')` is that `exists`, and the probe shows it is known here for `r[j - 1]` and
`r[j]`. In a larger proof the verifier may not find it by itself: then write the probe's assert as
a line of the proof, just before the `:|`.

| Experiment | Verifier |
|---|---|
| probe `assert Later(r[j - 1], r[j]);` | ✓ known |
| off W3 `W3_at(r, j - 1);` | ✗ precondition `&& Settled(s)` · ✗ precondition `&& s.total == Owed(s.tab)` |
| off W3 `W2_deed(r[j - 1], r[j], d);` | ✗ postcondition `&& Settled(s)` · ✗ postcondition `&& s.total == Owed(s.tab)` |
| off W3 `W3_at(r, j);` | ✗ forall postcondition `forall j \| 0 <= j < \|r\| ensures Settled(r[j]) {` |

## Part 2 · `PredictedRight`

Statement: take any state of a run, and let `rem` be the true remote inputs of all its `f` steps. If
every prediction in `P` is right, that is, if `rem` is `R` followed by `P`, then `cur` is the
authoritative state, even while steps are unconfirmed. `Safety` does not say this: it speaks about
`cur` only when `c == f`. `WF` is a requirement only because `Sim` needs two lists of the same
length; by `RollbackSafe`, every state of a run has it.

There is no new construct. `InvAt` at `k` (W3) gives your `Inv` for that state, and what it says
about `cur` must be strong enough for the claim. If it is not, change `Inv`, not this proof. The
lemma does not test the rest of `Inv`: with the ring or the distance conjunct missing it still
verifies, and the errors are in Part 1.

## Traps

- **`Inv` := `Safety` is the natural first try, and it fails.** A right prediction moves `c` on
  and writes nothing, so the snapshot of frame `c + 1` must already have been known. And after
  the last misprediction is repaired, `cur` is right only if `Resim` started from a right state
  and redid few enough steps.
- **`cur` need not be the authoritative state while steps are unconfirmed:** a prediction in `P` may
  be wrong, and the true input is not even known yet. So `Inv` cannot say that `cur` is always
  authoritative. Say what `cur` is computed from.
- **The predictions in `P` are the ones that were used, not the ones you would make now.** After a
  right prediction the old ones stay. After a wrong one `DoConfirm` makes new ones for all the
  remaining steps.
- **Eight slots, but at most 7 unconfirmed steps.** Frames `c .. f` are `f - c + 1` snapshots.
  With 8 unconfirmed steps the newest one would replace the snapshot of frame `c`, the one a
  rollback needs. (Change `MAXPRED` to 8 on a copy and see where the solution breaks.)
- **`Resim` starts from frame `c`, `Inv` counts from frame 0.** `ResimOK` speaks about
  `ls[..j]`, the inputs from step `c` on; `Inv` about prefixes of the whole lists. `SimAppend` is
  the bridge.
- **A `forall` statement needs `ensures`** when its body is more than one lemma call. Otherwise
  nothing is concluded, and the warning fails the check.
- **`{:induction false}` on `SimAppend` and `ResimOK`** switches off Dafny's automatic induction, so
  the recursive call is yours to write. If you delete the attribute, Dafny may supply the
  call: `SimAppend` then verifies without it, and `ResimOK` with or without it depending on how
  you name things in the proof. The guide's lemmas whose recursive call is a step (`R5_kept`,
  `W1_after`, `W3_at`) carry the attribute for the same reason.
- **`:|` may fail although the action exists.** In `InvAt` it verifies under `if k > 0 { … }`, but in
  the `else` of `if k == 0 { … }` it gives "cannot establish the existence of LHS values …". With
  `assert Next(step, b[k - 1], b[k]);` before it, both layouts verify.
- **Write `Slot(n)`, not `n % RING`, in your quantifiers, and do not mix the two.** Dafny uses a
  term such as `Slot(n)` as the trigger (R4). With `n % RING` in `ResimOK`'s two quantified
  `ensures` only, the same proof fails with "a postcondition could not be proved on this return
  path" (related location: the first of the two), because the proof's forall statement still says
  `Slot(n)`.
- **A failed `assert` is assumed afterwards.** Fix the first error first; a passing one is a known
  fact for the lines after it, so run probes one at a time.
- **"Could not be proved" does not mean false.** But here, ask first whether it is: from a state
  that your `Inv` allows and no run reaches, an action may really break it (W2).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a function on two glued lists | `assert (xs + ys)[1..] == xs[1..] + ys;`, once per list | R1 |
| unfold it on a prefix | `assert s[..j][1..] == s[1..][..j - 1];`, once per list | R2 |
| the empty first piece | `assert xs + ys == ys;` | W1 |
| a new snapshot does not hurt the old ones | a bound on the window: last minus first below the ring size minus 1 | R3 |
| use a `forall` about slots at another frame | assert that the two frames share a slot | R4 |
| a function that writes a ring | one `ensures` for the slots written, one for the others | R5 |
| "for every prefix", after one more element | `forall k \| … ensures … { if k <= \|s\| { … } else { … } }` with one prefix assert each | R6 |
| a prefix that reaches past the end of `a` | `assert (a + b)[..\|a\| + j] == a + b[..j];` | R7 |
| move an element over the `+` | `assert (a + [b[0]]) + b[1..] == a + b;` | R7 |
| find a missing conjunct | step back one action from the special moment the promise speaks about | W2 |
| name the action between two states | `assert Next(step, b[k - 1], b[k]);`, `var a :\| NextStep(step, b[k - 1], b[k], a);`, then `match a` | W3 |
| the invariant at every index, then the promise | induction on the index; `forall k \| … ensures … { InvAt(…); InvSafe(…); }` | W3 |
| a claim about one given index | the invariant at that index: `InvAt(…)`, with no `forall` statement | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

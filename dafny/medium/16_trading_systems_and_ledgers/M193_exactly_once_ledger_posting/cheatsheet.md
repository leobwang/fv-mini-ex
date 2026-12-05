# M193 · Exactly-once posting from an at-least-once feed: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants (the bound
first), datatypes, sequences and slices `s[..k]`, sets and maps. **New here:** a ghost parameter, a
set comprehension that grows with a slice, a dense key set, a fold that peels off the last element
(here into a ledger record) tracked against a log prefix, the whole-slice step after a loop,
mentioning a term so a `forall` fact fires, and the at-least-once channel model.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M193` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a step in the body (R3), or a stronger invariant |
| assertion might not hold | the asserted fact is not known there | the step or invariant that would supply it (R2, R4, R5) |
| upper bound below lower bound or above length of sequence | a slice `s[..k]` with `k <= \|s\|` not known | a bound invariant, written above the invariant that slices |
| Verification out of resource (+ the method's name) | the verifier ran out of budget before it found a proof; this is not a counterexample | look for a `forall` fact that keeps firing on terms its own uses create, and give it a narrower `{:trigger}` (why `FirstCopiesInOrder` has one, see Traps); or state the key fact as an `assert` |
| ghost variables such as log are allowed only in specification contexts | compiled code reads a ghost parameter | use the message's own copy of the data (`m.op`), and `log` only in invariants and asserts |

---

## Part 1 · `Consume`

Statement: the feed delivers every logged transfer at least once, possibly several times, and the
first copies arrive in log order. `Consume` must post each transfer exactly once, in log order, so
the ledger ends as `PostAll(Ledger(map[], []), log)`: what you get by posting the log itself.
`Post` appends every transfer it posts to the ledger's `journal`, so this ensures says
`L.journal == log`: nothing missed, nothing posted twice. The balances alone could not say that:
posting a duplicate and then a reversing transfer leaves every balance right. `log` is a **ghost
parameter**: it exists only for the verifier, so invariants and asserts may read it and code may
not. The code sees only `rx`, and each message carries a faithful copy of its log entry
(`Faithful`), so `m.op` is the transfer to post. The idempotency key is `m.seqNo`: a set `seen` of
the seqNos already posted decides whether a message is new. The channel predicates, in the
exercise's words:

| Predicate | Says | Used for |
|---|---|---|
| `Faithful(log, rx)` | every message has `1 <= seqNo <= \|log\|` and `rx[k].op == log[rx[k].seqNo - 1]` | a new message's `op` is the log entry to post |
| `NoLoss(log, rx)` | every seqNo `1 .. \|log\|` is in `SeqNos(rx)` | after the loop, `\|seen\|` reaches `\|log\|` (R5) |
| `FirstCopiesInOrder(rx)` | message k is seqNo 1, or seqNo − 1 is in `SeqNos(rx[..k])` | a new seqNo is `\|seen\| + 1` (R2); used only at a `k` where the term `SeqNos(rx[..k])` occurs (its `{:trigger}`) |

The third clause is what the journal's order needs: on a channel that reorders first copies, the
journal would list the transfers in arrival order. It also makes the proof short, because a new
seqNo is always the next one. On this channel `seen` is always `{1, …, |seen|}`, so a counter
(post iff `m.seqNo == |seen| + 1`) would do the same job; the set is the general idempotency-key
pattern, and it is the one the exercise asks for.

### The seen set

**R1 · an invariant `t == Passes(ss[..i])`, a set comprehension over a growing slice,** changes
the **context**: at every turn of the loop the verifier knows `t` is the set of passes scanned so
far. The loop keeps it with no step in the body: `Passes(ss[..i + 1])` is `Passes(ss[..i])` plus
`{ss[i].pass}`, and the verifier sees that by itself (the first probe). So the invariant is kept by
adding `ss[i].pass` to `t` (or by leaving `t` alone when the pass is already in it). The size of a
comprehension is **not** known: two indices may give one value (the second probe). In the exercise
this is the invariant `seen == SeqNos(rx[..i])`. Placeholders: `ss: seq<Scan>`, `t: set<nat>`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant t == Passes(ss[..i])` | ✗ postcondition `ensures t == Passes(ss[..\|ss\|])` |
| probe `assert Passes(ss[..i + 1]) == Passes(ss[..i]) + {ss[i].pass};` | ✓ known |
| probe `assert \|t\| <= i;` | ✗ unknown |

**R2 · a dense key set** `forall j :: j in T <==> 1 <= j <= |T|` ("`T` is exactly `1 .. |T|`")
changes the **context** for a new key `x`. If `x !in T` and its predecessor is in `T` (or `x` is
1), then `x` is `|T| + 1`, and adding it keeps `T` dense. The verifier knows
`|T + {x}| == |T| + 1` for `x !in T` by itself. Without the predecessor fact, `x` could be any
number above `|T|` (`T = {}`, `x = 5`). In the exercise the guide's `x == 1 || x - 1 in T` is
`FirstCopiesInOrder` at `k = i`, with `seen` for `T` once `seen == SeqNos(rx[..i])` (R1).
Placeholders: `T: set<nat>`, `x: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `requires x == 1 \|\| x - 1 in T` | ✗ postcondition `ensures x == \|T\| + 1` |
| probe `assert \|T + {x}\| == \|T\| + 1;` | ✓ known |

The off row lists one error, although the second `ensures` (T stays dense) does not follow from
the remaining `requires` either. When the verifier checks a later `ensures`, it assumes the earlier
ones, even one that failed: with `x == |T| + 1` assumed, `T + {x}` is dense. Delete the first
`ensures` as well, and the second one fails on its own ("a postcondition could not be proved on
this return path").

### The ledger

**R3 · `assert ss[..k + 1][..k] == ss[..k];`** changes the **context**. `Manifest(ss[..k + 1])`
unfolds to `Manifest` of "`ss[..k + 1]` without its last scan", which is the text
`ss[..k + 1][..k]`. The assert lets the verifier see that this is `ss[..k]`. Then the fold over
`k + 1` scans is the fold over `k` scans plus one map update. `PostAll` has the same shape, with
`log[..|seen| + 1]` for `ss[..k + 1]` and one `Post` (a `Ledger` record, not a map) for the
update. Placeholders: `ss: seq<Scan>`, `k < |ss|`.

| Experiment | Verifier |
|---|---|
| probe `assert Manifest(ss[..k + 1]) == Manifest(ss[..k + 1][..k])[ss[k].pass := ss[k].row];` | ✓ known |
| off R3 `assert ss[..k + 1][..k] == ss[..k];` | ✗ postcondition `ensures Manifest(ss[..k + 1]) == Manifest(ss[..k])[ss[k].pass := ss[k].row]` |

In the exercise the missing R3 step is in a loop body, so the error is "this invariant could not
be proved to be maintained by the loop", on the ledger invariant.

### After the loop

**R4 · `assert ss[..|ss|] == ss;`** changes the **context**. At `i = |ss|` an invariant talks
about `ss[..|ss|]`, which is different text from `ss`. Asked as a goal, the equation (or
`t == Passes(ss)`) is proved element by element. But until something asks, the verifier does not
know that `Passes(ss[..|ss|])` and `Passes(ss)` are the same set, so a `forall` fact about
`Passes(ss)` never fires on a term about `t`. After the assert they are one term. The exercise
uses this twice, for `SeqNos(rx[..|rx|])` (then `NoLoss` can fire on `seen`) and for
`log[..|seen|]` (then the ledger invariant's `PostAll(…, log[..|seen|])` is `PostAll(…, log)`).
Placeholders: `ss: seq<Scan>`, `t: set<nat>`, `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert \|ss[..\|ss\|]\| == \|ss\|;` | ✓ known |
| probe `assert t == Passes(ss);` | ✓ known |
| off R4 `assert ss[..\|ss\|] == ss;` | ✗ postcondition `ensures n > 0 ==> n in t` |

The second probe passes, and then the lemma verifies without the step: once asked, the equation
is known.

**R5 · `assert n > 0 ==> n in T;`** changes the **context** by mentioning a term. A `forall`
fact in the context is used only at terms already in the proof that match its trigger, here
`j in T`. Nothing mentions `n in T`, so the fact is never used at `j = n`. The assert mentions it,
and then the other `requires` bounds `n`. The guard `n > 0` is there because the fact is false at
`n = 0` (`T` may be empty). In the exercise, `NoLoss` plays the first `requires`, the dense
invariant plays the second (`j in seen ==> j <= |seen|`), and `n` is `|log|`. Placeholders:
`T: set<nat>`, `n c: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert n in T;` | ✗ unknown |
| off R5 `assert n > 0 ==> n in T;` | ✗ postcondition `ensures n <= c` |

The probe fails because it is false at `n = 0`, not because of triggers. The off row is the
trigger effect: the `forall` fact is in the context, and without a mention it is never used.

### Worked combinations

**W1 · R1 + R2 + R4:** a boarding gate records the set `t` of passes it let through. Passes
board in order, so `t` stays dense. When every pass `1 .. n` was scanned, `n` is in `t`. The
invariants are the bound, `t == Passes(ss[..i])` (R1) and the dense set (R2). A pass already in
`t` is a double read and changes nothing. After the loop, R4 lets the third `requires` fire.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: j in t <==> 1 <= j <= \|t\|` | ✗ postcondition `ensures forall j :: j in t <==> 1 <= j <= \|t\|` |
| probe `assert ss[i].pass == \|t\| + 1;` | ✓ known |
| off W1 `assert ss[..\|ss\|] == ss;` | ✗ postcondition `ensures n > 0 ==> n in t` |

**W2 · R3 + R4:** replay a log of scans one at a time. The invariant ties the map to the log
prefix replayed so far, indexed by the counter `c`. Each advance unfolds `Manifest` one scan
(R3). At the end, when `c == |log|`, the R4 step makes `log[..c]` the text `log`. In the exercise,
`|seen|` plays `c`, and the last step of step 4 is this R4 step.

| Experiment | Verifier |
|---|---|
| off W2 `invariant m == Manifest(log[..c])` | ✗ postcondition `ensures m == Manifest(log[..c])` |
| off W2 `assert log[..c + 1][..c] == log[..c];` | ✗ invariant maintained `invariant m == Manifest(log[..c])` |
| probe `assert c == \|log\| ==> m == Manifest(log);` | ✗ unknown |
| off W2 `assert c == \|log\| ==> log[..c] == log;` | ✗ postcondition `ensures c == \|log\| ==> m == Manifest(log)` |

The probe is R4's gap: `c == |log|` does not make `log[..c]` the text `log`, and asking for the
`Manifest` equation does not make the verifier compare the two sequences. The step after it asks
for the sequence equation itself, which is proved element by element.

The exercise combines the two: W1's seen set, with `rx` for `ss`, decides which messages to post.
W2's prefix invariant, with `|seen|` for `c` and `PostAll` for `Manifest`, tracks the ledger.
The channel model's `Faithful` links them: a new message's `op` is `log[|seen|]`.

## Traps

- **`log` is ghost.** `L := PostAll(Ledger(map[], []), log);` is rejected before verification
  ("ghost variables such as log are allowed only in specification contexts"). Post `m.op`; `log`
  belongs in the invariants.
- **Right balances are not enough.** The journal is part of the ledger, so posting a duplicate
  again, even a zero-amount one or one followed by a reversing transfer, breaks the ensures. The
  simple way to get it right: post each new message's `op` once with `Post`, and nothing else.
- **Posting every message double-posts.** Without the `seen` check the step-3 assert fails:
  `log = [t]` with `rx = [Msg(1, t), Msg(1, t)]` reaches the second copy with `|seen| = 1`, and
  the journal would be `[t, t]`.
- **The one-way dense invariant** (`j in seen ==> 1 <= j <= |seen|`) is true but too weak: the
  verifier does not count, so "a subset of `1 .. |seen|` with `|seen|` members is all of it" is
  not known. The step-3 assert fails.
- **`|SeqNos(rx)|` is unknown** (R1's probe). Do not try to bound `|seen|` by counting messages.
  The bound `|seen| <= |log|` comes from `Faithful`: every new seqNo is at most `|log|`.
- **The bounds go above the invariants that slice.** `i <= |rx|` must be above
  `seen == SeqNos(rx[..i])`, and `|seen| <= |log|` above the ledger invariant. Otherwise the
  slice gives "upper bound below lower bound or above length of sequence". The bound is never
  inferred from the guard. This order rule is about well-formedness only: whether the loop keeps
  an invariant is checked with all of them, so the other invariants may go in any order.
- **`FirstCopiesInOrder` carries an explicit trigger**, `{:trigger SeqNos(rx[..k])}` (see
  "Quantifiers and triggers" in `ANNOTATION_EFFECTS.md`). Dafny's own choice would be `rx[k]` and
  `rx[..k]` (either one fires it). With `rx[k]`, each use of the fact creates a term
  `SeqNos(rx[..k])`, and reasoning about its members creates terms `rx[k']` at new indices, which
  fire the fact again: a matching loop. Over 32 random seeds the reference solution needed up to 7.8 million resource units
  without the trigger, against at most 2.1 million (over 64 seeds) with it; the budget is 10
  million for you and 5 million for the reference. With the trigger, the fact is used only at
  `k = i`, where the invariant `seen == SeqNos(rx[..i])` puts the term. Write that invariant with
  `SeqNos`: an invariant that spells out the set some other way does not fire the fact unless the
  term `SeqNos(rx[..i])` appears somewhere else.
- **The step-3 assert (a new seqNo is `|seen| + 1`) is for you, not for the verifier.** Without
  it the method still verifies, with about 1.4 times the work. Keep it: it names the fact the
  new-message branch rests on, and when an invariant is missing the error lands on it (the
  checkpoints).
- **A failed `ensures` is assumed when the later ones are checked** (R2). Every `ensures` that
  fails on its own is reported, but one that only follows from an earlier failed one is not. So
  one error can hide another: in R2, the dense `ensures` fails once `ensures x == |T| + 1` is
  deleted too.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed. R4's second probe is an example: it
  also fixes the lemma.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the set of keys seen so far | `invariant t == Passes(ss[..i])`, no step in the body | R1 |
| keys arrive in order, so the set has no holes | `invariant forall j :: j in T <==> 1 <= j <= \|T\|` | R2 |
| a new key is the next one | `assert x == \|T\| + 1;` once `x !in T` and its predecessor is in `T` | R2 |
| a fold tracked against a log prefix | `invariant m == Manifest(log[..c])`, `c` a count the loop already keeps | W2 |
| unfold a last-element fold one step | `assert ss[..k + 1][..k] == ss[..k];` before the update | R3 |
| a function of `s[..\|s\|]` as a function of `s` | `assert s[..\|s\|] == s;` | R4 |
| use a `forall` fact at a specific value | mention the term: `assert n > 0 ==> n in T;` | R5 |
| read data the spec keeps ghost | read it from a faithful message (`m.op`), never from `log` | |
| exactly once, not just the right balances | compare the whole ledger, journal included; post each new `op` once with `Post` | |
| a `forall` fact that fires on its own output | narrow it with `{:trigger …}`, as on `FirstCopiesInOrder` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

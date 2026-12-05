# M196 · Limit up-limit down bands and pause: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `for` and `while` loops with
invariants, datatypes with discriminators `d.C?` and fields, sequences. **New here:** a latch held
in an option type, an output sequence built by appending, an explicit `{:trigger}` for a
quantifier about `i - 1`, a `forall` statement that calls a lemma at every index, a witness for
an `exists`, and the all-pairs time order behind an earliest-start argument.

**The LULD model** (this problem's frozen subset). **Limit Up-Limit Down** (LULD) is the US rule
that keeps a stock from trading far from a recent price. Prices are integers in ticks of one cent, and time is in
whole seconds. One fixed **reference price** `R > 0` gives two **price bands**,
`Lo(R) = R − R·PCT/100` and `Hi(R) = R + R·PCT/100` with `PCT = 5` and `/` rounding down
(**Tier 1** is the LULD class of large, liquid stocks; priced above $3, their bands are 5%). The
5% Tier 1 band applies for `R > 300` cents. The spec allows any `R > 0`, but below `R = 20` the
offset `R·PCT/100` rounds down to 0 and the band has zero width. The examples use
`R = 100` (one dollar) for small numbers: the bands are 95 and 105, still exactly 5%. The stream `es` mixes two kinds of event, each with a
time `t` that never goes down (`Mono`). `Quote(t, bid, ask)` is the national best bid and offer:
`bid` is the highest price a buyer offers, `ask` the lowest price a seller asks. `Trade(t, px)` is
a trade at `px`. A quote is **at a band** (`AtBand`, a **limit state**) when the best offer (the
lowest ask) is at or below the lower band (`ask <= Lo(R)`), or the best bid (the highest bid) is
at or above the upper band (`bid >= Hi(R)`). A
**run** `LimitRun(R, es, k, h)` starts at an at-band quote `k`; every quote from `k` to `h` (both
ends included) is at a band, and the trades between them do not end it. Three simplifications:
the band offset `R·PCT/100` rounds DOWN to a whole cent (real LULD rounds each band to the
nearest cent); a quote at OR BEYOND a band counts (real LULD: the best offer EQUAL to the lower
band, or the best bid equal to the upper band); and a limit-up quote followed directly by a
limit-down quote stays ONE run here (real LULD would start a new limit state with a new 15-second
timer). A run that has lasted `PAUSE = 15` seconds has **expired**
(`Expired(R, es, h)`), and the market **pauses** at the first expiry (`haltAt`). Expiry is checked
only when an event arrives (at some `es[h]`), never by a clock between events. Before the pause a trade is accepted (`ok[i]`) only inside the bands
(`Tradable`). This subset has no reference updates, no Tier 2 and no reopening. The guide uses a
help-desk ticket log instead (`Tk(t, urgent)`, an urgent streak `Hot`, the alarm `Alarm`): the
same shapes, other objects.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M196` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the invariant that carries it through the loop |
| Related location: this proposition could not be proved (at `exists k :: …` in `Expired` or `Alarm`) | the failing goal is an `exists`, and no term in the proof is a witness | an invariant or `assert` that mentions the witness's term (R5) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | fix the body (often the order of its steps), or add the link between `i - 1` and `i` (R4) |
| Warning: Could not find a trigger for this quantifier (the checker treats warnings as errors) | a `forall` whose only candidate term has arithmetic in it, such as `LimitRun(R, es, k, i - 1)` | name it: `forall k {:trigger LimitRun(R, es, k, i - 1)} :: …` (R3) |
| function precondition could not be proved (+ related location: the predicate's `requires`) | a predicate with a `requires` is applied where its arguments are not known to be in range, e.g. `start.v` not known `>= 0` | declare the type (`Option<nat>`) or add the bound to the invariant |
| destructor 'v' can only be applied to datatype values constructed by 'Some' | `start.v` is read where `start.Some?` is not known | test `start.Some?` first: `start.Some? && … start.v …` (R1) |
| index out of range | `ok[k]` or `es[start.v]` with the index not known to be in range | the length invariant (R2), or the bound in the run invariant |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Monitor`

Statement: in one pass over `es`, return `ok` (one flag per event) and `haltAt`. The ensures say:
`|ok| == |es|`; if `haltAt` is `Some(h)` then a limit state has expired at `h`; every expiry `h`
is at or after `haltAt` (so `haltAt` is the FIRST expiry, and `None` only if nothing ever
expires); and `ok[i]` holds exactly when event `i` is a trade inside the bands strictly before
the pause. `Expired` is a ghost predicate (an `exists` over the run's start), so the code
compares times instead: it keeps the start of the current run in `start`.

### The state

**R1 · a latch in an option type** changes the **context**. A `Mark` (`Unset | At(pos)`, the
guide's own option type) holds "maybe a position". Reading `m.pos` adds the goal `m.At?`: the
field exists only on `At`, so invariants about it are guarded, `m.At? ==> …`. To keep the FIRST
position with some property, the write is guarded by `m.Unset?`. Without the guard every later
urgent ticket moves the mark, and "no urgent ticket before `m.pos`" is not maintained. The
exercise has two such variables. `haltAt` is a latch exactly like this: it is written once,
guarded by `haltAt.None?`. `start` is set the same way (only when `start.None?`), but a quote
that is not at a band resets it. Placeholders: `s: seq<Tk>`, `m: Mark`.

| Experiment | Verifier |
|---|---|
| probe `assert m.pos < i;` | ✗ unknown (rejected: "destructor 'pos' can only be applied to datatype values constructed by 'At'") |
| off R1 `&& m.Unset?` | ✗ invariant maintained `invariant forall h :: 0 <= h < i && s[h].urgent ==> m.At? && m.pos <= h` |

**R2 · an output sequence built by `ok := ok + [b];`** changes the **context**. Afterwards `ok` is
one longer and ends with `b`, and its earlier entries are unchanged. The invariant `|ok| == i` is
what makes `ok[k]` a legal index in the per-entry invariant, and it gives the length ensures.
Here it is needed in the same three places as in the exercise. Placeholders: `s: seq<Tk>`,
`ok: seq<bool>`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant \|ok\| == i` | ✗ postcondition `ensures \|ok\| == \|s\|` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> (ok[k] <==> s[k].urgent)` · ✗ index `invariant forall k :: 0 <= k < i ==> (ok[k] <==> s[k].urgent)` |
| probe `assert ok[i] == s[i].urgent;` | ✓ known |

### The run start: an invariant about `i - 1`

**R3 · `{:trigger}` on a term with arithmetic** changes the **context**. After the pass for
position `i - 1` the run facts are about runs that END at `i - 1`, so the invariants mention
`LimitRun(R, es, k, i - 1)` (`Hot(s, j, i - 1)` in the guide). Dafny never picks a trigger that
contains arithmetic. In `forall j :: 0 <= j < i ==> !Hot(s, j, i - 1)` the only candidate is
`Hot(s, j, i - 1)`, so the quantifier has no trigger. That is a warning, and the checker counts
warnings as errors. Name the trigger yourself: `forall j {:trigger Hot(s, j, i - 1)} :: …`. The
fact is then used at every `j` for which a term `Hot(s, j, i - 1)` appears (here, the one in the
ensures). The **probe** is the trigger experiment: it is the same `requires` with only
`{:trigger …}` taken out, and it gives the warning. Turning the step off removes the whole fact,
so that row shows only that the proof uses it. In the exercise this is the no-earlier-start invariant,
`forall k {:trigger LimitRun(R, es, k, i - 1)} :: 0 <= k < i && … ==> …`. Placeholders:
`s: seq<Tk>`, `i k: int`.

| Experiment | Verifier |
|---|---|
| probe `requires forall j :: 0 <= j < i ==> !Hot(s, j, i - 1)` | ✗ unknown (rejected: the warning "Could not find a trigger for this quantifier"; the proof itself goes through) |
| off R3 `requires forall j {:trigger Hot(s, j, i - 1)} :: 0 <= j < i ==> !Hot(s, j, i - 1)` | ✗ postcondition `ensures !Hot(s, k, i - 1)` |

**R4 · `forall j | R(j) { L(j); }`** (a `forall` statement whose body is one lemma call) changes
the **context**. It adds `L`'s ensures for EVERY `j` in the range at once, as
`forall j :: R(j) ==> (L's ensures at j)`. Here `L` is `R4_one`, "a streak up to `i` is a
streak up to `i - 1`". That lemma needs no proof (`{}`: both sides unfold), but it is still
needed. The known fact (R3's) is about `Hot(s, j, i - 1)`, the goal is about `Hot(s, j, i)`, and
the verifier never links the two by itself, not even at `j = 0` (the probe). The statement's
conclusion is triggered on `Hot(s, j, i)`, so it fires on the goal's own term. In the exercise
the same link, `LimitRun(R, es, k, i) ==> LimitRun(R, es, k, i - 1)`, goes FIRST in the loop
body, while `i` still names the position being processed. State that lemma BELOW `Monitor`'s body
(or above `// BEGIN SPEC`): the spec region runs from `const PCT` to the method's last `ensures`,
and a lemma written inside it fails the checker ("spec region … was modified"). (A `forall k | 0 <= k < i ensures … { }`
with that implication as its `ensures` works too.) Placeholders: `s: seq<Tk>`, `i: int`.

| Experiment | Verifier |
|---|---|
| probe `assert !Hot(s, 0, i);` | ✗ unknown |
| off R4 `forall j \| 0 <= j < i { R4_one(s, j, i); }` | ✗ postcondition `ensures forall j :: 0 <= j < i ==> !Hot(s, j, i)` |

### The expiry: a witness and the earliest start

**R5 · a witness for an `exists` goal** changes the **context**. `Alarm(s, h)` (`Expired` in the
exercise) is an `exists` over the start `k` of a streak. The verifier never invents `k`: it tries
only terms already in the proof that fit the body (a `Hot(s, k, h)` or an `s[k]`). In the guide
the tickets `m .. h` are urgent and every one before `h` arrived at least `D` minutes before ticket
`h`, so `k = m` works, but no term names `m` as a start. Asserting `Hot(s, m, h)` puts the witness
in. In the exercise no step is needed: when the latch closes at `i`, the run invariant, checked
again at the end of the iteration (where its `i - 1` is this `i`), mentions
`LimitRun(R, es, start.v, i)`, and that is the witness. Placeholders:
`s: seq<Tk>`, `m h: int`, `D = 10`.

| Experiment | Verifier |
|---|---|
| probe `assert Alarm(s, h);` | ✗ unknown |
| off R5 `assert Hot(s, m, h);` | ✗ postcondition `ensures Alarm(s, h)` · ✗ postcondition `exists k :: 0 <= k <= h && Hot(s, k, h) && s[h].t - s[k].t >= D` |

**R6 · the all-pairs time order** changes the **context**. `InOrder(s)` (`Mono(es)` in the
exercise) says `s[a].t <= s[b].t` for EVERY pair `a < b`, so the verifier gets it for any two
positions whose terms appear, with no step. That gives the earliest-start argument: if `m` is the
first start of a streak ending at `h`, every other start `k` is at or after `m`, so its streak is
no longer than `m`'s, and `m`'s length decides the alarm. In the exercise this is why "the first
expiry" needs no step at `h = i`: any expired run reaching `i` starts at some `k >= start.v`, and
`Mono` gives `es[start.v].t <= es[k].t`. Placeholders: `s: seq<Tk>`, `m h: int`.

| Experiment | Verifier |
|---|---|
| off R6 `requires InOrder(s)` | ✗ postcondition `ensures !Alarm(s, h)` |

### Worked combinations

**W1 · R1 + R3 + R4:** follow the start of the CURRENT urgent streak, one ticket at a time. After
the pass for `i - 1`, `m` is `At` the first position of the streak ending at `i - 1`, or `Unset`
when ticket `i - 1` is not urgent. Two invariants: `m` starts a streak up to `i - 1`, and no
streak up to `i - 1` starts before `m` (R3's trigger). Each pass first links the streaks up to `i`
with those up to `i - 1` (R4). Then a non-urgent ticket clears `m`, and an urgent one sets `m`
only if `m` is `Unset` (R1's guard: a streak keeps its first ticket). W1 uses a `while` loop: its
ensures mention `Hot(s, k, |s| - 1)`, and only with a `while` loop's `i` (known `== |s|` after the
loop) does the invariant's trigger `Hot(s, k, i - 1)` match them.

| Experiment | Verifier |
|---|---|
| off W1 `invariant m.At? ==> m.pos < i && Hot(s, m.pos, i - 1)` | ✗ postcondition `ensures m.At? ==> m.pos < \|s\| && Hot(s, m.pos, \|s\| - 1)` · ✗ postcondition `forall j :: k <= j <= h ==> s[j].urgent` (the same `ensures`, with a related location in `Hot`'s body) · ✗ invariant maintained `invariant forall k {:trigger Hot(s, k, i - 1)}` |
| off W1 `invariant forall k {:trigger Hot(s, k, i - 1)} :: 0 <= k < i && Hot(s, k, i - 1) ==> m.At? && m.pos <= k` | ✗ postcondition `ensures forall k {:trigger Hot(s, k, \|s\| - 1)}` |
| off W1 `forall k \| 0 <= k < i { R4_one(s, k, i); }` | ✗ postcondition `ensures forall k {:trigger Hot(s, k, \|s\| - 1)}` · ✗ invariant maintained `invariant forall k {:trigger Hot(s, k, i - 1)}` |

The exercise's run tracker is W1 with one change: only QUOTES touch `start`. An at-band quote
starts a run if none is going, a quote that is not at a band ends it, and a trade leaves `start`
as it is. The exercise's ensures do not mention `|es| - 1`, so a `for` loop works there.

**W2 · R5 + R6:** what W1's two facts are for. If `m` is the earliest start of a streak ending at
`h`, the alarm at `h` is exactly "`m` is set and its streak has lasted `D`". The second requires
mentions `Hot(s, m.pos, h)`, which is R5's witness, so that direction needs no step. The other
direction is R6's argument.

| Experiment | Verifier |
|---|---|
| off W2 `requires InOrder(s)` | ✗ postcondition `ensures Alarm(s, h) <==> (m.At? && s[h].t - s[m.pos].t >= D)` |

The exercise does W2 inside the loop, at `h = i`, right after W1's update: the latch closes when
`haltAt.None? && start.Some? && es[i].t - es[start.v].t >= PAUSE`. The guide's `>= D` becomes
`>= PAUSE`, equality kept: a run that has lasted exactly 15 seconds has expired.

## Traps

- **`var start := None;` is inferred `Option<int>`.** Then `start.v` may be negative: "function
  precondition could not be proved" on the run invariant (related location: `LimitRun`'s
  `requires`) and "index out of range" at `es[start.v]`. Write `var start: Option<nat> := None;`.
- **No trigger on the `i - 1` invariant.** Without `{:trigger LimitRun(R, es, k, i - 1)}` the
  file still verifies, but with the warning "Could not find a trigger for this quantifier", and
  the checker counts warnings as errors (R3).
- **The link goes first in the body.** Without the R4 `forall` statement, the no-earlier-start
  invariant is "not maintained", although it is true.
- **The link lemma goes outside the spec region.** "A one-line lemma above the method" would land
  inside `// BEGIN SPEC … // END SPEC`, and the checker reports "spec region at line … was
  modified". Put it after `Monitor`'s body (or above `// BEGIN SPEC`).
- **A trade does not end a run.** Resetting `start` on a trade gives "this invariant could not be
  proved to be maintained by the loop" on the no-earlier-start invariant. With `R = 100`,
  `[Quote(0, 90, 95), Trade(5, 96), Quote(15, 90, 95)]` must pause at 2, from the run that began
  at 0.
- **A run keeps its first quote.** Setting `start := Some(i)` at every at-band quote gives the
  same error: `[Quote(0, 90, 95), Quote(15, 90, 95)]` must pause at 1.
- **Order in the body: link, update `start`, latch, then append.** The latch test before the
  update fails "the pause is an expiry" (`[Quote(0, 90, 95), Quote(15, 99, 101)]`: the second
  quote ends the run, so nothing expires). Appending `ok` before the latch test accepts the trade
  at the pause and fails the `ok` invariant.
- **`>= PAUSE`, not `> PAUSE`.** With `>`, `[Quote(0, 90, 95), Trade(15, 96)]` does not pause at 1,
  and the no-expiry-before-`haltAt` invariant is not maintained. Without the `haltAt.None?` test
  the latch moves on to later expiries, with the same error.
- **`start.Some?` before `start.v`.** `e.t - es[start.v].t >= PAUSE && start.Some?` is rejected:
  "destructor 'v' can only be applied to datatype values constructed by 'Some'". Put the test
  first; `&&` checks its right side only when the left side holds.
- **Mixing `&&` and `||` needs parentheses.** `Tradable(R, es[k]) && haltAt.None? || k < haltAt.v`
  is a parse error, "Ambiguous use of && and ||". Write `Tradable(R, es[k]) && (haltAt.None? ||
  k < haltAt.v)`, as the ensures does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "maybe a position" | `var start: Option<nat> := None;` (the type written out) | R1 |
| keep the first one | `if haltAt.None? && … { haltAt := Some(i); }` | R1 |
| a field of an option | `start.Some? && … start.v …`, invariants `start.Some? ==> …` | R1 |
| an output flag per input | `ok := ok + [b];`, `invariant \|ok\| == i` | R2 |
| an invariant about `i - 1` | `forall k {:trigger P(k, i - 1)} :: 0 <= k < i && P(k, i - 1) ==> …` | R3 |
| a lemma at every index at once | `forall k \| 0 <= k < i { L(k, i); }` | R4 |
| link runs up to `i` and up to `i - 1` | `lemma L(…) requires 0 <= k < i < \|es\| ensures P(k, i) ==> P(k, i - 1) {}` | R4 |
| prove an `exists` | a term for the witness in the proof: `assert P(m);`, or an invariant that mentions it | R5 |
| any two times in order | the all-pairs `requires Mono(es)`: no step | R6 |
| the earliest start decides | invariant "no run starts before `start.v`" + all-pairs time order | W2 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

# M191 · FIFO lots and the PnL identity: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `while` loops with
invariants, datatypes and field access `j.pages`, sequences and slices `s[1..]`. **New here:** a
counter's type as a free invariant, head-first recursive sums, loop termination with a variable
step, a conserved-quantity invariant, an induction whose recursive call changes another
argument, and the sequence equality that appending at the end needs.

**The ledger model** (the conventions of this topic). Prices are integers counted in
**ticks** (`int`; a tick is the smallest price step the market allows), quantities are whole
units (`nat`), money is price × quantity (`int`); there are no floats. A **lot** is one purchase
batch, `Lot(px, qty)`: `qty` units bought at price `px`. A long position is a `seq<Lot>`, oldest
lot first, each with `qty > 0`.
**FIFO** (first in, first out) accounting says a sale uses up the oldest lots first. Three
numbers describe the account: `cash`, the **cost basis** `Cost(lots)` (what the units held were
bought for, Σ px·qty), and the **realized PnL** `realized` (profit locked in by sales: a unit sold
at `p` out of a lot bought at `px` realizes `p − px`). A buy moves `px·qty` from cash into the cost
basis, a sale moves the lot's cost out of the basis and `p·q` into cash, so
**`cash == realized − Cost(lots)`** holds from the empty start on. Valued at a market price `m`,
the units held are worth `Pos(lots)·m`, and the **unrealized PnL** is Σ (m − px)·qty, the profit a
sale at `m` would realize. The guide uses a print queue instead (`Job(pages, rate)`, `Pages`,
`Fee`): the same head-first sums, other objects.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M191` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, `assert` or lemma call that supplies the missing fact |
| Related location: this proposition could not be proved (inside `Live`, `FifoTail`, `Busy`) | the failing `ensures` is a predicate; the related location is the clause of its body that is not known. One missing fact can give one error per clause | the invariant that carries that predicate through the loop |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | fix the body (often a wrong amount), or strengthen the invariants |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed a `decreases` measure from the guard (`rem` for `rem > 0`) and could not show a pass lowers it | the fact that every step is positive (R3), as an invariant or `requires` |
| index out of range | `s[0]` with `s` not known to be nonempty | the invariant that gives a positive total (R2) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma or method was called at arguments where its `requires` is not known | pass the arguments that make it true (R5, W2) |
| value does not satisfy the subset constraints of 'nat' | a `nat` variable or field gets a value not known to be `>= 0`, such as `h.qty - rem` | compute it only where the subtraction is safe |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Sell`

Statement: sell `q` units at price `p` out of a live position `lots` with `q <= Pos(lots)`, given
the ledger identity `cash == realized − Cost(lots)`. Return the lots left `lots2`, the new cash
`cash2 == cash + p·q` and the new realized PnL `realized2`, with: `q` fewer units held, every lot
left live, `FifoTail(lots, lots2)` (what is left is the END of `lots`, possibly empty, its
first lot at the same price with a qty at most the original's: the oldest units went first),
and the identity again, `realized2 − Cost(lots2) == cash2`. `Cost` and `Pos` are ghost: code
may not call them, so `realized2` cannot be read off `Cost(lots2)` after the loop. The intended
route builds it up in the loop, unit by unit sold: `(p − h.px)` per unit of lot `h`. (The
verifier would also accept a compiled copy of `Cost` you write yourself, plus a lemma that it
equals `Cost`; that skips the ledger invariant, which is what this problem practises. See
*Traps*.)

### The counter

**R1 · the counter's type** changes the **context** after the loop. On exit the verifier knows
the negated guard: after `while left > 0`, only `left <= 0`. A lower bound turns that into
`left == 0`. An `int` counter needs it as an invariant, `invariant 0 <= left`. A counter declared
`var left: nat := n;` has it for free, because a `nat` is `>= 0` at every point. That is the
exercise's form: `var rem: nat := q;`. Placeholders: `n: nat`, the counter `left`, a count `c`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant 0 <= left` | ✗ postcondition `ensures c == n` |
| probe `assert left == 0;` | ✓ known |

### The sums

**R2 · head-first recursive sums** change the **context**. The unfolding itself needs no step
(the three probes): `Pages(s)` is defined from `s[0]` and `Pages(s[1..])`, and the verifier
unfolds it one element by itself. It does the same
on a sequence written `[x] + t`, whose `[1..]` it knows is `t`. So `Cost(lots2[1..])` after
dropping the front lot and `Cost([Lot(h.px, k)] + lots2[1..])` after splitting it both unfold with
no step. The toggled step is the one use that takes a hypothesis: at `|s| == 0` the sum unfolds
to `0`, so a positive total says the sequence is nonempty, and that makes `s[0]` a legal index. In the
exercise that total is `Pos(lots2) >= rem > 0`. Placeholders: `s t: seq<Job>`, `x: Job`.

| Experiment | Verifier |
|---|---|
| off R2 `requires Pages(s) > 0` | ✗ postcondition `ensures \|s\| > 0` |
| probe `assert Pages(s) == s[0].pages + Pages(s[1..]);` | ✓ known |
| probe `assert Fee([x] + t) == x.rate * x.pages + Fee(t);` | ✓ known |
| probe `assert ([x] + t)[1..] == t;` | ✓ known |

### Termination

**R3 · termination with a variable step** changes the **goal list**: it adds the proof that
the loop terminates. For `while left > 0`, Dafny guesses
`decreases left` and must prove every pass makes `left` smaller. A pass that takes off `j.pages`
does that only if `j.pages > 0`: a 0-page job would let the loop run forever. In the exercise
each pass takes off the front lot's `qty`, so the fact is the `Live(lots2)` invariant (every lot
left has `qty > 0`), which is also an ensures. Placeholders: `j: Job`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `requires j.pages > 0` | ✗ termination `while left > 0` |

### The ledger invariant

**R4 · a conserved-quantity invariant** changes the **goal list**. A loop that moves value from
one place to another keeps a total unchanged; the invariant says so. Here, the fee billed plus the
fee of the jobs still queued is the fee of the whole queue. It holds at the start (nothing billed,
`r == s`), each pass moves one job's fee across (`Fee(r)` unfolds by R2), and at the end
`Fee(r) == 0` leaves the postcondition. Code does the billing; the ghost `Fee` appears only in the
invariant. The exercise has two such totals: the units (`Pos(lots2)` held plus the `q − rem`
sold so far is the starting position `Pos(lots)`) and the ledger identity, where the cash side is
the starting cash plus the cash of the units sold so far, `p` times the number of units sold.
Placeholders: `s: seq<Job>`, the running bill `billed`, the queue left `r`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant billed + Fee(r) == Fee(s)` | ✗ postcondition `ensures billed == Fee(s)` |
| probe `assert Fee(r) == 0;` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R4:** print whole jobs from the front while the next one fits in a page budget.
A `nat` budget counter (R1), the front job unfolds the sums (R2), and two conserved quantities (R4):
pages printed plus pages queued, and fee billed plus fee queued. `Busy(r)` is an invariant too,
for the ensures `Busy(r)`. Each invariant is needed for one ensures.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Busy(r)` | ✗ postcondition `ensures Busy(r)` |
| off W1 `invariant used + Pages(r) == Pages(s)` | ✗ postcondition `ensures used + Pages(r) == Pages(s)` |
| off W1 `invariant billed + Fee(r) == Fee(s)` | ✗ postcondition `ensures billed + Fee(r) == Fee(s)` |
| off W1 `invariant used + left == budget` | ✗ postcondition `ensures used <= budget` |
| probe `assert used == budget;` | ✗ unknown |

The failing probe is the point of W1's whole-jobs rule: the loop stops when the next job does not
fit, so the budget need not be used up. The exercise must sell exactly `q`, so where W1 stops it
SPLITS the front lot: `h.qty <= rem` sells all of `h`; otherwise `rem` units of it are sold, the
rest of `h` goes back at the front at the same price, and `rem` becomes 0. The loop guard is just
`rem > 0`, which is why the exercise needs R3's termination fact while W1 does not.

## Part 2 · `MarkToMarket`

Statement: from the ledger identity `cash == realized − Cost(lots)`, prove
`cash + Pos(lots)·m == realized + Unrealized(lots, m)`: the cash plus the market value of the
position is the realized PnL plus the unrealized PnL. The lemma is `{:induction false}`, so the
induction is yours.

**R5 · an induction whose recursive call changes another argument** changes the **context**: a
lemma call adds its ensures, at the arguments given, to the context. A statement about `s` with
an extra parameter (`acc` here, `cash` in the exercise) is usually true for `s[1..]` at a
*different* value of that parameter, and the call must pass that value. In the guide, the bill
from `s[1..]` starts from `acc` plus the first job's fee. In the exercise, the precondition of
`MarkToMarket(lots[1..], …)` is the identity for `lots[1..]`, and `Cost(lots[1..])` is
`Cost(lots)` minus the first lot's cost `lots[0].px * lots[0].qty` (an `int`: it may be 0 or
negative). Work out which `cash` makes that identity true. With the same `cash` the verifier
cannot prove the call's precondition (W2 shows that error). Placeholders: `s: seq<Job>`,
`acc: int`.

| Experiment | Verifier |
|---|---|
| probe `assert BillFrom(s, acc) == BillFrom(s[1..], acc + s[0].rate * s[0].pages);` | ✓ known |
| off R5 `R5_acc(s[1..], acc + s[0].rate * s[0].pages);` | ✗ postcondition `ensures BillFrom(s, acc) == acc + Fee(s)` |

**W2 · R5 + a precondition + products:** what a queue owes with a surcharge of `c` per page,
`Owed(s, c)` = Σ (rate + c)·pages. Its extra argument `waiting` is pinned by a `requires`
(`waiting == Pages(s)`, the page count), and for `s[1..]` that `requires` holds at a *different*
`waiting`, the first job's pages taken off. Pass that value (R5). With `waiting` unchanged you get
the error the exercise gives for the same mistake: "a precondition for this call could not be
proved", related location the `requires` (the probe). The products `(rate + c) * pages` and
`c * waiting` (with `waiting` = `pages + Pages(s[1..])`) need no step here: the verifier
multiplies them out by itself, as it does for `(qty + Pos(…)) * m` and `(m − px) * qty` in the
exercise. Placeholders: `s: seq<Job>`, `waiting c: int`.

| Experiment | Verifier |
|---|---|
| probe `W2_surcharge(s[1..], waiting, c);` | ✗ precondition `requires waiting == Pages(s)` |
| off W2 `W2_surcharge(s[1..], waiting - s[0].pages, c);` | ✗ postcondition `ensures Fee(s) + c * waiting == Owed(s, c)` |

In the exercise the pinning `requires` is the ledger identity, `cash == realized − Cost(lots)`:
a different function (the cost, not a count), with `cash` on the other side of a minus sign, and
a second argument, `realized`, that the identity also mentions. Ask the same question as in W2:
for `lots[1..]`, which `cash` makes the identity true? `realized` and `m` stay as they are.

## Part 3 · `BuyKeepsLedger`

Statement: a buy of `qty > 0` units at `px` appends `Lot(px, qty)` at the end of `lots` and pays
`px·qty` out of cash. From `Live(lots)` and the ledger identity, prove that the longer sequence is
live, that `Pos` grows by `qty`, and that the identity holds with cash `cash − px·qty` and
`realized` unchanged. The lemma is `{:induction false}`. The recursive call is on `lots[1..]`, with
the `cash` that makes its `requires` true (R5, W2); `realized`, `px` and `qty` stay as they are.
The `Live` ensures needs no step.

**R6 · a sequence equality assert** changes the **context**. The sums peel off the front, and the
new element is at the end, so the induction leaves two names for one sequence: the call speaks of
`s[1..] + [x]`, while `Fee(s + [x])` unfolds to `Fee((s + [x])[1..])`. The verifier does not try
their equality by itself. Asserting it makes the verifier compare the two element by element, and
then the call's fact applies. Each step is needed: the call gives the fact about the tail, the
assert connects it. Placeholders: `s: seq<Job>`, `x: Job`.

| Experiment | Verifier |
|---|---|
| probe `assert Fee(s + [x]) == s[0].rate * s[0].pages + Fee((s + [x])[1..]);` | ✓ known |
| off R6 `R6_append(s[1..], x);` | ✗ postcondition `ensures Fee(s + [x]) == Fee(s) + x.rate * x.pages` |
| probe `assert Fee(s + [x]) == s[0].rate * s[0].pages + Fee(s[1..] + [x]);` | ✗ unknown |
| off R6 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Fee(s + [x]) == Fee(s) + x.rate * x.pages` |

## Traps

- **`var rem := q;` is inferred `int` here.** After the loop only `rem <= 0` is known, and the
  `Pos` ensures fails ("a postcondition could not be proved on this return path"). Write
  `var rem: nat := q;` (R1).
- **The exact-fill case goes in the whole-lot branch.** With the test `h.qty < rem`, selling 5 out
  of `[Lot(10, 5)]` takes the split branch and leaves `Lot(10, 0)`: "this invariant could not be
  proved to be maintained by the loop" on `Live(lots2)`. Write `h.qty <= rem`.
- **What goes back is what is left.** The split puts back `h.qty - rem` units, not `rem`: selling
  2 out of `[Lot(10, 5)]` leaves `Lot(10, 3)`. With `Lot(h.px, rem)` the units invariant is not
  maintained.
- **`nat` subtraction costs a proof.** `var keep: nat := h.qty - rem;` before the `if` gives
  "value does not satisfy the subset constraints of 'nat'" (the whole-lot branch has
  `h.qty <= rem`). Compute `h.qty - rem` inside the split branch.
- **`Cost` is ghost.** `realized2 := cash2 + Cost(lots2);` is rejected before verification ("a call
  to a ghost function is allowed only in specification contexts"). Accumulate `realized2` in the
  loop; `Cost` belongs in the invariants. (A compiled copy of `Cost` outside the spec, plus a
  lemma that it equals `Cost`, also passes, but it skips the ledger invariant this problem is
  about.)
- **Without the `Live` invariant the loop may not terminate.** You get two errors: the `Live`
  ensures, and "cannot prove termination" on the `while` (R3).
- **One missing invariant, four errors.** Without `FifoTail(lots, lots2)` as an invariant, the
  verifier reports the `FifoTail` ensures four times, once per clause of `FifoTail`'s body.
- **`{:induction false}` on both lemmas.** Dafny does not try an induction there by itself, so
  an empty body fails. The recursive call is your induction hypothesis (R5).
- **The call alone does not prove `BuyKeepsLedger`.** The `Pos` ensures and the identity still fail
  until you assert that `(lots + [Lot(px, qty)])[1..]` and `lots[1..] + [Lot(px, qty)]` are equal
  (R6).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a counter that is 0 after `while c > 0` | `var c: nat := …;` (an `int` needs `invariant 0 <= c`) | R1 |
| unfold a head-first sum one element | nothing: `F(s)` unfolds to `s[0]…` + `F(s[1..])`, also on `[x] + t` | R2 |
| `s[0]` in the body | a positive total, `F(s) > 0` (it is 0 on `[]`) | R2 |
| drop the front element / replace it | `s[1..]` / `[x] + s[1..]` | R2 |
| a loop whose counter drops by a variable amount | every amount positive (here `Live(lots2)`) | R3 |
| value moved between two places | `invariant moved + F(left) == F(start)` | R4 |
| whole items while they fit, else stop | `while left > 0 && \|r\| > 0 && r[0].pages <= left` | W1 |
| exactly `q`, splitting the last item | `if h.qty <= rem { …whole… } else { …split…; rem := 0; }` | W1 |
| induction with an extra argument | `if \|s\| > 0 { L(s[1..], <the value that makes it true for s[1..]>); }` | R5 |
| that argument pinned by a `requires` | pass the value that satisfies the `requires` for `s[1..]`; the same value gives "a precondition for this call could not be proved" | W2 |
| a head-first sum of `s + [x]` | the call on `s[1..]`, then `assert (s + [x])[1..] == s[1..] + [x];` | R6 |
| products of sums | usually nothing: the verifier multiplies out `(a + b) * m` here | W2 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

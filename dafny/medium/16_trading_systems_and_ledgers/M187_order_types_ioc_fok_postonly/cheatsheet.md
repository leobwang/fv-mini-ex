# M187 · Market, IOC, FOK and post-only: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` and `while` loops with
invariants, datatypes and field access `o.px`, sequences and slices `s[..k]`, lemmas and lemma
calls. **New here:** a snoc lemma (snoc: add one element at the back, `s + [x]`) for a
head-first recursive function, calling it on a loop prefix, a `for` loop whose invariants are
such functions on the prefix `s[..i]` (and, for contrast, on the suffix `s[i..]`), `match`
with per-case ensures and a default set before the match, `nat` subtraction, and an all-pairs
order that turns a fact about the front element into a fact about every element.

**The book model** (the conventions of this topic). Prices are integer ticks (`int`), quantities
integer lots (`nat`); there are no floats. A side of the book is a `seq<Order>` kept in priority
order. On the ask (sell) side a lower price comes first, and at equal price the earlier
timestamp `ts`; so `asks[0]` is the **best ask**. A buy order with limit price `limit` may trade
against every ask priced at or below `limit` (it **crosses** them, and **takes liquidity**). What
it does not fill either **rests** (joins the bid (buy) side and waits) or is cancelled, and that is what
the order type (**time in force**, TIF) decides:

| TIF | filled | rests |
|---|---|---|
| GTC (good-till-cancel) | `Min(qty, Avail)` | `qty - filled` |
| IOC (immediate-or-cancel) | `Min(qty, Avail)` | 0 |
| FOK (fill-or-kill) | `qty` if `Avail >= qty`, else 0 | 0 |
| Market | `Min(qty, SumQ)` (no price limit) | 0 |
| PostOnly | 0; **rejected** if it would cross | `qty` if not rejected |

`Avail` is the number of lots at or below `limit`, `SumQ` the lots on the whole side. The guide
works on a box-office queue (`Ticket`, `Seats`, `VipSeats`, `ByRow`) and a till (`Pay`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M187` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; in a lemma, the induction is missing a step | an `assert`, a lemma call, or an invariant that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body: here R2's assert and the snoc lemma call |
| out-parameter 'rests', which is subject to definite-assignment rules, might be uninitialized at this return point | some path (often one `match` case) never assigns that out-parameter | assign it in every case, or give it a default before the `match` |
| value does not satisfy the subset constraints of 'nat' | a value stored into a `nat` (here `qty - avail`) may be negative | subtract something known to be at most `qty` (W2) |
| a call to a ghost function is allowed only in specification contexts | code (not a spec, invariant or assert) calls `Avail` or `SumQ` | compute the value in the loop; keep the ghost function in the invariants |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Accept`

Statement: `asks` is an ask side in priority order (`AskSorted(asks)`). For a buy order of size
`qty` with limit price `limit` and type `tif`, return `filled`, `rests` and `rejected` as in the
table above. Every outcome is fully determined: `rejected` is false except for a PostOnly that
`Crosses`, a rejected order has `filled == 0` and `rests == 0`, and only GTC and a non-rejected
PostOnly rest anything. `Avail` and `SumQ` are ghost, so the code computes both totals itself.

### Summing a head-first function in a loop

**R1 · a snoc lemma for a head-first function** (snoc: one element added at the back,
`s + [x]`) proves the **goal**
`Seats(s + [x]) == Seats(s) + x.seats`, which unfolding alone does not reach. `Seats` peels off
the *first* element, so `Seats(s + [x])` unfolds to `s[0].seats + Seats((s + [x])[1..])`, while the
new element `x` sits at the *back*. The proof is an induction on `s` with two steps: the
extensionality assert `(s + [x])[1..] == s[1..] + [x]` (the verifier compares the two sequences
element by element), and the recursive call, which gives the lemma for the shorter `s[1..]` (the
induction hypothesis). The guide's lemma has `{:induction false}`, which turns Dafny's automatic
induction off so that the recursive call is a visible step. A lemma without the attribute, like
yours in the exercise, gets that call from Dafny, and only the assert is left (W1). Placeholders:
`s: seq<Ticket>`, `x: Ticket`.

| Experiment | Verifier |
|---|---|
| probe `assert Seats(s + [x]) == s[0].seats + Seats((s + [x])[1..]);` | ✓ known |
| probe `assert Seats(s + [x]) == s[0].seats + Seats(s[1..] + [x]);` | ✗ unknown |
| off R1 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Seats(s + [x]) == Seats(s) + x.seats` |
| off R1 `R1_snoc(s[1..], x);` | ✗ postcondition `ensures Seats(s + [x]) == Seats(s) + x.seats` |

The two probes are the point of R1: the front unfolding is known, but only on the text
`(s + [x])[1..]`; the same sum on `s[1..] + [x]`, the shape the induction hypothesis talks
about, is unknown until the step.

**R2 · calling a lemma on a prefix** changes the **context**: after the call, its ensures hold at
the arguments given. A loop over prefixes needs `Seats(s[..i + 1])` from `Seats(s[..i])`. R1 at
`s[..i]` and `s[i]` speaks about `Seats(s[..i] + [s[i]])`, which is different text; the assert
`s[..i + 1] == s[..i] + [s[i]]` makes the two sequences equal. Both steps are needed.
Placeholders: `s`, `i < |s|`.

| Experiment | Verifier |
|---|---|
| off R2 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ postcondition `ensures Seats(s[..i + 1]) == Seats(s[..i]) + s[i].seats` |
| off R2 `R1_snoc(s[..i], s[i]);` | ✗ postcondition `ensures Seats(s[..i + 1]) == Seats(s[..i]) + s[i].seats` |

**R3 · `for i := 0 to |s|` with a sum invariant, prefix or suffix** changes the **goal list**.
With the prefix shape `invariant t == Seats(s[..i])` (method `R3_total`) the goals are: the
invariant at `i = 0` (`Seats(s[..0])` is `Seats([])`, which is 0), the invariant kept by one pass
of the body (here by R2), and the code after the loop from the invariant at `i = |s|`. That last
fact is about `s[..|s|]`, and the verifier does not see that `s[..|s|]` is `s`: one more
extensionality assert. `for` gives `0 <= i < |s|` in the body by itself, so no bound invariant is
needed. Placeholders: `s`, the total `t`.

The prefix grows at the back, against the head-first recursion, and that is why R1 and R2 are
needed. The suffix shape `invariant t + Seats(s[i..]) == Seats(s)` (method `R3_rest`: what is
added so far plus what is left is the whole) goes with the recursion: `Seats(s[i..])` unfolds
at its front, `s[i]`, which is exactly the element the body adds. So `R3_rest` needs no lemma,
no assert in the body and no assert after the loop (at `i = |s|` the suffix is empty). A loop
from the back (`for i := |s| downto 0` with `t == Seats(s[i..])`) is the same idea. The
contrast is the point of R3: it shows why the prefix shape needs R1 and R2. The exercise
practises the prefix shape (see Traps for the suffix shortcut).

| Experiment | Verifier |
|---|---|
| off R3 `invariant t == Seats(s[..i])` | ✗ postcondition `ensures t == Seats(s)` |
| probe `assert Seats(s[..i + 1]) == Seats(s[..i]) + s[i].seats;` | ✗ unknown |
| probe `assert t == Seats(s[..\|s\|]);` | ✓ known |
| probe `assert t == Seats(s);` | ✗ unknown |
| off R3 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures t == Seats(s)` |
| off R3 `invariant t + Seats(s[i..]) == Seats(s)` | ✗ postcondition `ensures t == Seats(s)` |
| probe `assert Seats(s[i..]) == s[i].seats + Seats(s[i + 1..]);` | ✓ known |

The two probes on one step of the loop are the contrast: the prefix fact for `i + 1` is
unknown until R2, the suffix unfolding is known with no step. In the exercise the guide's
`Seats(s[..i])` becomes `Avail(asks[..i], limit)` and `SumQ(asks[..i])`, and the step-5 assert
is `assert asks[..|asks|] == asks;`.

### Deciding by order type

**R4 · `match p` with a default set before it** changes the **context** of each case: inside
`case Card =>` the verifier knows `p == Card`. An ensures `p == Card ==> (…)` is proved from that
case's assignments, and in the other cases it holds because its left side is false. A value
assigned before the `match` (here `ok := true`) is the default every case starts from; a case
that needs another value overrides it. In the exercise that is `rejected := false`, overridden
only in the PostOnly case. Placeholders: `p: Pay`, `price: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert p == Card;` | ✓ known |
| off R4 `ok := price <= 20;` | ✗ postcondition `ensures p == Voucher ==> (fee == 0 && ok == (price <= 20))` |

### The best ask

**R5 · an all-pairs order and the front element** changes the **context**: with `ByRow(s)`, a fact
about `s[0]` extends to every `s[k]`, one pair `(s[0], s[k])` at a time. So "the nearest request
is past row `r`" gives "no request is for row `r` or nearer", the negation of an `exists`, with
no step: to refute the `exists` the verifier names a witness `k`, and `ByRow` at the pair `(0, k)`
rules it out. In the exercise the PostOnly case tests `asks[0]` only: `AskSorted` gives
`asks[0].px <= asks[k].px` for every `k` (from `AskBefore`, price lower, or equal with an earlier
`ts`), so that test equals `Crosses`, with no step. The guide's `s[0].row > r` becomes
`asks[0].px > limit` (no ask crosses); its negation, `asks[0].px <= limit`, is the reject test,
equality included. Placeholders: `s: seq<Ticket>`, a row `r`.

| Experiment | Verifier |
|---|---|
| off R5 `requires ByRow(s)` | ✗ postcondition `ensures !SomeNear(s, r)` |
| probe `assert forall k :: 0 <= k < \|s\| ==> s[k].row >= s[0].row;` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3:** two running totals in one loop, every seat and the VIP seats only (a
filtered sum, like `Avail`). One snoc lemma carries both facts. It has no `{:induction false}`,
so Dafny's automatic induction supplies the recursive call, and only the extensionality step is
left. In the loop body the lemma call and the prefix assert are both needed, in either order.

| Experiment | Verifier |
|---|---|
| off W1 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Seats(s + [x]) == Seats(s) + x.seats` · ✗ postcondition `ensures VipSeats(s + [x]) == VipSeats(s) + (if x.vip then x.seats else 0)` |
| off W1 `invariant vip == VipSeats(s[..i])` | ✗ postcondition `ensures all == Seats(s) && vip == VipSeats(s)` |
| off W1 `W1_snoc(s[..i], s[i]);` | ✗ invariant maintained `invariant all == Seats(s[..i])` · ✗ invariant maintained `invariant vip == VipSeats(s[..i])` |
| off W1 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant all == Seats(s[..i])` · ✗ invariant maintained `invariant vip == VipSeats(s[..i])` |

**W2 · R4 with `nat` outputs:** a till. Cash pays what the wallet allows and owes the rest, Card
pays everything, a Voucher is refused when the price is over the wallet. `refused` is false by
default and only the Voucher case sets it. `price - paid` is a `nat` because `paid <= price` is
known from the `if` that chose `paid`; `price - wallet` is not, since the wallet may hold more
than the price.

| Experiment | Verifier |
|---|---|
| probe `owed := price - wallet;` | ✗ unknown |
| off W2 `refused := price > wallet;` | ✗ postcondition `ensures p == Voucher ==> (refused <==> price > wallet)` |

The exercise combines them: W1's loop with `Avail` for `VipSeats` and `SumQ` for `Seats`, then
W2's match with five cases, and R5 for the PostOnly test.

## Traps

- **`Avail` and `SumQ` are ghost.** `filled := Min(qty, Avail(asks, limit));` is rejected before
  verification: "a call to a ghost function is allowed only in specification contexts". Compute
  `avail` and `total` in the loop.
- **A compiled copy skips the loop.** A non-ghost function with `Avail`'s body and
  `ensures AvailC(s, limit) == Avail(s, limit)` (the same for `SumQ`) verifies with no lemma,
  because both definitions peel off the front together, and the checker accepts it: it is a
  correct solution. It just practises nothing of this problem: write the loop.
- **Every case assigns every out-parameter.** A case without `rests := …` gives the postcondition
  error on that case's ensures and "out-parameter 'rests', which is subject to
  definite-assignment rules, might be uninitialized at this return point". Forgetting
  `rejected := false` before the `match` gives the same message for `rejected`.
- **`qty - avail` is not a `nat`.** `rests := qty - avail;` or `var left: nat := qty - avail;`
  gives "value does not satisfy the subset constraints of 'nat'" (qty 2 against 5 available lots
  is -3). GTC rests `qty - filled`, and `filled <= qty` is known from `Min`.
- **FOK is all or nothing.** `Min(qty, avail)` is IOC's fill; for FOK at qty 5 with 3 lots
  available it fills 3, and the FOK ensures fails. FOK fills `qty` or 0.
- **Market ignores `limit`.** It fills against the whole side, `SumQ`, so it needs the second
  total; `Min(qty, avail)` fails the Market ensures.
- **PostOnly rejects at or below `limit`.** An ask priced exactly at `limit` would trade, so
  `asks[0].px < limit` fails the PostOnly ensures.
- **A misspelled constructor in a pattern matches everything.** `case Gtc =>` is not a name
  error: `Gtc` is a new variable that matches every `tif`. As the first case it gives "Warning:
  this branch is redundant" on each of the 4 later cases (warnings fail the checker) and 5
  postcondition errors, on the IOC, FOK and PostOnly ensures. The Market ensures fails too but
  is not listed: Dafny reports at most 5 errors per method. Misspelled in the LAST case (`case PostOnl =>`) it gives nothing at
  all: it catches the one value left, so check the spelling yourself.
- **Prefix invariants need the lemma in the body, not after the loop.** The invariants fail as
  "not maintained" without it; the post-loop assert `asks[..|asks|] == asks` is a separate step
  whose absence fails four ensures (GTC, IOC, FOK and Market).
- **Suffix invariants skip the lemma.** With R3_rest's shape,
  `avail + Avail(asks[i..], limit) == Avail(asks, limit)` and the same for `total` and `SumQ`,
  the loop needs no lemma and no assert, and the checker accepts it: it is a correct solution.
  It just skips the snoc lemma this problem is built around (steps 3-5): write the prefix shape.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| snoc lemma for a head-first sum | `lemma L(s, x) ensures F(s + [x]) == F(s) + share(x) { if \|s\| > 0 { assert (s + [x])[1..] == s[1..] + [x]; } }` | R1, W1 |
| one more element of a prefix | `assert s[..i + 1] == s[..i] + [s[i]]; L(s[..i], s[i]);` | R2 |
| a running total over the whole side | `for i := 0 to \|s\| invariant t == F(s[..i]) { … }` | R3 |
| from `s[..\|s\|]` to `s` after the loop | `assert s[..\|s\|] == s;` | R3 |
| a filtered running total | `if s[i].px <= limit { avail := avail + s[i].qty; }` | W1 |
| a decision per datatype case | `match tif case GTC => … case IOC => …` (every case, no `case _`) | R4 |
| a flag false except in one case | `rejected := false;` before the `match` | R4, W2 |
| the smaller of two `nat`s | `Min(a, b)` (in the spec and compiled, so code may call it) | |
| a remainder that stays a `nat` | `qty - filled` with `filled <= qty` known | W2 |
| "nothing at or below `limit`" on a sorted side | test `asks[0]` only; the all-pairs order does the rest | R5 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

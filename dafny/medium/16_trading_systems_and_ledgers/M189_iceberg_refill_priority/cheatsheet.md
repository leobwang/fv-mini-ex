# M189 · Iceberg refill loses priority: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `if`, datatypes and field access
`c.items`, sequences, slices `s[..k]` and concatenation `s + t`. **New here:** an induction lemma
under `{:induction false}`, unfolding a last-element sum on a concatenation (extensionality),
splitting a sequence at its front so a lemma applies, lemma calls in a method, datatype update,
and appending at the back (no step).

**The book model** (the conventions of this topic). Prices are integer ticks and quantities integer
lots; there are no floats. A **price level** is the queue of resting orders at one price, front
first. Orders at one price trade in **time priority**: the order that arrived first (smallest
timestamp `ts`) is at the front and trades first. An **iceberg order** (also: reserve order) shows
only a slice of its size, the **display** (`shown`), and keeps the rest **hidden**. When an incoming
order uses up the display, the exchange shows a new slice of at most `peak` lots taken from the
hidden part. On most exchanges that new slice counts as a new order for priority: it gets a new
timestamp and joins the back of the queue. The market-data feed shows `Depth` (displays only); what
can really trade is `Total` (displays plus hidden).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M189` checks that. To try a checkpoint of the
exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`. For a sum (`Depth`, `Total`, `Items`) it usually means one unfolding or one lemma fact is missing | the split (R3), the lemma call (R4), or the extensionality step (R2) |
| Related location: this proposition could not be proved (inside `TimeOrder`) | the failing `ensures` is `TimeOrder(r)`; the related location is the pairwise `forall` in its body: some pair of `r` is out of `ts` order | look at the order you moved: its `ts` must be later than every other (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| value does not satisfy the subset constraints of 'nat' | a `nat` field or variable gets a value that may be negative, here a subtraction such as `h.hidden - h.peak` | subtract only what is known to be there: `Min(peak, hidden)` |
| Verification out of resource | the verifier gave up within its limit. With recursive sums it often means it unfolded them over and over looking for a fact you did not give | the missing step (e.g. in the Traps lemma *A missing split can look like a timeout*: the R3 split); do not raise a limit |
| Verification of 'FillHead' timed out after 30 seconds | the verifier gave up on Dafny's 30 s time limit, with no postcondition named (on another machine the same variant may report "Verification out of resource" instead). In the exercise this usually means `r` is not the `r` of a per-case ensures: a field of the order you built differs; measured: the refilled order's `id` (`h.id + 1`), which no other ensures checks | compare each field of the refilled order with the third per-case ensures; do not raise the limit |

---

**The guide's objects.** The guide does not use icebergs; it works on a queue at a deli counter,
front first. `Cust(id, items, ticket)` is a customer: `id` a name, `items` (a `nat`) the number of
items still to serve, `ticket` (a `nat`) the number on the ticket they took. `Items(s)` is the
number of items the whole queue `s: seq<Cust>` still wants; like the exercise's sums it peels off
the **last** customer (`Items(s)` is defined from `Items(s[..|s| - 1])`). `InTicketOrder(s)`:
ticket numbers increase strictly from front to back (the guide's counterpart of `TimeOrder`).

## Part 1 · `SumsCons`

Statement: `Depth` and `Total` peel off the **last** order, so the verifier can unfold them only at
the back. `SumsCons(x, s)` gives them at the **front**: `Depth([x] + s) == x.shown + Depth(s)` and
`Total([x] + s) == x.shown + x.hidden + Total(s)`. This is what FillHead needs, because a fill
takes the front order. The lemma carries `{:induction false}`: Dafny's automatic induction would
make the recursive call by itself, and here you write it (R1).

### The induction

**R1 · `{:induction false}` plus a recursive call** changes the **context**. With the attribute the
verifier does no induction of its own: the lemma at a smaller argument is known only after you call
it, so the call *is* the induction hypothesis. Induct the way the function is defined: a
last-element sum calls itself on `s[..|s| - 1]`, so the call is at `s[..|s| - 1]`. The function
itself unfolds one level on `s` with no step: `s[..|s| - 1]` is the very term in its definition.
Placeholders: `s: seq<Cust>`, every `items <= 5`.

| Experiment | Verifier |
|---|---|
| probe `assert Items(s) == Items(s[..\|s\| - 1]) + s[\|s\| - 1].items;` | ✓ known |
| off R1 `R1_bound(s[..\|s\| - 1]);` | ✗ postcondition `ensures Items(s) <= 5 * \|s\|` |

**R2 · extensionality on a concatenation** changes the **context**. Unfolding `Items(s + t)` one
element gives `Items((s + t)[..|s + t| - 1])`, but the induction hypothesis talks about
`Items(s + t[..|t| - 1])`. Those are the same sequence, and different terms to the verifier until
`assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];` compares them element by element. The
guide's append lemma also needs the step in its base case: `Items(s + t)` with `t` empty and
`Items(s)` are different terms until `assert s + t == s;`. Placeholders: `s t: seq<Cust>`.

| Experiment | Verifier |
|---|---|
| probe `assert Items(s + t) == Items(s + t[..\|t\| - 1]) + t[\|t\| - 1].items;` | ✗ unknown |
| off R2 `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | ✗ postcondition `ensures Items(s + t) == Items(s) + Items(t)` |
| off R2 `assert s + t == s;` | ✗ postcondition `ensures Items(s + t) == Items(s) + Items(t)` |

In the exercise, `[x]` plays `s` and `s` plays `t`: the step becomes
`([x] + s)[..|s|] == [x] + s[..|s| - 1]` (the length `|[x] + s| - 1` is `|s|`). The base case of
SumsCons needs **no** step: `[x] + s` with `s` empty has one order, and both sums of it unfold by
themselves. Dropping the recursive call, or the extensionality assert, gives two errors in the
exercise, one per ensures (Depth, then Total).

## Part 2 · `FillHead`

Statement: `lvl` is a nonempty level, every order well formed (`0 < shown <= peak`), every `ts`
earlier than `clock`, and the queue in `ts` order. An incoming order of `q` lots trades with the
front order `h` (`0 < q <= h.shown`; it cannot trade more than is displayed). Return the new level
`r`. The three per-case ensures pin `r` down exactly: the front stays with `shown - q`; or it leaves
(used up, nothing hidden); or it is refilled with `Min(peak, hidden)` from the hidden part, gets
`ts := clock` and goes to the back. The first four ensures are what must hold whatever the case:
`Total` drops by exactly `q` (no lot is created or lost), `Depth` grows by at most `peak - q`
(`q` lots leave the display, at most one `peak` of new lots joins it), every order stays well
formed with `ts <= clock`, and the level stays in time priority.

### Taking the front order off

**R3 · `assert s == [s[0]] + s[1..];`** changes the **context**. A lemma about `[c] + t` (the
guide's append at `[s[0]]` and `s[1..]`, the exercise's SumsCons) says nothing about `Items(s)`
until `s` is known to *be* that concatenation. The assert proves it by extensionality; afterwards
the two are one term. Placeholders: `s: seq<Cust>`, nonempty; the front customer leaves.

| Experiment | Verifier |
|---|---|
| probe `assert Items([s[0]]) == s[0].items;` | ✓ known |
| probe `assert Items(s) == Items([s[0]] + s[1..]);` | ✗ unknown |
| off R3 `assert s == [s[0]] + s[1..];` | ✗ postcondition `ensures Items(r) == Items(s) - s[0].items` |

**R4 · a lemma call `L(x);`** changes the **context**: `L`'s `ensures` at `x` become known from that
line on, and only at `x`. Before the call the fact is unknown, although `L` is proved. In the
exercise one call `SumsCons(h, lvl[1..])` serves every case, and the first case calls it once more
at the new front. Placeholders: `s: seq<Cust>`.

| Experiment | Verifier |
|---|---|
| probe `assert Items(s + s) == Items(s) + Items(s);` | ✗ unknown |
| off R4 `R2_append(s, s);` | ✗ postcondition `ensures n == 2 * Items(s)` |

### Building the new level

**R5 · `c.(items := v)` (datatype update)** changes the **context**: the result's `items` is `v` and
every other field equals `c`'s. No step is needed. In the exercise the first case's new front is
`h.(shown := h.shown - q)`, which is literally the front in the first per-case ensures.
Placeholders: `c: Cust`, `d <= c.items`.

| Experiment | Verifier |
|---|---|
| probe `assert c2.ticket == c.ticket && c2.id == c.id;` | ✓ known |
| probe `assert c2 == Cust(c.id, c.items - d, c.ticket);` | ✓ known |

**R6 · `s + [c]` (append at the back)** needs **no step**. Its prefix `s` and its last element `c`
are known by themselves, so a last-element sum unfolds on it directly. Only the *front* needs
R2/R3. In the exercise the refilled order goes to the back, so that case needs no sum step at all
beyond the split and call before the case split. Placeholders: `s: seq<Cust>`, `c: Cust`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + [c])[..\|s\|] == s;` | ✓ known |

### Worked combinations

**W1 · R3 + R4 + R5:** serve `d` items to the front customer, who keeps the place. The new queue
is `[c] + s[1..]` with `c` the updated front. Split `s` at its front, then one append call for `s`
and one for the new queue, both around the same rest `s[1..]`.

| Experiment | Verifier |
|---|---|
| off W1 `assert s == [s[0]] + s[1..];` | ✗ postcondition `ensures Items(r) == Items(s) - d` |
| off W1 `R2_append([s[0]], s[1..]);` | ✗ postcondition `ensures Items(r) == Items(s) - d` |
| off W1 `R2_append([c], s[1..]);` | ✗ postcondition `ensures Items(r) == Items(s) - d` |

**W2 · R3 + R4 + R6:** the front customer is not done, takes a **new** ticket and joins the back.
The front needs the split and the call; the back needs nothing (R6). The queue stays in ticket
order with no step either, because the new ticket is larger than every old one: every pair of the
new queue is a pair of `s`, or ends at the rejoined customer. Rejoining with the **old** ticket
breaks the order, which is why a refilled iceberg gets `ts := clock`.

| Experiment | Verifier |
|---|---|
| off W2 `requires forall k :: 0 <= k < \|s\| ==> s[k].ticket < now` | ✗ postcondition `ensures InTicketOrder(r)` |
| probe `assert InTicketOrder(s[1..] + [s[0]]);` | ✗ unknown |
| off W2 `assert s == [s[0]] + s[1..];` | ✗ postcondition `ensures Items(r) == Items(s)` |
| off W2 `R2_append([s[0]], s[1..]);` | ✗ postcondition `ensures Items(r) == Items(s)` |

The exercise is W1 (the first case) and W2 (the third case) on icebergs, with SumsCons in place of
the guide's append, and two sums (`Depth` and `Total`) instead of one. In the exercise, a missing
split or call gives **two** errors, on the Total ensures and on the Depth ensures.

## Traps

- **A refill loses priority.** Putting the refilled order back at the front (`[refilled] +
  lvl[1..]`), or at the back with its old `ts`, fails: the third per-case ensures says it goes to
  the back with `ts == clock`, and with the old `ts` `TimeOrder(r)` fails too (two orders at `ts`
  1 and 2: the refilled `ts` 1 would sit behind `ts` 2).
- **Refill at most what is hidden.** `shown := h.peak, hidden := h.hidden - h.peak` is rejected
  before any ensures is checked: "value does not satisfy the subset constraints of 'nat'" (hidden
  3, peak 10 would leave hidden at -7). `Min(peak, hidden)` is a frozen function you may call in
  code.
- **A wrong field can look like a timeout.** A refilled order with another `id`
  (`Iceberg(h.id + 1, m, …)`, the rest as it should be) gives no postcondition error: after about
  30 s, "Verification of 'FillHead' timed out after 30 seconds" (or "Verification out of
  resource" on another machine). Other wrong fields fail at once with a postcondition error:
  `peak` on the third per-case ensures, `shown` or `hidden` on the Total ensures,
  `ts := clock + 1` on the `r[k].ts <= clock` ensures. On a timeout, check every field of the
  order you built against the third per-case ensures.
- **`{:induction false}` is on purpose.** Without it Dafny would add the recursive call of
  SumsCons by itself. With it, the call is yours (R1).
- **The front needs steps, the back does not.** `Depth` and `Total` unfold at the back with no help
  (R6). Taking an order off the front needs the split (R3) and SumsCons (R4).
- **A missing split can look like a timeout.** A lemma such as
  `ensures Items(s) == Items([s[0]]) + Items(s[1..])` (`requires |s| > 0`; not in the guide, write
  it yourself next to R2) with the append call `R2_append([s[0]], s[1..]);` but without the R3
  split reports "Verification out of resource", not a postcondition error: the verifier keeps
  unfolding `Items`. The fix is the split, not a higher limit.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a last-element sum | `if \|s\| > 0 { L(x, s[..\|s\| - 1]); … }` under `{:induction false}` | R1 |
| unfold a sum of `a + b` at the back | `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | R2 |
| `s + []` is `s` | `assert s + t == s;` (t empty) | R2 |
| take the front off | `assert s == [s[0]] + s[1..];` | R3 |
| use a lemma's fact | call it at the arguments you need, before the goal | R4 |
| change one field | `h.(shown := h.shown - q)` | R5 |
| append at the back | `s + [v]`: sums unfold on it with no step | R6 |
| front stays, partly served | split, call at the old front, call at the new front | W1 |
| front to the back with a new ts | split, call at the old front; time order is automatic with the newest ts | W2 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

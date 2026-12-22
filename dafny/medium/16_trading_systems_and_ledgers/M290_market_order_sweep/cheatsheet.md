# M290 · Market order sweep: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, datatypes
and field access `r.len`, sequences and slices `s[i..]`. **New here:** choosing which end of a
sequence a recursive sum peels, so that a loop needs no lemma; two balance invariants in one loop;
the type of a local (`var left: nat`); an early `return` for the special last case; the datatype
update `r.(len := e)`.

**The book model** (the conventions of this topic). Prices are integer ticks (`int`), quantities
integer lots (`nat`). The ask (sell) side is a `seq<Order>` in price-time priority: a lower price
first, at equal price the earlier timestamp `ts`. A market buy has no price limit, so it eats this
sequence from the front, and each trade (a **fill**) happens at the resting order's price. An order
that gives up only some of its lots is **partially filled**: it keeps its place in the queue with a
smaller `qty`. The guide works on rolls of ribbon in a shop: `Roll(no, len)`, `Metres(s)` (the
ribbon on all rolls of `s`, peeled from the first roll) and `Total(c)` (the sum of a list of
lengths, peeled from the last).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M290` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and the part of the predicate that fails) | what the verifier knows at that return does not imply that `ensures`. Reported at the method's `{` when the path runs to the end, at the `return;` when it leaves there | an invariant that supplies the missing fact, or the right value for the out-parameter |
| this invariant could not be proved to be maintained by the loop | the invariants and the guard at the start of the body, then the body, do not give the invariant again | a stronger invariant, or a balance written on the other end of the sequence (R1) |
| index out of range / lower bound out of range | `s[k]`, or the slice `s[i..]`, where the index is not known to be in bounds | the bound invariant, placed first (R3) |
| value does not satisfy the subset constraints of 'nat' | a value stored into a `nat` may be negative | subtract only what is known to fit: test it with an `if` first (R4, R6) |
| out-parameter 'rest', which is subject to definite-assignment rules, might be uninitialized at this return point | some path ends without assigning `rest` | assign it after the loop as well as before the early `return` |
| a call to a ghost function is allowed only in specification contexts | a value from `SumQ` or `SumF` is stored in a compiled variable: `left := n - SumF(fills);` | count in a variable; keep the ghost function in the invariants |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context · return statement is not allowed in this context (because it is guarded by a specification-only expression) | a `while` guard or an `if` condition uses `SumQ` or `SumF`. The errors point to the statements inside, not to the condition | test `left` in the condition instead |
| ghost variables such as z are allowed only in specification contexts | `z` was made ghost by its initial value (`var z := SumF(fills);`) and compiled code uses it | as above |

---

## Part 1 · `SweepMarket`

Statement: `asks` is an ask side in priority order with no empty orders. Buy `n` lots from its front.
`fills` lists the trades: `fills[k]` has the id and price of `asks[k]`, and every fill but the last
takes the whole order. `rest` is what stays: the asks after the filled ones, with a partially filled
order kept at the front. The total bought is `Min(n, SumQ(asks))`, bought plus left is what there
was, and no fill is priced above an order in `rest`.

### Sums that need no lemma

**R1 · a head-first sum on what is left** as an invariant, `t + Metres(s[i..]) == Metres(s)`,
changes the **goal list**: it is proved at `i = 0` (`s[0..]` is `s`), kept by one pass, and usable
after the loop. One pass takes roll `i` off the *front* of `s[i..]`, and the front is the end
`Metres` peels, so the verifier unfolds it with no step. The prefix sum `Metres(s[..i])` grows at
the *back*, against the recursion: there the same fact is unknown and would need a lemma.
Placeholders: `s: seq<Roll>`, the total `t`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant t + Metres(s[i..]) == Metres(s)` | ✗ postcondition `ensures t == Metres(s)` |
| probe `assert Metres(s[i..]) == s[i].len + Metres(s[i + 1..]);` | ✓ known |
| probe `assert Metres(s[..i + 1]) == Metres(s[..i]) + s[i].len;` | ✗ unknown |

**R2 · `c := c + [x]` with a last-first sum** changes the **context**: `Total(c + [x])` is
`Total(c) + x` with no step, because the new element sits at the end `Total` peels. So a list that
grows at the back keeps an invariant about its `Total`. A head-first sum over an append is not
known (lemma `R2_front`). Placeholders: `c: seq<nat>`, the appended value 2.

| Experiment | Verifier |
|---|---|
| off R2 `invariant Total(c) == 2 * i` | ✗ postcondition `ensures Total(c) == 2 * n` |
| probe `assert Total(c + [2]) == Total(c) + 2;` | ✓ known |
| probe `assert Metres(s + [r]) == Metres(s) + r.len;` | ✗ unknown |

In the exercise `SumQ` is head-first and the book shrinks at the front; `SumF` is last-first and
`fills` grows at the back. Each sum fits its sequence.

### The loop

**R3 · a list built next to a `while` loop** needs three invariants, in this order: the bound of `i`
(never inferred from the guard), the length of the list, and what every entry written so far is.
Each changes the **context** of the ones below it: `s[k]` is in range because of the first, `c[k]`
because of the second. Placeholders: `s: seq<Roll>`, the list `c` of labels.

| Experiment | Verifier |
|---|---|
| off R3 `invariant i <= \|s\|` | ✗ postcondition `ensures \|c\| == \|s\|` · ✗ index `invariant forall k :: 0 <= k < i ==> c[k] == s[k].no` |
| off R3 `invariant \|c\| == i` | ✗ postcondition `ensures \|c\| == \|s\|` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> c[k] == s[k].no` · ✗ index `invariant forall k :: 0 <= k < i ==> c[k] == s[k].no` |
| off R3 `invariant forall k :: 0 <= k < i ==> c[k] == s[k].no` | ✗ postcondition `ensures forall k :: 0 <= k < \|s\| ==> c[k] == s[k].no` |

In the exercise an entry is a whole `Fill`, so the third invariant says `fills[k] == Fill(…)`, with
all three fields of a complete fill of `asks[k]`.

**R4 · the type of a local** changes the **context** at the loop head. `var left: nat := n` is known
to be `>= 0` there, with no invariant, and in return every assignment to `left` must prove it
(here the `if` does). With `var left := n` Dafny infers the type from every use of `left`, and
subtracting a field (`left - s[i].len`) makes it an `int`, although `n` is a `nat`. Then
`left >= 0` is forgotten by the loop, unless an invariant says it (method `R4_int`). Placeholders:
`s: seq<Roll>`, `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert left >= 0;` | ✓ known |
| off R4 `invariant left >= 0` | ✗ postcondition `ensures left >= 0` |

**R5 · `return;` inside a loop** changes the **goal list**: every `ensures` becomes a goal at that
point, proved from the invariants, the guard and the `if` condition, and the invariants are not
checked on that pass. So a last step that would break an invariant can be taken there. After the
`if`, its condition is known to be false. Placeholders: `s: seq<Roll>`, a length `k`.

| Experiment | Verifier |
|---|---|
| off R5 `return;` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> s[j].len <= k` |
| probe `assert s[i].len <= k;` | ✓ known |

### The partial fill and the total

**R6 · `r.(len := e)`** (datatype update) changes the **context**: field `len` is `e` and every
other field is `r`'s. When the field is a `nat` it also adds a **goal**, `e >= 0`. The probe
subtracts the wrong way round, so its value may be negative. Placeholders: `r: Roll`,
`k <= r.len`.

| Experiment | Verifier |
|---|---|
| off R6 `q := r.(len := r.len - k);` | ✗ postcondition `ensures q.len + k == r.len && q.no == r.no` |
| probe `q := r.(len := k - r.len);` | ✗ unknown |

**R7 · two balances and "one side ran out"** change the **goal** `used == the smaller of the two`
into plain arithmetic. Of `n` metres wanted, `used + left == n`; of `q` metres in stock,
`used + kept == q`; and `left` or `kept` is 0. The verifier needs all three. In the exercise `used`
is `SumF(fills)`, `q` is `SumQ(asks)`, and the third fact comes from the negated guard after the
loop, and from `left` being bought completely at the early `return`. Placeholders: five `nat`s.

| Experiment | Verifier |
|---|---|
| off R7 `requires used + left == n` | ✗ postcondition `ensures used == (if n <= q then n else q)` |
| off R7 `requires used + kept == q` | ✗ postcondition `ensures used == (if n <= q then n else q)` |
| off R7 `requires left == 0 \|\| kept == 0` | ✗ postcondition `ensures used == (if n <= q then n else q)` |

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** use up whole rolls from the front while the next one still fits into the
`n` metres wanted. Two balances run through the loop, one per quantity: the metres wanted
(`Total(c) + left == n`) and the metres on the rolls (`Total(c) + Metres(s[i..]) == Metres(s)`).
Losing one loses exactly the ensures that speak about that quantity.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Total(c) + left == n` | ✗ postcondition `ensures Total(c) <= n` · ✗ postcondition `ensures \|kept\| > 0 ==> Total(c) + kept[0].len > n` |
| off W1 `invariant Total(c) + Metres(s[i..]) == Metres(s)` | ✗ postcondition `ensures Total(c) + Metres(kept) == Metres(s)` |

**W2 · R1 + R6, no loop:** cut `k` metres off the first roll. The shortened roll goes back to the
front, where the head-first `Metres` sees it at once, so the balance needs no step. The probe asks
for the balance before the roll is put back.

| Experiment | Verifier |
|---|---|
| probe `assert k + Metres(kept) == Metres(s);` | ✗ unknown |
| off W2 `kept := [s[0].(len := s[0].len - k)] + kept;` | ✗ postcondition `ensures \|kept\| == \|s\| && kept[0].no == s[0].no` |

The exercise combines them: W1's loop, which stops when `left` is 0 instead of when the next one does
not fit, and W2's cut inside the loop, followed by R5's `return`.

## Traps

- **`var left := n;` is an `int` here** (R4). Both balances still hold, but after the loop `left`
  could be negative for all the verifier knows, and the `Min` ensures fails. Write
  `var left: nat := n;`, or add `invariant left >= 0`.
- **`SumQ` and `SumF` are ghost.** The running program cannot depend on them, and Dafny says so
  before it verifies anything. The message depends on the place. In an assignment
  (`left := n - SumF(fills);`): "a call to a ghost function is allowed only in specification
  contexts". In a guard (`while i < |asks| && SumF(fills) < n`): the guard itself gets no error, but
  every assignment and `return` in the body does ("the statement is in a ghost context").
  `var z := SumF(fills);` is accepted, because `z` silently becomes a ghost variable; the error comes
  where the code uses `z`. The code needs only `left`.
- **The book's balance is about what is left, not what is gone.**
  `SumF(fills) == SumQ(asks[..i])` is true, but it is "not maintained" without a lemma: `asks[..i]`
  grows at the back and `SumQ` peels the front (R1).
- **`PriorityFills(asks, fills)` is too weak as the invariant.** It says nothing about whether the
  last fill is complete, so after the next append it is not maintained. In the loop every fill so
  far is complete: say so.
- **An order with exactly `left` lots is a complete fill.** Test `>`, not `>=`: with `>=` an order
  of 0 lots stays at the front of `rest`, and `Remaining` fails.
- **`left > 0` belongs in the guard.** Without it a fill of 0 lots is written when `left` is 0, and
  `PriorityFills` asks for `0 < fills[k].qty`.
- **`break` instead of `return` in the partial case** runs into `rest := asks[i..];`, which
  overwrites the reduced order: the postcondition error on `Remaining`.
- **Popping the front of `rest` also works.** A loop with `rest := rest[1..];` and no index
  verifies, with `|fills| <= |asks| && rest == asks[|fills|..]` as its first invariant.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a balance while a sequence is consumed from the front | `invariant t + F(s[i..]) == F(s)`, `F` head-first | R1 |
| the sum of a list that grows at the back | `c := c + [x];`, the sum last-first | R2 |
| a list with one entry per element passed | `invariant i <= \|s\|`, `invariant \|c\| == i`, `invariant forall k :: 0 <= k < i ==> c[k] == …` | R3 |
| a count that stays `>= 0` with no invariant | `var left: nat := n;` | R4 |
| a special last step | `if … { …; return; }` inside the loop | R5 |
| a copy with one field changed | `r.(len := r.len - k)` | R6 |
| total == the smaller of two amounts | two balances, and one remainder is 0 | R7 |
| put a changed element back in front | `[x] + s[i + 1..]` | W2 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

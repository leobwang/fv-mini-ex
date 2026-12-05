# M186 · Cancel/replace priority rules: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `while` loops with
invariants, datatypes and field access `o.px`, sequences and slices `s[..k]`. M184 helps (the same
book, and the insert scan, which is given here as `Insert`) but is not needed. **New here:** a
head-first recursive filter and its append lemma, induction with `{:induction false}`, a find loop
whose bound comes from a precondition, calling a given helper method or lemma whose `ensures` is
all you know, and splitting a sequence so a lemma about written pieces applies to it.

**The book model** (the conventions of this topic). Prices are integer ticks (`int`), quantities
integer lots (`nat`); there are no floats. A side of the book is a `seq<Order>` kept in priority
order. On the bid (buy) side a higher price comes first; at equal price the order that arrived
first (smaller timestamp `ts`) comes first. That is **price-time priority**: the best price trades
first, and among equal prices the queue is first come, first served. Sortedness is the pairwise
predicate `forall i, j :: 0 <= i < j < |s| ==> Before(s[i], s[j])`.

**The rule this exercise is about.** A **cancel/replace** (FIX's OrderCancelReplaceRequest; FIX is
the message protocol between brokers and exchanges) asks the exchange to change the price or size
of a **resting** order (one already in the book, waiting to trade). Exchanges let an order keep
its **queue position** only when the change cannot hurt the orders queued behind it: the same
price and a size that does not grow (`KeepsPriority`). Any other change is treated as a cancel
followed by a new order: the order gets a fresh timestamp `now` and goes to the back of the queue
at its (new) price.

**The guide's objects.** `guide.dfy` works on a restaurant waiting list instead of a book, so it
gives nothing of the exercise away. A `Ticket(num, party)` has a ticket number `num` (unique on the
list) and a party size `party`. `Nums(q)` is the set of ticket numbers on the list `q`. `Big(q)`
keeps the parties of 4 or more, in list order; like the exercise's `Without`, it peels off the
**first** element (it is defined from `q[0]` and `Big(q[1..])`). `Desc(q)` means larger parties
come first: every entry's party is at least every later one's (the all-pairs form, like
`BidSorted`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M186` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures`. In a lemma with an `if`, the error points at ONE failing branch (`if` or `else`): with both branches failing only one is reported, so after you fix it the error can move to the other branch | the step that supplies the missing fact: an extensionality `assert`, a recursive call, a lemma call |
| Related location: this proposition could not be proved (inside `BidSorted`) | the failing goal is a sortedness goal; some pair is not known to be in order | in `Amend`: call the given `CutSorted` or `KeepSorted` (Traps); in a scan: check the guard and its invariant |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a second invariant that carries the missing fact (R4) |
| index out of range | `s[k]` with `k` not known to be in `0 .. \|s\| - 1`, often inside an invariant | a bound invariant, written first (R4) |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure (the guard is `!=`, not a comparison) | `decreases \|s\| - i` (R4) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` there | a lemma call (or an `assert`) that supplies it just before the call |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `WithoutAppend`

Statement: `Without(a + b, id) == Without(a, id) + Without(b, id)`. Taking the order `id` out of a
concatenation is taking it out of each piece. `Without` peels off the **first** element, so the
induction goes down `a` from the front. The lemma carries `{:induction false}`: Dafny would
otherwise try an induction by itself, and with the attribute the induction hypothesis is there
only where your proof calls the lemma on a shorter sequence (R2).

### Unfolding the filter on a concatenation

**R1 · `assert (a + b)[1..] == a[1..] + b;`** changes the **context**. `Big(a + b)` (in the
exercise, `Without(a + b, id)`) unfolds to its first element and `Big((a + b)[1..])`. To continue
with `a`'s tail the verifier needs "`a + b` without its first element is `a[1..] + b`", which it
does not see by itself. The assert makes it compare the two sequences element by element
(extensionality). The first element `(a + b)[0] == a[0]` needs no step. Placeholders:
`a b: seq<Ticket>` with `|a| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert (a + b)[0] == a[0];` | ✓ known |
| off R1 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `ensures Big(a + b) == (if a[0].party >= 4 then [a[0]] else []) + Big(a[1..] + b)` |

### The induction

**R2 · a recursive call `L(q[1..]);` under `{:induction false}`** changes the **context**: `L`'s
`ensures` at the shorter sequence becomes known. That is the induction hypothesis, and with the
attribute it exists only after the call (the probe before the call fails). The call is also a
termination goal, met because `q[1..]` is a slice of `q`. Placeholders: `q: seq<Ticket>`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Big(q[1..])\| <= \|q[1..]\|;` | ✗ unknown |
| off R2 `R2_short(q[1..]);` | ✗ postcondition `ensures \|Big(q)\| <= \|q\|` |

**R3 · `assert a + b == b;`** (the base case) changes the **context**. With `|a| == 0`, `a + b`
and `b` are different terms to the verifier until extensionality says they are equal; then
`Big(a + b)` is `Big(b)`. Placeholders: `a b: seq<Ticket>` with `|a| == 0`.

| Experiment | Verifier |
|---|---|
| off R3 `assert a + b == b;` | ✗ postcondition `ensures Big(a + b) == Big(b)` |

### Worked combination

**W1 · R1 + R2 + R3:** small parties at the front of a list do not change `Big`. The proof has
exactly the shape `WithoutAppend` needs: `if |a| == 0` with R3's step, else R1's step and the
recursive call on `a[1..]`. One missing step is reported on the branch it belongs to (the rows
below). With steps missing in both branches only one branch is reported (measured on the exercise
with both branches empty: only the `if`), so fixing it can move the error to the `else`.

| Experiment | Verifier |
|---|---|
| off W1 `assert a + b == b;` | ✗ postcondition `if \|a\| == 0 {` |
| off W1 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `} else {` |
| off W1 `W1_skip(a[1..], b);` | ✗ postcondition `} else {` |

In the exercise the `else` branch ends with `WithoutAppend(a[1..], b, id);`, and the statement
differs: after the unfolding, the head of `a` (kept or dropped) is the head of the result.

## Part 2 · `Amend`

Statement: `s` is a sorted bid side with unique ids, the order `id` is in it (`id in Ids(s)`), and
`now` is later than every timestamp. Return the new side `r` and the index `j` of the amended order
in `r`. If `KeepsPriority` (same price, size not larger), the order keeps its index and timestamp
and only `qty` changes. Otherwise it gets the new price and size and `ts := now`, and it ends up
behind every order at its new price (`forall m :: j < m < |r| ==> r[m].px < newPx`). Either way
`r` is sorted, `|r| == |s|`, and `Without(r, id) == Without(s, id)`: the other orders are exactly
those of `s`, in the same order.

### Finding the order

**R4 · a find loop `while q[i].num != n`** changes the **goal list**. The guard reads `q[i]` and
has no `i < |q|` in it, so the bound must be an invariant, and it survives `i := i + 1` only
because the ticket is somewhere ahead. `n in Nums(q)` means some `k` has `q[k].num == n` (the
first probe), and "every ticket passed has another number" puts that `k` beyond `i`. A `!=` guard
gives Dafny no measure to guess, so the loop needs `decreases |q| - i`. After the loop the
negated guard says `q[i].num == n`. In the exercise the guard is `s[i].id != id` and the
precondition is `id in Ids(s)`. Placeholders: `q: seq<Ticket>`, `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert exists k :: 0 <= k < \|q\| && q[k].num == n;` | ✓ known |
| off R4 `invariant i < \|q\|` | ✗ index `invariant forall k :: 0 <= k < i ==> q[k].num != n` |
| off R4 `invariant forall k :: 0 <= k < i ==> q[k].num != n` | ✗ invariant maintained `invariant i < \|q\|` |
| off R4 `decreases \|q\| - i` | ✗ termination `while q[i].num != n` |
| probe `assert forall k :: 0 <= k < i ==> q[k].num != n;` | ✓ known |

With unique ids, "every order before `i` has another id" and `s[i].id == id` make `i` the only
index of the order. The exercise's last `ensures` (`forall k :: … s[k].id == id ==> …`) uses that
at every `k` by itself, with no step.

### Putting the order back with the given `Insert`

**R5 · a helper method** changes the caller's **context** only through its `ensures`: the caller
never sees the body. `R5_seat` puts `x` into a `Desc` list with M184's scan, and its first
`ensures` says where `x` went, as a written concatenation `q[..j] + [x] + q[j..]`. Without it the
caller knows only `Desc(r)`, not even the length. In the exercise the helper is the given `Insert`
(scan while `t[j].px >= o.px`, equality kept: `o` is the newest order, so it goes behind its own
price level). You only call it: `r, j := Insert(t, o);`. Its two `requires`, `BidSorted(t)` and
`forall k :: 0 <= k < |t| ==> t[k].ts < o.ts`, are the two `ensures` of the given lemma
`CutSorted(s, i, t, now)` (with `o.ts == now`): call it just before. A lemma call works like a
method call here: its `requires` become goals, its `ensures` become known, its body is never seen.
Placeholders: `q: seq<Ticket>`, `x: Ticket`.

| Experiment | Verifier |
|---|---|
| off R5 `ensures j <= \|q\| && r == q[..j] + [x] + q[j..]` | ✗ postcondition `ensures Desc(r) && \|r\| == \|q\| + 1` |
| probe `assert r[j] == x;` | ✓ known |

In the exercise the same cut (`Insert`'s first `ensures` down to `j <= |t| && |r| == |t| + 1 &&
r[j] == o`) gives two postcondition errors in `Amend`, on the `Without` ensures and on the last
ensures: `Amend` no longer knows what the other orders are.

Removing an order keeps a side sorted: every pair of `s[..i] + s[i + 1..]` is a pair of `s`.
Replacing an order by one with the same `px` and `ts` (`s[..i] + [v] + s[i + 1..]`) keeps it
sorted too, since `Before` reads only `px` and `ts`. Both facts verify with an empty body in a
lemma, and those lemmas are given: `CutSorted` (which also carries the timestamp bound over to
`t`) and `KeepSorted`. Inside `Amend` the verifier can often prove them with no step too, but not
reliably (Traps), so call the lemmas.

### Worked combination

**W2 · R4 + W1 + a split:** find the first big party, then `Big(q) == Big(q[i..])`. `W1_skip`
gives a fact about the *written* concatenation `q[..i] + q[i..]`, and the verifier connects that
to `q` only after `assert q == q[..i] + q[i..];`. To take out the one element at `i`, split into
three pieces: `assert s == s[..i] + [s[i]] + s[i + 1..];`.

| Experiment | Verifier |
|---|---|
| off W2 `W1_skip(q[..i], q[i..]);` | ✗ postcondition `ensures Big(q) == Big(q[i..])` |
| probe `assert Big(q[..i] + q[i..]) == Big(q[i..]);` | ✓ known |
| probe `assert Big(q) == Big(q[i..]);` | ✗ unknown |
| off W2 `assert q == q[..i] + q[i..];` | ✗ postcondition `ensures Big(q) == Big(q[i..])` |

The two probes are the point of W2: the lemma's fact is known on the concatenation and unknown on
`q`, until the split says they are the same sequence. The exercise calls your helper lemma
`WithoutSplice(a, x, b, id)`: `Without(a + [x] + b, id) == Without(a + b, id)` for `x.id == id`
three times: on `s` split around `i`, on the in-place `r` (built as those pieces already), and on
`t` split around `j`. Its own proof is three `WithoutAppend` calls (which ones: HINTS H2).

## Traps

- **`{:induction false}` means every induction hypothesis is a call you write.** Without the
  recursive call `WithoutAppend(a[1..], b, id)` the `else` branch fails, although the statement is
  true (R2).
- **Dafny shows only some of the failing `ensures`, not all.** The stub's empty `Amend` shows four
  postcondition errors (`BidSorted(r)`, `|r| == |s|`, `j < |r|`, `r[j].id == id`) plus one for the
  unassigned `j`. The `Without` ensures and the last ensures are open too but not shown: add
  `j := 0;` and a different four appear, the `Without` ensures among them. An `ensures` missing from
  the list is not thereby proved; only a run with no errors says that.
- **`r := s[i := v]` is the right sequence but the wrong shape.** The `Without` helper is about a
  written concatenation, so with `s[i := v]` the `Without` ensures fails until you also
  `assert r == s[..i] + [v] + s[i + 1..];`. Build `r` as the concatenation directly.
- **The find loop needs its bound invariant first.** `forall k :: 0 <= k < i ==> s[k].id != id`
  is fine with `i < |s|` above it; on its own it reads `s[k]` out of range.
- **A true fact in a big method can fail by luck; move it into a lemma.** In a method with many
  facts in its context, whether the verifier finds a proof can depend on code that has nothing to
  do with it. Measured on a copy of the solution: delete the `CutSorted` and `KeepSorted` calls
  and `Amend` still verifies; then also write `v` inline in the keep branch (`s[i].(qty :=
  newQty)` in both remaining places) and the `Insert` call in the OTHER branch fails, "a
  precondition for this call could not be proved", on `requires BidSorted(t)`. An
  `assert BidSorted(t);` before the call is not a reliable fix: in an earlier version of this
  solution it failed on 3 of 25 solver random seeds (a different seed acts like a small change
  to your code). A lemma proves the fact in a context holding only its `requires`, so its proof
  does not depend on the rest of `Amend`; that is why `CutSorted` and `KeepSorted` are given.
  With both calls in place the inline `v` verifies, and the solution verifies on 100 of 100
  seeds.
- **A passing `assert` is a known fact for the lines after it.** Probes are cumulative: run them
  one at a time, or a probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a head-first function on `a + b` | `assert (a + b)[1..] == a[1..] + b;` | R1 |
| the induction hypothesis under `{:induction false}` | the recursive call `L(a[1..], b, …);` | R2 |
| base case of a lemma on `a + b` with `a` empty | `assert a + b == b;` | R3 |
| induction down the front of `a` | `if \|a\| == 0 { R3 } else { R1; L(a[1..], …); }` | W1 |
| find the index of a key known to be present | `while s[i].id != id invariant i < \|s\| invariant forall k :: 0 <= k < i ==> s[k].id != id decreases \|s\| - i` | R4 |
| what a call of a helper method gives you | only its `ensures`: after `r, j := Insert(t, o);`, `r == t[..j] + [o] + t[j..]` and `BidSorted(r)` | R5 |
| take one element out, still sorted | `var t := s[..i] + s[i + 1..]; CutSorted(s, i, t, now);` (also gives `t`'s ts bound) | R5 |
| replace one element by one with the same `px` and `ts`, still sorted | `KeepSorted(s, i, v);` gives `BidSorted(s[..i] + [v] + s[i + 1..])` | R5 |
| a lemma about `a + b` applied to `q` | `assert q == q[..i] + q[i..];` | W2 |
| the same, one element taken out at `i` | `assert s == s[..i] + [s[i]] + s[i + 1..];` | W2 |
| `Without` across a splice | `WithoutSplice(a, x, b, id)`: `Without(a + [x] + b, id) == Without(a + b, id)`, from three `WithoutAppend` calls (HINTS H2) | W2 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

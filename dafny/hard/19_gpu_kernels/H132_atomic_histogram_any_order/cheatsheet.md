# H132 · atomicAdd histogram equals the sequential histogram in any order: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, sequences and
slices `s[..k]`, `s[1..]`, sets and set comprehensions `set u | R(u)`, the size `|S|` of a finite
set, calling a lemma from a proof. **New here:** induction with `{:induction false}` and an
accumulator, splitting a set comprehension into a smaller one plus one element, distinctness as
"the new element is not in the rest", equating two comprehensions that have the same members,
and a `forall` statement that turns a per-bin fact into an equality of whole histograms.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H132` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the `ensures`), pointing at the body's `{` | nothing in the body helps: an empty lemma body. Once the body has its `if` branches, a missing recursive call is reported at a branch instead (next row) | start the induction: the `if`, the recursive call (R1) and the branch asserts (R2) |
| the same error, pointing at an `if … {` or `} else {` branch | on that branch the verifier lacks a fact: the recursive call (R1) missing, the set equality of that case (R2) missing, or the smaller set named differently from the induction hypothesis (R4). All three look the same | first check that the recursive call is there; then the branch's set equality, with the smaller set written as the call's `ensures` writes it |
| the same error in `HistogramAnyOrder` | no fact about every bin: the `forall` statement is missing, or proves only some bins | a `forall` statement over all bins (R5) |
| possible violation of postcondition of forall statement | the body of the `forall` statement does not prove its `ensures` for an arbitrary bin: a milestone call or the set equality is missing | the missing call, or the R4 assert |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement with no `ensures` whose body is more than one lemma call; it comes with "Could not find a trigger", and warnings fail the checker | write the `ensures` clause |
| cannot prove termination; try supplying a decreases clause | a recursive call whose argument Dafny does not see shrink | `decreases \|order\|` (the milestone already has it) |

---

## Part 1 · `ApplyCount` (milestone)

Statement: running the atomics of a list `order` of distinct thread ids on any starting histogram
`h` adds, to each bin, the number of listed threads `t` with `x[t] == bin`:
`Apply(h, x, order)[bin] == h[bin] + |set t | t in order && x[t] == bin|`. `Apply` runs the first
atomic and then the rest on the updated histogram, so the proof is an induction on `order` that
peels its first entry. The statement is stronger than the theorem on purpose: the induction
hypothesis is needed at the updated histogram (so any `h`, not only all zeros) and on `order[1..]`
(so distinct ids, not a permutation of `0 .. n - 1`). `Distinct` is given outside the spec
(you may change it).

### Induction with an accumulator

**R1 · a recursive lemma call `L(c', d[1..]);` with a changed accumulator** changes the
**context**: `L`'s `ensures` at `(c', d[1..])`, the induction hypothesis, becomes known. With
`{:induction false}` Dafny supplies no hypothesis by itself, so each call is yours. When a function
passes a running value along (`Clicks(c, d)` is `Clicks(c', d[1..])` for the updated `c'`, as
`Apply(h, …)` is `Apply(h', …)`), the hypothesis is needed at that updated value, so the lemma
must hold for every starting value. One level of unfolding is known with no step (the probe).
Placeholders: `c: int`, `d: seq<int>`, `w` the click of the first ticket.

| Experiment | Verifier |
|---|---|
| probe `assert Clicks(c, d) == Clicks(c + w, d[1..]);` | ✓ known |
| off R1 `R1_accumulator(c + w, d[1..]);` | ✗ postcondition `ensures Clicks(c, d) == c + Clicks(0, d)` |
| off R1 `R1_accumulator(w, d[1..]);` | ✗ postcondition `ensures Clicks(c, d) == c + Clicks(0, d)` |

### A set one element bigger

**R2 · `assert A == B + {v};` on set comprehensions** changes the **context**. The verifier knows
who is in each comprehension, member by member, but it never relates two different comprehensions
by itself, so it cannot compare their sizes, not even when one has every member of the other and
one more. Asserting the equality makes it check the members both ways. Afterwards `A` is
`B + {v}`, and when `v` is not in `B` the size `|A| == |B| + 1` follows with no further step.
When the new element does not qualify, the equality is `A == B` and the sizes are equal.
Placeholders: `s: seq<int>`, a winning ticket `v` not in `s`.

| Experiment | Verifier |
|---|---|
| probe `assert v in (set u \| u in s + [v] && Win(u));` | ✓ known |
| probe `assert v !in (set u \| u in s && Win(u));` | ✓ known |
| probe `assert \|set u \| u in s && Win(u)\| < \|set u \| u in s + [v] && Win(u)\|;` | ✗ unknown |
| off R2 `assert (set u \| u in s + [v] && Win(u)) == (set u \| u in s && Win(u)) + {v};` | ✗ postcondition `ensures \|set u \| u in s + [v] && Win(u)\| == \|set u \| u in s && Win(u)\| + 1` |

### The new element is new

**R3 · a distinctness `requires`** changes the **context**. With "no two positions hold the same
value" known, the verifier sees by itself that `d[0]` does not occur in `d[1..]`, and that `d[1..]`
has no repeats either (so the induction hypothesis's own distinctness `requires` holds). That is the
"`v` is not in `B`" that R2's size fact needs when `B` is built from the rest of the sequence. In
the exercise, `Distinct(order)` in `ApplyCount`'s `requires` does this, and `IsPerm` supplies it
at the call in `HistogramAnyOrder`. Placeholders: `d: seq<int>`, nonempty.

| Experiment | Verifier |
|---|---|
| off R3 `requires NoRepeats(d)` | ✗ postcondition `ensures d[0] !in d[1..]` |
| probe `assert NoRepeats(d[1..]);` | ✓ known |

## Part 2 · `CountIsCard` (milestone)

Statement: the sequential histogram counts a set, `Count(x, bin) == |set t | 0 <= t < |x| &&
x[t] == bin|`, the positions of `x` that hold `bin`. `Count` peels the last element, so the
induction peels the last position `n = |x| - 1` and calls the lemma on `x[..n]` (R1). Its
`ensures` is about `set t | 0 <= t < n && x[..n][t] == bin`, written with the slice.

### Two ways to write one set

**R4 · `assert A == B;` for two comprehensions with the same members** changes the **context**.
`set k | 0 <= k < n && Win(d[..n][k])` and `set k | 0 <= k < n && Win(d[k])` have the same
members, and the verifier even knows `d[..n][k] == d[k]` (the probe), but it treats them as two
different sets until told they are equal. After the assert they are one set, and a fact about one's
size is a fact about the other's. The same goes for any two descriptions of one set, such as
"listed in a sequence `p`" and "in the range `0 .. n - 1`" when `p` lists exactly those numbers.
Placeholders: `d: seq<int>`, `0 <= n <= |d|`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k < n ==> d[..n][k] == d[k];` | ✓ known |
| off R4 `assert (set k \| 0 <= k < n && Win(d[..n][k])) == (set k \| 0 <= k < n && Win(d[k]));` | ✗ postcondition `ensures \|set k \| 0 <= k < n && Win(d[..n][k])\| == \|set k \| 0 <= k < n && Win(d[k])\|` |

In `CountIsCard` the easy way round R4 is to name the smaller set `S` with the slice term
`x[..n][t]`, exactly as the induction hypothesis writes it. Writing `S` with `x[t]` instead also
works, if you then assert that the two ways of writing it are equal.

### Worked combination

**W1 · R1 + R2 + R3:** with no repeats, the raffle's `Tally(d)` (winners counted from the back) is
the number of winning ticket numbers drawn, `|set u | u in d && Win(u)|`. Induction on `d`
peeling the last ticket (R1); the smaller set `S` named exactly as the hypothesis writes it, over
`d[..n]`; the set for `d` is `S + {d[n]}` when the last ticket wins and `S` when not (R2); the last
ticket is new because of `NoRepeats` (R3, no step). Each branch needs its own assert.

| Experiment | Verifier |
|---|---|
| off W1 `W1_tally(d[..n]);` | ✗ postcondition `ensures Tally(d) == \|set u \| u in d && Win(u)\|` |
| off W1 `assert (set u \| u in d && Win(u)) == S + {d[n]};` | ✗ postcondition `ensures Tally(d) == \|set u \| u in d && Win(u)\|` |
| off W1 `assert (set u \| u in d && Win(u)) == S;` | ✗ postcondition `ensures Tally(d) == \|set u \| u in d && Win(u)\|` |

Where the errors land: off the call, at `} else {`; off the first assert, at `if Win(d[n]) {`;
off the second, at `} else {`. A missing recursive call is reported at a branch, just like a
missing branch assert, so when a branch fails, check the call first.

W1 is a set of values peeled from the back. `ApplyCount` is a set of thread ids peeled from the
front, with an accumulator (R1); `CountIsCard` is a set of positions peeled from the back, with a
slice (R4).

## Part 3 · `HistogramAnyOrder`

Statement: for every `order` with `IsPerm(order, |x|)`, running all the atomics from all-zero
counters `seq(NBINS, _ => 0)` gives exactly the sequential histogram `SeqHist(x)`, whose counter
`bin` is `Count(x, bin)`. With the two milestones it needs no induction. For one bin:
`ApplyCount` at the zero histogram gives the size of the set of threads listed in `order`,
`CountIsCard` gives the size of the set of positions `0 .. |x| - 1`, and `IsPerm` says those two
sets have the same members. The verifier needs that last fact as an R4 assert: which two
comprehensions to equate is the one-line exercise of this part. The one-bin argument then has
to hold for every bin at once.

### From one bin to the whole histogram

**R5 · `forall c | R(c) ensures Q(c) { … }` (a forall statement)** changes the **context**. A lemma
call gives its fact at one value. The `forall` statement proves `Q` for an arbitrary `c` with
`R(c)` (its body runs once, on a fresh `c`, and may hold several statements), and afterwards
`forall c :: R(c) ==> Q(c)` is known. Two sequences of the same length that agree at every index
are equal with no further step, so a fact about every element is enough for an equality of whole
sequences. Placeholders: `d: seq<int>`, four starting values `c` of the clicker.

| Experiment | Verifier |
|---|---|
| probe `assert Clicks(1, d) == 1 + Clicks(0, d);` | ✗ unknown |
| off R5 `forall c \| 0 <= c < 4 ensures Clicks(c, d) == c + Clicks(0, d) { R1_accumulator(c, d); }` | ✗ postcondition `ensures seq(4, c => Clicks(c, d)) == seq(4, c => c + Clicks(0, d))` |

The probe sits before the `forall` statement: before it, even one value is unknown. In the exercise
the body has three statements (two milestone calls and the R4 assert), so the `ensures` clause is
required (Traps).

## Traps

- **State the milestone for any `h` and any distinct list.** An induction on
  `Apply(seq(NBINS, _ => 0), x, order)` with `IsPerm(order, |x|)` gets stuck at the first step:
  the rest runs on a histogram that is no longer all zeros, and `order[1..]` is not a permutation
  of `0 .. |x| - 2`. That is why `ApplyCount` has a free `h` and asks only `Distinct`.
- **`{:induction false}` is on the milestones** so that their induction calls are yours, as the
  GOAL says. Without it Dafny would supply the hypothesis by itself and the call could be left out
  (the set asserts are still needed). The theorem itself is not inductive: `IsPerm` does not
  survive `order[1..]`.
- **Name the smaller set as the hypothesis writes it** (R4). `S` over `order` with `u != t` (in
  `ApplyCount`), or with `x[t]` instead of `x[..n][t]` (in `CountIsCard`), has the same members
  but is a different set to the verifier: the error is at the branch, not at the call.
- **One assert per branch.** The set grows by `{t}` only when `x[t] == bin`. A single assert of
  `S + {t}` with no `if` is false in the other case: "assertion might not hold" on that assert.
- **Atomics are not a race.** Two atomicAdds to the same bin serialize, so no update is lost and
  only the order varies, which is what `Apply` models. A plain `hist[x[t]]++` (a read, then a
  write, by two threads at once) could lose updates, and this theorem would not hold for it.
- **A `forall` statement needs its `ensures`** unless its body is a single lemma call. Without it,
  the body of `HistogramAnyOrder`'s statement gives two warnings ("the conclusion of the body of
  this forall statement will not be known outside the forall statement", "Could not find a
  trigger"), and warnings fail the checker.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact, usually a set
  equality the verifier will not guess.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a front-peeling function with an accumulator | `L(h', x, order[1..], …);` with `h'` the updated accumulator; state `L` for every `h` | R1 |
| induction on a back-peeling function | `n := \|x\| - 1; L(x[..n], …);` | R1 |
| the bigger set is the smaller one plus one element | `assert (set u \| u in s && P(u)) == S + {v};` inside `if P(v)` | R2 |
| the bigger set is the smaller one | `assert (set u \| u in s && P(u)) == S;` inside the `else` | R2 |
| `v` is not in the set built from the rest of the list | a distinctness predicate in `requires` | R3 |
| two comprehensions with the same members are one set | `assert A == B;` | R4 |
| the smaller set as the induction hypothesis states it | `var S := set t \| 0 <= t < n && x[..n][t] == bin;` | R4 |
| a fact for every bin, from a proof for one bin | `forall bin \| 0 <= bin < NBINS ensures F(bin) { … }` | R5 |
| two histograms are equal | the per-bin `forall` statement; the equality of the sequences follows | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

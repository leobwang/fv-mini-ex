# M142 · Selective-repeat receive ring: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
datatypes and datatype update `d.(f := v)`, sequence update `s[i := v]`, slices, `%`. **New here:**
a ring buffer indexed by `k % W`, a loop over a datatype value, a measure for a guard that is not a
comparison, a bound invariant that explains why the loop stops, a helper lemma about one pass, and
mentioning a term so a `forall` fact is used.

**The domain in one paragraph.** Selective repeat (SR) is a reliable-delivery protocol: the sender
numbers its packets and may have up to W unacknowledged packets in flight; the network may lose,
duplicate or reorder them. The receiver accepts any packet whose number lies in its window
`rb, ..., rb + W - 1` (`rb`, the receive base, is the next number the application is owed), keeps
out-of-order arrivals in a buffer of W slots, and hands packets to the application strictly in
order: whenever packet `rb` is present it is delivered, `rb` moves up by one, and the window slides.
A packet below `rb` is a duplicate of one already delivered (its acknowledgement was lost); a
packet at `rb + W` or beyond cannot be buffered. Because the window never holds two numbers that are
W or more apart, slot `k % W` is enough to tell packets apart, and a slot is reused once the window
slides past it. The exercise is that receive step on a fixed W = 4 (the end-to-end protocol, with
sender, acknowledgements and network, is H084).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M142` checks that. To try a change to the
exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the method knows at the end does not give that `ensures` | an invariant whose value after the loop is that `ensures` |
| related location: this proposition could not be proved, pointing **inside** `Valid` | Dafny unfolded `Valid` and names the conjunct that failed | read that conjunct: it is the fact still missing |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | check the code before the loop (the store) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | a helper lemma call (R4), a mention (R5), or another invariant (R2) |
| cannot prove termination; try supplying a decreases clause for the loop | the guard is not a comparison, so Dafny guessed no measure | `decreases e` (R1) |
| decreases expression must be bounded below by 0 at end of loop iteration | the measure is not known to stay at or above 0 | a bound invariant (R2) |
| index out of range | `s[i]` with `i` not known to be in range (in the guard: the invariant is missing) | a bound or well-formedness invariant |
| a precondition for this call could not be proved | a lemma's `requires` is not known at the call | the invariant that gives it, plus the guard |
| Verification out of resource | the verifier gave up within its limit: too much to search in one proof | move a fact into a helper lemma (R4) |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

---

## Part 1 · `Receive`

Statement: given a valid receiver `r` and an arriving packet `k` with payload `v == input[k]`,
return a valid receiver `r'` in which `rb` moved forward by at most W, packet `r'.rb` is not
buffered (every packet that could be delivered was), and nothing was lost: every packet of the old
window that was buffered, or is `k`, is now delivered (`j < r'.rb`) or still buffered. `input` is a
ghost parameter, so the code can extend `out` only with payloads it holds in slots. The code stores
`k`, then delivers in a loop; the proof is the loop's invariants and measure, plus one helper lemma.

### Termination of the delivery loop

**R1 · `decreases e` on a loop** changes the **goal list**: every pass must make `e` smaller, and
`e` must stay at or above 0. Dafny guesses a measure only from a comparison guard (`i < n` gives
`n - i`). For a guard such as `s[i] != 0` it guesses none, and the loop needs one. A measure is
never compiled, so it may mention ghost values. Placeholders: `s: seq<int>`, a ghost `m` with
`s[m] == 0`, the index `i`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases m - i` | ✗ termination `while s[i] != 0` |

**R2 · a bound invariant `i <= m`** changes the **goal list**: every pass must keep it, so the pass
that would start at `i == m` must not happen. It does not, because the cell at the bound stops the
guard (`s[m] == 0`). After the loop the invariant bounds how far the loop went, and during it the
invariant keeps the index `s[i]` and the measure `m - i` in range. In the exercise the bound is
`r.rb + W`, and the invariant that stops the guard there says which packet numbers can still be
buffered. Placeholders as R1.

| Experiment | Verifier |
|---|---|
| off R2 `invariant i <= m` | ✗ postcondition `ensures i <= m` · ✗ index `while s[i] != 0` · ✗ termination `decreases m - i` |
| probe `assert i < m;` | ✓ known |

The probe sits in the loop body: the invariant `i <= m` and the guard `s[i] != 0` together give
`i < m`, because `s[m] == 0`.

### The ring index

**R3 · `x % 4` with a literal modulus** changes the **context**: Dafny knows the remainder lies in
`0..3`, and that two numbers less than 4 apart have different remainders, with no step. So writing
entry `a % 4` of a 4-entry sequence leaves entry `b % 4` unchanged. That is why one slot per
packet works: the window holds W numbers in a row, so their slots are all different. With a
variable modulus `n` the same fact is not found (Dafny runs out of resource on it), which is one
reason the exercise fixes W = 4. Placeholders: `a b: int` with `a < b < a + 4`,
`t: seq<int>` with 4 entries, `n > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert a % 4 != b % 4;` | ✓ known |
| probe `assert t[a % 4 := 7][b % 4] == t[b % 4];` | ✓ known |
| probe `assert a % n != b % n;` | ✗ unknown |

### What one pass does

**R4 · a lemma call `CountFront(t);` before an update** changes the **context**: the lemma's
`ensures` at the current value become known, here for every `x` at once (its `ensures` is a
`forall`). Placed just before `t := t[1..]`, it tells the verifier what one pass does, and the
invariant "nothing counted is lost" is kept. The guide's lemma needs an induction, so the verifier
cannot find its fact alone. In the exercise the helper's fact is easy on its own (its body is
empty), but inside the loop, among all the invariants, the verifier runs out of resource: the lemma
lets it prove the fact once, in a small context. Placeholders:
`s t: seq<int>`, `x: int`, `Count(s, x)` = how many times `x` occurs in `s`.

| Experiment | Verifier |
|---|---|
| probe `assert Count(t, x) == Count(t[1..], x) + (if t[0] == x then 1 else 0);` | ✗ unknown |
| off R4 `CountFront(t);` | ✗ invariant maintained `invariant c + Count(t, x) == Count(s, x)` |

The probe sits just before the call: the fact is exactly what the call adds.

### Using a `forall` fact at one point

**R5 · `assert Lit(s, k);` (mentioning a term)** changes the **context**. A `forall` fact in the
context, here `forall j :: b <= j ==> !Lit(s, j)`, is used only at terms `Lit(s, t)` that are
already in the proof. The `requires` says `s[k]`, which is what `Lit(s, k)` unfolds to, but never
the term `Lit(s, k)` itself, so the fact is not used at `k`. The assert proves `Lit(s, k)` and puts
the term in; then the fact rules out `b <= k`. In the exercise the guard reads the slot
(`r'.slots[r'.rb % W]`), while the stop invariant speaks of `Buffered`. Placeholders:
`s: seq<bool>`, `k b: nat`, `Lit(s, j)` = `j` is an index of `s` and `s[j]` is true.

| Experiment | Verifier |
|---|---|
| probe `assert k < b;` | ✗ unknown |
| off R5 `assert Lit(s, k);` | ✗ postcondition `ensures k < b` |

### Worked combination

**W1 · R1 + R2 + R4 on a datatype value.** A `Tray(row, hits)` holds a row of numbers and a hit
counter. `Take(p, x)` moves the front number out of the row and counts it if it equals `x`; its
`requires` is a nonempty row. `W1_until_zero` takes until the front is 0, which the caller knows
sits at position `m`. Invariant 1 says the 0 is still ahead (the rest of the row is a suffix that
still contains position `m`): it makes the guard's `p.row[0]` and `Take`'s `requires` provable,
and it is the bound that stops the loop (R2). Invariant 2 says nothing counted is lost: hits plus
what is still in the row. `CountFront` keeps it (R4). The measure is the row's length (R1).

| Experiment | Verifier |
|---|---|
| off W1 `invariant \|p0.row\| - \|p.row\| <= m && p.row == p0.row[\|p0.row\| - \|p.row\|..]` | ✗ index `while p.row[0] != 0` |
| off W1 `invariant p.hits + Count(p.row, x) == p0.hits + Count(p0.row, x)` | ✗ postcondition `ensures p.hits + Count(p.row, x) == p0.hits + Count(p0.row, x)` |
| off W1 `CountFront(p.row);` | ✗ invariant maintained `invariant p.hits + Count(p.row, x) == p0.hits + Count(p0.row, x)` |

The exercise has the same roles: the receiver's well-formedness lets the guard read a slot and the
delivery meet its `requires`; a bound says why the loop stops; "delivered or still buffered" is the
nothing-lost invariant; the helper lemma says what one delivery does.

## Traps

- **Empty the slot before `rb` moves past it.** After `rb` goes up by one, slot `rb % W` stands for
  packet `rb + W`, which has not arrived. A delivery that leaves the payload there claims that
  packet `rb + W` arrived with the old payload: the helper lemma's postcondition fails.
- **Check the window before storing.** A packet below `rb` (a duplicate of one already delivered,
  whose acknowledgement was lost) or at `rb + W` or beyond would land in the slot of another
  packet of the window. Storing it anyway fails the well-formed invariant on entry, related location
  the `forall` line of `Valid`.
- **`input` is ghost.** The code cannot read it: `out := input[..rb + 1]` is rejected before
  verification ("ghost variables such as input are allowed only in specification contexts").
  `out` grows only by the payloads the slots hold, which is what makes the spec say something.
- **`!Buffered(r', r'.rb)` is not an invariant.** It is the negated guard: false at the start of every
  pass. It holds after the loop by itself.
- **The stop invariant.** Without it, nothing says the guard is false when `rb` reaches
  `r.rb + W`, and "how far rb has come" is not maintained. The slot read there is the one the first
  delivery emptied; only an invariant carries that from pass to pass.
- **"Verification out of resource" does not mean false.** The verifier gave up. In this exercise it
  is the loop body doing too much at once: give it the helper lemma (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows: look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a measure for a loop whose guard is not a comparison | `decreases m - i` (may mention ghost values) | R1 |
| a bound on how far a loop goes | `invariant i <= m`, plus a fact that makes the guard false at `m` | R2 |
| two numbers less than 4 apart have different slots | nothing: automatic for a literal modulus | R3 |
| what one pass does, proved once | a lemma about one step, called before the update: `CountFront(t);` | R4 |
| use a `forall` fact at a point the code reads differently | `assert Lit(s, k);` | R5 |
| a loop over a datatype value | invariants for its well-formedness, its bound, and what is kept | W1 |
| which conjunct of a predicate failed | the "this proposition could not be proved" related location | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

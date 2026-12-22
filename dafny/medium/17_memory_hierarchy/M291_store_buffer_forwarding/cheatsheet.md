# M291 · Store buffer forwarding: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method whose name
starts with **Rn** there. Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods, `requires`/`ensures`, datatypes, maps
(`m[k]`, `m[k := v]`), sequences and slices `s[1..]`, `s[..k]`, `for` loops with invariants, ghost
functions (E046), a lemma proved by induction with `{:induction false}` (E017), a lemma call in a
method (E032), sequence extensionality (E040).
**New here:** a **fold** (a recursive function that consumes a sequence one element at a time while it
updates an accumulator, as `Apply` does with the memory) that peels the FRONT of the sequence while
the program adds at the BACK, and the lemma that joins the two; an induction whose accumulator changes; a backward `for … downto` loop
that returns early; an invariant about the part not scanned yet; an invariant about one key of a map.

**Symbols.** A **store** writes a value to memory, a **load** reads one. Memory is slow, so a core
puts each store into its **store buffer**, a first-in first-out queue, and carries on. **Draining**
moves the oldest store from the buffer to memory. A load must not miss a store that is still in the
buffer: it takes the value of the youngest buffered store to its address (**store-to-load
forwarding**), and reads memory only when there is none.

| Name | Meaning |
|---|---|
| `Addr`, `N` | an address: an int in `0 .. N - 1`, with `N = 16` |
| `W(a, v)` | a pending store: address `a` gets value `v` |
| `Core(mem, buf)` | memory `mem`, and the buffer `buf`, oldest store first: `buf[0]` drains next |
| `Full(m)` | the map `m` has every address as a key, so `m[a]` is always safe |
| `Valid(c)` | `c.mem` is full and `c.buf` has at most `CAP = 4` stores |
| `Apply(m, buf)` | `m` after all of `buf` is written to it, oldest first (it peels off `buf[0]`) |
| `View(c)` | `Apply(c.mem, c.buf)`: the memory the core believes in |
| `Youngest(buf, a, i)` | `buf[i]` is a store to `a`, and no later entry is |

Example: `mem[5] == 0` and `buf == [W(5, 1), W(7, 2), W(5, 3)]`. A load of 5 returns 3 (the youngest),
a load of 7 returns 2, a load of 6 returns `mem[6]`. One drain makes `mem[5] == 1`, and a load of 5
still returns 3.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M291` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at that `return` (or at the end) does not imply that `ensures` | a lemma call (R3), a sequence equation (R2, R5), or a missing invariant (R4) |
| this loop invariant could not be proved on entry | the invariant is not known before the first pass | an equation before the loop (R5) |
| this invariant could not be proved to be maintained by the loop | the invariant one step up, then the body, do not give it again | the two lines of W2's body, or an invariant about one key (R6) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| function precondition could not be proved | `Apply` or `View` is applied where `Full` or `Valid` is not known | add `requires Full(m)` to your lemma |
| out-parameter 'v' … might be uninitialized at this return point | some path ends without giving the result a value | assign it, or `return` a value |
| Verification out of resource | the verifier gave up | `{:induction false}` on your lemma (a plain `lemma` with `decreases \|buf\|` ends here), and both lines of its body (W1) |

---

## Part 1 · `Store`

Statement: append `W(a, v)` to the buffer, leave memory alone, and prove that the view gets `v` at
`a`. The code is one line. The proof is not free: `Apply` unfolds from the oldest store, and the new
one is at the other end. The guide's `Dec(acc, s)` has the same shape with numbers: it reads the
digits `s` after `acc` (`Dec(12, [3, 4]) == 1234`), and it peels off `s[0]`.

### Moving through a front-peeling fold

**R1 · a recursive lemma call** changes the **context**: the lemma's `ensures` at the smaller sequence
becomes known (the induction hypothesis). `Dec` changes its accumulator before it recurses, so the
call must pass the *same* new accumulator, `10 * acc + s[0]`, and the lemma must be stated for every
`acc`. The verifier unfolds the function one level by itself (first probe). Placeholders: `acc: int`,
`s: seq<int>`, both without negative numbers.

| Experiment | Verifier |
|---|---|
| probe `assert Dec(acc, s) == Dec(10 * acc + s[0], s[1..]);` | ✓ known |
| probe `assert Dec(10 * acc + s[0], s[1..]) >= 10 * acc + s[0];` | ✗ unknown |
| off R1 `R1_grows(10 * acc + s[0], s[1..]);` | ✗ postcondition `ensures Dec(acc, s) >= acc` |

**R2 · `assert (s + [d])[1..] == s[1..] + [d];`** changes the **context**. `Dec(acc, s + [d])` unfolds
to `Dec` at `(s + [d])[1..]`, while the induction hypothesis speaks of `s[1..] + [d]`. They are the
same sequence, but the verifier compares two sequences element by element only when you ask.
Placeholders: `s: seq<int>` nonempty, `d: int`; the hypothesis is given as a `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + [d])[0] == s[0];` | ✓ known |
| probe `assert Dec(acc, s + [d]) == Dec(10 * acc + s[0], s[1..] + [d]);` | ✗ unknown |
| off R2 `assert (s + [d])[1..] == s[1..] + [d];` | ✗ postcondition `ensures Dec(acc, s + [d]) == 10 * Dec(acc, s) + d` |

**W1 · R1 + R2:** the whole lemma: a digit on the END of `s` multiplies the result by ten and adds
the digit. Each recursive step carries `d` one place closer to the front. The empty sequence needs no
step. Your helper for `Apply` has this form, with a map update in place of "times ten plus `d`".

| Experiment | Verifier |
|---|---|
| off W1 `W1_snoc(10 * acc + s[0], s[1..], d);` | ✗ postcondition `ensures Dec(acc, s + [d]) == 10 * Dec(acc, s) + d` |
| off W1 `assert (s + [d])[1..] == s[1..] + [d];` | ✗ postcondition `ensures Dec(acc, s + [d]) == 10 * Dec(acc, s) + d` |

### Using the lemma in code

**R3 · a lemma call in a method** changes the **context**: the lemma's `ensures` at exactly these
arguments becomes known from that line on. It is ghost, so it costs nothing at run time.
Placeholders: `s: seq<int>`, `d: int`, the result `t`.

| Experiment | Verifier |
|---|---|
| probe `assert Dec(0, s + [d]) == 10 * Dec(0, s) + d;` | ✗ unknown |
| off R3 `W1_snoc(0, s, d);` | ✗ postcondition `ensures Dec(0, t) == 10 * Dec(0, s) + d` |

---

## Part 2 · `Drain`

Statement: write `buf[0]` to memory, drop it from the buffer, and prove that the view does not
change. `Apply` starts with exactly that write, so R1's first probe is the whole proof: no step.

**R6 · a map update `m[k := v]`** changes the **context**: `k` has the value `v`, and every *other* key
keeps its value. `Drain` needs only the first half. `Load` needs the second: a store to another
address leaves the lookup at `a` alone, although it does change the map. Placeholders:
`m: map<int, int>`, keys `k` and `j`, value `v`.

| Experiment | Verifier |
|---|---|
| probe `assert m[k := v][k] == v;` | ✓ known |
| probe `assert m[k := v] == m;` | ✗ unknown |
| off R6 `requires j != k` | ✗ postcondition `ensures m[k := v][j] == m[j]` |

---

## Part 3 · `Load`

Statement: return the value of the youngest buffered store to `a`, or `mem[a]` when there is none
(first postcondition), and prove that it equals `View(c)[a]` (second). `View` is ghost, so the code
has to search the buffer.

**R4 · `for i := hi downto 0` with an early `return`** changes the **goal list**. In the body `i` has
already gone down: `0 <= i < hi`, and `i` is the entry to look at now. The invariant speaks of the
entries seen so far, from `i` on. Each `return e;` makes every `ensures` a goal there, with the
facts of that pass known. An `exists` in the `ensures` needs no step here: the verifier finds the
index `i` by itself (last probe). Placeholders: `s: seq<int>`; `LastEvenAt(s, i)` says `s[i]` is even
and nothing after it is.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall j :: i <= j < \|s\| ==> s[j] % 2 != 0` | ✗ postcondition `\|\| ((forall i :: 0 <= i < \|s\| ==> s[i] % 2 != 0) && v == -1)` |
| probe `assert 0 <= i < \|s\|;` | ✓ known |
| probe `assert s[i] % 2 != 0;` | ✗ unknown |
| probe `assert forall j :: i < j < \|s\| ==> s[j] % 2 != 0;` | ✓ known |
| probe `assert LastEvenAt(s, i);` | ✓ known |

**R5 · `assert s[..|s|] == s;` and `assert s[..i + 1] == s[..i] + [s[i]];`** change the **context**. A
backward loop with a fact about `s[..i]` starts at `s[..|s|]`. The verifier proves that this is `s` when
asked, but inside `Dec(…)` it does not ask by itself. Then each pass goes from `s[..i + 1]` to
`s[..i]`. The second equation puts the slice in the form "sequence plus one element on the end",
which is the form the lemma of W1 speaks about.
Placeholders: `s: seq<int>`, `0 <= i < |s|`.

| Experiment | Verifier |
|---|---|
| off R5 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures Dec(0, s[..\|s\|]) == Dec(0, s)` |
| probe `assert Dec(0, s[..i] + [s[i]]) == 10 * Dec(0, s[..i]) + s[i];` | ✓ known |
| off R5 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ postcondition `ensures Dec(0, s[..i + 1]) == 10 * Dec(0, s[..i]) + s[i]` |

**W2 · R3 + R4 + R5:** compute the ghost `LastEven(d, s)` (the last even element of `s`, or `d`) with a
backward scan. The invariant: the part not scanned yet has the same answer as all of `s`. An even
`s[i]` is the answer, so return it. An odd one changes nothing, so the shorter slice still has the
same answer.

| Experiment | Verifier |
|---|---|
| off W2 `assert s[..\|s\|] == s;` | ✗ invariant on entry `invariant LastEven(d, s[..i]) == LastEven(d, s)` |
| off W2 `invariant LastEven(d, s[..i]) == LastEven(d, s)` | ✗ postcondition `ensures v == LastEven(d, s)` |
| probe `assert LastEven(d, s[..i + 1]) == LastEven(d, s);` | ✓ known |
| probe `assert LastEven(d, s[..i]) == LastEven(d, s);` | ✗ unknown |
| off W2 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant LastEven(d, s[..i]) == LastEven(d, s)` · ✗ postcondition `ensures v == LastEven(d, s)` |
| off W2 `LastEvenSnoc(d, s[..i], s[i]);` | ✗ invariant maintained `invariant LastEven(d, s[..i]) == LastEven(d, s)` · ✗ postcondition `ensures v == LastEven(d, s)` |

`Load` needs both kinds of invariant: R4's (nothing scanned so far matches) for the first
postcondition, and W2's for the second.

## Traps

- **Scanning from the oldest store returns a stale value.** A younger store to the same address may
  follow, so both postconditions fail at the `return` inside the loop. Going forward is right only if
  you scan the whole buffer and keep the last match; that verifies too, with more work in the
  invariants.
- **Keep `{:induction false}` on the helper lemma.** With a plain `lemma`, Dafny's own induction is on
  as well, and with `decreases |buf|` written the correct two-line body ends in "Verification out of
  resource". (Without the `decreases` line the plain lemma happens to verify. With
  `{:induction false}` the lemma verifies either way.)
- **The helper is about every memory `m`.** `Apply` recurses on an updated memory. A recursive call
  with the old `m` gives a hypothesis about the wrong map.
- **Peel the same end as `Apply`.** A recursive call on the buffer without its *last* store does not
  match `Apply`'s recursion, and the postcondition still fails.
- **The invariant is about the key `a`, not the whole map.** `Apply(…) == View(c)` breaks at the first
  skipped store, which changes the map at its own address (R6).
- **Call the helper before the `if`.** The `return` inside the `if` needs it as well.
- **`return View(c)[a];` is rejected before verification:** "a call to a ghost function is allowed only
  in specification contexts".
- **One missing invariant, one error.** Several `return`s may fail the same `ensures`, but Dafny may
  report only one of them. Read the related location (which `ensures`), not only the `return`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct along a front-peeling fold | `L(<the fold's new accumulator>, s[1..]);` in `if \|s\| > 0 { … }` | R1 |
| connect `s + [d]` without its front to the hypothesis | `assert (s + [d])[1..] == s[1..] + [d];` | R2 |
| what one more element on the END does to a front-peeling fold | `lemma {:induction false}` with the body of W1 | W1 |
| use a lemma in a method | call it before the line that needs it | R3 |
| scan from the last entry to the first | `for i := \|s\| downto 0 invariant … { … }` | R4 |
| "nothing seen so far matches" | `invariant forall j :: i <= j < \|s\| ==> …` | R4 |
| start a loop over `s[..i]` at the end | `assert s[..\|s\|] == s;` before the loop | R5 |
| split off the last element of a slice | `assert s[..i + 1] == s[..i] + [s[i]];` | R5 |
| a lookup survives an update at another key | nothing: known when the keys differ | R6 |
| "the rest gives the same answer as the whole" | `invariant F(s[..i]) == F(s)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

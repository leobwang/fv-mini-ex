# M289 · A write-back cache refines memory: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, sequences. **New
here:** splitting an address with `/` and `%`, a machine step written as one function (`var … ;`,
`if … then … else`), updating sequences and records in place, returning a pair, tests that are
lemmas with an empty body, and a lemma that returns a counterexample.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M289` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in this exercise the error sits on a test lemma's `{`, and the related location is the test clause that your function breaks | fix the function, not the lemma; take the clauses of `FillOk` and `FillFrame` first |
| the same, with a second related location inside `Hit`, `Inv` or `WF` | which part of that predicate is false after your step | the field of the new line that this part reads |
| index out of range | an index is not known to be in `0 .. \|s\| - 1` | an address rebuilt from the wrong parts (R1), or a missing guard (R3) |
| function precondition could not be proved | a function is applied where its `requires` (here `WF`) is not known | the state you built has a wrong size or tag |
| out-parameter 'a', which is subject to definite-assignment rules, might be uninitialized at this return point | the lemma ends without assigning its result | assign it (R6) |
| a call to a ghost function is allowed only in specification contexts | your code calls `View` | read the cache line instead |

---

## Part 1 · `Fill`

Statement: return the state in which address `a` is a hit. If `a` already hits, that is `s`. If not,
the line at `Idx(a)` is replaced, and the line that was there (the **victim**) may hold the only
copy of a word. The tests: `FillOk` (the CPU sees no change, `Inv` is kept, `a` hits, a newly loaded
line is clean) and `FillFrame` (the other lines, the other words of memory, and memory itself when
there is nothing to write back, stay as they were).

**R1 · `n / 5`, `n % 5`** changes the **context**: the verifier knows `(n / 5) * 5 + n % 5 == n` and
`0 <= n % 5 < 5` with no step. The two parts together identify `n`; one part alone does not.
Rebuilding a number from two parts is in range only if both parts are. Placeholders: 3 floors of 5
rooms, a list `names` of 15 entries.

| Experiment | Verifier |
|---|---|
| off R1 `requires 0 <= floor < 3` | ✗ index `names[floor * 5 + door]` |
| probe `assert (n / 5) * 5 + n % 5 == n;` | ✓ known |
| probe `assert m % 5 == n % 5 ==> m == n;` | ✗ unknown |
| probe `assert m % 5 == n % 5 && m / 5 == n / 5 ==> m == n;` | ✓ known |

**R2 · `s[i := v]`** changes the **context**: a new sequence of the same length, with `v` at `i` and
every other element as in `s`. `s` itself does not change. It adds the goal that `i` is in range.
Placeholders: `accounts: seq<int>`, an index `i`, an amount.

| Experiment | Verifier |
|---|---|
| off R2 `[i := accounts[i] + amount]` | ✗ postcondition `ensures Deposit(accounts, i, amount)[i] == accounts[i] + amount` |
| probe `assert \|Deposit(accounts, i, amount)\| == \|accounts\|;` | ✓ known |
| probe `assert j != i ==> Deposit(accounts, i, amount)[j] == accounts[j];` | ✓ known |
| probe `assert Deposit(accounts, i, amount)[j] == accounts[j];` | ✗ unknown |

**R3 · `var x := e;` and `if c then e1 else e2` in a function** change the **context**. A function
body is one expression. `var x := e;` names a value for the rest of it; `if` always has both arms,
with `c` known in `e1` and `!c` in `e2`. In `A && B`, `A` is known while `B` is checked.
Placeholders: `shelf: seq<int>` of item counts, a shelf number `i`.

| Experiment | Verifier |
|---|---|
| off R3 `&& 0 <= i < \|shelf\|` | ✗ index `&& shelf[i] > 0` |
| probe `assert left >= 0;` | ✓ known |
| probe `assert shelf[i] <= 0;` | ✗ unknown |

The last probe also gives "index out of range": in the `else` arm only "`i` is no shelf, **or** it is
empty" is known.

**R4 · `d.(f := e)`** changes the **context**: a new record whose field `f` is `e` and whose other
fields are `d`'s. For a field that is a sequence of records, build from the inside out: the new
element, then the sequence (R2), then the record. Placeholders: `Room(seats, count)`,
`Seat(taken, guest)`.

| Experiment | Verifier |
|---|---|
| off R4 `count := r.count + 1,` | ✗ postcondition `ensures Sit(r, i, g).count == r.count + 1` |
| probe `assert Sit(r, i, g).seats[i] == Seat(true, g);` | ✓ known |
| probe `assert j != i ==> Sit(r, i, g).seats[j] == r.seats[j];` | ✓ known |

**W1 · R2 + R3 + R4:** a counter bank with one pending entry. `base` holds six counters, and the
additions to counter `key` wait in `pend`. `Totals(b)` is the **abstraction function**: it computes
from the state what a user sees, pending additions included. When another counter is used, the old
entry must first be settled in *its own* place, or its additions are lost and `Totals` changes.

| Experiment | Verifier |
|---|---|
| off W1 `[b.key := b.base[b.key] + b.pend]` | ✗ postcondition `ensures Totals(Add(b, k, d)) == Totals(b)[k := Totals(b)[k] + d]` |
| probe `assert Add(b, k, d).base == b.base;` | ✗ unknown |
| probe `assert k == b.key ==> Add(b, k, d).base == b.base;` | ✓ known |

The two probes show what "pending" means: `base` stays the same as long as the same counter is used.
A cache differs from this bank in two ways: it has several lines, and a line may have nothing to
settle.

## Part 2 · `Read`

Statement: return the word the CPU sees at `a`, and the state after `a` was made a hit. `ReadOk`
asks that the word is `View(s)[a]` and that the state is `Fill(s, a)`.

**R5 · `(v, d)`, and tests with an empty body.** A function returns a pair with type `(V, D)`;
`.0` and `.1` select the parts. A test about it is a lemma with body `{ }`: the verifier unfolds the
function's body in the **goal**, and the test's `requires` is the **context**. If the function
trusts a stored value, the test needs the invariant that makes it trustworthy. Placeholders:
`Memo(x, ok, sq)` remembers `x * x` in `sq` once `ok` holds; `Honest(m)` says that `sq` is right.

| Experiment | Verifier |
|---|---|
| off R5 `requires Honest(m)` | ✗ postcondition `ensures Get(m).0 == m.x * m.x` |
| probe `assert Get(m).1.ok;` | ✓ known |
| probe `assert Honest(Get(m).1);` | ✓ known |
| probe `assert Get(m).1 == m;` | ✗ unknown |

## Part 3 · `Write`

Statement: store `v` at `a` in the cache only. `WriteOk` asks that the CPU then sees
`View(s)[a := v]`, that `Inv` holds, that memory is what `Fill(s, a)` left, and that `a`'s line is
marked dirty, even when `v` happens to equal the word in memory. It needs no new entry: name the
state after `Fill` (R3), then replace one line in it (R2 inside R4). Before you choose the line's
fields, read `Inv` again and ask which lines it speaks about.

## Part 4 · `StaleCleanLine`

Statement: give one state `s` that satisfies `WF` and two addresses `a`, `b` such that `Fill(s, a)`
changes what the CPU sees at `b`. `FillOk` says that this cannot happen from a state with `Inv`, so
your `s` must break `Inv`.

**R6 · `lemma L() returns (x: T) ensures P(x)`** changes the **goal**: not "for all" but "here is
one". The body assigns concrete values and the verifier evaluates `P` at them; it does not search
for them. A sequence is written `[e0, e1, e2]` or `seq(n, i => e)`. Placeholders: `s: seq<int>`, an
index `k`, such that setting `s[k]` to 0 makes a difference.

| Experiment | Verifier |
|---|---|
| off R6 `s := seq(3, _ => 2);` | ✗ postcondition `ensures \|s\| == 3 && 0 <= k < 3 && s[k := 0][k] != s[k]` |
| probe `assert s == [2, 2, 2];` | ✓ known |
| probe `assert seq(3, _ => 0)[k := 0][k] != seq(3, _ => 0)[k];` | ✗ unknown |

**W2 · R4 + R5 + R6:** why a test needs its invariant. `Val(m)` is what a user of the memo sees and
`Forget(m)` drops the remembered square. For an honest memo nothing changes. A memo that claims to be
right and is not shows the difference.

| Experiment | Verifier |
|---|---|
| off W2 `requires Honest(m)` | ✗ postcondition `ensures Val(Forget(m)) == Val(m)` |
| off W2 `m := Memo(2, true, 5);` | ✗ postcondition `ensures Val(Forget(m)) != Val(m)` |
| probe `assert !Honest(m);` | ✓ known |
| probe `assert Val(m) == 5 && Val(Forget(m)) == 4;` | ✓ known |
| probe `assert Val(Forget(Memo(2, false, 5))) != Val(Memo(2, false, 5));` | ✗ unknown |

The last probe has a wrong `sq` too, but `ok` is false, so nobody reads it: breaking a field that
is not looked at shows nothing.

## Traps

- **The errors are on the tests, the mistakes in your functions.** The test lemmas have empty bodies
  and are frozen. `Read` and `Write` call `Fill`, so a wrong `Fill` also breaks `ReadOk` and
  `WriteOk`: repair `FillOk` and `FillFrame` first.
- **`old` is a keyword.** `var old := s.lines[i];` gives "invalid CasePattern". Use another name.
- **No statements in a function.** `t.lines[Idx(a)] := …;` gives "rbrace expected", and
  `t.(lines[Idx(a)] := …)` gives "gets expected". Write the new sequence inside the record update
  (R4). An `if` without `else` gives "else expected".
- **`View` is ghost.** `(View(s)[a], t)` in `Read` is rejected before verification. The word is in
  the cache line once `a` hits.
- **A dirty bit on an invalid line means nothing.** `WF` allows a line that is invalid and dirty. Ask
  what such a line holds before you use it.
- **`Inv` is silent about dirty lines.** It does not say that their data is in memory. That is what
  makes a fast store legal, and what makes an eviction dangerous.
- **`Inv` is needed.** `FillFrame` starts from `WF` alone, the other tests from `Inv`.
  `StaleCleanLine` shows what goes wrong without it.
- **Two addresses in different lines never meet.** In `StaleCleanLine`, a `b` in another line than
  `a` is not touched by `Fill(s, a)`.
- **"Could not be proved" does not mean the test is false.** Here, though, the solution needs no
  `assert`: if a test fails, look for a mistake in the function first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split a number, put it together again | `n / 5`, `n % 5`, `q * 5 + r` | R1 |
| replace one element of a sequence | `s[i := v]` | R2 |
| name a part of a function's result | `var x := e;` then the rest of the expression | R3 |
| choose between two results | `if c then e1 else e2` | R3 |
| replace fields of a record | `d.(f := e, g := e2)` | R4 |
| replace one element of a sequence inside a record | `r.(seats := r.seats[i := e])` | R2, R4 |
| settle the old entry before a new one replaces it | update the old entry's own place first | W1 |
| return a value and a new state | `(v, d)`, read with `.0`, `.1` | R5 |
| give a counterexample | assign the out-parameters: `s, k := …, …;` | R6 |
| a constant sequence of length n | `seq(n, _ => e)` | R6 |
| show that an invariant is needed | a state that breaks it, in a field that is read | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

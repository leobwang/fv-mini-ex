# M253 · ext4 orphan chain: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `while` and `for` loops with
invariants, sequences, maps (`k in m`, `m[k]`), sets (`{}`, `s + {x}`), datatypes, and ghost
parameters (E047: a `ghost` parameter is visible to the verifier and erased at run time). **New
here:** a ghost index pinned to a pointer that walks a linked list, a `decreases` clause measured on
a ghost list, a set-comprehension accumulator, induction on an index in a helper lemma, the
`forall` statement with sequence extensionality, and naming a term so that a `forall` fact applies
to it.

**The model.** ext4 deletes a file in two steps: `unlink` removes its last name, and the inode is
freed only when the last process that has it open closes it. An inode that is unlinked and still
open is an **orphan**. Open counts live in memory and a crash loses them, so ext4 also chains the
orphans together on disk: the superblock field `s_last_orphan` names the first orphan, and each
orphan's inode stores the number of the next one. Mounting after a crash walks this chain and frees
every orphan on it. In the exercise, `type Ino = nat` is an inode number and `const NONE: Ino := 0`
ends the chain (ext4 never uses inode 0). `OrphanList(head, next)` is the on-disk state: `head` is
`s_last_orphan`, and `next[i]` is the link stored in orphan `i`'s inode. `Chain(o, c)` says the
sequence `c` lists the orphans of `o` in order: `head` is `c[0]` (or `NONE` when `c` is empty),
every orphan is a key of `next` and is not `NONE`, `next[c[k]] == c[k + 1]`, the last orphan links to
`NONE`, and no orphan appears twice. That last rule follows from the others (a repeated orphan
would send the list round a loop that never reaches `NONE`), and neither proof uses it. The crash
is implicit: what survives is exactly this on-disk state, and recovery is a function of it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M253` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end) the known facts do not give the `ensures` | an invariant that carries the fact out of the loop (R3), or the missing lemma call or assert (R4, R5, R6) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next pass | a stronger invariant: in the exercise, the pin that says where `cur` is (R1) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | check it at `k = 0`, including the empty list |
| cannot prove termination; try supplying a decreases clause for the loop | the measure Dafny guessed from the guard does not go down (from `cur != NONE` it guesses `cur` itself, and a link may lead to a larger number), or the guard (`cur in m`) gives it none | `decreases` on the ghost count of what is left (R2) |
| decreases expression might not decrease | the measure stays the same on some pass | move the ghost index with the pointer (`k := k + 1`, R1) |
| decreases expression must be bounded below by 0 at end of loop iteration | the measure `\|t\| - k` may be negative | an invariant that bounds the index (R1) |
| index out of range | `c[j]` with `j` not known to be below `\|c\|` | a bound invariant `k <= \|c\|` |
| element might not be in domain | `m[x]` with `x in m` not known | the pin: it makes `cur` an element of the list, and every element is a key |
| assertion might not hold | the asserted fact is not known there | the step that supplies it (in Part 2, the `forall` of R5 first) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` (for example an empty body `{ }`) | call the index lemma inside it: `{ L(i); }` (R5) |
| out-parameter 'found', which is subject to definite-assignment rules, might be uninitialized at this return point | some path reaches the end of the method without assigning `found` (the untouched stub does this) | start with `found := {};` |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | a loop or `if` whose guard reads ghost data (`for i := 0 to \|c\|`, `while k < \|c\|`) assigns compiled variables (rejected before verification) | let the compiled data drive the loop (`while cur != NONE`); ghost data goes in invariants and `decreases` |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'j' | an untyped `j` bounded only by `j < k` may be any negative `int` (rejected before verification) | type it: `set j: nat \| j < k :: …` |

---

## Part 1 · `Recover`

Statement: return the set of the orphans, `set k: nat | k < |c| :: c[k]` (the values `c[k]` for
every position `k` of `c`). The code may not read `c`: it is a ghost parameter that only tells the
verifier what the chain looks like. So the code does what mount does: start at `head`, follow
`next` until it reaches `NONE`, and collect what it passes. The ghost list is used three times: to
say where the pointer is (R1), to prove that the walk ends (R2), and to state what has been
collected so far (R3).

### Where the pointer is

**R1 · a ghost index pinned to a pointer: `ghost var k` with `invariant k < |t| && cur == t[k]`**
changes the **goal list**. The code follows links (`cur := g.behind[cur]`) and never sees the list
`t`, so it has no position to count. The ghost index `k` is that position, for the verifier only.
It moves with the pointer (`k := k + 1` next to `cur := …`), and the invariant pins `cur` to the
`k`-th element. After that, every fact about `t` at `k` is a fact about `cur`: in the body,
`cur in g.behind` means `cur` is not the last dancer, so `k + 1 < |t|`; after the loop,
`cur !in g.behind` means `k` is the last position. Compiled code may not read `k` or `t`. The
guide's conga line has no stop value, so the loop stops **at** the last element and the pin needs
one case. The exercise's chain ends in `NONE` and the loop runs **past** the last orphan, so its pin
needs a second case: `cur == NONE` when `k == |c|`. Placeholders: the conga line `g` (leader,
`behind` map) and its ghost list `t`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant k < \|t\| && cur == t[k]` | ✗ postcondition `ensures cur == t[\|t\| - 1]` · ✗ termination `decreases \|t\| - k` |
| probe `assert k + 1 < \|t\|;` | ✓ known |
| off R1 `k := k + 1;` | ✗ termination `while cur in g.behind` |
| probe `assert k == \|t\| - 1;` | ✓ known |

Without the pin, the measure `|t| - k` is not known to stay `>= 0` ("bounded below by 0"). Without
`k := k + 1`, the measure does not go down ("might not decrease").

### The walk ends

**R2 · `decreases |t| - n` on a walk over links** changes the **goal list**: every pass must make
`|t| - n` smaller and keep it `>= 0`. With no `decreases`, Dafny guesses a measure from the guard:
`n - i` from `i < n`, the distance between the two sides from `i != n`, and nothing from
`cur in g.behind`. From the exercise's `cur != NONE` it guesses `cur` itself, which is useless: a
link may lead to a larger inode number, so the guess need not go down ("cannot prove
termination"). Nothing compiled bounds the walk either: a corrupted map could link elements in a
circle. The ghost list says the walk ends, and the measure counts the elements not reached yet. A
ghost expression is allowed in `decreases`. Here the index `n` is compiled because the count is
the answer; with a ghost index (R1, the exercise) the clause is the same. Placeholders: `g`, `t`,
the count `n`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|t\| - n` | ✗ termination `while cur in g.behind` |
| probe `assert n < \|t\|;` | ✓ known |

### What has been collected

**R3 · a set-comprehension accumulator `invariant s == set j: nat | j < i :: F(j)`** changes the
**goal list**. `s` is the set of the values `F(j)` at the positions already read. At `i = 0` the set
is empty. One pass adds `{F(i)}`, and the verifier sees by itself that the comprehension up to
`i + 1` is the one up to `i` plus `{F(i)}` (the probe), so the body needs no assert. At the end `i`
is the length, and the invariant is the `ensures`. Write `j: nat`: an untyped `j` bounded only by
`j < i` is rejected before verification ("the result of a set comprehension must be finite").
Placeholders: `a: seq<int>`, `F(j) = a[j] * a[j]`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant s == set j: nat \| j < i :: a[j] * a[j]` | ✗ postcondition `ensures s == set j: nat \| j < \|a\| :: a[j] * a[j]` |
| probe `assert (set j: nat \| j < i + 1 :: a[j] * a[j]) == (set j: nat \| j < i :: a[j] * a[j]) + {a[i] * a[i]};` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** the set of the even-numbered dancers. The ghost index is pinned to `cur`
(R1), the measure is R2's, and the accumulator is R3's with a filter (`t[j] % 2 == 0`). The loop
stops at the last dancer before handling it, so the last dancer is handled after the loop.

| Experiment | Verifier |
|---|---|
| off W1 `invariant s == set j: nat \| j < k && t[j] % 2 == 0 :: t[j]` | ✗ postcondition `ensures s == set j: nat \| j < \|t\| && t[j] % 2 == 0 :: t[j]` |
| off W1 `if cur % 2 == 0 { s := s + {cur}; }` | ✗ postcondition `ensures s == set j: nat \| j < \|t\| && t[j] % 2 == 0 :: t[j]` |

The exercise differs in three places. Its loop runs past the last orphan to `NONE`, so nothing is
left to do after the loop. Its pin needs the `NONE` case (R1). It collects every element, with no
filter.

## Part 2 · `ChainUnique`

Statement: if `c1` and `c2` are both chains of the same `o`, then `c1 == c2`. So each disk state
has exactly one chain. `Recover`'s code reads only the disk anyway; what this adds is that its
`ensures`, which is stated through the ghost `c`, names one set for each disk.
The proof has two halves. The sequences agree at every index both have (by induction on the
index, in a helper lemma of your own, R4, called everywhere at once with R5). And their lengths
are equal: a shorter chain would end in `NONE` where the longer one goes on (R6).

### Induction on an index

**R4 · induction on an index: the recursive call `if i > 0 { R4_index(a, i - 1); }`** changes the
**context**. Suppose a fact about `a[i]` follows from a rule that links each element to the one
before it (`a[k + 1] == a[k] + 2`). Then it needs every step from `a[0]` up to `a[i]`. The call gives
the fact at `i - 1` (the induction hypothesis), and the rule at `k = i - 1` turns it into the fact
at `i`. The lemma carries `{:induction false}`, so Dafny does not do this induction by itself and the
call is what proves it. In the exercise the rule is the link `next[c[k]] == c[k + 1]`, applied in
both chains. Placeholders: `a: seq<int>` with `a[0] == 0`, the index `i`.

| Experiment | Verifier |
|---|---|
| off R4 `if i > 0 { R4_index(a, i - 1); }` | ✗ postcondition `ensures a[i] == 2 * i` |

### Every index at once, then equality

**R5 · `forall i: nat | R(i) ensures P(i) { L(i); }`** changes the **context**. It calls the lemma at
every `i` at once, and afterwards `forall i: nat :: R(i) ==> P(i)` is known (the probe before it
fails). Two sequences of the same length that agree at every index are equal, and the verifier
takes that extensionality step by itself once the pointwise fact is known. So an `ensures` of the
form `s == t` needs only the lengths and the `forall`. Placeholders: `a` as in R4, the lemma
`R4_index`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i: nat :: i < \|a\| ==> a[i] == 2 * i;` | ✗ unknown |
| off R5 `forall i: nat \| i < \|a\| ensures a[i] == 2 * i { R4_index(a, i); }` | ✗ postcondition `ensures a == seq(\|a\|, i => 2 * i)` |

### Naming a term

**R6 · `assert g.behind[t[n]] == t[n + 1];` (naming a term)** changes the **context**. The verifier
applies a `forall` fact only to terms that already occur in the proof. Here `t[n + 1]` occurs
nowhere, so "every dancer's number is positive" is never applied to it, and the `ensures` stays
unknown (the probe). The assert names `t[n + 1]`. `Line`'s link rule proves the assert, and then the
positivity fact applies at `n + 1`. In the exercise the unnamed term is the longer chain's orphan
just past the end of the shorter chain: "no orphan is `NONE`" must be applied to it. Placeholders:
`g`, `t`, a position `n` with `n + 1 < |t|`.

| Experiment | Verifier |
|---|---|
| probe `assert g.behind[t[n]] > 0;` | ✗ unknown |
| off R6 `assert g.behind[t[n]] == t[n + 1];` | ✗ postcondition `ensures g.behind[t[n]] > 0` |

### Worked combination

**W2 · R4 + R5:** a countdown `n, n - 1, …, 0` is exactly `seq(n + 1, i => n - i)`. The index lemma
is R4's, with the rule `s[k + 1] == s[k] - 1`, and the `forall` is R5's. Here the length needs no
extra step. The `forall` fact at the last index, with `s[|s| - 1] == 0`, gives `|s| == n + 1`. The
probe before the `forall` shows that the length was not known.

| Experiment | Verifier |
|---|---|
| off W2 `if i > 0 { W2_index(s, n, i - 1); }` | ✗ postcondition `ensures s[i] == n - i` |
| probe `assert \|s\| == n + 1;` | ✗ unknown |
| off W2 `forall i: nat \| i < \|s\| ensures s[i] == n - i { W2_index(s, n, i); }` | ✗ postcondition `ensures s == seq(n + 1, i => n - i)` |

In the exercise the two lengths come from no formula. They need the contradiction of R6: the
shorter chain's last orphan links to `NONE`, while in the longer chain the same orphan links to a
real orphan.

## Traps

- **`c` is ghost.** A loop driven by it, such as `for i := 0 to |c| { found := found + {c[i]}; }` or
  `while k < |c|` with a ghost `k`, is rejected before verification: "assignment to non-ghost
  variable is not allowed in this context, because the statement is in a ghost context". The
  compiled pointer drives the loop (`while cur != NONE`), and `c` and `k` belong in invariants and
  `decreases`.
- **A recursive walk skips the exercise.** `Recover` can call itself on the list that starts at the
  second orphan (`head` replaced by `next[head]`, ghost list `c[1..]`) after a learner line
  `decreases |c|`. That verifies with no invariant at all, and `./check` passes it: the checker
  cannot forbid recursion. The GOAL's "one while loop, no recursion" is on you. Mount walks the list
  in a loop with constant stack, and the point of Part 1 is the pin (R1) and the measure (R2).
- **The pin needs its `NONE` case.** R1's one-case form `k < |c| && cur == c[k]` is false on entry
  when the chain is empty, and false after the last orphan: "could not be proved on entry" and
  "not maintained". The half form `k < |c| ==> cur == c[k]` says nothing once `k == |c|`, so in the
  body `k < |c|` is unknown: "not maintained" on the bound `k <= |c|`, and "element might not be in
  domain" on `o.next[cur]`. Write both cases: `cur == (if k < |c| then c[k] else NONE)`.
- **No `decreases`, no termination.** Without it, Dafny reports "cannot prove termination" on
  `while cur != NONE`: its own guess from the guard, `cur`, need not go down along a link. This is
  not a bug in the walk. Only the ghost chain shows that the links do not loop forever.
- **The ghost index must move.** Forgetting `k := k + 1` gives "decreases expression might not
  decrease", not an invariant error.
- **Type the comprehension's variable.** `set j | j < k :: c[j]` is rejected ("must be finite");
  write `set j: nat | j < k :: c[j]`.
- **The helper lemma needs the recursive call.** Dafny does not prove the "agree at index `i`"
  lemma by automatic induction (its empty body fails, with or without `{:induction false}`). Give it
  `{:induction false}` anyway, so you know the call is what proves it.
- **Pointwise agreement is not enough.** Without the two length asserts, `c1 == c2` stays unproved:
  the verifier never looks at the orphan just past the shorter chain (R6). Without the `forall`,
  the length asserts themselves fail, because they need the agreement at the last common index.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the position of a pointer in a ghost list | `ghost var k: nat := 0;` … `k := k + 1;` next to the pointer step | R1 |
| pin the pointer to the list, with a stop value | `invariant cur == (if k < \|c\| then c[k] else NONE)` plus `invariant k <= \|c\|` | R1 |
| termination of a walk over links | `decreases \|c\| - k` (a ghost measure is allowed) | R2 |
| "the set of what I have read" | `invariant s == set j: nat \| j < k :: c[j]`, and `s := s + {x};` in the body | R3 |
| induction on an index | `lemma {:induction false} L(…, i: nat) … { if i > 0 { L(…, i - 1); } }` | R4 |
| a lemma at every index at once | `forall i: nat \| i < \|s\| ensures P(i) { L(i); }` | R5 |
| `s == t` from pointwise equality | equal lengths + `forall i … s[i] == t[i]`; the verifier does the rest | R5 |
| make a `forall` fact apply to a term | `assert` a fact that mentions the term (`assert m[t[n]] == t[n + 1];`) | R6 |
| a ghost list the code may not read | a `ghost` parameter; it may appear in `requires`, invariants and `decreases` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

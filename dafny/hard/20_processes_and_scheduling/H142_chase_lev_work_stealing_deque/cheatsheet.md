# H142 · Chase-Lev work-stealing deque under SC: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn_…** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes with discriminators
(`o.P3?`) and destructors (`o.b`), datatype update `d.(f := v)`, maps and map update
`m[k := v]`, sequences, slices and multisets, `forall` statements, `while` loops with
invariants; a protocol as ghost predicates `Init`/`Next`/`IsTrace` with an inductive invariant
stronger than the safety property, and induction along a trace (M244, H141). **New here:** two
threads whose program counters (pcs: the step each thread runs next) carry local snapshots that
go stale; compare-and-swap as one atomic conditional
step; a recursive multiset over an index range of a map, which unfolds at one end only; the
lemma that peels its other end, and a frame lemma for writes outside the range; multiset
counting (no duplicates from "each id at most once"); splitting a proof into one lemma per step
when one lemma is too big for the resource limit; a ghost `while` loop inside a lemma as the
trace induction; and designing an invariant that says what each stale snapshot still
guarantees.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location (the `ensures`, the `requires`, or the conjunct of a predicate that could not be
proved). Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny H142` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the conjunct) | on the path ending at the marked line (a lemma's `{`, an `if` line, `} else if …`), what the verifier knows does not give that conjunct | an Inv conjunct, or the lemma call or `assert` that supplies the fact on that path |
| a precondition for this call could not be proved (+ related location: the `requires`, then the conjunct) | the caller does not know the callee's `requires` there | an invariant or an earlier call that gives it (WindowLow's `lo < hi` comes from Inv's race conjunct) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the arbitrary value | a lemma call at the value, or the split `assert` (R5, R6) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | the step lemma on the pair `(tr[k - 1], tr[k])` in the body |
| index out of range | an index (here `tr[i]` in an invariant) is not known to be in bounds | the bound invariant `k <= \|tr\|` |
| Verification out of resource (L) | lemma `L` is too big for the resource limit: too many cases, each unfolding recursive functions | move the expensive cases into their own lemmas and call them from `L` |

---

## Part 1 · `Inv`

**The domain.** A work-stealing scheduler (Cilk, Rust's rayon, Java's fork/join) gives each CPU a
deque of ready tasks. The owner pushes and pops at the *bottom*, like a stack, so it runs the task
it spawned last, with warm caches. An idle CPU, the *thief*, steals from the *top*, the oldest
task. Owner and thief touch different ends, so the owner's common case, with at least two tasks in
the deque, needs no lock and no compare-and-swap; every successful steal does one. Owner and thief
compete only when one task is left. Chase and Lev's deque (2005), in the C11 form of Le, Pop,
Cohen and Zappa Nardelli (PPoPP 2013), settles that race with a single compare-and-swap (CAS) on
`top`. `CAS(top, t, t + 1)` checks, atomically, that `top` still equals the `t` the thread read
earlier; if so it writes `t + 1` and succeeds, otherwise it changes nothing and fails.

The pop lowers `bottom` *before* it reads `top` (P1, then P2). A thief that reads `bottom` after
P1 sees the smaller value and does not go for index `b`; a thief that read it before may still be
heading for `b`. When the owner then sees `t < b`, at least two tasks were there. Its `t` is only
a snapshot: thieves can go on past it and take tasks up to index `b - 1`. But they cannot win `b`.
To win `b`, a steal must read `top == b`; at P2 `top` was still below `b`, so that steal reads
`bottom` after P1, sees `bottom == b`, and gives up. So the owner takes `b` with no CAS. When it
sees `t == b`, `b` is the last task and both may want it: whoever's CAS moves `top` from `b` to
`b + 1` first wins, and the other's CAS fails. The real code needs a sequentially consistent fence
between P1 and P2; this exercise assumes sequential consistency throughout, so that fence is
implicit.

**The model.** Each pc names the step its thread runs next and carries the values it has read:
`P3(b, t)` is an owner about to run P3 having read `b` and `t`; `S4(t, x)` is a thief about to run
its CAS having read `t` and `x`. A snapshot goes **stale**: `top` can grow after the thread read
it. Stale does not mean useless: `top` only grows, so an old value still says something about the
current one, and a CAS on a `t` that `top` has left behind simply fails. The ghost `next` and
`taken` exist only for the statement (fresh ids, every successful take).

Statement: write the inductive invariant. `Safety` is not inductive: its nothing-lost part
constrains only states where both threads are idle, and no part says what a thread at S4 will
take. Inv says what each snapshot still guarantees, and keeps a conservation law at every state,
not only at idle ones. The SKELETON lists the roles, not the formulas. Two are the heart of it,
and both depend on the owner's pc: where the live window **ends** while the owner is inside a pop
(P1 has already lowered `bottom`, but the task at `b` is not taken yet), and the **race**, what a
thief whose CAS would succeed now may aim at. To find them, run the last-element race by hand
(hint H1), write down each state, and ask of each: is index `b` still live, and who can still win
it?

Dafny proves `Init ==> Inv` by itself once the roles are right (no lemma needed); InvSafety turns
Inv into Safety.

## Part 2 · `WindowLow`

Statement: `Window(buf, lo, hi)` is `{Get(buf, lo)}` plus `Window(buf, lo + 1, hi)` for
`lo < hi`: the window peeled at its low end, where the thief takes.

**R1 · a recursive function over an index range** changes the **context** at the end it peels.
`Books(m, lo, hi)` (the guide's `Window`) is defined from `Books(m, lo, hi - 1)` and slot
`hi - 1`, so that equation is known with no step, and a one-slot range unfolds twice, to its one
book. The other end, slot `lo`, is not known: a proof that takes from the low end needs a lemma
(R2). In the exercise the Pop3 helper states the one-slot window as an `assert`: in a small lemma
like `R1_ends` Dafny unfolds it alone, but inside a lemma as big as Pop3's it does not.
Placeholders: the guide's shelf `m: map<int, int>` with `BookAt(m, j)` (0 for an empty slot),
`lo < hi`.

| Experiment | Verifier |
|---|---|
| probe `assert Books(m, lo, hi) == Books(m, lo, hi - 1) + multiset{BookAt(m, hi - 1)};` | ✓ known |
| probe `assert Books(m, lo, lo + 1) == multiset{BookAt(m, lo)};` | ✓ known |
| probe `assert Books(m, lo, hi) == multiset{BookAt(m, lo)} + Books(m, lo + 1, hi);` | ✗ unknown |

**R2 · a recursive lemma call on a smaller range** changes the **context**: the lemma's own
`ensures` at `(lo, hi - 1)` becomes known, the induction hypothesis. Both sides of the goal then
unfold at `hi - 1` (R1) and match. `decreases hi - lo` names what gets smaller; Dafny does not find
this induction by itself (without the call the lemma fails). Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| off R2 `R2_front(m, lo, hi - 1);` | ✗ postcondition `ensures Books(m, lo, hi) == multiset{BookAt(m, lo)} + Books(m, lo + 1, hi)` |

## Part 3 · `OwnerStep`

Statement: every owner step keeps Inv. Only Push and Pop3 move the window; Pop1, Pop2 and Pop4
change only `bottom` and the owner's pc, and need no step.

**R3 · a frame lemma** changes the **context** where you call it. `R3_frame` says `Books` does not
see slots outside `lo .. hi - 1`. Dafny proves it by its own induction (empty body), but it never
applies it by itself: after a write at slot `hi`, `Books(m[hi := v], lo, hi)` and
`Books(m, lo, hi)` are different terms to it until the call (the probe). In the exercise, Push
writes `buf[bottom]`, just past the window `top .. bottom - 1`: `WindowFrame` at `(top, bottom)`,
then the new task joins at the high end by R1. Placeholders: two shelves `m`, `m'` that agree on
`lo .. hi - 1`; a value `v`.

| Experiment | Verifier |
|---|---|
| probe `assert Books(m[hi := v], lo, hi) == Books(m, lo, hi);` | ✗ unknown |
| off R3 `R3_frame(m, m[hi := v], lo, hi);` | ✗ postcondition `ensures Books(m[hi := v], lo, hi + 1) == Books(m, lo, hi) + multiset{v}` |

**R4 · `multiset(xs + [x])`** changes the **context** with no step: it is `multiset(xs)` plus
`x`, so a take adds exactly one to the count of the id taken. That is why the conservation
conjunct survives a take with no help once the window side is right. Placeholders:
`xs: seq<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(xs + [x]) == multiset(xs) + multiset{x};` | ✓ known |
| probe `assert multiset(xs + [x])[x] == multiset(xs)[x] + 1;` | ✓ known |

**One lemma per expensive step.** Each step lemma unfolds Inv twice (before and after), with
`Window` and `Ids` inside. Five owner steps, each with its own cases, are one proof obligation
for the verifier if they share a lemma. With Push's and Pop3's work written straight into
OwnerStep's branches, that obligation runs out of resource with the solution's Inv, and takes 6 to
8 of the 10 million resource units allowed with two equivalent ones. The solution keeps
OwnerStep as a dispatcher, `if Push(s, s') { … } else if Pop3(s, s') { … }`, with one helper
lemma per branch; the other steps are proved in OwnerStep itself.

## Part 4 · `ThiefStep`

Statement: every thief step keeps Inv. Only a successful S4 moves the window: `top` goes up by
one, so the window loses its **low** end, the one `Window` does not unfold. That is WindowLow at
`(top, your end)`; its `requires lo < hi` is what the race conjunct gives (the thief aims at a
live task). Steal1 to Steal3 change only the thief's pc, and a failed S4 changes nothing else.
Give S4 its own helper lemma, as in OwnerStep. Inline, ThiefStep still verifies, but its cost
depends on how Inv is written: about 7 of the 10 million resource units with the solution's Inv, 2
to 3 million with equivalent ones. With the helper (solution's Inv), ThiefStep took 0.3 million and
the helper 0.6 million.

### Worked combination

**W1 · R3 + R2 (+ R1, R4):** a library shelf, where a Buy puts book `n + 1` at the right end and a
Lend takes the leftmost book. Each keeps `Counted` ("every bought book is on the shelf or lent,
exactly once"). Buy: the frame lemma for the write just past the shelf (R3), then the new book
joins at the high end by unfolding (R1). Lend: the front lemma (R2), and `lent` grows by one (R4).
These are the exercise's Push and successful S4.

| Experiment | Verifier |
|---|---|
| off W1 `R3_frame(l.m, l'.m, l.lo, l.hi);` | ✗ postcondition `ensures Counted(l')` |
| off W1 `R2_front(l.m, l.lo, l.hi);` | ✗ postcondition `ensures Counted(l')` |

## Part 5 · `InvSafety`

Statement: Inv gives Safety. The idle conjunct follows by itself (your end is `bottom` when the
owner is idle). The other two come from the conservation conjunct (role 7): `taken` is part of
what `Ids(next)` counts, so every id's count in `taken` is at most its count in `Ids(next)`,
which is 1 inside `0 .. next - 1` and 0 outside.

**R5 · `assert xs == xs[..j] + xs[j..];`** changes the **context**: `multiset(xs)` splits into the
counts of the two parts. With `xs[i]` in the first part (`i < j`) and `xs[j]` first in the second,
a value at both positions counts at least twice. Without the split, Dafny does not relate the
count to the two positions. Placeholders: `xs: seq<int>`, `0 <= i < j < |xs|` with
`xs[i] == xs[j]`.

| Experiment | Verifier |
|---|---|
| off R5 `assert xs == xs[..j] + xs[j..];` | ✗ postcondition `ensures multiset(xs)[xs[i]] >= 2` |

**R6 · a lemma about ONE value, called at the value you need,** changes the **context** there.
`R6_count(n, x)` gives the count of `x` in `Bought(n)` (the guide's `Ids`, numbered from 1);
Dafny proves it by its own induction (empty body). A goal such as `1 <= xs[i] <= n` never
mentions the term `Bought(n)[xs[i]]`, so a `forall x` version of the lemma would never be
instantiated there; the call at `xs[i]` puts the fact in. The two failures below are the two
bounds. Placeholders: `xs: seq<int>` with `multiset(xs) <= Bought(n)`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_count(n, xs[i]);` | ✗ postcondition `ensures 1 <= xs[i] <= n` · ✗ postcondition `ensures 1 <= xs[i] <= n` |

### Worked combination

**W2 · R6 + R5:** `Counted` gives "no book lent twice" and "only bought books lent". One `forall`
statement per property, each with its `ensures`. The range: the count lemma at `lent[i]`. No
duplicates: the count lemma at `lent[p]`, then the split at `q`. InvSafety is the same with
`Ids`, `taken` and `next`.

| Experiment | Verifier |
|---|---|
| off W2 `R6_count(l.n, l.lent[i]);` | ✗ forall postcondition `ensures 1 <= l.lent[i] <= l.n` · ✗ forall postcondition `ensures 1 <= l.lent[i] <= l.n` |
| off W2 `R6_count(l.n, l.lent[p]);` | ✗ forall postcondition `ensures l.lent[p] != l.lent[q]` |
| off W2 `assert l.lent == l.lent[..q] + l.lent[q..];` | ✗ forall postcondition `ensures l.lent[p] != l.lent[q]` |

## Part 6 · `Safe`

Statement (the frozen goal): every state of every trace is safe.

**R7 · a `while` loop inside a lemma** changes the **goal list** exactly as in a method: the
invariant must hold on entry and be kept by one pass of the body, and after the loop the
invariant and the negated guard are all that is known. The loop is ghost; it only builds a
proof. Here the invariant carries "every element so far is nonnegative" along a sequence, and the
body links element `k` to element `k - 1`, as the exercise's body links `tr[k]` to `tr[k - 1]` by
a step lemma. The probe shows what the invariant gives inside the body. Placeholders:
`t: seq<int>` with `t[0] >= 0` and each element at least the one before.

| Experiment | Verifier |
|---|---|
| off R7 `invariant forall i :: 0 <= i < k ==> t[i] >= 0` | ✗ postcondition `ensures forall i :: 0 <= i < \|t\| ==> t[i] >= 0` |
| probe `assert k > 0 ==> t[k - 1] >= 0;` | ✓ known |
| off R7 `assert t[k] >= t[k - 1];` | ✗ invariant maintained `invariant forall i :: 0 <= i < k ==> t[i] >= 0` |

### Worked combination

**W3 · R7 + W1 + W2:** no book is ever lent twice, on any run of days. A ghost loop carries
`Counted` along the run: index 0 by itself (the library opens empty), index `j` from index
`j - 1` by the lemma of that day's kind, Buy or Lend. Then a `forall` statement whose body is one
call of W2's lemma turns `Counted` into `Once` at every index. Safe is the same with OwnerStep and
ThiefStep for the two kinds of step, and InvSafety at the end. Without the loop invariant, every
call loses its `requires` (two failures per call with two conjuncts in `Counted`).

| Experiment | Verifier |
|---|---|
| off W3 `invariant forall k :: 0 <= k < j ==> Counted(d[k])` | ✗ precondition `requires Counted(l) && Buy(l, l')` · ✗ precondition `requires Counted(l) && Buy(l, l')` · ✗ precondition `requires Counted(l) && Lend(l, l')` · ✗ precondition `W2_once(d[k]);` · ✗ precondition `W2_once(d[k]);` |
| off W3 `W1_buy(d[j - 1], d[j]);` | ✗ invariant maintained `invariant forall k :: 0 <= k < j ==> Counted(d[k])` |
| off W3 `W1_lend(d[j - 1], d[j]);` | ✗ invariant maintained `invariant forall k :: 0 <= k < j ==> Counted(d[k])` |
| off W3 `W2_once(d[k]);` | ✗ postcondition `ensures forall k :: 0 <= k < \|d\| ==> Once(d[k].lent)` |

## Traps

- **Safety is not inductive.** `Inv := Safety(s)` fails in both step lemmas: Safety says nothing
  about snapshots, so a thief at S4 may hold anything.
- **The window's end is not `bottom` at every pc.** With `bottom` everywhere, P1 alone already
  breaks "top never passes the end" and the conservation conjunct. Check your end at each owner
  pc in turn, also just after the owner's CAS has won.
- **The race conjunct is not the same at every owner pc.** Too strict, and it rejects a state that
  a real run reaches (hint H1 walks to one). Too loose, and an owner that takes `b` with no CAS and
  a thief both get the task at `b`. The step that fails, and the role
  in its related location, say where to look.
- **A snapshot is not the current value.** The owner's `t` at P3 can already be behind `top`: a
  thief may have taken tasks since P2. A conjunct such as "top <= the owner's t" is false in some
  reachable states.
- **`Window` unfolds only at its high end.** Push and the owner's no-CAS take work at the high end
  by themselves; the thief takes at the low end, which needs WindowLow (R1, R2).
- **A lemma Dafny proves alone must still be called.** WindowFrame and IdsCount have empty
  bodies, and do nothing until you call them where the fact is needed (R3, R6).
- **IdsCount for one `x`, not `forall x`.** The `forall` version, called once, leaves InvSafety
  with three "possible violation of postcondition of forall statement" errors: its trigger
  `Ids(n)[x]` never appears in those goals.
- **One lemma per expensive step.** Push's and Pop3's proofs written straight into OwnerStep can
  give "Verification out of resource (OwnerStep)"; whether they do depends on how Inv is written
  (they do with the solution's). Keep OwnerStep and ThiefStep as dispatchers with a
  helper lemma per window-moving step. If your own Inv makes a step lemma run out of resource,
  split it further.
- **No lemma for Init.** `Init ==> Inv` follows by itself; the solution has none.
- **"Never" here, not "eventually".** The theorem says no task is taken twice and none is lost
  while both are idle. It does not say a thief eventually gets work, or that a pop eventually
  returns: those are liveness properties (Lean topics).
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact (often a missing Inv conjunct, or a lemma not called),
  not a bug in the model.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a range function at the end it peels | nothing: `Books(m, lo, hi)` is `Books(m, lo, hi - 1)` plus slot `hi - 1` by itself | R1 |
| the one-slot range in a big proof | `assert Window(buf, b, b + 1) == multiset{Get(buf, b)};` | R1 |
| peel the other end | a lemma with `decreases hi - lo` and the call at `(lo, hi - 1)` | R2 |
| a write outside the range changes nothing | a frame lemma (empty body), called at the range: `WindowFrame(s.buf, s'.buf, s.top, s.bottom);` | R3 |
| a take adds one to the count | nothing: `multiset(xs + [x]) == multiset(xs) + multiset{x}` | R4 |
| two equal entries count twice | `assert xs == xs[..j] + xs[j..];` | R5 |
| the count of one value | a lemma for one `x` (empty body), called at the value: `IdsCount(s.next, s.taken[i]);` | R6 |
| induction along a trace | a ghost `while k < \|tr\|` with `invariant k <= \|tr\|` and `invariant forall i :: 0 <= i < k ==> Inv(tr[i])` | R7, W3 |
| one Next step keeps Inv | `if OwnerNext(tr[k - 1], tr[k]) { OwnerStep(…); } else { ThiefStep(…); }` | W3 |
| a step lemma runs out of resource | one helper lemma per expensive step, called from a dispatcher | |
| every state of a trace is safe | after the loop, `forall i \| 0 <= i < \|tr\| { InvSafety(tr[i]); }` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

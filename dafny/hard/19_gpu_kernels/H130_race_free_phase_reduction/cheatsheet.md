# H130 · Race-free phases are order-independent (GPUVerify reduction): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes, sets and set
comprehensions, sequences, slices and updates `s[i := v]`, recursive functions, `forall`
statements, lambdas and function types (`int -> int`); and M223 (the topic's race model:
`Access`, `Conflict`, `RaceFree`). **New here:** naming members of a set comprehension to use a
"no two members clash" fact, `{:induction false}` with your own recursive call on a prefix, the
prefix-of-a-prefix step, a frozen fact with an explicit trigger and the term that fires it, what
the verifier knows about a value chosen with `:|`, the `if x :| P(x) { … } else { … }` split, and
`assert x in s` to reach a fact about every entry `s[j]`.

**GPUVerify's reduction.** A GPU kernel runs many threads at once, and between two barriers
(`__syncthreads()`) their shared-memory operations interleave in an order nobody controls.
GPUVerify, a verifier for CUDA and OpenCL kernels, checks each barrier interval for **data races**
(two threads touch one address, at least one writes, with no barrier between them) and then
reasons about the interval as if every thread ran on the memory from before it and all writes
landed at once. This problem proves that this is sound: for a race-free interval, running the
threads one at a time, each to completion, in any order gives exactly that synchronous result.
The topic's barrier-phase problems (E132, M226-M228, M231, M232, M235, H131, H133, ...) freeze a
synchronous step function and rely on this fact. GPUVerify's own argument also covers orders that
interleave the instructions of different threads; this model does not (a thread reads, computes
and makes its single write as one step), and every thread `t < n` writes exactly once.

**The model.** A `Phase` has `n` threads `t = 0 .. n - 1`. Thread `t` writes one address
`W(t)` with the value `F(t, m)`, computed from the memory `m: seq<int>`, and `F` may look only at
the addresses in `R(t)`. `W`, `R` and `F` are fields of function type, applied like functions:
`p.W(t)`, `p.F(t, m)`. A real kernel line `sdata[W(t)] = F(t, sdata);` is one such thread.

---

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H130` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the lemma call, recursive call or naming step that supplies the missing fact |
| possible violation of postcondition of forall statement | the body of a `forall x \| … ensures Q(x) { … }` does not prove `Q` for an arbitrary `x` | the lemma call or membership assert the body is missing (R1, R6, R7) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call, the verifier cannot show the lemma's `requires` | the fact that gives it, earlier: in `Written`, the `RaceFacts` call before the `Frame` calls |
| assertion might not hold (+ related location: inside `Agree`) | the asserted `Agree` is not known yet: some address of `R(t)` is not known to hold `m`'s value | the `forall` statement over `R(t)` before the assert |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var j :\| P(j);` where `exists j :: P(j)` is not known | `assert t in order;` first (R7); then the `var` is not even needed |

---

## Part 1 · `OrderIndependent` (milestones `RaceFacts`, `Frame`, `Written`, `SyncAt`)

Statement: if `p` is `WellFormed` for memories of size `|m|`, `RaceFree(GenericStep(p))` holds,
and `order` is a permutation of the threads (`IsPerm(order, p.n)`), then
`RunSeq(p, m, order) == RunSync(p, m)`.

- `WellFormed(p, size)`: every `W(t)` and every address in `R(t)` lies in `[0, size)`, and `F(t, _)`
  reads only `R(t)`: two memories `m1`, `m2` of that size that `Agree` on `R(t)` (equal at every
  address of `R(t)`) give `F(t, m1) == F(t, m2)`. That last clause has the explicit trigger
  `Agree(m1, m2, p.R(t))` (R4).
- `GenericStep(p)`: thread `t`'s write `Access(t, W(t), true)` and a read `Access(t, a, false)` for
  every `a` in `R(t)`. Race freedom of this set means two things about threads (milestone
  `RaceFacts`): different threads write different addresses, and no thread writes an address
  that another thread reads. A thread may read its own write address.
- `RunSeq(p, m, order)` peels off the **last** thread of `order`: the others run first, then it
  writes `W(t)` with `F(t, cur)` computed on the memory `cur` they left. `order[0]` runs first.
- `RunSync(p, m)`: address `a` holds `F(t, m)` for a thread `t` that writes `a`, chosen with `:|`,
  or keeps `m[a]` when no thread writes it. Every thread reads `m` itself.

The plan: after the first `k` threads of the order, every address nobody wrote still holds its
value from `m` (`Frame`), and each of those `k` threads has written `F(t, m)`, its value on the
original memory (`Written`). At `k = n` that is `RunSync` address by address, once you know that
`RunSync`'s `:|` picks the thread you have (`SyncAt`).

### Race freedom as facts about threads

**R1 · `assert Op(t, Lo(k, t), true) in OneStep(k);`** changes the **context**. A "no two members
clash" fact (`Clean` in the guide, `RaceFree` in the exercise) is about every pair of members,
and the verifier uses it only at members it has seen. Asserting that a particular value is a
member (a goal it proves from the comprehension, with `t` as the witness) puts that value into
the proof; with two members named, the fact says they do not clash. The member must be written
with the comprehension's own terms (`Lo(k, t)`, not its body; in the exercise `p.W(t)`).
Placeholders: `k t u: int`, the guide's `Op`/`Clash`/`Clean` and `OneStep(k)`.

| Experiment | Verifier |
|---|---|
| probe `assert Op(t, 3 * k * t, true) in OneStep(k);` | ✗ unknown |
| off R1 `assert Op(t, Lo(k, t), true) in OneStep(k);` | ✗ postcondition `ensures Lo(k, t) != Hi(k, u)` |
| off R1 `assert Op(u, Hi(k, u), false) in OneStep(k);` | ✗ postcondition `ensures Lo(k, t) != Hi(k, u)` |

In `RaceFacts` the clash you rule out depends on the case: two writes, or a write and a read.
Name the read only when it exists (`if p.W(t) in p.R(u) { … }`).

### Induction along the order

**R2 · `{:induction false}` with a recursive call `L(.., q[..|q| - 1], ..);`** changes the
**context**. Dafny proves simple inductive lemmas by itself (automatic induction); with
`{:induction false}` the lemma's own `ensures` for a shorter sequence is no longer assumed. The
recursive call on the sequence without its last element brings it in: that is the induction
hypothesis. A function that peels off the last element (`Post` in the guide, `RunSeq` in the
exercise) unfolds to exactly that shorter sequence, so nothing else is needed. Placeholders:
`b q: seq<int>`, `a: int`, the guide's `Post`.

| Experiment | Verifier |
|---|---|
| probe `assert Post(b, q[..\|q\| - 1])[a] == b[a];` | ✗ unknown |
| off R2 `R2_untouched(b, q[..\|q\| - 1], a);` | ✗ postcondition `ensures Post(b, q)[a] == b[a]` |

**R3 · `assert q[..k][..k - 1] == q[..k - 1];`** changes the **context**. Applied to a prefix
`q[..k]`, the function unfolds to the prefix of a prefix `q[..k][..k - 1]`. The verifier does not
see by itself that this is `q[..k - 1]`, the sequence every other fact (the recursive call at
`k - 1`, `Frame`) talks about. The assert compares the two element by element (extensionality),
and then they line up. The same kind of step turns `order[..|order|]` into `order`.
Placeholders: `b q: seq<int>`, `k: int` with `0 < k <= |q|`.

| Experiment | Verifier |
|---|---|
| off R3 `assert q[..k][..k - 1] == q[..k - 1];` | ✗ postcondition `ensures Post(b, q[..k]) == Post(b, q[..k - 1])` |

### What a thread reads: the read-only clause

**R4 · `assert Same(x, y, A);`** changes the **context**. A `forall` fact with an explicit
`{:trigger T(x, y)}` is used only at `x`, `y` for which a term `T(x, y)` appears in the proof.
`WellFormed`'s read-only clause has the trigger `Agree(m1, m2, p.R(t))`: knowing that two memories
agree address by address is not enough; asserting the `Agree` term (a goal it proves from those
facts) fires the clause, and `F(t, cur) == F(t, m)` follows. (Without the explicit trigger the
verifier picks its own, and on this spec it runs out of resource even on the empty stub; that is
why the spec carries one.) Placeholders:
`g: seq<int> -> int`, `x y: seq<int>`, the guide's `Same` and `ReadsOnly`.

| Experiment | Verifier |
|---|---|
| off R4 `assert Same(x, y, {0, 1});` | ✗ postcondition `ensures g(x) == g(y)` |

In `Written` the agreement itself needs a proof first: each address of `R(t)` keeps `m`'s value
because no earlier thread of the order writes it (`Frame` at that address, in a `forall`
statement; `RaceFacts` gives `Frame`'s requires, since every earlier thread differs from `t`).

### Worked combination

**W1 · R2 + R3:** after the first `k` volunteers of the queue, each of them has posted what it
saw on the **original** board plus its number. Induction on `k`: the recursive call at `k - 1`,
the prefix step (R3), and `R2_untouched` at the last volunteer's `Look` slot (an even slot, which
nobody writes). Earlier posts survive the new write with no step: two volunteers share a slot
only if they are the same volunteer, and then they post the same value.

| Experiment | Verifier |
|---|---|
| off W1 `W1_posted(b, q, k - 1);` | ✗ postcondition `ensures forall j :: 0 <= j < k ==> Post(b, q[..k])[Slot(q[j])] == b[Look(q[j])] + q[j]` |
| off W1 `assert q[..k][..k - 1] == q[..k - 1];` | ✗ postcondition `ensures forall j :: 0 <= j < k ==> Post(b, q[..k])[Slot(q[j])] == b[Look(q[j])] + q[j]` |
| off W1 `R2_untouched(b, q[..k - 1], Look(q[k - 1]));` | ✗ postcondition `ensures forall j :: 0 <= j < k ==> Post(b, q[..k])[Slot(q[j])] == b[Look(q[j])] + q[j]` |

`Written` is W1 with two changes: the value `F(t, cur)` depends on more than one address, so the
"nobody wrote what it reads" part is a `forall` over `R(t)` plus R4; and the volunteers' slots are
distinct by arithmetic, the threads' write addresses only by `RaceFacts`.

### The synchronous side: a value chosen with `:|`

**R5 · `var v :| P(v); e`** (let-such-that, in a ghost function) changes the **context** of every
use. About the chosen `v` the verifier knows `P(v)` and nothing else; when several values satisfy
`P`, which one it is stays unknown. A uniqueness fact pins it to the value you have. In the guide
the step is a `requires` saying `f` is one-to-one; in `SyncAt` it is `RaceFacts`'s first ensures
(different threads, different write addresses). Placeholders: `f: int -> int`, `n v: int`, the
guide's `Pick`.

| Experiment | Verifier |
|---|---|
| off R5 `requires forall v1, v2 :: 0 <= v1 < n && 0 <= v2 < n && f(v1) == f(v2) ==> v1 == v2` | ✗ postcondition `ensures Pick(f, n, f(v)) == v` |
| probe `assert 0 <= Pick(f, n, f(v)) < n;` | ✓ known |
| probe `assert f(Pick(f, n, f(v))) == f(v);` | ✓ known |

The probes show what is known without uniqueness: the chosen volunteer is in range and has the
right slot, but not that it is `v`.

### Comparing address by address

**R6 · `if i :| P(i) { A } else { B }`** changes the **context** of each branch. In `A`, `i` is a
fresh name with `P(i)`. In `B`, no value satisfies `P`, so `forall i :: !P(i)` is known, which is
often exactly the `requires` of a frame lemma. (`if exists i :: P(i) { var i :| P(i); … }` does
the same in two lines.) Placeholders: `b q: seq<int>`, `a: int`.

| Experiment | Verifier |
|---|---|
| probe `R2_untouched(b, q, a);` | ✗ precondition `requires forall i :: 0 <= i < \|q\| ==> Slot(q[i]) != a` |
| probe `assert Slot(q[i]) == a;` | ✓ known |
| probe `assert forall i :: 0 <= i < \|q\| ==> Slot(q[i]) != a;` | ✓ known |
| off R6 `R2_untouched(b, q, a);` | ✗ postcondition `ensures (exists i :: 0 <= i < \|q\| && Slot(q[i]) == a) \|\| Post(b, q)[a] == b[a]` |

The first probe is the same call before the `if`: without the branch's context its `requires`
cannot be shown.

**R7 · `assert v in q;`** changes the **context**. `v in q` means some index `j` has `q[j] == v`,
and asserting it puts such a `q[j]` into the proof, so a `forall j` fact about every entry
`q[j]` (W1's closed form, the exercise's `Written`) applies to `v`. The assert is a goal too:
here "every volunteer below `n` is in `q`", in the exercise `IsPerm`'s last clause. Placeholders:
`b q: seq<int>`, `n v: int`.

| Experiment | Verifier |
|---|---|
| off R7 `assert v in q;` | ✗ postcondition `ensures Post(b, q)[Slot(v)] == b[Look(v)] + v` |

Put together in `OrderIndependent`: a `forall` statement over the addresses `a` of `m`, split
with R6 on "some thread writes `a`". In the first branch R7 and then `SyncAt`; in the second,
`Frame` over the whole order. Two sequences of equal length with equal elements are equal with
no further step.

---

## Part 2 · `AnyTwoOrders`

Statement: any two permutations `o1`, `o2` of the threads give the same memory. No new
construct: both equal `RunSync(p, m)` by Part 1, so call `OrderIndependent` once for each
order. With one call, the verifier still has to compare two `RunSeq`s directly and cannot.

## Traps

- **`Frame` would prove itself.** Without `{:induction false}`, Dafny's automatic induction proves
  `Frame` with an empty body. The attribute is there so that the recursive call is yours (R2).
- **`Written` needs the prefix step; `Frame` does not.** `Frame` recurses on `o[..|o| - 1]`, the
  exact term `RunSeq(p, m, o)` unfolds to. `Written` talks about `order[..k]`, which unfolds to
  `order[..k][..k - 1]`, and its recursive call is about `order[..k - 1]` (R3).
- **The read-only clause does not fire by itself.** `F(t, cur)` and `F(t, m)` stay unrelated until
  the term `Agree(cur, m, p.R(t))` appears (R4). Asserting it before the `forall` over `R(t)` gives
  "assertion might not hold", with the related location inside `Agree`: the agreement must be
  proved first.
- **One `RaceFacts` call per lemma.** Each lemma is verified on its own: calling `RaceFacts` in
  `OrderIndependent` does not help `Written` or `SyncAt`. Without it in `Written`, the `Frame`
  calls also lose their `requires` ("a precondition for this call could not be proved").
- **`:|` picks some writer, not yours.** `RunSync` at an address with two writers would be
  ambiguous, and the verifier assumes nothing about which one it took. Only uniqueness
  (`RaceFacts`) makes `RunSync(p, m)[p.W(t)]` equal `F(t, m)` (R5).
- **`t in order` is not known until you say it.** `IsPerm`'s clause `forall t :: … ==> t in order`
  is used at a term `t in order`. Writing `var j :| 0 <= j < |order| && order[j] == t;` instead
  gives "cannot establish the existence of LHS values that satisfy the such-that predicate"; the
  assert alone is enough, and the `var` is not needed (R7).
- **A probe can pass because of a later line.** A lemma body is one verification problem, so a
  term named further down (an `Agree` or a membership assert) can make an earlier probe pass.
  Probe with nothing after it, or on a copy.
- **"Could not be proved" does not mean false.** Look for the missing fact: a membership assert,
  a recursive call, a prefix step or an `Agree` term.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use "no two members clash" on two particular members | `assert Access(t, p.W(t), true) in GenericStep(p);` for each member | R1 |
| a fact for every pair of threads | `forall t, u \| 0 <= t < p.n && 0 <= u < p.n && t != u ensures … { … }` | R1 |
| induction along a sequence, done by hand | `lemma {:induction false} L(.., o: seq<int>, ..) decreases \|o\|`, body `if \|o\| > 0 { L(.., o[..\|o\| - 1], ..); }` | R2 |
| unfold a last-element function on a prefix `s[..k]` | `assert s[..k][..k - 1] == s[..k - 1];` | R3 |
| turn `s[..\|s\|]` into `s` | `assert s[..\|s\|] == s;` | R3 |
| fire a fact whose trigger is `Agree(m1, m2, A)` | a `forall a \| a in A ensures m1[a] == m2[a] { … }`, then `assert Agree(m1, m2, A);` | R4 |
| identify the value a ghost function chose with `:\|` | a uniqueness fact in the context (a lemma call) | R5 |
| case split on "some x has P(x)" | `if x :\| P(x) { … } else { … }`; in `else`, `forall x :: !P(x)` is known | R6 |
| apply a fact about every entry `s[j]` to a value `v` | `assert v in s;` | R7 |
| prove two sequences equal | equal lengths plus a `forall a \| 0 <= a < \|m\| ensures x[a] == y[a] { … }`; equality then follows with no further step | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

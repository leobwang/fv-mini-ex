# M255 · APIC in-service priority stack: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`/`u16`/`u32`, `Vec`, its view `v@`
and `push`, `Seq`, `spec fn`, `proof fn`, `Option`, an early `return`, `&&` guarding its right side
(E142, R4). **New here:** the topic's interrupt model (vectors, priority classes, the in-service
stack), a `&mut Vec` parameter with `old`/`final`, `pop`, a pairwise `forall` predicate kept by push
and pop, the spec forms `r is None` and `r matches Some(x) ==> P`, exec `>>` read as the spec `>>`,
a `proof fn … by (bit_vector)` lemma, a proof by induction (a recursive `proof fn` with
`decreases`), and a length bound by contradiction.

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| vector `v: u8` | an interrupt number, 0 to 255. Vectors 0–31 are reserved for CPU exceptions |
| `FIRST_EXTERNAL_VECTOR` | 32, the first vector a device may use (Linux's name) |
| `class(v)` | `v >> 4`, the vector's top four bits: its priority class, 0 to 15. A higher class is more urgent |
| ISR, `isr: &mut Vec<u8>` | the in-service register: the vectors whose handlers are running, innermost (newest) last |
| `wf(s)` | every vector in `s` is `>= 32`, and classes strictly rise along `s`: `class(s[i]) < class(s[j])` for every `i < j` |
| `try_deliver(isr, v)` | accept `v` (push it, return `true`) exactly when `v >= 32` and the ISR is empty or `class(v)` is above the last vector's class; otherwise `false`, ISR unchanged |
| `eoi(isr)` | end of interrupt: pop the innermost vector and return it (`None` on an empty ISR); it outranks every vector still in service |
| `depth_bound(s)` | `wf(s)` implies `s.len() <= 14`: at most one level per class 2 to 15 |

Real hardware keeps a 256-bit ISR and services its highest set bit. Because nested classes strictly
rise, that bit is always the stack's last entry, so the stack is the same register in another form.
Single CPU: nothing else changes `isr` during a call. Not modeled: the task priority (TPR/PPR),
pending requests (IRR: a refused vector is simply refused), and level-triggered EOI broadcasts.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M255` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return the context does not imply that clause | a test before the return (R2), or a lemma call that supplies the fact (R6, R7) |
| possible arithmetic underflow/overflow (tree `0 <= n - 1 ✘`) | an exec `-` may go below 0 | test `n > 0` first, on the left of `&&` (R2) |
| precondition not satisfied | a call's `requires` is not known there: for a lemma, its index may be out of range (tree `tmp%% < tmp%%` for a chained `0 <= i < s.len()`) | call it at an index the context puts in range (R8) |
| bitvector assertion not satisfied (pointing at a `proof fn … by (bit_vector)`) | the bit-vector solver could not prove the ensures from the lemma's own `requires` | add the missing `requires` (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `final(t)` as `mut_ref_future(old(t))`, `old(t)` as
`mut_ref_current(old(t))`, `v[k]` as `v.view().index(k)`, a named constant as
`FIRST_EXTERNAL_VECTOR()`, and every parameter as `old(…)`.

---

## Part 1 · `try_deliver`

Statement: given a well-formed ISR, accept `v` exactly when it is not reserved and it outranks the
innermost vector (or nothing is in service). Accepting pushes `v`; refusing leaves the ISR as it
was. Either way the ISR stays well formed.

### Changing the Vec in place

**R1 · a `&mut Vec` parameter** changes the **goal list**: the `ensures` speak about `old(t)` (the
Vec at the start) and `final(t)` (the Vec at the return), and each clause about `final(t)` is a goal
at every return. In the body, `t` is the current value. After `t.push(x)`, `t@` is the old `t@` with
`x` appended. Placeholders: the timetable `t: &mut Vec<u32>`, a departure `x: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `t.push(x);` | ✗ postcondition `final(t)@ == old(t)@.push(x),` |
| probe `assert(t.len() == old(t).len() + 1);` | ✓ known |

### Refusing without a change

**R2 · a guarded reject before the push** changes the **context** for the code after it.
`n > 0 && x <= t[n - 1]` reads `t[n - 1]` only when there is a last element (the left side of `&&`
guards the right side, E142's R4). The early return leaves `t` untouched, so `!ok ==> final(t)@ == old(t)@`
holds there. After the `if`, `n == 0 || x > t[n - 1]` is known, and with it the pairwise predicate
survives the push (on an empty `t` there is no pair to keep): every earlier element is below the last one, which is below `x`. Placeholders: `t` with
`rising(old(t)@)`, the result `ok: bool`.

| Experiment | Verifier |
|---|---|
| probe `if x <= t[n - 1] { return false; }` | ✗ overflow `if x <= t[n - 1] { return false; }` · ✘ `0 <= n - 1` |
| off R2 `if n > 0 && x <= t[n - 1] { return false; }` | ✗ postcondition `rising(final(t)@),` · ✘ `rising((mut_ref_future(old(t))).view())` |

Without the length test, `n - 1` underflows on an empty `t`. Verus reports only that, because after a
failed check it assumes the fact and goes on.

### Comparing classes in exec code

**R3 · an exec shift `a >> 12`** is the same term as the spec shift inside `tier(a)`, so an exec
comparison of two shifts proves a fact about `tier` with no bit-vector step. `a / 4096` is the same
number, but the ordinary solver does not know that `>>` is a division, so the `/` form proves
nothing about `tier`. The exercise compares `v >> 4` with `isr[n - 1] >> 4` in the same way.
Placeholders: crate labels `a b: u16`.

| Experiment | Verifier |
|---|---|
| probe `return a / 4096 == b / 4096;` | ✗ postcondition `r <==> tier(a) == tier(b),` · ✘ `tier(old(a)) == tier(old(b))` |

## Part 2 · `eoi`

Statement: pop the innermost vector and return it, or return `None` and change nothing when the ISR
is empty. The vector returned outranks every vector left in service.

Reading the `ensures`: `r is None` holds when `r` is the `None` variant. `r matches Some(x) ==> P`
holds when `r` is `None`; when `r` is `Some(x)` it binds `x` to the vector inside and requires `P`.
So the last clause says nothing about an empty ISR and speaks about the returned vector otherwise.

**R4 · `t.pop()`** changes the **context**: on a non-empty `t` it returns `Some(old t@.last())` and
leaves `t@ == old t@.drop_last()`; on an empty `t` it returns `None` and `t` is unchanged. A pairwise
predicate survives the pop by itself, since every pair of the shorter sequence is a pair of the
longer one. `drop_last` of an **empty** sequence is an unspecified value, so a fact about it needs
the length test. Placeholders: `t` with `rising(old(t)@)`, the result `r: Option<u32>`.

| Experiment | Verifier |
|---|---|
| probe `assert(rising(t@.drop_last()));` | ✗ unknown |
| probe `assert(t.len() > 0 ==> rising(t@.drop_last()));` | ✓ known |
| probe `return None;` | ✗ postcondition `old(t).len() > 0 ==> r == Some(old(t)@.last()) && final(t)@ == old(t)@.drop_last(),` · ✘ `!(r is None)` |

In the exercise the last `ensures` ("the vector retired outranks every one left") also needs no
step: it is `wf` of the old stack at the pairs `(k, last)`.

## Part 3 · `depth_bound`

Statement: a well-formed ISR holds at most 14 vectors. The proof is the work of the exercise: the
two exec functions need no proof step, but this bound needs two lemmas.

### Facts about `>>`

**R5 · `proof fn … by (bit_vector)`** changes the **goal**: the whole lemma goes to the bit-vector
solver, which knows `>>`, `&` and `|` at the parameter's width (`u16` in the guide, `u8` in the
exercise). It sees **only** the lemma's own `requires`, so a fact such as "the label is at least
`0x3000`" must be a `requires`. Without `by (bit_vector)` the ordinary solver tries, and it knows
nothing about `>>`. Placeholders: a crate label `c: u16`.

| Experiment | Verifier |
|---|---|
| off R5 `by (bit_vector)` | ✗ postcondition `c >> 12 <= 15,` |
| off R5 `c >= 0x3000,` | ✗ assertion `proof fn r5_tier_at_least_3(c: u16)` |

The second row is "bitvector assertion not satisfied", reported at the lemma's name.

**R6 · a call of a bit-vector lemma at a term** changes the **context**: its `ensures`, about that
term, become known (`s[k] >> 12 >= 3`, which is `tier(s[k]) >= 3` once `tier` is unfolded). Its
`requires` is a goal at the call, proved by the ordinary solver from what is known there. Even on a
literal, the ordinary solver does not evaluate `>>`. Placeholders: `s: Seq<u16>`, `k: int` with
`s[k] >= 0x3000`.

| Experiment | Verifier |
|---|---|
| probe `assert(0x3000u16 >> 12 == 3);` | ✗ unknown |
| off R6 `r5_tier_at_least_3(s[k]);` | ✗ postcondition `tier(s[k]) >= 3,` |

### Induction over positions

**R7 · a recursive `proof fn` with `decreases i`** is a proof by induction on `i`, and the call on
`i - 1` changes the **context**: the claim at `i - 1` becomes known (the induction hypothesis). The
pairwise predicate at the pair `(i - 1, i)` then gives the one-step gap, with no step, because both
`s[i - 1]` and `s[i]` now appear. `decreases i` adds the goal that the call's `i - 1` is smaller and
`>= 0`, which `i > 0` proves. The case `i == 0` is the base case. Placeholders: the timetable
`s: Seq<u32>` with `rising(s)`, the position `i: int`.

| Experiment | Verifier |
|---|---|
| off R7 `r7_spread(s, i - 1);` | ✗ postcondition `s[i] >= s[0] + i,` |
| probe `assert(s[i - 1] < s[i]);` | ✓ known |

### A bound by contradiction

**R8 · `if s.len() > K { lemma(s, K); }`** proves `s.len() <= K`. Inside the `if`, the lemma at
position `K` (in range, since `s.len() > K`) gives a value too large to exist, so the branch has
contradictory facts and its goal holds. Outside it, `s.len() <= K` is the negated condition. Call the
lemma at the **first** position past the bound: one further is not known to exist. Placeholders:
departures `s` with every `s[k] < 60`, the bound 60.

| Experiment | Verifier |
|---|---|
| probe `r7_spread(s, 61);` | ✗ precondition `r7_spread(s, 61);` · ✘ `tmp%% < tmp%%` |
| off R8 `r7_spread(s, 60);` | ✗ postcondition `s.len() <= 60,` |

### Worked combination

**W1 · R7 + R5 + R6 + R8:** a well-stacked pile of crates (tiers strictly rising, `tier(c) = c >> 12`)
has at most 16 crates. By induction (R7) the crate at position `i` has tier at least `i`; the base
case `tier(s[0]) >= 0` is free, because a `u16` is never negative. If there were 17 crates or more,
the crate at position 16 would have tier at least 16 (R8), but the bit-vector lemma at that crate
(R5, called as in R6) caps every tier at 15.

| Experiment | Verifier |
|---|---|
| off W1 `w1_tier_grows(s, i - 1);` | ✗ postcondition `tier(s[i]) >= i,` |
| off W1 `w1_tier_grows(s, 16);` | ✗ postcondition `s.len() <= 16,` |
| off W1 `r5_tier_at_most_15(s[16]);` | ✗ postcondition `s.len() <= 16,` |

The exercise is W1 with a different bottom. A vector is at least 32, so the bottom class is at least
2, but only the bit-vector lemma knows that: the base case of the induction calls it at `s[0]`, and
the claim starts from 2 instead of 0. With classes at most 15, that leaves 14 levels.

## Traps

- **Reserved vectors.** `wf` requires every vector to be `>= 32`. Without the first reject, a vector
  such as 5 (class 0) is pushed onto an empty ISR and `wf` fails.
- **Read the last vector only when there is one** (R2). `isr[n - 1]` on an empty ISR is an underflow
  on `n - 1`; put `n > 0` on the left of the `&&`.
- **An equal class does not nest.** A vector of the same class as the running handler waits on real
  hardware, and here it is refused: the test is `class(v) <= last class`, not `<`.
- **`>>` is invisible to the ordinary solver** (R5, R6). Even on literals: `assert(0x3000u16 >> 12 == 3);`
  fails (R6's probe). Exec code that compares shifts is fine (R3): it is the same term as the spec.
- **The bit-vector solver sees only its `requires`** (R5). A `proof fn … by (bit_vector)` must state
  `v >= 32` itself; the caller proves it from `wf` at the call.
- **The induction starts at 2, not 0.** Claiming `class(s[i]) >= i` proves only `s.len() <= 16`.
- **Call the lemma at the first index past the bound** (R8): at 14 for `s.len() <= 14`. At 15 the
  index is not known to exist.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| speak about a `&mut` Vec before and after | `ensures final(t)@ == old(t)@.push(x)` | R1 |
| refuse without a change | `if n > 0 && x <= t[n - 1] { return false; }` before the `push` | R2 |
| compare the spec `c >> 12` in exec code | `(a >> 12) == (b >> 12)` | R3 |
| take the last element off | `t.pop()`: `Some(old t@.last())`, `t@ == old t@.drop_last()` | R4 |
| a fact about `>>` for every value | `proof fn l(c: u16) by (bit_vector) requires … ensures … { }` | R5 |
| that fact at one term | `l(s[k]);` | R6 |
| a claim for every position, by induction | `proof fn p(s, i) … decreases i { if i > 0 { p(s, i - 1); } }` | R7 |
| `s.len() <= K` from a lemma that grows with the position | `if s.len() > K { p(s, K); }` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# M135 · Quorums intersect for any n: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires` and `ensures`, `if`, recursive functions, sets
`set<T>` with `in`, union `+`, intersection `*`, difference `-`, subset `<=` and size `|s|`; and
E109 (calling a given lemma, the union/intersection size identity). **New here:** induction
with `{:induction false}` and a recursive lemma call, a helper lemma for a fact the induction
needs (proved by Dafny's automatic induction), when the size of `a + {x}` is known, and turning a
subset into a size bound with a disjoint split.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M135` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures`; in an `if n > 0 { … }` it is reported at the `if` line | a recursive call (R1), a helper lemma's call (W1), a set equation (R3) or a lemma call (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it, often a lemma call before the assert |

---

## Part 1 · `RangeCard`

Statement: `Range(n)` is the set of node ids `0 .. n - 1`, defined recursively as
`Range(n - 1) + {n - 1}` (with `Range(0) == {}`). Prove `|Range(n)| == n`. The lemma carries
`{:induction false}`, so Dafny assumes nothing about smaller `n` until you call the lemma there.
A set comprehension `set i | 0 <= i < n` would be shorter, but it has no trigger: a warning, which
fails the checker. That is why `Range` is recursive.

### Induction by a recursive call

**R1 · `{:induction false}` and a recursive call `L(k - 1);`** change the **context**. With the
attribute, the lemma's own `ensures` at `k - 1` (the induction hypothesis) is known only after a
call you write; the call also adds a termination goal (`k - 1` is smaller than `k`, as a `nat`).
Without the attribute Dafny does the induction by itself: the same lemma verifies with an empty
body (the probe lemma). Placeholders: `Odds(k)`, the first `k` odd numbers `{1, 3, …, 2k - 1}`,
built as `Odds(k - 1) + {2k - 1}`; the fact "every member is odd".

| Experiment | Verifier |
|---|---|
| off R1 `R1_odd(k - 1);` | ✗ postcondition `ensures forall x :: x in Odds(k) ==> x % 2 == 1` |
| probe `lemma R1_auto(k: nat) ensures forall x :: x in Odds(k) ==> x % 2 == 1 { }` | ✓ known |

### When adding an element grows a set

**R2 · `requires x !in a`** changes the **context**: the size of `a + {x}` is known exactly only
when `x` is known to be new, and then `|a + {x}| == |a| + 1` needs no step. Without it the verifier
knows only `|a + {x}| <= |a| + 1`. It does not even get `|a + {x}| == |a|` from `x in a`.
Placeholders: `a: set<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R2 `requires x !in a` | ✗ postcondition `ensures \|a + {x}\| == \|a\| + 1` |
| probe `lemma R2_le(a: set<int>, x: int) ensures \|a + {x}\| <= \|a\| + 1 { }` | ✓ known |
| probe `lemma R2_old(a: set<int>, x: int) requires x in a ensures \|a + {x}\| == \|a\| { }` | ✗ unknown |

### Worked combination

**W1 · R1 + R2:** `|Odds(k)| == k`. The recursive call gives `|Odds(k - 1)| == k - 1`. But
`Odds(k)` is `Odds(k - 1) + {2k - 1}`, which grows by one only if `2k - 1` is new (R2), and the
verifier cannot see that: it would need a bound on every member of `Odds(k - 1)`, which takes an
induction of its own. That bound is the guide's helper `OddsBound(k)` (every member lies between
`0` and `2k`). It has no attribute, so Dafny proves it by itself with an empty body. Calling it at
`k - 1` makes `2k - 1 !in Odds(k - 1)` known.

| Experiment | Verifier |
|---|---|
| off W1 `W1_card(k - 1);` | ✗ postcondition `ensures \|Odds(k)\| == k` |
| probe `assert 2 * k - 1 !in Odds(k - 1);` | ✗ unknown |
| off W1 `OddsBound(k - 1);` | ✗ postcondition `ensures \|Odds(k)\| == k` |

Both postcondition errors are reported at the `if k > 0 {` line. `RangeCard` is W1 on `Range`:
write the helper for `Range` (no attribute, empty body) outside the spec regions.

## Part 2 · `SubsetCard`

Statement: for any two sets with `a <= b`, `|a| <= |b|`. The verifier knows subset facts member by
member but never counts, so this is not automatic.

### A disjoint split

**R3 · `assert a == (a * b) + (a - b);`** changes the **context**. A set equation is proved member
by member with no help. The verifier also knows the size of a union of two disjoint sets,
`|c + d| == |c| + |d|`. So the split makes `|a| == |a * b| + |a - b|` known, and with it
`|a * b| <= |a|`. Without the split, `a * b <= a` is known but `|a * b| <= |a|` is not (the probe
lemma). Placeholders: `a b: set<T>` for any type `T`.

| Experiment | Verifier |
|---|---|
| probe `assert a * b <= a;` | ✓ known |
| off R3 `assert a == (a * b) + (a - b);` | ✗ postcondition `ensures \|a * b\| <= \|a\|` |
| probe `lemma R3_sub<T>(a: set<T>, b: set<T>) ensures \|a * b\| <= \|a\| { assert a * b <= a; }` | ✗ unknown |

For `SubsetCard`, choose which of its two sets to split, and into which two disjoint parts, so
that the size you need is one of the parts. E109's proof (pick `x` in `a` with `:|`, recurse on
`a - {x}` and `b - {x}`) works too, but needs an induction.

## Part 3 · `QuorumsIntersect`

Statement: two quorums `q1`, `q2` inside `Range(n)` whose sizes add up to more than `n` share a
node: `q1 * q2 != {}`. This is the flexible-quorum rule (flexible Paxos, quorum reads): a write
quorum and a read quorum meet when `|W| + |R| > n`, even if neither is a majority.

### Worked combination

**W2 · R3 + W1:** two picks `a`, `b` from `Odds(k)` overlap in at least `|a| + |b| - k` numbers.
Their union lies inside `Odds(k)`, which has `k` members (W1), and a disjoint split of `Odds(k)`
(R3) bounds the union by `k`. The union/intersection identity
`|a + b| + |a * b| == |a| + |b|` is known with no step and finishes the proof.

| Experiment | Verifier |
|---|---|
| probe `assert \|a + b\| <= k;` | ✗ unknown |
| off W2 `W1_card(k);` | ✗ postcondition `ensures \|a * b\| >= \|a\| + \|b\| - k` |
| off W2 `assert Odds(k) == (a + b) + (Odds(k) - (a + b));` | ✗ postcondition `ensures \|a * b\| >= \|a\| + \|b\| - k` |

In the exercise, the lemma you proved in Part 2 already does the split's job, so the proof is
lemma calls only. Pick carefully which set they bound: see the Traps.

The given `MajoritiesIntersect` is the corollary for majorities: `IsMajority(n, q)` is
`2 * |q| > n`, more than half of the `n` nodes, and two majorities have sizes adding up to more
than `n`. It is the case that Raft and majority Paxos use; its proof is one call to
`QuorumsIntersect`.

## Traps

- **The recursive call is not enough for `RangeCard`.** It gives `|Range(n - 1)| == n - 1`, but
  `|Range(n - 1) + {n - 1}| == n` also needs `n - 1 !in Range(n - 1)` (R2).
  `assert n - 1 !in Range(n - 1);` fails: that fact is an induction of its own, so it goes in a
  helper lemma.
- **The helper needs no proof.** A lemma with no attribute, `ensures forall x :: x in Range(m) ==>
  …`, is proved by Dafny's automatic induction with an empty body. Only `RangeCard` carries
  `{:induction false}`, so only there must the induction hypothesis be called.
- **A helper can do RangeCard's induction for you.** Put the size in the helper's `ensures` too
  (`|Range(m)| == m && forall x :: …`), with no attribute: Dafny's automatic induction proves the
  pair with an empty body, and `RangeCard` becomes one call. It is a valid proof, but R1, the
  induction by a recursive call, is never used. Keep the helper to the bound.
- **No `set i | 0 <= i < n`.** That comprehension has no trigger; the warning fails the checker.
- **The verifier does not count.** `q1 + q2 <= Range(n)` is known, `|q1 + q2| <= n` is not:
  a subset fact becomes a size fact only through a step, a disjoint split (R3) or a call of a lemma
  that has it, `SubsetCard`.
- **Bound the union, not each quorum.** `SubsetCard(q1, Range(n))` and the same for `q2` give
  `|q1| <= n` and `|q2| <= n`, which say nothing about the overlap.
- **Argument order.** `SubsetCard(a, b)` needs `a <= b`: the smaller set first.
- **A probe placed above a step can pass because of the step.** An `assert` later in the same
  lemma puts its terms into the proof for the lines before it too: `assert |a * b| <= |a|;` passes
  above R3's split and fails without it. That is why R3's last probe is a separate lemma.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on `n` with `{:induction false}` | `if n > 0 { L(n - 1); … }` | R1 |
| a lemma Dafny proves by induction itself | no attribute, empty body `{ }` | R1 |
| `\|a + {x}\| == \|a\| + 1` | make `x !in a` known first | R2 |
| `x` is not in a recursively built set | a helper lemma bounding every member, called at the smaller argument | W1 |
| a size bound from a set equation | `assert A == C + D;` with `C * D == {}`: then `\|A\| == \|C\| + \|D\|` | R3 |
| at most `\|U\|` members in a subset `S` of `U` | the subset-size lemma on `S` and `U`, plus a lemma giving `\|U\|` | W2 |
| sizes of union and intersection | nothing: `\|a + b\| + \|a * b\| == \|a\| + \|b\|` is known | W2 |
| two sets overlap | bound the union by the whole set, then the identity above | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

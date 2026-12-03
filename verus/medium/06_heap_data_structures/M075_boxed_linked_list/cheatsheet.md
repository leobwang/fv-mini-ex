# M075 · Boxed linked list: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, recursive spec fns with `decreases`; Rust enums and
`match`. **New here:** an enum whose variant holds a `Box` of itself, `match` on `&self`,
`unreached()`, recursive exec fns with `decreases self`, a `&List` cursor walked in a loop, `loop`
with `break` and the loop's own `ensures`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M075` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return (after a `loop`: only its `invariant` and its `ensures`) does not imply that clause | give the loop an `ensures` (R4), or strengthen its invariant (R3) |
| precondition not satisfied, at `unreached()` | the arm is reachable as far as the verifier knows | the `requires` (or an earlier `match`/`if`) that rules the arm out (R1) |
| precondition not satisfied, at a recursive call | the callee's `requires` for the smaller part are not known | pass the fact down in `requires`; it usually follows by one unfolding (R2) |
| loop invariant not satisfied, `failed this invariant` … `at this loop exit` (pointing at a `break`) | an `invariant` clause, or a clause of the loop's `ensures`, is not known at that `break` | an invariant that ties the cursor to self (R3) |
| could not prove termination (at a recursive call) | the recursive call is not on a smaller part of `self` | recurse on `rest`, not on `self` (R2) |
| decreases not satisfied at end of loop | a pass of the loop does not make the measure smaller: the cursor did not move on | move the cursor on, `cur = rest;` (R3) |
| recursive function must have a decreases clause | a recursive exec fn without `decreases`; reported before verification starts | add `decreases self,` after the contract (R2) |
| loop must have a decreases clause | a `loop` with no `decreases`; reported before verification starts | `decreases cur.size()`, the size of what is left (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in `requires`, passed down to the recursive call (R2) or restated in the invariant (W2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `old(self)` for `self` at the start of the function, and `clip(u64, d)`
for the digit `*d` read as a `u64`. A spec fn on a `Box<Chain>` shows the `Box` dropped: `rest.size()`.

---

## Part 1 · `nth`

Statement: `List` is `Nil` or `Cons(x, tail)` with the rest of the list in a `Box`, and
`to_seq()` is its sequence of values. Given `i < self.to_seq().len()`, return the value at index `i`,
recursively.

### Matching on the list

**R1 · `match self { … }` and `unreached()`** change the **context** in each arm and add a **goal**
in the arm marked impossible. On `&self` the arms bind references: `d: &u8` (write `*d` for the
value) and `rest: &Box<Chain>`. In each arm the verifier knows which variant `self` is, so a spec fn
of `self` unfolds to that variant's case. `unreached()` (from vstd) has `requires false`: calling it
is a goal the verifier can prove only when the arm's context is contradictory, here `size() > 0`
against `End`'s size `0`. Without the `requires`, the call fails, and its result, an arbitrary `u8`,
breaks the `ensures` too. Placeholders: `Chain`, `size()`, `total()`.

| Experiment | Verifier |
|---|---|
| off R1 `self.size() > 0,` | ✗ precondition `unreached()` · ✗ postcondition `r <= self.total()` |
| probe `assert(false);` | ✓ known |

### Recursion on the tail

**R2 · a recursive exec fn with `decreases self`** changes the **goal list**: every recursive call
must be on a part of `self` (here `rest`), and without `decreases self` the function is rejected
before verification ("recursive function must have a decreases clause"). A recursive call is a call
like any other: its `requires` for `rest` are a goal, and its `ensures` for `rest` become known after
it (the induction hypothesis). The `requires` bound `total() <= 1000` passes down to `rest` by one
unfolding, and it is what keeps `*d as u64 + t` from overflowing. Placeholders: `r2_total`, the
tail's sum `t: u64`.

| Experiment | Verifier |
|---|---|
| off R2 `self.total() <= 1000,` | ✗ overflow `*d as u64 + t` · ✘ `clip(u64, d) + t < 18446744073709551616` |
| probe `assert(t == rest.total());` | ✓ known |
| probe `let again = self.r2_total();` | ✗ termination `let again = self.r2_total();` |

### Worked combination

**W1 · R1 + R2:** the digit in the last link. `decreases self` and a recursive call on `rest` (R2);
the `End` arm is ruled out by the `requires` (R1). `match &**rest` looks at the next link without
moving it (`rest: &Box<Chain>`, `**rest: Chain`): when it is `End`, `d` is the last digit; otherwise
the call on `rest` has its `requires` because `rest` is a `Link`.

| Experiment | Verifier |
|---|---|
| off W1 `self.size() > 0,` | ✗ precondition `Chain::End => unreached(),` · ✗ postcondition `r == self.last_digit()` |

The exercise's `nth` recurses the same way, on the index: `i - 1` into the tail when `i != 0`.

## Part 2 · `to_vec`

Statement: return a new `Vec<u64>` whose view is the list's `to_seq()`, built by a loop that walks a
`&List` cursor down the list.

### Walking a cursor

**R3 · a cursor `let mut cur: &Chain = self;`** walked by `cur = rest;` changes the **context** of
the loop: there the verifier knows nothing about `cur` except the invariant, so the invariant ties
`cur` to `self`: "the answer for `self` is the part already seen combined with the answer for
`cur`". `rest: &Box<Chain>` becomes a `&Chain` by itself on assignment. `decreases cur.size()`
shrinks on every pass because `rest` is one link shorter than `cur`. The loop's `ensures cur.small(),`
is R4's construct, met here early: without it the postcondition fails at the `true` after the loop.
Placeholders: `small()`, every digit below 10.

| Experiment | Verifier |
|---|---|
| off R3 `self.small() == cur.small(),` | ✗ postcondition `return false;` · ✗ postcondition `true` · ✘ `old(self).small()` |
| probe `cur = self;` | ✗ termination `loop` |

The probe puts the cursor back at the start: the measure no longer shrinks, and Verus reports it at
the `loop`.

### Leaving the loop

**R4 · `loop { … break; … }` with `ensures E`** changes the **context** after the loop: there only
the loop's `invariant` clauses and its `ensures` clauses are known. A `loop` has no guard whose
negation could say why it stopped, so `E` says it: `E` is proved at every `break` (in the `End` arm,
where `cur` is `End`), and afterwards it is known. Placeholders: the counter `n: u64`, with
`n + cur.size() == self.size()` as the invariant.

| Experiment | Verifier |
|---|---|
| off R4 `cur.size() == 0,` | ✗ postcondition `n == self.size()` |
| probe `assert(cur.size() == 0);` | ✓ known |
| probe `assert(n + cur.size() == self.size());` | ✓ known |

The second probe sits after the loop: the invariant is known there, but without `E` nothing says
`cur.size()` is `0`.

### Worked combination

**W2 · R3 + R4:** add up the digits with a cursor and a running total `t: u64`. Invariant: what `t`
holds plus what is left at `cur` is the whole total (R3), and the bound restated from `requires`
(a loop does not see the function's `requires`), so `t + d <= self.total() <= 1_000_000` cannot
overflow. Ensures: at the break nothing is left at `cur` (R4).

| Experiment | Verifier |
|---|---|
| off W2 `t + cur.total() == self.total(),` | ✗ overflow `t = t + *d as u64;` · ✗ postcondition `t == self.total()` · ✘ `t + clip(u64, d) < 18446744073709551616` |
| off W2 `self.total() <= 1_000_000,` | ✗ overflow `t = t + *d as u64;` · ✘ `t + clip(u64, d) < 18446744073709551616` |
| off W2 `cur.total() == 0,` | ✗ postcondition `t == self.total()` |

The exercise's `to_vec` has W2's shape with a `Vec` in place of `t`: "seen + left == whole" becomes
"what was pushed, followed by what is left, is the whole list", with `+` on sequences.

## Traps

- **`decreases self` goes outside the spec region,** between `// END SPEC` and the body's `{`. Without
  it Verus rejects `nth` before verifying anything (R2).
- **After a `loop`, only its `invariant` and its `ensures` are known** (R4). Without the loop's own
  `ensures`, the function's postcondition fails even though the invariant is right.
- **`match` on `&self` binds references.** `x` is a `&u64`: return `*x`, not `x`.
- **The `Nil` arm of `nth` is impossible,** so any `u64` there verifies. `unreached()` says so and
  makes Verus check it (R1).
- **No assert is needed to regroup the sequences** at this Verus version: `v@.push(x) + rest` against
  `v@ + (seq![x] + rest)`, and `v@ + seq![]` against `v@`, are proved by themselves.
- **Seq concatenation is `+`,** as on numbers. Verus has no `++`: writing it is a parse error,
  "expected an expression".
- **In spec code a `Box` is invisible:** `tail.to_seq()` works on a `&Box<List>` directly.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| look at the variant, copy a value out | `match self { List::Nil => …, List::Cons(x, tail) => … *x … }` | R1 |
| an arm the `requires` rule out | `List::Nil => unreached(),` | R1 |
| a recursive exec fn | `decreases self,` after the contract; recurse on `tail` | R2 |
| the recursive call's result | its `ensures` for the tail are known after the call | R2 |
| walk the list in a loop | `let mut cur: &List = self; loop … { match cur { … => { …; cur = tail; } } }` | R3 |
| the loop's invariant | "seen so far, combined with what is left at `cur`, is the whole" | R3 |
| the loop's measure | `decreases cur.to_seq().len()` | R3 |
| know something after a `loop` | `loop invariant … ensures E, decreases …, { … break; … }` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# E078 · Your first broadcast lemma: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`, `Seq`
with `push` and `drop_last`. E031: `broadcast use` of a vstd lemma group. E068: a
`broadcast proof fn` with `#[trigger]`, listed in a group of your own. **New here:** writing a
broadcast lemma's statement and choosing its trigger yourself, `broadcast use` of a single lemma
(no group), a broadcast lemma that fires several times in a chain, and the `=~=` step that unfolds
a last-element spec fn at a `push`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E078` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in client | the lemma's statement, used at every matching term, does not give client's equation: wrong statement, a missing case, or a trigger the goal's terms never match | state both cases (`y == x` and `y != x`) and trigger on the push term (R2) |
| postcondition not satisfied, in the lemma | the lemma's own proof is missing | the `=~=` step (R1) |
| trigger does not cover variable y | the `#[trigger]` term does not mention every parameter, so a match could not choose a value for `y` | put `#[trigger]` on a term that mentions all of them: `count(s.push(y), x)` |
| warning: broadcast functions should have explicit #[trigger] or #![trigger ...] | no `#[trigger]` written; Verus chose one itself | not an error; write the trigger so you know when the lemma fires |
| `broadcast use` statements require a broadcast proof fn | the lemma was declared without the word `broadcast` | keep `broadcast proof fn` (it is frozen here) |
| error[E0283]: type annotations needed (`spec_eq`) | `if y == x { 1 } else { 0 }`: the literals' type is not fixed | write `1nat` and `0nat` |

When client's postcondition fails, `note: diagnostics via expansion` shows the clause as the verifier
sees it: `count(old(s).push(old(a)).push(old(b)).push(old(a)), old(a)) == clip(nat, count(old(s), old(a)) + 2)`.
`old(s)` is the parameter `s` as passed in, and `clip(nat, e)` is `e` cast to `nat` (`count(s, a) + 2`
is computed as an `int`).

---

## Part 1 · `lemma_count_push`

Statement: `count(s, x)` is the number of indices `i` with `s[i] == x`, defined from the right:
`count(s, x) == 0` when `s` is empty, otherwise `count(s.drop_last(), x)` plus 1 if `s.last() == x`
and plus 0 if not. client's goal is `count(s.push(a).push(b).push(a), a) == count(s, a) + 2` for any
integers `a != b`, and its body is frozen as `broadcast use lemma_count_push;`. The lemma's signature
`broadcast proof fn lemma_count_push(s: Seq<int>, y: int, x: int)` is frozen; its `ensures` (a
placeholder that is always true in the stub) and its body are the hole.

### Unfolding at a push

**R1 · `assert(s.push(y).drop_last() =~= s);`** changes the **context**. With fuel 1 the verifier
unfolds `total(s.push(y))` one level by itself, to `total(s.push(y).drop_last()) + y` (the probe). It
does not see that `s.push(y).drop_last()` is `s`. `=~=` makes it compare the two sequences element
by element (extensionality); afterwards they are equal, so `total(s.push(y)) == total(s) + y`.
Placeholders: `total(s)`, the sum of the elements of `s: Seq<int>` (peels off the last element, like
`count`); `y: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(total(s.push(y)) == total(s.push(y).drop_last()) + y);` | ✓ known |
| off R1 `assert(s.push(y).drop_last() =~= s);` | ✗ postcondition `total(s.push(y)) == total(s) + y,` |

### A broadcast lemma used alone

**R2 · `broadcast proof fn` with one `#[trigger]` term, and `broadcast use l;`** changes the
**context**. `broadcast use r2_total_push;` names one lemma, no group. From that line to the end of
its block the verifier knows `∀ s y. total(s.push(y)) == total(s) + y` and uses it at every term of
the shape `total(A.push(B))` that it meets, with `s := A`, `y := B`. The trigger is that shape. It
must mention every parameter: `total(s)` alone says nothing about `y`, and Verus rejects it ("trigger
does not cover variable y"). A broadcast lemma is still proved like any lemma; `r2_total_push` calls
R1's. Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| probe `assert(total(s.push(5)) == total(s) + 5);` | ✗ unknown |
| off R2 `broadcast use r2_total_push;` | ✗ postcondition `total(s.push(5)) == total(s) + 5,` |
| probe `assert(total(s.push(4).push(4)) == total(s) + 8);` | ✗ unknown |

The first probe sits above the `broadcast use` line, so the fact is not in force yet. The last probe
is in `r2_call`, which calls the lemma as a plain lemma, `r2_total_push(s, 4);`. A call gives the fact
at its arguments only, `total(s.push(4)) == total(s) + 4`; the outer term `total(s.push(4).push(4))`
needs a second instance, which only a `broadcast use` (or a second call) supplies.

### Worked combinations

**W1 · R2 in a chain:** the goal mentions `total(s.push(1).push(2).push(3))`, which matches the
trigger with `s := s.push(1).push(2)`, `y := 3`. The fact learned mentions `total(s.push(1).push(2))`,
which matches again, and so on down to `total(s)`. One `broadcast use` line does all three steps.
Each firing makes the term shorter, so the chain stops.

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use r2_total_push;` | ✗ postcondition `total(s.push(1).push(2).push(3)) == total(s) + 6,` |
| probe `assert(total(s.push(1).push(2)) == total(s) + 3);` | ✓ known |
| probe `assert(total(s.push(3).push(2).push(1)) == total(s.push(1).push(2).push(3)));` | ✓ known |

The second probe: both sides are terms of the trigger's shape, so both chains run down to `total(s)`
and the two sides are each `total(s) + 6`.

The exercise is W1 with `count` in place of `total`. client's goal is a chain of three pushes, so its
frozen `broadcast use` fires your lemma three times, once at `y := a`, once at `y := b`, once at
`y := a`, all with `x := a`. Your statement adds an `if` that `total`'s does not need: pushing `y`
adds one occurrence of `x` only when `y == x`.

## Traps

- **Both cases in one equation.** A lemma stated only for `y == x`
  (`y == x ==> #[trigger] count(s.push(y), x) == count(s, x) + 1`) verifies, but client fails: its
  middle push is `b`, and nothing says what pushing `b` does to the count of `a`. A lemma for one fixed
  number (`x == 1 ==> …`) fails too: `a` is arbitrary.
- **The trigger must mention `s`, `y` and `x`.** With `#[trigger]` on `count(s, x)`, Verus stops with
  "trigger does not cover variable y"; on `s.push(y)` alone, "trigger does not cover variable x".
  `count(s.push(y), x)` mentions all three.
- **A valid trigger can still never fire.** A two-term trigger
  `#![trigger count(s.push(y), x), count(s, x)]` is accepted, but it fires only when both terms are
  already present. client's goal has `count(S.push(a), a)` for the full chain but not
  `count(S, a)` for the same `S` (its other term is `count(s, a)`, three pushes shorter), so the lemma
  never fires and client fails.
- **No `#[trigger]` at all** verifies with a warning (Verus picks the trigger). The checker accepts
  it, but write the trigger: it says when the lemma is used.
- **Without the `=~=` step the error is in the lemma, not in client.** client trusts the lemma's
  statement and verifies; the lemma's own `ensures` fails (R1). `assert(s.push(y).drop_last() == s);`
  also works: Verus tries extensionality for `==` between sequences inside an `assert`.
- **`1nat` / `0nat`, not `1` / `0`,** in the `if` of the statement, or Verus asks for type
  annotations.
- **`broadcast use` acts from its line on** (R2's first probe). In client it is the first line.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element spec fn at a push | `assert(s.push(y).drop_last() =~= s);` | R1 |
| a lemma usable as a quantified fact | `broadcast proof fn l(s: Seq<int>, y: int) ensures #[trigger] f(s.push(y)) == …,` | R2 |
| when it fires | at every term matching the `#[trigger]` term; the trigger must mention every parameter | R2 |
| switch one lemma on, no group | `broadcast use l;` (from that line to the end of the block) | R2 |
| the fact at one argument only | a plain call `l(s, 4);` | R2 |
| several nested terms at once | one `broadcast use l;`: each firing produces the next, shorter term | W1 |
| a 0-or-1 term in a `nat` equation | `if c { 1nat } else { 0nat }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

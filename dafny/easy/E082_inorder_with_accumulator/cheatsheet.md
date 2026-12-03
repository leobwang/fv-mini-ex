# E082 · Linear-time in-order flatten: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: a `datatype` with several constructors, functions defined by `match`,
lemmas with `ensures`, a lemma call putting the lemma's `ensures` into the context, and structural
induction (`match` in a lemma, a call of the lemma on each part, `{:induction false}`; E030).
**New here:** generalizing an accumulator: when a recursive function passes a changed accumulator
down, prove a helper lemma about it for every accumulator, then call that lemma at the starting
one.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E082` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the brace or `case` the error points to, what the verifier knows does not give the `ensures`. In an induction over an accumulator function this is usually a hypothesis at the wrong accumulator | state the lemma for every accumulator (R1), then call it at the starting one (R2) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call is on something not known to be smaller, e.g. on `t` itself | call the lemma on a part bound by the `case` (`l`, `r`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `FlattenOk`

Statement: `Tree` is a binary tree, `Leaf` or `Node(left, key, right)`. `Inorder(t)` is the list of
its keys in order (left subtree, key, right subtree); it is the spec, a `ghost function`, and its
`+` copies whole lists. `InorderAcc(t, acc)` walks `t` from the right, putting each key in front
of the list `acc` built so far, and `Flatten(t) = InorderAcc(t, [])`. Prove
`Flatten(t) == Inorder(t)`. The recursion on the left subtree runs with a nonempty accumulator,
so the statement about `[]` alone cannot be proved by induction: generalize it first.

### Generalizing the accumulator

**R1 · a lemma about `F(x, acc)` for every `acc`** changes the **goal**. Placeholders:
`datatype List = Nil | Cons(head: int, tail: List)`, the spec `Rev(l)` (the elements of `l` in
reverse, built by `Rev(t) + [h]`), the accumulator version `RevAcc(l, acc)` (each head goes in
front of `acc`: `RevAcc(Cons(h, t), acc) = RevAcc(t, [h] + acc)`), and
`FastRev(l) = RevAcc(l, [])`. The statement you want, `FastRev(l) == Rev(l)`, fixes the
accumulator at `[]`. Its induction hypothesis is then about `RevAcc(t, [])`, but unfolding gives
`RevAcc(t, [h])`: the hypothesis never applies. The general statement
`RevAcc(l, acc) == Rev(l) + acc` holds for every `acc`, so its hypothesis can be called at the
accumulator the function passes down, `[h] + acc`. That call is the step. Afterwards
`Rev(t) + ([h] + acc)` is the goal `Rev(l) + acc` regrouped, which the verifier sees by itself.

| Experiment | Verifier |
|---|---|
| probe `assert RevAcc(l, acc) == RevAcc(t, [h] + acc);` | ✓ known |
| probe `assert RevAcc(t, [h] + acc) == Rev(t) + ([h] + acc);` | ✗ unknown |
| off R1 `R1_rev_acc(t, [h] + acc);` | ✗ postcondition `ensures RevAcc(l, acc) == Rev(l) + acc` |
| probe `lemma {:induction false} R1_direct(l: List) ensures FastRev(l) == Rev(l) { match l case Nil => case Cons(_, t) => R1_direct(t); }` | ✗ unknown |
| probe `lemma R1_direct_auto(l: List) ensures FastRev(l) == Rev(l) { }` | ✗ unknown |
| probe `lemma R1_auto(l: List, acc: seq<int>) ensures RevAcc(l, acc) == Rev(l) + acc { }` | ✓ known |

The first probe is the one-level unfolding; the second is the hypothesis at the new accumulator,
which only the call supplies. `R1_direct` is the induction on the fixed-`[]` statement, written
by hand: it fails. `R1_direct_auto` is the same statement left to Dafny's automatic induction: it
fails too, for the same reason. `R1_auto` is the general statement with an empty body and no
`{:induction false}`: Dafny's automatic induction proves it, because its hypothesis holds for every
`acc`. So in the exercise the hard part is the *statement* of the helper, not its proof.

### Using the general lemma

**R2 · a call of the general lemma at the starting accumulator** changes the **context**:
`R1_rev_acc(l, []);` makes `RevAcc(l, []) == Rev(l) + []` known. `FastRev(l)` unfolds to
`RevAcc(l, [])` by itself, and `s + [] == s` is known for every sequence, so the goal
`FastRev(l) == Rev(l)` follows. No `match` and no induction here: the induction lives in the
general lemma. Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| probe `assert FastRev(l) == RevAcc(l, []);` | ✓ known |
| off R2 `R1_rev_acc(l, []);` | ✗ postcondition `ensures FastRev(l) == Rev(l)` |
| probe `assert Rev(l) + [] == Rev(l);` | ✓ known |

### Worked combinations

**W1 · R1 on a tree:** `datatype Tree = Leaf | Node(left: Tree, val: int, right: Tree)`, the spec
`Size(t)` (the number of `Node`s), and `SizeAcc(t, n)`, the same count added to the accumulator
`n`: `SizeAcc(Node(l, _, r), n) = SizeAcc(l, 1 + SizeAcc(r, n))`. The general statement is
`SizeAcc(t, n) == Size(t) + n` for every `n`. `SizeAcc` recurses twice, so the induction makes two
calls, each at the accumulator `SizeAcc` passes to that subtree: `n` for `r`, and
`1 + SizeAcc(r, n)` for `l`. With `{:induction false}` both are needed; without the attribute an
empty body verifies, as in R1's `R1_auto`. `SizeAcc(t, 0) == Size(t)` would then be R2 at `n = 0`.

| Experiment | Verifier |
|---|---|
| probe `assert SizeAcc(t, n) == SizeAcc(l, 1 + SizeAcc(r, n));` | ✓ known |
| off W1 `W1_size_acc(r, n);` | ✗ postcondition `ensures SizeAcc(t, n) == Size(t) + n` |
| off W1 `W1_size_acc(l, 1 + SizeAcc(r, n));` | ✗ postcondition `ensures SizeAcc(t, n) == Size(t) + n` |

The exercise is W1 with a list of keys as the accumulator, then R2 at `acc = []`.

## Traps

- **The direct induction gets stuck.** Inducting on `FlattenOk` itself (by hand or by Dafny's
  automatic induction, which is on for `FlattenOk`) gives a hypothesis about
  `InorderAcc(l, [])`, but `Flatten(Node(l, k, r))` unfolds to `InorderAcc(l, [k] + …)`. The
  empty stub fails for this reason: "a postcondition could not be proved on this return path".
- **No `{:induction false}` on `FlattenOk`.** It is not needed: Dafny's own induction fails on
  the fixed-`[]` statement (R1's `R1_direct_auto` probe), so the empty stub already fails. Your
  helper may also leave the attribute off and keep an empty body (R1's `R1_auto` probe).
- **Generalize over the accumulator, not just the tree.** A helper with only the tree as
  parameter (`ensures InorderAcc(t, []) == Inorder(t)`) is the original statement again: its
  proof fails the same way.
- **The order of the concatenation.** `InorderAcc(t, acc)` puts the keys of `t` *before* `acc`:
  `Inorder(t) + acc`. The other order, `acc + Inorder(t)`, is false and fails.
- **Each call at the accumulator the function passes.** In a hand-written induction, the call for
  the left subtree uses `[k] + InorderAcc(r, acc)`, not `acc`; with `acc` the hypothesis is about
  the wrong list and the `Node` case fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a function whose recursion changes an accumulator | a helper lemma over every accumulator: `ensures F(x, acc) == Spec(x) + acc` | R1 |
| the induction hypothesis at a changed accumulator | the recursive call at the accumulator the function passes: `L(t, [h] + acc);` | R1 |
| let Dafny prove the general lemma | leave `{:induction false}` off; an empty body | R1 |
| two recursive uses (a tree) | one call per subtree, each at its own accumulator | W1 |
| the statement at the starting accumulator | one call: `L(x, []);` (`s + [] == s` is known) | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

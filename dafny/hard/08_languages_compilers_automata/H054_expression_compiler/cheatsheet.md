# H054 · Expression compiler: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, recursive functions, lemmas, `requires`/`ensures`,
sequences, concatenation `s + t` and slices `s[1..]`. **New here:** structural induction over a
datatype (`match` and a lemma call per subterm), induction on a sequence's length, the
head/tail-of-a-concatenation step, generalizing an induction hypothesis to every accumulator (or
stack), and splitting a three-piece concatenation with an append lemma.

A **stack machine** runs a list of instructions; each instruction changes a stack of numbers
(here a `seq<int>` whose last element is the top). **Postfix order** writes an operation after its
operands: `1 + 2` becomes `Push(1), Push(2), IAdd`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H054` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in that case of the proof, what the verifier knows does not give the `ensures` | the missing induction hypothesis (a lemma call), an extensionality step (R3), or a call of a helper lemma |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| missing case in match expression: Var(_) | a `match` in a function leaves out a constructor | one `case` per constructor |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call is not on a smaller argument | call it on `s[1..]` or on a subterm |
| index out of range | `s[0]` where `s` may be empty | split on `\|s\| == 0` first |
| lower bound out of range | `s[1..]` where `s` may be empty | split on `\|s\| == 0` first |

---

## Part 1 · `Compile`

Statement: `Compile(e)` is the stack-machine code for `e`. The proof in Part 2 says what that code
must do: running it on an empty stack leaves exactly `[Eval(e, env)]`.

### A function by match, and induction over its datatype

**R1 · structural induction (`match t` and a lemma call per subtree)** changes the **context**.
In each `case`, the function being reasoned about unfolds one level by itself: in the `Node` case,
`Flatten(t)` is `Flatten(l) + [v] + Flatten(r)`. What it does not know is the statement for the
subtrees. A call `R1_len(l);` adds the lemma's `ensures` at `l` (the induction hypothesis). The
lemma carries `{:induction false}`, so Dafny does not add those hypotheses by itself and the calls
are what proves it. The guide's `Flatten` is also the shape of a seq-valued function by `match`:
one `case` per constructor, the pieces joined with `+`. Placeholders: `t: Tree`, `Flatten`,
`Size`.

| Experiment | Verifier |
|---|---|
| probe `assert Flatten(t) == Flatten(l) + [v] + Flatten(r);` | ✓ known |
| probe `assert \|Flatten(l)\| == Size(l);` | ✗ unknown |
| off R1 `R1_len(l);` | ✗ postcondition `ensures \|Flatten(t)\| == Size(t)` |
| off R1 `R1_len(r);` | ✗ postcondition `ensures \|Flatten(t)\| == Size(t)` |
| probe `assert Flatten(Node(Node(Leaf, 1, Leaf), 2, Leaf)) == [1, 2];` | ✓ known |
| probe `assert Flatten(Node(Node(Leaf, 1, Leaf), 2, Leaf)) == [2, 1];` | ✗ unknown |

The last two probes sit in `R1_example`: on a concrete value the verifier unfolds the function all
the way, so an `assert` in a lemma is a quick test of a definition. For `Compile`, both
`assert Compile(Add(Const(1), Const(2))) == [Push(1), Push(2), IAdd];` and the same with
`Exec(…, [], env) == [3]` verify for a correct definition.

## Part 2 · `CompileCorrect`

Statement: for every expression `e` and environment `env` (a function `string -> int` giving
each variable name its value; `Var` and `Load` read it),
`Exec(Compile(e), [], env) == [Eval(e, env)]`. Two milestones come first: `ExecAppend` (running
two pieces of code one after the other) and `CompileGen` (what `Compile(e)` does to any stack).

### Induction on a sequence

**R2 · a lemma call on `s[1..]`** changes the **context**: the lemma's `ensures` for the shorter
sequence becomes known. That is induction on `|s|`. Dafny proves termination by itself, since
`|s[1..]| < |s|`. Placeholders: `s: seq<int>`, `CountPos` (which peels off the first element).

| Experiment | Verifier |
|---|---|
| probe `assert CountPos(s) == (if s[0] > 0 then 1 else 0) + CountPos(s[1..]);` | ✓ known |
| off R2 `R2_bound(s[1..]);` | ✗ postcondition `ensures CountPos(s) <= \|s\|` |

### The head and tail of a concatenation

**R3 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**. A function that peels off
the first element (`CountPos` here, `Exec` in the exercise) unfolds on `s + t` to `(s + t)[0]` and
`(s + t)[1..]`. The head is known to be `s[0]`, but the verifier does not see by itself that the
tail is `s[1..] + t`. The assert makes it compare the two sequences element by element
(extensionality); afterwards the unfolded call is about `s[1..] + t`, the shape the induction
hypothesis has. When `s` is empty, the same is true of `s + t == t`. Placeholders:
`s t: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + t)[0] == s[0];` | ✓ known |
| off R3 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures CountPos(s + t) == (if s[0] > 0 then 1 else 0) + CountPos(s[1..] + t)` |
| off R3 `assert s + t == t;` | ✗ postcondition `ensures CountPos(s + t) == CountPos(t)` |

### Generalizing the induction hypothesis

**R4 · prove the statement for every accumulator, then call it at the one you need.** It changes
the **goal**: a stronger statement to prove, whose induction hypothesis is strong enough.
`SumAcc(s, 0) == Sum(s)` cannot be proved by induction as stated: `SumAcc(s, 0)` unfolds to
`SumAcc(s[1..], s[0])`, a call at accumulator `s[0]`, while the hypothesis would be about
accumulator `0`. The general `SumAcc(s, acc) == acc + Sum(s)` calls itself at `acc + s[0]`. The
particular case is then one lemma call, which changes the **context**. In the exercise the
accumulator is the stack: `CompileGen` is the statement for every stack `st`. Placeholders:
`s: seq<int>`, `acc: int`.

| Experiment | Verifier |
|---|---|
| probe `assert SumAcc(s, acc) == SumAcc(s[1..], acc + s[0]);` | ✓ known |
| off R4 `R4_general(s[1..], acc + s[0]);` | ✗ postcondition `ensures SumAcc(s, acc) == acc + Sum(s)` |
| off R4 `R4_general(s, 0);` | ✗ postcondition `ensures SumAcc(s, 0) == Sum(s)` |
| probe `assert SumAcc(s, 0) == Sum(s);` | ✗ unknown |

`R4_zero` has no `{:induction false}`, so without its step Dafny tries automatic induction, and
fails for the reason above. The last probe sits in `R4_weak`, which assumes what the `acc = 0`
statement would give as its hypothesis (`SumAcc(s[1..], 0) == Sum(s[1..])`): the goal still does
not follow.

### Worked combinations

**W1 · R2 + R3:** `CountPos(s + t) == CountPos(s) + CountPos(t)`, by induction on `|s|`. Empty
`s`: the R3 step for `s + t == t`. Otherwise the R3 step for the tail, then the lemma on `s[1..]`
(R2). `ExecAppend` has this shape, with the stack carried along: the call on `c1[1..]` is at the
stack after one `Step`.

| Experiment | Verifier |
|---|---|
| off W1 `assert s + t == t;` | ✗ postcondition `ensures CountPos(s + t) == CountPos(s) + CountPos(t)` |
| off W1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures CountPos(s + t) == CountPos(s) + CountPos(t)` |
| off W1 `W1_append(s[1..], t);` | ✗ postcondition `ensures CountPos(s + t) == CountPos(s) + CountPos(t)` |

**W2 · W1 twice:** a three-piece concatenation. `s + [x] + t` is parsed as `(s + [x]) + t`, so
split there (W1 with the pieces `s + [x]` and `t`), and split `s + [x]` (W1 with `s` and `[x]`).
`Compile(a) + Compile(b) + [IAdd]` is grouped the same way.

| Experiment | Verifier |
|---|---|
| off W2 `W1_append(s + [x], t);` | ✗ postcondition `ensures CountPos(s + [x] + t) == CountPos(s) + (if x > 0 then 1 else 0) + CountPos(t)` |
| off W2 `W1_append(s, [x]);` | ✗ postcondition `ensures CountPos(s + [x] + t) == CountPos(s) + (if x > 0 then 1 else 0) + CountPos(t)` |
| probe `assert (s + [x] + t)[..\|s\|] == s;` | ✓ known |

The probe shows that cutting a prefix back off a concatenation needs no step: the same is true of
dropping the two top elements of `st + [p] + [q]`.

**W3 · R1 + R4:** `TAcc(t, 0) == TreeSum(t)`. `TAcc` walks the tree left to right with a running
total. Prove the statement for every accumulator by structural induction; in the `Node` case the
two hypotheses are used at **different** accumulators: `acc` for the left subtree, and what the
left walk returns (plus `v`) for the right subtree. Then one call at `0`. `CompileGen` uses its
hypotheses the same way: `a` at the stack `st`, `b` at the stack `a` leaves.

| Experiment | Verifier |
|---|---|
| probe `assert TAcc(t, acc) == TAcc(r, TAcc(l, acc) + v);` | ✓ known |
| off W3 `W3_general(l, acc);` | ✗ postcondition `ensures TAcc(t, acc) == acc + TreeSum(t)` |
| off W3 `W3_general(r, TAcc(l, acc) + v);` | ✗ postcondition `ensures TAcc(t, acc) == acc + TreeSum(t)` |
| off W3 `W3_general(t, 0);` | ✗ postcondition `ensures TAcc(t, 0) == TreeSum(t)` |

The exercise combines them: `ExecAppend` is W1 with a stack, and `CompileGen` is W3 with W2's
splitting in the `Add` and `Mul` cases.

## Traps

- **The empty-stack statement is too weak as an induction hypothesis** (R4). Proving
  `CompileCorrect` directly by `match e`, with the two `ExecAppend` splits and the calls
  `CompileCorrect(a, env); CompileCorrect(b, env);`, fails with "a postcondition could not be
  proved": the code for `b` runs on the stack `[Eval(a, env)]`, not on `[]`. Prove what
  `Compile(e)` does to any stack.
- **`{:induction false}` in the guide, not in the exercise.** The guide's induction lemmas carry it
  so that their recursive calls are needed steps. The exercise's milestones do not, so Dafny's
  automatic induction supplies the recursive calls there (the solution verifies without
  `ExecAppend(c1[1..], …)` and the `CompileGen` calls on `a` and `b`). The R3 steps and the
  `ExecAppend` calls in `CompileGen` are needed either way.
- **Grouping.** `c1 + c2 + c3` is `(c1 + c2) + c3`: split at `(c1 + c2, c3)` and at `(c1, c2)`
  (W2). In `CompileGen`, splitting instead at `(Compile(a), Compile(b) + [IAdd])` and
  `(Compile(b), [IAdd])` fails with "a postcondition could not be proved" in the `Add` case. The
  order of the two calls does not matter.
- **Operand order.** Postfix code puts the left operand's code first. The two operands swapped in
  the `Add` case fails `CompileGen` in that case, even though `+` is commutative: the proof follows
  the code.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a seq-valued function on a datatype | `match e case C(x) => [...] case D(a, b) => F(a) + F(b) + [...]` | R1 |
| test a definition on a value | `assert F(D(C(1), C(2))) == [...];` in a lemma | R1 |
| structural induction | `match t case Leaf => case Node(l, v, r) => L(l); L(r);` | R1 |
| induction on a sequence | `if \|s\| > 0 { L(s[1..]); }` | R2 |
| unfold a first-element function on `s + t` | `assert (s + t)[1..] == s[1..] + t;` | R3 |
| `s + t` when `s` is empty | `assert s + t == t;` | R3 |
| an induction hypothesis at a different accumulator or stack | prove it for every `acc`, call `L(s[1..], acc + s[0]);` | R4 |
| the particular case | one call `L(s, 0);` (`CompileGen(e, [], env);`) | R4 |
| a fold over `s + t` | append lemma: induction on `\|s\|` with both R3 steps | W1 |
| split `a + b + c` | append lemma at `(a + b, c)`, then at `(a, b)` | W2 |
| hypotheses at different states | `L(l, acc); L(r, TAcc(l, acc) + v);` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

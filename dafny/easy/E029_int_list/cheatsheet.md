# E029 · Integer list length: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and methods with `ensures`, sequences (`[]`, `[x]`, `s + t`,
`|s|`).
**New here:** a recursive `datatype` (a cons list: either `Nil`, or `Cons(head, tail)` with a
first element `head` and the rest of the list `tail`, itself a list), `match` with one case per
constructor and the wildcard `_`, the constructor test `t.C?`, and recursive functions on such a
type: termination with no `decreases`, and the function's own `ensures` known at its recursive calls.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E029` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value on that path breaks the `ensures`, or a caller needs a fact the callee's `ensures` does not state | fix the case on that path; or add the fact to the callee's `ensures` |
| missing case in match expression: `Cons(_, _)` | the `match` has no case for that constructor | add the case |
| cannot prove termination; try supplying a decreases clause | a recursive call is not on a part of the argument (with no `decreases`, Dafny compares the parameters) | call on a field: the tail `t` of `Cons(h, t)`, not `l` itself or a value built around it |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Length`

Statement: `datatype IntList = Nil | Cons(head: int, tail: IntList)` is a cons list of ints, and
`ToSeq(l)` is the sequence it represents (`ToSeq(Cons(1, Cons(2, Nil))) == [1, 2]`). `Length(l)`
must equal `|ToSeq(l)|`, the number of elements.

### Taking a value apart

**R1 · `match t { case Leaf => … case Node(_, k, _) => … }`** changes the **context**. Each case
names one constructor of the datatype. Inside the case the verifier knows that `t` was built with
that constructor, and the names in the pattern are `t`'s fields: in `case Node(_, k, _)` it knows
`k == t.key` and `t == Node(t.left, k, t.right)`. `_` stands for a field you do not need. The cases
must cover every constructor that `t` can have there (else "missing case in match expression"); only
one that a known fact rules out, such as `requires t.Node?`, may be left out. In a function body
`match` is an expression: `match t case Leaf => e1 case Node(l, k, r) => e2`. The braces around the
cases are optional, in a method and in a function alike. In R1's `ensures`, `t.Node?` is true when
`t` was built with `Node` (and false when it is `Leaf`): every constructor `C` gives such a test
`t.C?`. Placeholders: the guide's `datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)`;
the result `n` starts at `0`.

| Experiment | Verifier |
|---|---|
| probe `assert t == Leaf;` | ✓ known |
| probe `assert k == t.key;` | ✓ known |
| probe `assert t == Node(t.left, k, t.right);` | ✓ known |
| off R1 `n := k;` | ✗ postcondition `ensures t.Node? ==> n == t.key` |

### Recursion on the tail

**R2 · a recursive function on a recursive datatype** changes the **goal list** and the
**context**. Every recursive call adds a termination goal. A call on a *field* of the argument
(`l` or `r` inside `case Node(l, _, r)`, the tail `t` inside `case Cons(h, t)`) is on a smaller
value, so Dafny proves termination with no `decreases` clause. A call on the argument itself, or on
a value built around it, is not. The function's `ensures` is known at every call, its own
recursive calls included: at `R2_Size(l)` the verifier knows `R2_Size(l) == |Keys(l)|`. That is the
induction, and you write nothing for it. Callers know only the `ensures`: without it, `R2_use`
fails, because "`R2_Size` counts the keys" would need an induction that a caller never does.
Placeholders: `Keys(t)`, the keys of the tree `t` from left to right; `R2_Size(t)`, the number of
its nodes.

| Experiment | Verifier |
|---|---|
| off R2 `ensures R2_Size(t) == \|Keys(t)\|` | ✗ postcondition `ensures n == 2 * \|Keys(t)\| + 1` |
| probe `assert R2_Size(l) == \|Keys(l)\|;` | ✓ known |
| probe `assert R2_Size(t) >= 0;` | ✗ termination `assert R2_Size(t) >= 0;` |

The first probe is the induction hypothesis, known with nothing written. The second calls the
function on its own argument `t`: no smaller, so "cannot prove termination".

---

## Part 2 · `Snoc`

Statement: `Snoc(l, x)` appends `x` at the end of the list: `ToSeq(Snoc(l, x)) == ToSeq(l) + [x]`.
It uses R1 and R2 again, now in a function that *builds* a list.

### Worked combinations

**W1 · R1 + R2:** insert `x` as the new leftmost key of a tree. `W1_AddLeft` walks down the left
side and rebuilds each `Node` around the result of the recursive call on `l` (R2), with the key `k`
and right subtree `r` of the `Node` it took apart (R1). Its `ensures` says which sequence the new
tree represents; at the recursive call it is known for `l`, and the verifier does the sequence
arithmetic `([x] + Keys(l)) + [k] + Keys(r) == [x] + (Keys(l) + [k] + Keys(r))` by itself. The
caller `W1_use` adds two keys and relies on that `ensures` alone.

| Experiment | Verifier |
|---|---|
| off W1 `ensures Keys(W1_AddLeft(t, x)) == [x] + Keys(t)` | ✗ postcondition `ensures Keys(u) == [1, 2] + Keys(t)` |
| probe `assert Keys(W1_AddLeft(l, x)) == [x] + Keys(l);` | ✓ known |

`Snoc` is the same walk on a list: down the tails, rebuilding each `Cons` cell around the
recursive result, with the new element placed where the walk stops.

## Traps

- **`Snoc` puts `x` at the end.** `Cons(x, l)` puts it in front: "a postcondition could not be
  proved on this return path". So does dropping the head (returning only the recursive result).
- **Recurse on the tail, not on `l`.** `Snoc(l, x)` inside `Snoc`'s own `Cons` case gives "cannot
  prove termination; try supplying a decreases clause". A call on the field `t` needs no
  `decreases`.
- **One case per constructor.** Here nothing is known about the shape of `l`, so a `match` without a
  `Nil` (or `Cons`) case gives "missing case in match expression".
- **No lemma is needed.** The `ensures` of `Length` and `Snoc` is the induction hypothesis at the
  recursive call (R2), and the verifier rearranges `[h] + (ToSeq(t) + [x])` itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive type | `datatype IntList = Nil \| Cons(head: int, tail: IntList)` | |
| take a value apart | `match l case Nil => e1 case Cons(h, t) => e2` | R1 |
| ignore a field | `case Cons(_, t) => …` | R1 |
| the same, with optional braces (statement or expression) | `match t { case Leaf => … case Node(_, k, _) => … }` | R1 |
| which constructor built `t` | `t.Node?`, `t.Leaf?` (true or false) | R1 |
| recursion that terminates | call on a field: `F(t)` inside `case Cons(h, t)`; no `decreases` | R2 |
| induction for a recursive function | nothing: its `ensures` is known at the recursive call | R2 |
| what callers know | only the `ensures`: put the fact there | R2 |
| build a value around the recursive result | `case Node(l, k, r) => Node(F(l, x), k, r)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

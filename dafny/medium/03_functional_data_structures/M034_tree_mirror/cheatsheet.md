# M034 · Tree mirror: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, recursive functions, lemmas, `requires`/`ensures`,
sequences, slices `s[1..]` and concatenation `a + b`. **New here:** functions and lemmas by
`match` on a generic tree, structural induction with `{:induction false}`, induction on a
sequence, and the extensionality steps for the head and tail of a concatenation.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M034` checks that.

## Reading the verifier output

Placeholders: `F` is the sequence function that peels off the first element (`NegS` in the
guide, `RevSeq` in the exercise); `L` is the lemma being proved.

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (at a `case` line, + related location: the `ensures`) | in that case of the `match`, what the verifier knows does not give the `ensures` | the induction hypotheses: call the lemma on each subtree (R1) |
| a postcondition could not be proved on this return path (in `Mirror`'s body, + related location: `Mirror`'s `ensures`) | that case of `Mirror` does not build the tree its `ensures` names | build exactly that tree: swap the children and recurse on both (R1) |
| a postcondition could not be proved on this return path (at an `if` / `else` branch) | in that branch, the verifier cannot connect `F(a + b)` to `F(a[1..] + b)` or `F(b)` | the R2 step for the tail or the empty case, or the call on `a[1..]` (R3) |
| a postcondition could not be proved on this return path (at the lemma's opening `{`, empty body) | the lemma has `{:induction false}` and no proof | write the proof: `match` and the recursive calls |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot prove termination; try supplying a decreases clause | a recursive call is not on a smaller argument (e.g. `L(t);` inside `L(t)`) | call the lemma on a subtree or on `s[1..]`, never on `t` or `s` itself |

---

## Part 1 · `Mirror`

Statement: `Mirror(t)` is `t` with the two children of every node swapped. The spec's two
`ensures` say exactly that, one per constructor: a `Leaf` maps to a `Leaf`, and a `Node` maps to
a `Node` with the same value whose children are the mirrors of the old children, swapped. Together
they pin `Mirror` down (by induction on the tree there is only one such function), so the body is
those two cases written as a `match`. The verifier checks the body against them, and the three
lemmas are proved from them.

### Functions and lemmas by `match`

**R1 · structural induction (`match t` and a call per subtree)** changes the **goal list** and
the **context**. In a function, `match t case Tip => … case Bin(a, k, b) => …` gives one result
per constructor, and a result may call the function on `a` and `b`; the verifier unfolds such a
function all the way on a concrete tree. In a lemma, the `match` splits the goal into one goal per
constructor, and in the `Bin` case the context knows `t == Bin(a, k, b)`, so `Tips(t)` and
`Post(t)` unfold one level by themselves. A call `R1_tips(a);` puts the lemma's `ensures` at `a`
into the context (the induction hypothesis). The spec lemmas carry `{:induction false}`, which
turns off Dafny's automatic induction: without it, Dafny would try such calls by itself (the
`R1_auto` probe). Placeholders: `t: BTree<T>` with `T` any type, `a`, `k`, `b` the parts of a
`Bin`.

| Experiment | Verifier |
|---|---|
| probe `assert Post(t) == Post(a) + Post(b) + [k];` | ✓ known |
| probe `assert Tips(a) == \|Post(a)\| + 1;` | ✗ unknown |
| off R1 `R1_tips(a);` | ✗ postcondition `ensures Tips(t) == \|Post(t)\| + 1` |
| off R1 `R1_tips(b);` | ✗ postcondition `ensures Tips(t) == \|Post(t)\| + 1` |
| probe `lemma R1_auto<T>(t: BTree<T>) ensures Tips(t) == \|Post(t)\| + 1 { }` | ✓ known |
| probe `lemma {:induction false} R1_none<T>(t: BTree<T>) ensures Tips(t) == \|Post(t)\| + 1 { }` | ✗ postcondition `ensures Tips(t) == \|Post(t)\| + 1` |
| probe `assert Post(Bin(Bin(Tip, 1, Tip), 2, Tip)) == [1, 2];` | ✓ known |
| probe `assert Post(Bin(Bin(Tip, 1, Tip), 2, Tip)) == [2, 1];` | ✗ unknown |
| probe `assert Neg(Bin(Tip, 3, Tip)) == Bin(Tip, -3, Tip);` | ✓ known |

The second probe is the gap the calls close: the unfolding is free, the hypothesis is not. The
last three probes (in `R1_example`) are how to test a function by `match`, such as your `Mirror`,
before proving anything about it.

## Part 2 · `MirrorMirror`

Statement: mirroring twice gives the tree back. R1's shape on a function that builds a tree.

### Worked combination

**W1 · R1 on a tree-building function:** `Neg(Neg(t)) == t`. In the `Bin` case
`Neg(Neg(t))` unfolds two levels by itself, to a `Bin` built from `Neg(Neg(a))` and
`Neg(Neg(b))`; the hypothesis on each subtree finishes it.

| Experiment | Verifier |
|---|---|
| probe `assert Neg(Neg(t)) == Bin(Neg(Neg(a)), k, Neg(Neg(b)));` | ✓ known |
| off W1 `W1_negneg(a);` | ✗ postcondition `ensures Neg(Neg(t)) == t` |
| off W1 `W1_negneg(b);` | ✗ postcondition `ensures Neg(Neg(t)) == t` |

## Part 3 · `SizeMirror`

Statement: mirroring keeps the number of nodes. It uses R1 only: `R1_tips` is the same shape
(`match t`, then the lemma on each subtree).

## Part 4 · `InorderMirror`

Statement: the in-order traversal of the mirror is the reversed in-order traversal. `RevSeq`
peels off the first element and puts it at the end, so this needs a helper lemma about `RevSeq`
of a concatenation, proved by induction on a sequence, before the tree induction.

### The head and tail of a concatenation

**R2 · `assert (s + t)[1..] == s[1..] + t;`** (and `assert s + t == t;` when `s` is empty)
changes the **context**. A function that peels off the first element (`NegS` in the guide,
`RevSeq` in the exercise) unfolds `NegS(s + t)` by itself to `(s + t)[0]` and
`NegS((s + t)[1..])`. To turn that into a statement about `s[1..] + t`, the verifier needs
"the tail of `s + t` is `s[1..] + t`", which it does not see by itself. The assert makes it
compare the two sequences element by element (extensionality); afterwards
`NegS((s + t)[1..])` and `NegS(s[1..] + t)` are the same term. When `s` is empty, `s + t` and
`t` are different terms until the same kind of assert. Placeholders: `s t: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + t)[0] == s[0];` | ✓ known |
| probe `assert NegS(s + t) == [-s[0]] + NegS((s + t)[1..]);` | ✓ known |
| off R2 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures NegS(s + t) == [-s[0]] + NegS(s[1..] + t)` |
| probe `assert \|s + t\| == \|t\|;` | ✓ known |
| off R2 `assert s + t == t;` | ✗ postcondition `ensures NegS(s + t) == NegS(t)` |

### Induction on a sequence

**R3 · a call of the lemma on `s[1..]`** changes the **context**: the lemma's `ensures` for the
shorter sequence becomes known (the induction hypothesis). Dafny proves termination by itself
(`|s[1..]| < |s|`). As in R1, `{:induction false}` makes the call necessary. Placeholders:
`s: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert NegS(s) == [-s[0]] + NegS(s[1..]);` | ✓ known |
| probe `assert \|NegS(s[1..])\| == \|s[1..]\|;` | ✗ unknown |
| off R3 `R3_len(s[1..]);` | ✗ postcondition `ensures \|NegS(s)\| == \|s\|` |

### Worked combinations

**W2 · R2 + R3:** `NegS(s + t) == NegS(s) + NegS(t)`, by induction on the first sequence.
`s` empty: the concatenation is just `t` (R2). `s` nonempty: the tail of the concatenation is
`s[1..] + t` (R2), then the lemma on `s[1..]` (R3).

| Experiment | Verifier |
|---|---|
| off W2 `assert s + t == t;` | ✗ postcondition `ensures NegS(s + t) == NegS(s) + NegS(t)` |
| off W2 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures NegS(s + t) == NegS(s) + NegS(t)` |
| off W2 `W2_concat(s[1..], t);` | ✗ postcondition `ensures NegS(s + t) == NegS(s) + NegS(t)` |

The exercise's helper about `RevSeq(a + b)` is W2's shape. `RevSeq` puts the first element at
the end, so its version of the statement swaps the order of the two pieces on the right.

**W3 · R1 + W2:** `Post(Neg(t)) == NegS(Post(t))`, a tree function and a sequence function
meeting. `Bin` case: the hypothesis on each subtree (R1), then split `NegS` of
`Post(a) + Post(b) + [k]` with W2 twice. `+` groups to the left, so that is
`(Post(a) + Post(b)) + [k]`: split at `[k]` first, then inside the first part. That `+` on
sequences is associative is provable when you assert it (the second probe), but the verifier
does not apply it by itself inside `NegS`: splitting at the other grouping,
`W2_concat(Post(a), Post(b) + [k]); W2_concat(Post(b), [k]);`, fails unless you first assert
`Post(a) + Post(b) + [k] == Post(a) + (Post(b) + [k]);`. `NegS([k])` unfolds by itself.

| Experiment | Verifier |
|---|---|
| probe `assert Post(t) == (Post(a) + Post(b)) + [k];` | ✓ known |
| probe `assert (Post(a) + Post(b)) + [k] == Post(a) + (Post(b) + [k]);` | ✓ known |
| off W3 `W3_post(a);` | ✗ postcondition `ensures Post(Neg(t)) == NegS(Post(t))` |
| off W3 `W3_post(b);` | ✗ postcondition `ensures Post(Neg(t)) == NegS(Post(t))` |
| off W3 `W2_concat(Post(a) + Post(b), [k]);` | ✗ postcondition `ensures Post(Neg(t)) == NegS(Post(t))` |
| off W3 `W2_concat(Post(a), Post(b));` | ✗ postcondition `ensures Post(Neg(t)) == NegS(Post(t))` |
| probe `assert NegS([k]) == [-k];` | ✓ known |

The exercise's `Node` case is W3's shape, with `Inorder(l) + [x] + Inorder(r)` in place of
`Post(a) + Post(b) + [k]`.

## Traps

- **`{:induction false}`.** The spec lemmas carry it so that an empty body fails: Dafny's
  automatic induction would otherwise prove MirrorMirror and SizeMirror by itself (the `R1_auto`
  and `R1_none` probes). With it, every hypothesis comes from a call you write.
- **Write `Mirror` first.** The stub's `Mirror` returns `t` unchanged, and the identity is an
  involution that keeps `Size`: with the stub, MirrorMirror and SizeMirror verify with empty
  bodies. Only `Mirror`'s own `Node` `ensures` and InorderMirror fail.
- **`Mirror`'s errors show up in `Mirror`.** A `Mirror` that forgets to swap, or swaps without
  recursing, fails its second `ensures` at its `Node` case. The lemmas use `Mirror`'s `ensures`,
  not its body, so they still verify: fix the body until `Mirror` itself is clean.
- **A helper without `{:induction false}`.** Give your `RevSeq` helper `{:induction false}`, as
  W2 has, so that its recursive call is needed. Without the attribute, it verifies without its
  recursive call (automatic induction supplies it), but never without the two R2 asserts.
- **`+` groups to the left.** `Inorder(l) + [x] + Inorder(r)` is `(Inorder(l) + [x]) + Inorder(r)`.
  Call the helper on that grouping: at `Inorder(l) + [x]` and `Inorder(r)`, then at `Inorder(l)`
  and `[x]` (the order of the two calls does not matter). The other grouping,
  `Inorder(l) + ([x] + Inorder(r))`, fails at the `Node` case unless you first
  `assert Inorder(l) + [x] + Inorder(r) == Inorder(l) + ([x] + Inorder(r));`: associativity is
  provable when asserted, but the verifier does not apply it by itself inside `RevSeq`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function on a tree, one result per constructor | `match t case Leaf => … case Node(l, x, r) => …` | R1 |
| test a function on a concrete tree | `assert F(Node(Node(Leaf, 1, Leaf), 2, Leaf)) == …;` in a lemma | R1 |
| structural induction | `match t case Leaf => case Node(l, _, r) => L(l); L(r);` | R1 |
| why the empty body fails | `{:induction false}`: no automatic induction hypotheses | R1 |
| the tail of a concatenation | `assert (a + b)[1..] == a[1..] + b;` | R2 |
| an empty sequence on the left | `assert a + b == b;` (when `\|a\| == 0`) | R2 |
| induction on a sequence | `if \|a\| > 0 { …; L(a[1..], b); }` | R3 |
| a function of a concatenation | a helper lemma by induction on the first sequence | W2 |
| a traversal of a transformed tree | the hypotheses on both subtrees, then the helper at each `+` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

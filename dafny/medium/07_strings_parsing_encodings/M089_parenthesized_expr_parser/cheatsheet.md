# M089 · Parse what you print: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
sequences, slices `s[k..]` and concatenation `+`. A `string` is a `seq<char>`. From E097: a
**prefix parser** returns `Option<(T, string)>`, `None` or `Some((v, rest))`, where `rest` is the
text it did not consume. From E098: the rest of a concatenation, `(u + v)[|u|..]`, is known to be
`v` once it is written down. **New here:** termination of a function whose recursive call is on
the result of another recursive call (a measure plus a postcondition), structural induction on a
syntax tree, an induction hypothesis used at a different value of an extra parameter, and
regrouping a concatenation so that a known fact applies.

**Words.** An **expression** here is a digit, or `(l+r)`, or `(l*r)` with `l`, `r` expressions:
always fully parenthesised, so `((1+2)*3)` but never `1+2`. `Expr` is its **syntax tree**
(`Lit(d)`, `Add(l, r)`, `Mul(l, r)`); `WF(e)` says every `Lit` holds one digit `0..9`. `Print(e)`
is the text of `e`. `Parse` is a **recursive-descent** parser: it decides what to read from the
first character, and calls itself for each sub-expression. **Completeness** (the lemma
`Complete`) says that the parser accepts everything the printer produces and returns the same
tree, whatever text follows. **Structural induction** on a tree: prove the statement for a node
from the statement for its subtrees, which Dafny accepts as smaller.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M089` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause | a recursive call is on an argument that is not smaller under the default measure (for a string parameter: not a slice of it) | `decreases \|s\|` (R1) |
| decreases clause might not decrease | with your measure, the argument of that call is not known to be smaller | a postcondition that bounds what the inner call returns (R2) |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `.value` is read where `Some?` is not known | guard it: `F(s).Some? ==> …` |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of that path (for a `match`, at the case line) the verifier does not know the `ensures` | the induction hypothesis (R3, R4) or a regrouping assert (R5); a probe after each call finds which |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource | the verifier gave up before finding a proof or a counterexample | none needed here: with automatic induction on, `Complete` ends in this even with the full proof, which is why its frozen statement carries `{:induction false}` |

---

## Part 1 · `Parse`

Statement: the body is frozen. Its second recursive call, `Parse(t[1..])`, is on a slice of `t`,
the rest returned by the first call `Parse(s[1..])`. You write the termination clauses on the open
line between the signature and the body. The frozen lemma `ParseUnfolds` after the body pins
`Parse` to that body; it verifies as it stands and needs nothing from you.

### A measure that sees past slices

**R1 · `decreases |s|`** changes the **goal list**: each recursive call must make `|s|` smaller.
Without it Dafny uses its default measure, the parameter `s` itself, which goes down only to a
slice of `s` (`s[1..]`, `s[..k]`). `[s[0]] + s[2..]` is shorter than `s` but is not a slice of it.
Placeholders: `s: string`, the function `R1_Squash`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\|` | ✗ termination `else R1_Squash([s[0]] + s[2..])` |

The message is "cannot prove termination; try supplying a decreases clause". In `Parse`, `t[1..]`
is a slice of `t`, not of `s`: the same error at `Parse(t[1..])`.

### A promise the recursive calls can use

**R2 · `ensures` on a function** changes the **context** at every call of the function, its own
recursive calls included: there the promise is already known, and the termination check may use
it. `R2_Skip(s)` skips one block in prefix notation (`'<'` is followed by two blocks, any other
character is a block), so its outer call is on what the inner call returned. Under `decreases |s|`
alone, Dafny knows nothing about the length of that result. The promise must hold on every path:
the strict version fails on the path that consumes nothing. Placeholders: `s: string`, the function
`R2_Skip`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures \|R2_Skip(s)\| <= \|s\|` | ✗ termination `R2_Skip(R2_Skip(s[1..]))` |
| probe `ensures \|R2_Skip(s)\| < \|s\|` | ✗ postcondition `ensures \|R2_Skip(s)\| < \|s\|` · ✗ postcondition `if \|s\| == 0 then s` |

The first message is "decreases clause might not decrease". `Parse` returns an `Option`, so its
promise is about `Parse(s).value.1` and holds only when `Parse(s).Some?`: put that guard in front.
Every `Some` that `Parse` returns has consumed at least one character, so `<` holds there (`<=`
works too: the argument `t[1..]` is one shorter than `t` anyway).

---

## Part 2 · `Complete`

Statement: for every well-formed `e` and every string `rest`,
`Parse(Print(e) + rest) == Some((e, rest))`. The lemma carries `{:induction false}`, so each
induction hypothesis is a call you write.

### Structural induction on a tree

**R3 · `match t` and a call on a field** change the **context**. In the case `Node(l, r)`,
functions defined by `match` unfold one level at `t`, and the call `L(l)` adds the lemma's
`ensures` at `l`, the induction hypothesis (`l` is structurally inside `t`, so the recursion
terminates). `{:induction false}` stops Dafny from adding such calls by itself. The `Leaf` case is
one unfolding. Placeholders: `t: Tree`, `Leaves(t)` (the leaf characters), `Size(t)` (the number
of leaves).

| Experiment | Verifier |
|---|---|
| probe `assert \|Leaves(l)\| == Size(l);` | ✗ unknown |
| off R3 `R3_size(l);` | ✗ postcondition `ensures \|Leaves(t)\| == Size(t)` · ✗ postcondition `case Node(l, r) =>` |
| off R3 `R3_size(r);` | ✗ postcondition `ensures \|Leaves(t)\| == Size(t)` · ✗ postcondition `case Node(l, r) =>` |

The error sits on the case line and does not say which call is missing. In `Complete` the `Lit`
case needs nothing: `Print` and `Parse` unfold one level and the digit is read back.

### The hypothesis at another rest

**R4 · a hypothesis at another value of the extra parameter** changes the **context**. The lemma
is proved for every `acc`, so the call on `l` may choose its own `acc'`. The useful one is what the
definition hands to `l`, here `LeavesAcc(r, acc)`. The hypothesis at the original `acc` says
nothing about that term. Placeholders: `t: Tree`, `acc: string`, `LeavesAcc(t, acc)` (the leaves of
`t` followed by `acc`, built with an accumulator).

| Experiment | Verifier |
|---|---|
| probe `R4_acc(l, acc); assert LeavesAcc(l, LeavesAcc(r, acc)) == Leaves(l) + LeavesAcc(r, acc);` | ✗ assertion `assert LeavesAcc(l, LeavesAcc(r, acc)) == Leaves(l) + LeavesAcc(r, acc);` |
| off R4 `R4_acc(l, LeavesAcc(r, acc));` | ✗ postcondition `ensures LeavesAcc(t, acc) == Leaves(t) + acc` · ✗ postcondition `case Node(l, r) =>` |

In `Complete`, `rest` is that extra parameter. `Parse` reads `l` from a text that continues with
the operator, `Print(r)`, `")"` and `rest`: that whole tail is the `rest` of the hypothesis on `l`.

### Regrouping a concatenation

**R5 · `assert ("<" + x + y)[1..] == x + y;`** changes the **context**: two sequence terms written
differently become known equal, so a fact about `R2_Skip(x + y)` applies to
`R2_Skip(("<" + x + y)[1..])`. The verifier knows the lengths agree, but it compares two sequences
element by element only when an equation between them is asked for. Placeholders: `x y: string`,
the function `R2_Skip` of R2.

| Experiment | Verifier |
|---|---|
| probe `assert \|("<" + x + y)[1..]\| == \|x + y\|;` | ✓ known |
| probe `assert R2_Skip(("<" + x + y)[1..]) == R2_Skip(x + y);` | ✗ unknown |
| off R5 `assert ("<" + x + y)[1..] == x + y;` | ✗ postcondition `ensures R2_Skip(("<" + x + y)[1..]) == y` |

In `Complete`, `Print(e) + rest` is `"(" + Print(l) + "+" + Print(r) + ")" + rest`, grouped from the
left. `Parse` calls itself on its slice `[1..]`, the hypothesis speaks of `Print(l) + tail`: assert
that the two are equal. After the operator, the same again for `tail[1..]` and
`Print(r) + (")" + rest)`.

### Worked combination

**W1 · R3 + R4 + R5:** `Drop(t, s)` drops one character of `s` per leaf of `t`, left subtree first,
and `W1_drop` proves `Drop(t, Leaves(t) + rest) == rest`. Induction on `t` (R3). `Drop` works on
`l` first, on the input `Leaves(l) + Leaves(r) + rest`: regroup it as `Leaves(l)` followed by
everything after it (R5), then use the hypothesis on `l` with that tail as its rest (R4). The
hypothesis on `r`, with the original `rest`, finishes.

| Experiment | Verifier |
|---|---|
| probe `assert Drop(l, Leaves(l) + (Leaves(r) + rest)) == Leaves(r) + rest;` | ✗ unknown |
| off W1 `assert Leaves(t) + rest == Leaves(l) + (Leaves(r) + rest);` | ✗ postcondition `ensures Drop(t, Leaves(t) + rest) == rest` · ✗ postcondition `case Node(l, r) =>` |
| off W1 `W1_drop(l, Leaves(r) + rest);` | ✗ postcondition `ensures Drop(t, Leaves(t) + rest) == rest` · ✗ postcondition `case Node(l, r) =>` |

`Drop` is driven by the tree and reads no characters. `Parse` is driven by the text: it checks
`'('`, the operator and `')'`, and goes through `Option` matches, so `Complete` needs W1's two
steps twice per case (once for `l` after `'('`, once for `r` after the operator), and the
regrouping is on the slices `Parse` takes.

## Traps

- **`{:induction false}` on `Complete`.** Without it, Dafny's automatic induction adds its own
  hypotheses, and even the full solution ends in "Verification out of resource". With it, an
  empty body fails with "a postcondition could not be proved", and the two calls per case are
  yours. The guide's induction lemmas carry it too: without it, deleting their step would change
  nothing.
- **The attribute covers one lemma, not the file.** That is why the card's review rule asks for
  `{:induction false}` on every lemma you add and forbids any other `{:induction …}` attribute.
- **The hypothesis on `l` at the original `rest` proves nothing useful.** `Complete(l, rest)` is
  about `Print(l) + rest`, a text `Parse` never sees. Use the tail after `Print(l)` (R4).
- **Dafny does not say which step is missing.** Every missing assert or call in a case gives the
  same "a postcondition could not be proved" at the case line. Probe after the call on `l` with
  `assert Parse((Print(e) + rest)[1..]) == Some((l, tail));`, the slice `Parse` really takes. It
  fails ("assertion might not hold") until the regrouping and the call on `l` are both right.
  Written as `Parse(Print(l) + tail)`, the probe passes without the regrouping assert: that form is
  the hypothesis itself, so it cannot find the missing regrouping.
- **A `match` covers one constructor per case.** `Mul` is the same proof as `Add` with `"*"`; a
  case left empty fails at its own case line.
- **Guard `.value` by `Some?`.** `ensures |Parse(s).value.1| < |s|` reads `.value` of a `None`:
  "destructor 'value' can only be applied to datatype values constructed by 'Some'", and the
  postcondition fails at a `None`. The promise is about successful parses only.
- **The hole in `Parse` takes clauses, not code.** Text there is outside the frozen regions, so
  a `{ … }` body plus a new `function` header would hand the frozen body to that other function.
  The frozen lemma `ParseUnfolds` states that `Parse(s)` equals the frozen body unfolded once and
  is proved by Dafny as it stands; with any other body for `Parse` it fails. Only `decreases` and
  `ensures` go there.
- **Both termination clauses are needed.** The measure alone: "decreases clause might not
  decrease" at `Parse(t[1..])`. The postcondition alone: "cannot prove termination" there, as in
  the stub.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| terminate on a string that is shorter but not a slice | `decreases \|s\|` | R1 |
| terminate on what an inner recursive call returned | `ensures \|F(s)\| <= \|s\|` (on a function) | R2 |
| the same for an `Option` result | `ensures F(s).Some? ==> \|F(s).value.1\| < \|s\|` | R2 |
| structural induction on a datatype | `match t case Node(l, r) => L(l); L(r);` | R3 |
| make the recursive calls required | `lemma {:induction false} L(…)` | R3 |
| the hypothesis with another extra argument | `L(l, <what l is followed by>);` | R4 |
| make a fact about `F(x + y)` apply to `F(("<" + x + y)[1..])` | `assert ("<" + x + y)[1..] == x + y;` | R5 |
| parse-of-print with an arbitrary rest | regroup (R5), then the hypothesis on `l` with the tail as rest (R4) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; on a scratch copy outside a problem folder: `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |

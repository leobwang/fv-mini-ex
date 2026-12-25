# H001 · Sum is invariant under permutation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences and slices `s[..k]`, `s[k..]`;
induction by a recursive lemma call under `{:induction false}` (M001, M006); extensionality asserts
such as `assert (a + b)[1..] == a[1..] + b;` and splitting `s == s[..k] + s[k..]` (M001 R2–R4);
`var k :| P(k);` to name a witness (E026). `SumConcat` is M001's lemma again. **New here:**
membership in a bag, and what it takes for a `:|` over a sequence position, the bag of a sequence
with one element removed (the difference form), why bag cancellation needs a step, the bag of an
updated sequence, and an induction whose second argument is built in the body.

Notation: `multiset(s)` is the **bag** of `s`'s elements, each value counted as often as it occurs,
order forgotten. `multiset{x}` is the bag holding one copy of `x`. On bags, `A + B` adds the counts,
`A - B` subtracts them (never below 0), `A <= B` says every value occurs in `B` at least as often as
in `A` (a sub-bag), and `x in A` says `x` occurs at least once. `s[i := v]` is `s` with entry `i`
replaced by `v`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H001` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the missing lemma call (the induction hypothesis, a milestone) or the `assert` that supplies the fact |
| a precondition for this call could not be proved | at a lemma call, the caller does not know the callee's `requires`; in this exercise, usually the bag equation of the recursive call | the bag facts of R3 (in the difference form), or an R4 step |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var k :\| P(k);` whose `exists k :: P(k)` is not known | a membership in a bag (R1) before the `:\|` |
| Verification out of resource (+ the lemma's name) | the verifier gave up within the resource limit; in this exercise, `SumRemove` with the left-associated split and two `SumConcat` calls | the right-associated split `t[..j] + ([t[j]] + t[j + 1..])` (see W1's last paragraph and Traps) |

The such-that message has no kind of its own in the experiment tables: it appears only as a probe
that is `✗ unknown`. The out-of-resource message appears in no experiment; it is a SKELETON
checkpoint of `SumRemove`.

---

## Part 1 · `SumPerm`

Statement: two sequences `s` and `t` with the same bag have the same `Sum`. `Sum` peels the first
element. Automatic induction is off (`{:induction false}`), so the induction hypothesis is a call
you write, and you choose its second argument.

### s[0] is somewhere in t

**R1 · `assert u[i] in multiset(u);`** changes the **context**. "`x` occurs in the sequence"
(`x in t`) and "`x` occurs in the bag" (`x in multiset(t)`) are linked by a built-in fact, but the
verifier uses it only for a membership it is asked about in the **bag** form. A relation between two
bags (a sub-bag here, equal bags in the exercise) then carries the membership across:
`u[i] in multiset(u)`, so `u[i] in multiset(t)`, so `u[i] in t`. Asking for `u[i] in t` directly
fails. After the step, a position of `u[i]` in `t` is known to exist, which is what R2 needs.
Placeholders: `u t: seq<int>`, `0 <= i < |u|`, `multiset(u) <= multiset(t)`.

| Experiment | Verifier |
|---|---|
| probe `assert u[i] in t;` | ✗ unknown |
| off R1 `assert u[i] in multiset(u);` | ✗ postcondition `ensures u[i] in t` |
| probe `assert exists k :: 0 <= k < \|t\| && t[k] == u[i];` | ✓ known |

In the exercise this is the milestone `HeadIn`, at `i = 0` and with equal bags.

### Naming the position

**R2 · `var k :| P(k);`** (assign such that) changes the **goal list**, then the **context**. Goal:
some `k` satisfies `P`, so `exists k :: P(k)` must be known. Afterwards `k` is a fresh name with
`P(k)` known, and you can use it in terms (`t[..k]`) and lemma calls. Here `x in multiset(t)` is
enough for a position of `x` in `t`. The first probe asks for a position of `x + 1`, which nothing
guarantees. Placeholders: `t: seq<int>`, `x in multiset(t)`.

| Experiment | Verifier |
|---|---|
| probe `var bad :\| 0 <= bad < \|t\| && t[bad] == x + 1;` | ✗ unknown |
| probe `assert t[k] == x;` | ✓ known |

The failing probe's message is "cannot establish the existence of LHS values that satisfy the
such-that predicate". You see the same message in `SumPerm` if the `:|` comes before `HeadIn` (or
before an R1 step).

### The bag without one element

**R3 · `assert s == s[..|s| - 1] + [s[|s| - 1]];`** changes the **context**. Dafny knows
`multiset(a + b) == multiset(a) + multiset(b)` for the **term** `a + b`, not for `s` until `s` is
written as that concatenation. After the extensionality assert, `s`'s bag is the bag of all but the
last element plus one copy of the last, and the **difference form**
`multiset(s[..|s| - 1]) == multiset(s) - multiset{s[|s| - 1]}` follows. The same step works with the
element at the front (`s == [s[0]] + s[1..]`) or in the middle as three pieces
(`t == t[..k] + [t[k]] + t[k + 1..]`). Placeholders: `s: seq<int>`, `|s| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(s[..\|s\| - 1] + [s[\|s\| - 1]]) == multiset(s[..\|s\| - 1]) + multiset{s[\|s\| - 1]};` | ✓ known |
| probe `assert multiset(s) == multiset(s[..\|s\| - 1]) + multiset{s[\|s\| - 1]};` | ✗ unknown |
| off R3 `assert s == s[..\|s\| - 1] + [s[\|s\| - 1]];` | ✗ postcondition `ensures multiset(s[..\|s\| - 1]) == multiset(s) - multiset{s[\|s\| - 1]}` |
| probe `assert multiset(s[..\|s\| - 1]) + multiset{s[\|s\| - 1]} == multiset(s);` | ✓ known |

The milestone `MultisetRemove` is this step with the element in the middle. In `SumPerm`, the same
step at the front gives `s[1..]`'s bag as `s`'s bag minus one copy of `s[0]`. Both bags are then in
the difference form, `s[0] == t[j]`, and `multiset(s) == multiset(t)`, so the verifier sees the two
tails' bags are equal.

### Cancellation is not automatic

**R4 · `assert multiset(a) == multiset(a) + multiset{x} - multiset{x};`** changes the **context**.
For bags `A`, `B`: from `A + multiset{x} == B + multiset{x}` the verifier does not get `A == B`.
Writing `A` as `(A + multiset{x}) - multiset{x}` turns the equation into
`A == (B + multiset{x}) - multiset{x}`, which it simplifies. Better still, state bag facts in the
difference form (R3) from the start, and nothing needs cancelling. Placeholders: `a b: seq<int>`,
`x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(a) == multiset(b);` | ✗ unknown |
| off R4 `assert multiset(a) == multiset(a) + multiset{x} - multiset{x};` | ✗ postcondition `ensures multiset(a) == multiset(b)` |

### Worked combination

**W1 · R1 + R2 + R3 + induction:** a sub-bag of `t` is no longer than `t`
(`multiset(u) <= multiset(t)` implies `|u| <= |t|`). Induction on `u`, but the second argument of
the recursive call is **not** `t[1..]`: it is `t` with one copy of `u[0]` cut out. `u[0]` occurs in
`t` (R1's step at the front; it is unmarked in the guide, because without it the `:|` fails with the
message above) and gets a name `k` (R2). Then the bags of the two remainders (R3's step in the
middle for `t`, at the front for `u`, then the difference form), and the induction hypothesis at
`u[1..]` and `t[..k] + t[k + 1..]`.

| Experiment | Verifier |
|---|---|
| off W1 `assert t == t[..k] + [t[k]] + t[k + 1..];` | ✗ precondition `W1_SubLen(u[1..], t[..k] + t[k + 1..]);` |
| off W1 `assert u == [u[0]] + u[1..];` | ✗ assertion `assert multiset(u[1..]) == multiset(u) - multiset{u[0]};` |
| probe `assert multiset(u[1..]) <= multiset(t[..k] + t[k + 1..]);` | ✗ unknown |
| off W1 `assert multiset(u[1..]) == multiset(u) - multiset{u[0]};` | ✗ precondition `W1_SubLen(u[1..], t[..k] + t[k + 1..]);` |
| probe `assert multiset(u[1..]) <= multiset(t[..k]) + multiset(t[k + 1..]);` | ✓ known |
| off W1 `W1_SubLen(u[1..], t[..k] + t[k + 1..]);` | ✗ postcondition `ensures \|u\| <= \|t\|` |

The two probes are the recursive call's precondition before and after the difference-form step.
`SumPerm` has the same shape with equal bags, where the difference-form assert for `s[1..]` is not
needed (the extensionality step at the front is). It adds one call at the end: the milestone
`SumRemove`, which says `Sum(t)` is `t[j]` plus the `Sum` of `t` with entry `j` cut out. Prove it as
in M001 W2: write `t` as three pieces **right-associated**, `t[..j] + ([t[j]] + t[j + 1..])`, then
call `SumConcat` twice: at the outer `+`, and at the two pieces left once `t[j]` is peeled. (For bags
the association does not matter, which is why R3's middle step is written without parentheses.)

## Part 2 · `SumSwap`

Statement: exchanging entries `i` and `j` of `s` (`s[i := s[j]][j := s[i]]`) leaves `Sum` unchanged.

### The bag of an updated sequence

**R5 · `t[i := v]`** needs no step for bags: the verifier knows the bag of an updated sequence by
itself, one copy of the old `t[i]` out and one copy of `v` in. So updates that only move values
around keep the bag. Placeholders: `t: seq<int>`, `0 <= i < |t|`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(t[i := v]) == multiset(t) - multiset{t[i]} + multiset{v};` | ✓ known |

### Worked combination

**W2 · R5 + a general lemma at a particular argument:** `t[0]` still occurs after two entries of `t`
are exchanged. The exchanged sequence has `t`'s bag by itself (R5), so `R1_Member` applies with the
exchanged sequence as its second argument. A lemma call at a computed argument puts the lemma's
`ensures` at that argument into the context.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(t[p := t[q]][q := t[p]]) == multiset(t);` | ✓ known |
| off W2 `R1_Member(t, t[p := t[q]][q := t[p]], 0);` | ✗ postcondition `ensures t[0] in t[p := t[q]][q := t[p]]` |

`SumSwap` is one call of the same kind, to `SumPerm`.

## Traps

- **`{:induction false}` on `SumPerm`.** With automatic induction on, Dafny supplies the recursive
  call itself (it finds the instance at `s[1..]` and `t` without entry `j` once `SumRemove` is
  called), so writing the induction hypothesis would teach nothing. With it off, the call is yours.
  A copy of `SumPerm` without the attribute, proved the same way minus the recursive call and called
  from `SumPerm`, also verifies. That is accepted: it saves one line and still needs every other step.
- **The second argument is not `t[1..]`.** `s[0]` and `t[0]` need not be equal. Recurse on `t` with
  the entry `j` holding `s[0]` cut out: `t[..j] + t[j + 1..]`.
- **`s[0] in t` is not automatic** from `multiset(s) == multiset(t)`: the `:|` fails with "cannot
  establish the existence of LHS values" until a membership in a bag is asserted (R1, `HeadIn`).
  `assert s[0] in t;` alone does not help; ask in the bag form.
- **Bag cancellation is not automatic** (R4). If `MultisetRemove` is stated as a sum,
  `multiset(t[..j] + t[j + 1..]) + multiset{t[j]} == multiset(t)`, the recursive call's precondition
  fails ("a precondition for this call could not be proved") until an R4 step. The difference form
  avoids it.
- **The base case needs nothing.** When `s` is empty, both bags are empty, and the verifier gets
  `t == []` by itself.
- **`SumConcat` (milestone) has no `{:induction false}`,** so, as in M001, its recursive call is
  optional; its two extensionality asserts are not.
- **Split `t` right-associated in `SumRemove`.** `t[..j] + [t[j]] + t[j + 1..]` parses as
  `(t[..j] + [t[j]]) + t[j + 1..]`. With that split and the two `SumConcat` calls that fit the
  right-associated one, Dafny answers "Verification out of resource (SumRemove)", not an ordinary
  error. Use `t[..j] + ([t[j]] + t[j + 1..])`, or keep the left split and add a third call,
  `SumConcat(t[..j], [t[j]])`, with the outer one at `(t[..j] + [t[j]], t[j + 1..])`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x` occurs in `t`, from a bag equation | `assert x in multiset(s);` (the bag form, on either side), not `assert x in t;` | R1 |
| a name for a position of `x` in `t` | `var k :\| 0 <= k < \|t\| && t[k] == x;` after R1 | R2 |
| the bag of `s` without its last / first element | `assert s == s[..\|s\| - 1] + [s[\|s\| - 1]];` / `assert s == [s[0]] + s[1..];` | R3 |
| the bag of `t` without entry `k` | `assert t == t[..k] + [t[k]] + t[k + 1..];` gives `multiset(t) - multiset{t[k]}` | R3, W1 |
| `A == B` from `A + multiset{x} == B + multiset{x}` | `assert multiset(a) == multiset(a) + multiset{x} - multiset{x};`, or use the difference form | R4 |
| the bag of `t[i := v]` | nothing: known by itself | R5 |
| induction with a second argument built in the body | `L(s[1..], t[..k] + t[k + 1..]);` under `{:induction false}` | W1 |
| a corollary at a particular argument | `L(e1, e2);` with the arguments you need | W2 |
| `Sum` of a concatenation | `SumConcat` (M001) at the pieces, after writing the sequence as those pieces | M001 |
| `Sum(t)` as `t[j]` plus the rest | `assert t == t[..j] + ([t[j]] + t[j + 1..]);` (right-associated), then `SumConcat` twice | W1, M001 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

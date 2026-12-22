# H117 · Tree-PLRU protects the last h accesses: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_auto`, R2 `R2_prefix`, R3 `R3_skip`, R4 `R4_child`, R5 `R5_steps`, W1
`W1_grow`). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions, lemmas,
`requires`/`ensures`, sequences and slices. M020's slice step `assert s[..k + 1][..k] == s[..k];`
and M199's witness assert before an `exists` (M199 R3). M199 is the 4-way version of this
problem. **New here:** automatic induction and `{:induction false}` on a lemma about a recursive
datatype; induction along a fold that peels its last element; a filter function and a
projection lemma; sequence extensionality to rewrite under a function; a recursive call on a
chosen subtree with a different list; stepping stones for a fold over a literal list.

**Symbols.** A **set-associative cache** keeps each line in one set, in any of the set's
**ways** (slots). When the set is full, the **replacement policy** picks a **victim** way, whose
line is evicted. **True LRU** (least recently used) evicts the way accessed longest ago.
**Tree-PLRU** (pseudo-LRU) keeps one bit at every inner node of a binary tree whose leaves are the
ways. `Tree` is `Leaf | Node(b, l, r)`. `Complete(t, h)` says every root-to-`Leaf` path has length
`h`, the **height**, so there are `2^h` ways. A way is its path from the root, a `seq<bool>` of
length `h` (`false`: go to `l`, `true`: go to `r`). For `h = 3`:

```
                    b                 root bit: false sends the victim search left
            /               \
          b                   b
       /     \             /     \
      b       b           b       b
     / \     / \         / \     / \
   FFF FFT FTF FTT     TFF TFT TTF TTT     the 8 ways (F = false, T = true)
```

`Victim(t)` follows the bits from the root. `Access(t, w)`, a hit or fill of way `w`, sets every
bit on `w`'s path to point **away** from `w`: going left sets the bit to `true`, going right sets it
to `false`. The other bits stay. `AccessAll(t, ws)` accesses `ws[0]`, `ws[1]`, …, `ws[|ws| - 1]`
in that order, so the last element is the most recent access. It is defined by peeling the
**last** element: `AccessAll(t, ws) = Access(AccessAll(t, ws[..|ws| - 1]), ws[|ws| - 1])`.
`ProtectsLastH`: after at most `h` accesses, the victim is none of them. True LRU over `2^h` ways
never evicts one of the last `2^h - 1` different ways, but tree-PLRU guarantees only `h`.
`NotLRU` shows that for `h = 3` a fourth access can already evict the oldest.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H117` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | the missing induction hypothesis or helper call (R2, R4, W1), or an extensionality assert (R3) |
| a postcondition could not be proved … (+ a second related location inside `Complete`'s body) | the named conjunct of `Complete` is what is missing, e.g. completeness of a child | a helper that gives `Complete` of that tree (W1) |
| a precondition for this call could not be proved (+ related location: a `requires`) | at your lemma call, that `requires` is not known for the arguments you passed | a call that supplies it first (`SideFacts`, the hypothesis at the prefix, the milestone `AccessAllComplete`) |
| a precondition for this call could not be proved, several times (+ a second related location inside `Complete`'s body) | one error per conjunct of `Complete` that is not known for the tree you passed, e.g. `VictimIsWay` calling the victim-length helper without the milestone call | the call that gives `Complete` of that tree first (W1) |
| assertion might not hold | the asserted fact is not known there; for a fold over a literal list, often only because the fold did not unfold far enough | stepping stones before it (R5) |
| index out of range | `w[0]` on a `w` not known to be nonempty | a guard `\|w\| > 0 && …` |

---

## Part 1 · `VictimIsWay`

Statement: from a complete tree of height `h`, after any accesses to ways of length `h`, the victim
is a path of length `h`, a real way. Two facts combine: the tree stays complete after the
accesses (the milestone `AccessAllComplete`), and a complete tree's victim has length `h`. Each
needs an induction, but of two kinds: on the tree for one access, which Dafny does by itself
(R1), and on the list of accesses, which you write (R2).

### Induction that Dafny does by itself

**R1 · automatic induction (a lemma with no attribute)** changes the **context**. For a lemma
about a recursive function on a datatype, Dafny assumes the lemma's own `ensures` for the parts
of the argument (the children `x` and `y` of a `Fork`), and the empty body verifies. So the two
one-tree helpers, "`Access` keeps a tree complete" and "a complete tree's victim has length `h`",
need only their statement, with no attribute. Adding `{:induction false}` turns this off, and
the empty body fails. Placeholders: `s: Shape`, `Size` and `Swap`.

| Experiment | Verifier |
|---|---|
| probe `{:induction false}` | ✗ postcondition `ensures Size(Swap(s)) == Size(s)` |

### Induction along a fold

**R2 · `{:induction false}` and a call at the prefix, `L(c, ks[..|ks| - 1])`** changes the
**context**. With the automatic induction off, the only induction hypothesis is the one you call.
For a fold that peels its last element (`Play`, `AccessAll`), the right one is the lemma at the
prefix `ks[..|ks| - 1]`: the fold unfolds one step by itself (the probe) to a term about that
prefix, and the call supplies the fact about it. `decreases |ks|` says what shrinks. Placeholders:
`c: int`, `ks: seq<int>`, the running maximum `Play`.

| Experiment | Verifier |
|---|---|
| probe `assert Play(c, ks) == Tick(Play(c, ks[..\|ks\| - 1]), ks[\|ks\| - 1]);` | ✓ known |
| off R2 `R2_prefix(c, ks[..\|ks\| - 1]);` | ✗ postcondition `ensures Play(c, ks) >= c` |

### Worked combination

**W1 · R1 + R2:** a fold keeps a property. `GrowSize` (no attribute, R1) says one `Grow` never
shrinks a shape. `W1_grow` calls the hypothesis at the prefix (R2), which is about
`GrowAll(s, ps[..|ps| - 1])`, then `GrowSize` at that shape and the last path. Two calls, in that
order. `AccessAllComplete` has the same shape, and `VictimIsWay` then needs only the milestone
and the second helper.

| Experiment | Verifier |
|---|---|
| off W1 `W1_grow(s, ps[..\|ps\| - 1]);` | ✗ postcondition `ensures Size(GrowAll(s, ps)) >= Size(s)` |
| off W1 `GrowSize(GrowAll(s, ps[..\|ps\| - 1]), ps[\|ps\| - 1]);` | ✗ postcondition `ensures Size(GrowAll(s, ps)) >= Size(s)` |

## Part 2 · `ProtectsLastH`

Statement: if at most `h` accesses (any ways of length `h`, repeats allowed) happen from a complete
tree of height `h`, the victim is none of them. The proof is an induction on the height. The last
access points the root **away** from itself, to the side `d`, so the victim is `d` followed by the
victim of the final tree's child on side `d`. That child is `t`'s original subtree on side `d`
(`if d then t.r else t.l`) after only the accesses that went to side `d` (milestone `Project`),
with their first bit removed (milestone `Side`); the hypothesis is called on that original subtree. The last access did not go
there, so at most `h - 1` did (milestone `SideFacts` at the prefix), and the hypothesis applies to
the subtree with height `h - 1`. `Side` is a filter like the guide's `Pick`. It peels the last
element, so it unfolds in step with `AccessAll`.

### Rewriting under a function

**R3 · `assert F(s) == F(s[..|s| - 1]);`** changes the **context**. When the last element adds
nothing to a filter, `Pick(xs)` unfolds to `Pick(xs[..|xs| - 1]) + []` (the probe). To the verifier
that is a different term, so a function applied to it (`Play(0, Pick(xs))`, or in the problem
`AccessAll(t.l, Side(ws, false))`) is not rewritten. The assert compares the two sequences element
by element (extensionality). Afterwards any function of one equals the same function of the
other. On the side where the last element *was* kept, nothing is needed:
`(s + [x])[..|s|] == s` is known by itself, so the fold unfolds. Placeholders: `xs: seq<int>` whose
last element is not positive, the filter `Pick`.

| Experiment | Verifier |
|---|---|
| probe `assert Pick(xs) == Pick(xs[..\|xs\| - 1]) + [];` | ✓ known |
| off R3 `assert Pick(xs) == Pick(xs[..\|xs\| - 1]);` | ✗ postcondition `ensures Play(0, Pick(xs)) == Play(0, Pick(xs[..\|xs\| - 1]))` |

### A hypothesis on a chosen subtree, for another list

**R4 · `var c := if … then s.x else s.y; L(c, p[1..]);`** changes the **context**. It adds the
hypothesis for whichever child the argument enters, written once for both cases. The lemma is
stated for every list, so the call may pass a different one (`p[1..]` here, `Side(ws, d)` in the
problem): this is why `ProtectsLastH` quantifies over all `ws`, not just the one you started
with. Naming `c` makes the function's unfolding mention the same term (the probe). The call
terminates because `c` is a part of `s`. Placeholders: `s: Shape`, `p: seq<bool>`, the walk
length `Reach`.

| Experiment | Verifier |
|---|---|
| probe `assert Reach(s, p) == 1 + Reach(c, p[1..]);` | ✓ known |
| off R4 `R4_child(c, p[1..]);` | ✗ postcondition `ensures Reach(s, p) <= \|p\|` |

## Part 3 · `NotLRU`

Statement: for height 3 there are a complete tree `t` and four **different** ways `ws` after which
the victim is `ws[0]`, the oldest of the four. True LRU over 8 ways would evict none of them. The
witnesses are literals. As in M199's `NotLRU`, one assert of the `exists` body at the witnesses
supplies them, and the lengths and distinctness are checked on the literals. The new part: the
assert needs `AccessAll` unfolded four times.

**R5 · stepping stones** change the **context**. On a list held in a variable, a recursive
function unfolds only about two levels by itself, so `Play(0, ks)` on a 4-element `ks` is not
computed, and a literal written in place is not either (the probe). Each stepping stone puts in
a term to unfold from: one prefix fact per level, `ks[..k + 1][..k] == ks[..k]` (M020's step),
and the value after the first element. Each one is needed. In the problem the same three lines
read `ws[..3][..2] == ws[..2]`, `ws[..2][..1] == ws[..1]` and
`AccessAll(t, ws[..1]) == Access(t, ws[0])`. Placeholders: the list `[3, 1, 4, 2]`, the running
maximum `Play`.

| Experiment | Verifier |
|---|---|
| probe `assert Play(0, [3, 1, 4, 2]) == 4;` | ✗ unknown |
| off R5 `assert ks[..3][..2] == ks[..2];` | ✗ assertion `assert Play(0, ks) == 4;` |
| off R5 `assert ks[..2][..1] == ks[..1];` | ✗ assertion `assert Play(0, ks) == 4;` |
| off R5 `assert Play(0, ks[..1]) == 3;` | ✗ assertion `assert Play(0, ks) == 4;` |

## Traps

- **`{:induction false}` is on `VictimIsWay`, `ProtectsLastH` and the three lemma milestones.**
  Dafny's automatic induction is off there, so each hypothesis is a call you write (R2, R4), and
  a missing fact shows up as a named error rather than as the solver giving up. Your own
  one-tree helpers should have **no** attribute: Dafny then proves them with an empty body (R1).
  Written with `{:induction false}`, "`Access` keeps `Complete`" fails twice at its opening `{`,
  related locations its `ensures` and `Complete(t.l, h - 1)` or `Complete(t.r, h - 1)`.
- **The victim side is away from the last access.** `d := !last[0]`, not `last[0]`. The subtree
  the last access entered is exactly the one the victim avoids.
- **`SideFacts` at the prefix, not at `ws`.** The bound you need is `|Side(ws, d)| <= h - 1`. That
  is `Side` of the prefix, which has `|ws| - 1 <= h - 1` elements, because the last access went
  the other way. Called at `ws`, the bound is only `|ws| <= h`, and the hypothesis call fails on
  `requires |ws| <= h`.
- **Peel the last element in `Side`, as `AccessAll` does.** Then `Project`'s step lines up with
  one unfolding of each, and its proof is the hypothesis call plus one assert (or one per branch
  of a split on `last[0]`).
- **`Side` has no `requires`, so `last[0]` needs a guard:** `|last| > 0 && last[0] == d`. Without
  it: "index out of range" in `Side`'s body.
- **The unchanged side in `Project`** is `Side(pre, ·) + []` to the verifier (R3). Which side it
  is depends on `last[0]`: write one assert at the side `!last[0]`, or an `if last[0]` with one
  assert per branch. Where the error lands depends on that choice. With no assert and no split,
  it names both child `ensures` at `if |ws| > 0 {`, not the side that lacks the assert. With the
  split, an empty branch gets one error at its own opening brace, naming the `ensures` of the
  side it left unchanged (`.l` for the true branch, `.r` for the false one).
- **No R3 assert in `ProtectsLastH`.** `Side(ws, d)` there is also `Side(pre, d) + []`, but the
  length and membership facts from `SideFacts` pass through `+ []` by themselves, and `Project`'s
  `ensures` and the hypothesis call both mention the same term `Side(ws, d)`, so no function
  application needs rewriting.
- **`VictimIsWay` without the milestone call** reports four precondition errors at the
  victim-length helper's call, one per conjunct of `Complete`, not a postcondition error. The
  tree after the accesses is not known to be complete: that is what the milestone supplies.
- **A fold over a literal list is not computed** (R5). A correct witness can still fail with
  "assertion might not hold" until the stepping stones are in. Check the witness by hand first.
- **A failed assert is assumed afterwards.** In `NotLRU`, a failing final assert hides the
  `ensures exists` error, so fix the assert first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma Dafny proves by structural induction | no attribute, empty body | R1 |
| turn automatic induction off | `lemma {:induction false} L(…)` | R1, R2 |
| induction along a fold that peels its last element | `if \|s\| > 0 { L(…, s[..\|s\| - 1]); }`, `decreases \|s\|` | R2 |
| a fold keeps a property | hypothesis at the prefix, then the one-step lemma at the prefix's result and the last element | W1 |
| a filter that unfolds with the fold | `F(s[..\|s\| - 1]) + (if keep(last) then [g(last)] else [])` | R3 |
| rewrite `G(F(s))` when the last element adds nothing | `assert F(s) == F(s[..\|s\| - 1]);` | R3 |
| hypothesis on the child an argument enters | `var c := if b then t.r else t.l; L(c, …);` | R4 |
| the hypothesis for another list | the lemma holds for every list: call it at `Side(ws, d)` | R4 |
| unfold a fold over a 4-element list | `assert s[..3][..2] == s[..2]; assert s[..2][..1] == s[..1];` and the value after `s[0]` | R5 |
| a concrete counterexample | `var` the witnesses, then `assert` the `exists` body at them | M199 R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

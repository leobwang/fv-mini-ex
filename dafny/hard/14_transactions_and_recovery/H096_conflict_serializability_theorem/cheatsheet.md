# H096 · Acyclic precedence graph implies serializable: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `if`, sequences and slices,
sets and tuples, datatypes with destructors (`h[i].t`), a lemma that calls itself on a smaller
argument with `{:induction false}` and `decreases`. M161 (the precedence graph `PrecEdges`) and
M162 (state-passing `Final`/`ReadsOf`, the append lemmas, and comparing two states with one
`assert` of two `Apply` terms).
**New here:** a relation that quantifies over every start state (`Equiv`), proved with a nested
`forall` statement and chained with no step; regrouping concatenations so a lemma applies;
unfolding a front filter whose head is dropped; a membership lemma proved by automatic
induction; turning `y in s[1..]` into a position with `:|` to name a comprehension member; and a
proof that moves one transaction at a time to the front.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H096` checks that. To try a SKELETON
checkpoint, copy `problem.dfy` (or your work), edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: `Equiv`'s `forall db :: …`) | at the end of the lemma, or of one `if` branch, an `Equiv` fact is not known; the error points at the branch | the missing `EquivContext` call or regrouping assert in that branch (R2) |
| a postcondition could not be proved on this return path (+ related location: `Fwd`'s `\|h\| == 0 \|\|`) | `Fwd` of the result is not known: its head condition or its tail | the recursive call, the membership facts (R5), or the R4 step |
| possible violation of postcondition of forall statement | the block of a `forall … ensures Q { … }` does not prove `Q` for its arbitrary variable | the lemma calls at that variable inside the block (R1), a regrouping assert (R2), or a witness assert (R6) |
| a precondition for this call could not be proved | a milestone or helper is called where its `requires` (an `Equiv`, `Fwd`, a membership `forall`) is not known | the call that supplies it: the recursive call, `FilterIn` (R5), `TwoOps`, `FwdRest` |
| assertion might not hold | the asserted fact is not known there | the step before it (here: `SerialRest`) |

---

## Part 1 · `Serializable`

The domain. A database interleaves the operations of several transactions. A **serial** schedule
runs each transaction's operations together, one transaction after another, and is correct by
definition (every transaction sees a database no one else is changing). A history is
**serializable** when it is equivalent to some serial schedule: from every starting database the
same final state, and every transaction reads the same values. Databases do not test that
directly. They use **conflict serializability**: two operations conflict when they are of
different transactions, on one key, and one of them writes. The precedence graph (M161) has an
edge `Ti → Tj` when an operation of `Ti` comes before a conflicting one of `Tj`. If the graph has
no cycle, its transactions can be listed so that every edge points forward, a **topological
order** `ord`, and this exercise proves that the serial schedule in that order is equivalent to
the history. The proof is the textbook one: the first transaction of `ord` has no incoming edge,
so none of its operations conflicts with an earlier operation of anyone else, and neighbour swaps
of non-conflicting operations (M162) carry all its operations to the front without changing
anything anyone sees. The rest of the history is again ordered by the rest of `ord`; repeat.

Statement: `Serializable(h, ord)` assumes `NoDup(ord)`, every transaction of `h` in `ord`, and
`Before(ord, a, b)` for every edge `(a, b)` of `PrecEdges(h)`; it proves
`Equiv(SerialOf(h, ord), h)`. `Equiv` quantifies over **every** starting `db` (and, inside, every
transaction `t`). That is what makes it compose: the part after a common prefix starts from a
different state, and the equivalence still applies there. The milestones are, in order:
`EquivContext` (a common prefix and suffix keep `Equiv`), `CommutePast` (one operation moves past a
block it does not conflict with), `MoveFront` (the first transaction of `ord` moves to the front),
`EdgesFwd` (the `PrecEdges` hypothesis becomes `Fwd`, which says the same thing one operation at a
time and by membership), and `FwdRest` (`Fwd` survives removing that first transaction). The
SKELETON names your own helpers: `TwoOps`, `FilterIn`, `ProjRest`, `SerialRest` and the induction
on `ord`, `SerialFwd`.

### A relation over every start

**R1 · a nested `forall` statement** changes the **goal**. A predicate such as `Same(p, q)` (the
guide's `Equiv`) unfolds to `forall y :: A(y) && forall c :: B(y, c)`. To prove it, write
`forall y ensures A(y) && forall c :: B(y, c) { … }`, a block proved for one arbitrary `y`, and
inside it `forall c ensures B(y, c) { … }` for one arbitrary `c`. Lemma calls at `y` go in the
outer block; calls at `y` and `c` in the inner one. A `requires` that is itself such a predicate
is known at that `y` with no step (the probe). Placeholders: the counter `Run(y, s)`, the
watcher `Seen(y, s, c)`, the relation `Same`; in the exercise `db` for `y`, `t` for `c`,
`FinalAppend`/`ReadsAppend` for `RunAppend`/`SeenAppend`.

| Experiment | Verifier |
|---|---|
| probe `assert Run(y, p) == Run(y, q);` | ✓ known |
| off R1 `RunAppend(y, p, r);` | ✗ forall postcondition `forall y ensures Run(y, p + r) == Run(y, q + r)` |
| off R1 `RunAppend(y, q, r);` | ✗ forall postcondition `forall y ensures Run(y, p + r) == Run(y, q + r)` |
| off R1 `SeenAppend(y, p, r, c);` | ✗ forall postcondition `forall c ensures Seen(y, p + r, c) == Seen(y, q + r, c)` |
| off R1 `SeenAppend(y, q, r, c);` | ✗ forall postcondition `forall c ensures Seen(y, p + r, c) == Seen(y, q + r, c)` |

Each missing call shows up on the block it belongs to: the outer one for the end value, the
inner one for what a watcher sees.

**R2 · `assert x + p + r == x + (p + r);`** (regrouping a concatenation) changes the **context**.
`+` groups to the left, so `x + p + r` is `(x + p) + r`, while `RunAppend(y, x, p + r)` is about
`x + (p + r)`. To the verifier these are two terms until an assert compares them element by
element; after it, the lemma about one is a lemma about the other. Padding with `[]` is the same:
`[] + p == p` is provable when asked, but a function of `[] + p` is not known to equal that
function of `p` until the assert. In the exercise every call with an empty prefix or suffix
(`EquivContext([], …)`, `EquivContext(…, [])`) needs such an assert to connect its result to
the shapes you have. Placeholders: `y: int`, `x p r: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `assert x + p + r == x + (p + r);` | ✗ postcondition `ensures Run(y, x + p + r) == Run(Run(y, x), p + r)` |
| probe `assert Run(y, [] + p) == Run(y, p);` | ✗ unknown |
| probe `assert [] + p == p;` | ✓ known |

**R3 · chaining facts of a relation over every start** changes the **context**, with no step.
From `Same(p, q)` and `Same(r, q)` the verifier knows `Same(q, p)` and `Same(p, r)`: both unfold
to `forall`s whose instances it combines. So `CommutePast`, `MoveFront` and the induction on `ord`
can state two or three `Equiv` facts in a row and get the end-to-end one for free, as long as the
sequences in them are the same terms (R2). `Same` is not equality (the last probe). Placeholders:
`p q r: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert Same(q, p);` | ✓ known |
| probe `assert Same(p, r);` | ✓ known |
| probe `assert p == r;` | ✗ unknown |

### Filters from the front

**R4 · `assert Keep(s, c) == Keep(s[1..], c);`** when the head is dropped changes the
**context**. A filter defined from the front unfolds to `(if s[0] != c then [s[0]] else []) +
Keep(s[1..], c)`. When `s[0]` is dropped that is `[] + Keep(s[1..], c)`, and the verifier does not
simplify `[] + …` by itself (R2): the first probe is known, the equation without `[]` is not. When
the head is kept nothing is needed: the tail of `[s[0]] + …` is known (the second probe). In the
exercise `Rest(h, t)` is such a filter: the step is needed in `FwdRest` and `ProjRest` in the case
`h[0].t == t`. Placeholders: `s: seq<int>`, `c: int`, the filter `Keep`.

| Experiment | Verifier |
|---|---|
| probe `assert Keep(s, c) == [] + Keep(s[1..], c);` | ✓ known |
| off R4 `assert Keep(s, c) == Keep(s[1..], c);` | ✗ postcondition `ensures Keep(Keep(s, c), c) == Keep(s, c)` |
| probe `assert Keep(s, c)[1..] == Keep(s[1..], c);` | ✓ known |

**R5 · a membership lemma proved by automatic induction, and its call,** change the **context**.
`R5_KeepIn` ("every element of `Keep(s, c)` is in `s` and is not `c`") has an empty body: Dafny
inducts on `s` by itself, since the lemma has no `{:induction false}`. Its facts are known only
where it is called. In the exercise `FilterIn(h, t)` is this lemma for `Proj` and `Rest`: called
at `s` in `MoveFront` it says every operation of `Proj(s, t)` is in `s` and belongs to `t` (so
`Fwd` applies to it), and called at `h` in the induction on `ord` it says `Rest(h, t)`'s
transactions are in `ord[1..]`. Placeholders: `s: seq<int>`, `c x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert x != c;` | ✗ unknown |
| off R5 `R5_KeepIn(s, c);` | ✗ postcondition `ensures x in s && x != c` (twice, one per conjunct) |

### From positions to membership

**R6 · `var j :| 0 <= j < |s[1..]| && s[1..][j] == y;` then `assert (s[0], s[j + 1]) in
Falling(s);`** changes the **context**. `y in s[1..]` says some position of the tail holds `y`;
`:|` names it (`j`), and then `s[j + 1] == y` is known (the first probe). A comprehension over
pairs of positions, such as `Falling(s)` or the exercise's `PrecEdges(h)`, has as members the
values at its positions, so the pair at positions `0` and `j + 1` is a member. The verifier proves
that when asked (the second probe) but does not ask by itself: the assert is what puts the member
into the context, where it meets the hypothesis (`Falling(s) == {}` here, the `PrecEdges`
hypothesis in `EdgesFwd`). The other direction needs nothing: a comprehension over the positions
of `s[1..]` maps back to `s` by itself (R6_tail's probes), so in `EdgesFwd` the hypothesis for
`h[1..]` holds with no step. Placeholders: `s: seq<int>`, `y: int`, the set `Falling(s)` of
falling pairs.

| Experiment | Verifier |
|---|---|
| probe `assert s[j + 1] == y;` | ✓ known |
| probe `assert (s[0], y) in Falling(s);` | ✓ known |
| off R6 `assert (s[0], s[j + 1]) in Falling(s);` | ✗ postcondition `ensures s[0] <= y` |
| probe `assert Falling(s[1..]) <= Falling(s);` | ✓ known |
| probe `assert forall y :: y in s[1..] ==> y in s;` | ✓ known |

### Worked combinations

**W1 · R1 at a moved start:** `Same(p, q)` gives `Same(x + p, x + q)`. Run `x` first; from the
state `Run(y, x)` the two runs agree, because `Same(p, q)` holds from every start, that one
included (the probe). `RunAppend` and `SeenAppend` cut the runs at `x`. Together with R1 (a common
suffix) and R2 (regrouping `x + p + y`), this is `EquivContext`.

| Experiment | Verifier |
|---|---|
| off W1 `RunAppend(y, x, p);` | ✗ forall postcondition `forall y ensures Run(y, x + p) == Run(y, x + q)` |
| off W1 `RunAppend(y, x, q);` | ✗ forall postcondition `forall y ensures Run(y, x + p) == Run(y, x + q)` |
| probe `assert Run(Run(y, x), p) == Run(Run(y, x), q);` | ✓ known |
| off W1 `SeenAppend(y, x, p, c);` | ✗ forall postcondition `forall c ensures Seen(y, x + p, c) == Seen(y, x + q, c)` |
| off W1 `SeenAppend(y, x, q, c);` | ✗ forall postcondition `forall c ensures Seen(y, x + p, c) == Seen(y, x + q, c)` |

**W2 · R4 + R5 in an induction:** a recursive membership property survives a filter. `Up(s)`
("each element is at most every later one", by membership in the tail) gives `Up(Keep(s, c))`:
the induction hypothesis at `s[1..]`, R5's facts at `s[1..]` (an element of `Keep(s[1..], c)` is
an element of `s[1..]`, where `Up(s)` covers it), and R4's step when the head is dropped. This is
`FwdRest`, with `Fwd` for `Up` and `Rest` for `Keep`; there `Before(ord, …)` also has to become
`Before(ord[1..], …)`, which the verifier does by itself.

| Experiment | Verifier |
|---|---|
| off W2 `W2_up_keep(s[1..], c);` | ✗ postcondition `ensures Up(Keep(s, c))` |
| off W2 `R5_KeepIn(s[1..], c);` | ✗ postcondition `ensures Up(Keep(s, c))` |
| off W2 `assert Keep(s, c) == Keep(s[1..], c);` | ✗ postcondition `ensures Up(Keep(s, c))` |

**W3 · R6 in an induction:** from a fact about pairs of positions (no falling pair) to the
recursive membership form `Up`. A `forall` statement over the tail's elements with R6 in its
body, then the recursive call; the hypothesis at `s[1..]` holds by itself. This is `EdgesFwd`,
with the `PrecEdges` hypothesis for `Falling(s) == {}`.

| Experiment | Verifier |
|---|---|
| off W3 `assert (s[0], s[j + 1]) in Falling(s);` | ✗ forall postcondition `forall y \| y in s[1..] ensures s[0] <= y` |
| off W3 `W3_up(s[1..]);` | ✗ postcondition `ensures Up(s)` |

The exercise adds two things the guide does not show. `TwoOps` is M162's step 3 inside a `forall
db` statement (R1): one assert that `Apply(Apply(db, x), a)` equals `Apply(Apply(db, a), x)`. And
the induction on `ord` (`SerialFwd`) recurses on a different history, `Rest(h, ord[0])`, so it
needs `SerialRest` to see that `SerialOf` of the rest of `ord` does not notice the removal.

## Traps

- **The `PrecEdges` hypothesis does not survive `Rest`.** It talks about positions of `h`, and
  removing a transaction renumbers them. Trying to induct with it means proving
  `PrecEdges(Rest(h, t)) <= PrecEdges(h)` through that renumbering. Convert it once to `Fwd`
  (`EdgesFwd`), which talks about membership in the tail, and carry `Fwd` instead (`FwdRest`).
- **`Serializable` itself is not the induction.** Its hypothesis is the `PrecEdges` one; the
  recursive call needs `Fwd`. Put the induction on `ord` in a helper of your own (`SerialFwd`) and
  call it from `Serializable` after `EdgesFwd`.
- **`[] + s` is not `s` to the verifier.** Every `EquivContext` call with an empty prefix or
  suffix, and every filter step that drops the head, needs an assert that writes the sequence
  without the `[]` (R2, R4). The error is a postcondition (or `forall`) failure, not anything
  that mentions `[]`.
- **`+` groups to the left.** `x + p + y` is `(x + p) + y`. `FinalAppend(db, x, p + y)` is about
  `x + (p + y)`: assert the two equal first (R2).
- **The induction hypothesis of `SerialFwd` is about `SerialOf(Rest(h, t), ord[1..])`, the goal
  about `SerialOf(h, ord[1..])`.** They are equal only because `t` is not in `ord[1..]`
  (`NoDup`), and only through `SerialRest`. Without it the regrouping assert after the
  `EquivContext` call fails ("assertion might not hold").
- **`FilterIn` needs no proof, but it needs calls.** Its empty body verifies by automatic
  induction (R5). Its facts are known only after a call, at the history you call it at. Do not
  add `{:induction false}` to it.
- **The milestones carry `{:induction false}`** (all but `EquivContext`, which is not an
  induction). With it, the induction hypothesis is exactly your recursive call, at the arguments
  you choose: `MoveFront(s, ord)` and `FwdRest(h[1..], ord)` keep `ord`, `CommutePast(x, r)` keeps
  `x`. Removing it does not make the empty bodies verify.
- **`Equiv` is not `==`.** `SerialOf(h, ord)` and `h` are different sequences; only what they do
  agrees. An assert that they are equal fails (R3's last probe).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a relation that holds from every start | `forall db ensures A(db) && forall t :: B(db, t) { …; forall t ensures B(db, t) { … } }` | R1 |
| let a lemma about `x + (p + y)` speak about `x + p + y` | `assert x + p + y == x + (p + y);` | R2 |
| drop an empty prefix or suffix | `assert [] + s + [] == s;` (written out at the terms you have) | R2 |
| chain two `Equiv` facts, or turn one around | nothing: state them, same terms on both sides | R3 |
| unfold a front filter whose head is dropped | `assert Rest(h, t) == Rest(h[1..], t);` | R4 |
| membership facts about a filter | an empty-body lemma `ensures forall y :: y in F(h) ==> y in h && …`, then call it | R5 |
| a position for `y in s[1..]` | `var j :\| 0 <= j < \|s[1..]\| && s[1..][j] == y;` | R6 |
| a member of a comprehension over positions | `assert (s[0], s[j + 1]) in Falling(s);` (at the terms you have) | R6 |
| `Equiv` after a common prefix | `FinalAppend`/`ReadsAppend` at `x` in a `forall db` block | W1 |
| a recursive membership property through a filter | induction: recursive call, `FilterIn`, the R4 step | W2 |
| from pairs of positions to the recursive form | induction: `forall y \| y in s[1..] …` with R6 inside, recursive call | W3 |
| two non-conflicting operations commute | `forall db ensures … { assert Apply(Apply(db, x), a) == Apply(Apply(db, a), x); }` | M162 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

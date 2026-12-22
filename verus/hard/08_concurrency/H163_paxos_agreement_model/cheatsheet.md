# H163 · Single-decree Paxos: agreement: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `requires`/`ensures`, structs with `..s`, enums and
`match`, `Option`, `forall`, `exists`, `Seq` (`len`, indexing, `update`), `Set` (`contains`, `insert`,
`subset_of`, `len`; `Set::range(0, n)` is the finite set {0, 1, .., n - 1}), and recursive proof fns
with `decreases`. No knowledge of Paxos is needed. **New
here:** an invariant that you find yourself for a protocol with messages, "the highest vote below a
bound" as a predicate, a claim with a `forall` and an `exists` inside that must survive every step, a
case split on an `exists`, and the way from "chosen" to an acceptor that two majorities share.

**Terms.** An **acceptor** is a node that votes. A **ballot** is the number of an attempt to agree on a
value. A **majority** is more than half of the acceptors, here at least two of the three; it is
also called a **quorum** (as in the lemmas `quorums_intersect` and `quorum_blocks`). A value is
**chosen** at ballot `b` when all members of some majority have voted for it at `b`. A **run** is a
start state followed by any number of steps, in any order. An **inductive invariant** is a predicate
`inv` that holds in every start state and is kept by every step, so it holds in every state of every
run.

**The protocol.** One run in which acceptor 2 misses the first attempt (`-` is `None`, `1:7` is a vote
for value 7 at ballot 1):

| Step | `max_bal` | `last` | new in `net` |
|---|---|---|---|
| start | 0 0 0 | - - - | |
| `Promise` by 0 and by 1, ballot 1 | 1 1 0 | - - - | two promises, both report `None` |
| `Propose` 7 at ballot 1 (no reports: any value is allowed) | 1 1 0 | - - - | the proposal (1, 7) |
| `Accept` by 0 | 1 1 0 | 1:7 - - | 0 voted for 7 at 1 |
| `Promise` by 0 and by 2, ballot 2 | 2 1 2 | 1:7 - - | 0 reports 1:7, 2 reports `None` |
| `Accept` by 1 (it has not promised ballot 2) | 2 1 2 | 1:7 1:7 - | 1 voted for 7 at 1: now 7 is chosen |
| `Propose` at ballot 2 | 2 1 2 | 1:7 1:7 - | the proposal (2, 7): the report 1:7 forces 7 |

When the promises for ballot 2 were made, 7 was not chosen yet, and the proposer cannot know that it
is now. The rule makes it propose 7 anyway.

**The words of the proof**, given below the spec: `blocks(s, a, bb, w)`: acceptor `a` has not voted for
`w` at ballot `bb` and never will, because it has promised a higher ballot. `none_choosable(s, bb, w)`:
every majority has a member that blocks, so `w` can never be chosen at `bb`. `safe_at(s, b, v)`: that
is so for every ballot `bb < b` and every value `w != v`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H163` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in `inv_init` | a start state does not satisfy `inv` | a fact in `inv` is too strong |
| postcondition not satisfied, in `inv_step`, `✘` on a fact about votes or reports | from some old state that `inv` allows, a step breaks this fact | if no run reaches that state, add the fact that rules it out (R1, R2); if a run does, the fact is false: weaken it |
| postcondition not satisfied, in `inv_step`, `✘` on `safe_at(old(t), b, v)` | the claim about proposals is not carried over to `t` | the `assert forall` of W2 |
| assertion failed on an `assert forall … by { … }` line | the block does not prove the claim for an arbitrary instance | name the instance that is known (R4), or call the lemma (R5) |
| precondition not satisfied at `quorum_blocks`, `✘` on `blocks` | it is not known that every member of `q` blocks | the case split (R5); if it is there, a missing fact in `inv` |
| assertion failed on an assert that names `none_choosable(..)` | the proposal that would give it is not known, or a hypothesis such as `v1 != v2` is missing | the shared acceptor (R7), the full implication (W3) |
| could not prove termination, and precondition not satisfied, at a recursive call | the call is also reached at position 0 | put it under `if k > 0` (R8) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is one that was not proved | look for the outermost `✘` |

In the trees Verus writes `old(t)` for the parameter `t`, `x.index(a)` for `x[a]`,
`s.net.to_iset().contains(m)` for `s.net.contains(m)`, `clip(nat, e)` for `e as nat`, `r.0` for the
content of an `Option`, and `tmp%` for an argument that was already computed. Many failures in this
exercise come without a tree: then read which `assert` or call the error points to.

---

## Part 1 · `inv`

Statement: write `inv(s)`, a fact about one state that holds in every state of a run. `max_bal[a]` is
the highest ballot that acceptor `a` has promised or voted at, `last[a]` its latest vote, `net` the set
of all messages sent so far.

**R1 · strengthening an invariant** changes the **goal list**: one more fact to prove about the new
state, and one more fact known about the old one. A fact can be true in every state of a run and still
not be kept, because the verifier also tries old states that no run reaches. A second fact has to rule
them out. Placeholders: a cart starts at `pos` 0 with `speed` 0; it either rolls (`pos + speed`) or is
pushed (`speed + 1`).

| Experiment | Verifier |
|---|---|
| off R1 `&&& speed >= 0` | ✗ postcondition `r1_good(pos + speed, speed)` |
| probe `assert(!(pos == 0 && speed == -5));` | ✓ known |

**R2 · "the last … before a bound", a spec fn with the bound as a parameter.** Two things happen to such
a fact, and each needs one fact in the **context**. When the bound goes up, nothing may lie between the
two bounds. When the set gets a new element, it may not lie below the bound; if it does, the answer
changes (the two probes). Placeholders: `last_before(book, end, r)` says that `r: Option<nat>` is the day
of the last visit before day `end` in the guest book `book` of a hut, a set of lines. `now` is the
current day.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|d: nat\| #[trigger] book.contains(Line::Visit { day: d }) ==> d <= now,` | ✗ postcondition `last_before(book, end, r)` |
| off R2 `day >= end,` | ✗ postcondition `last_before(book.insert(Line::Visit { day }), end, r)` |
| probe `assert(last_before(book.insert(Line::Visit { day }), day + 1, r));` | ✗ unknown |
| probe `assert(last_before(book.insert(Line::Visit { day }), day + 1, Some(day)));` | ✓ known |

**R3 · the trigger of a fact about messages** changes the **context**: the verifier uses a `forall` fact
only at terms that match its trigger. In a proof you have a message in the set, so `contains(..)` is the
term to mark. When the conclusion is a spec fn call and nothing is marked, Verus may pick that call.
Placeholders: `r3_marked` and `r3_unmarked` say the same, "every stamp in the book tells the truth", with
and without the mark. In the experiment `r3_unmarked(book)` is still a `requires`, and it does not help.

| Experiment | Verifier |
|---|---|
| off R3 `r3_marked(book),` | ✗ postcondition `!book.contains(Line::Visit { day: 6 })` |

**W1 · R1 + R2:** a complete invariant for the hut. The wish is that every stamp tells the truth, and a
stamp copies the warden's note `latest`. Three more facts carry it: no visit lies in the future, `latest`
is the last visit so far, and no stamp lies in the future. Each row shows which fact breaks without it.
Placeholders: `h: Hut`; a visit may come on the day of the latest line, a stamp needs a new day.

| Experiment | Verifier |
|---|---|
| off W1 `&&& forall\|d: nat\| #[trigger] h.book.contains(Line::Visit { day: d }) ==> d <= h.now` | ✗ postcondition `w1_good(g)` · ✘ `last_before(old(g).book, clip(nat, old(g).now + 1), old(g).latest)` |
| off W1 `&&& last_before(h.book, h.now + 1, h.latest)` | ✗ postcondition `w1_good(g)` · ✘ `last_before(old(g).book, d, r)` |
| off W1 `&&& forall\|d: nat, r: Option<nat>\| #[trigger] h.book.contains(Line::Stamp { day: d, r }) ==> d <= h.now` | ✗ postcondition `w1_good(g)` · ✘ `last_before(old(g).book, d, r)` |

The hut has one warden and one kind of number. In the exercise there are three acceptors, a vote also
has a value, and the reports are used by somebody else, for a rule. What do the reports have to say for
that rule to work?

---

## Part 2 · `propose_safe`

Statement: when a majority `q` has promised ballot `b` with the reports `r`, and `max_vote_rule` allows
the value `v`, then no other value can ever be chosen below `b`.

**R4 · `assert forall|d| A(d) implies #[trigger] P(d) by { … }`, where `P(d)` is a spec fn with a `forall`
and an `exists` inside,** changes the **goal**: prove `P(d)` for one arbitrary `d`. If the same is known
about an older state, that known fact waits for its own trigger term. The goal speaks of the new state, so
name the old instance. From there the verifier finds the witness of the `exists` alone. Placeholders:
`opens(keys, d)`: every crew has a member with the key of door `d`; `opens_below(keys, n)`: so for all
doors below `n`; `more` contains all the keys of `keys`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(opens(keys, d));` | ✗ assertion `assert forall\|d: nat\| d < n implies #[trigger] opens(more, d) by {` |
| probe `assert(opens(more, d));` | ✗ unknown |

**R5 · `if exists|x| P(x) { … } else { … }`** changes the **context**: in the first branch there is an `x`
with `P(x)`, in the second one `!P(x)` is known for every `x`. Use it when the two situations have
different reasons. A branch whose claim the verifier sees alone stays empty. Placeholders: a crew `c`,
each member of which has the key of door `d` or a master key; one master key is known to settle the claim;
`one_crew` is a lemma that wants the key of `d` from everybody.

| Experiment | Verifier |
|---|---|
| probe `assert(opens(keys, d));` | ✓ known |
| probe `assert(forall\|x: nat\| #[trigger] c.contains(x) ==> !master.contains(x));` | ✓ known |
| off R5 `one_crew(keys, c, d);` | ✗ postcondition `opens(keys, d)` |
| probe `one_crew(keys, c, d);` | ✗ precondition `one_crew(keys, c, d);` · ✘ `keys.to_iset().contains((x, d))` |

The first probe is in the first branch, the second one in the `else` branch. The last probe is the same
call above the `if`, where somebody may have only a master key.

---

## Part 3 · `inv_step`

Statement: if `inv(s)` holds and the step `st` takes the system from `s` to `t`, then `inv(t)` holds.

**R6 · `if let Deed::Hang { n, c } = a { … }`** changes the **context** inside the block: `a` is that
variant, and its fields have names, so a lemma can be called at them. In front of the block it is not
known which variant `a` is. Placeholders: the museum's action `a` either hands out a key (`Hand`) or
hangs up a sign (`Hang`), for which a crew `c` has shown its keys.

| Experiment | Verifier |
|---|---|
| probe `assert(crew(a->c));` | ✗ unknown |
| probe `assert(crew(c));` | ✓ known |
| off R6 `one_crew(m.keys, c, 0);` | ✗ postcondition `a is Hang ==> opens(m.keys, 0)` |

**W2 · R4 + R6:** every sign in the museum is right, after every action. A sign `n` promises that every
crew can open the doors below `n`. The new sign is right about the old state, by a lemma of its own. Then
one `assert forall` carries all signs, old and new, from the old state to the new one.

| Experiment | Verifier |
|---|---|
| off W2 `one_crew(keys, c, d);` | ✗ assertion `assert forall\|d: nat\| d < n implies #[trigger] opens(keys, d) by {` |
| probe `assert(a is Hang ==> opens_below(m.keys, a->n));` | ✗ unknown |
| off W2 `w2_new_sign(m.keys, c, n);` | ✗ precondition `r4_more_keys(m.keys, w.keys, n);` · ✘ `opens_below(tmp%, n)` |
| off W2 `r4_more_keys(m.keys, w.keys, n);` | ✗ assertion `assert forall\|n: nat\| #[trigger] w.signs.contains(n) implies opens_below(w.keys, n) by {` |

In the museum keys are only added, so nothing can be lost. In the exercise acceptors keep voting. Why can
no new vote undo a `blocks`?

---

## Part 4 · `inv_safe`

Statement: in a state with `inv`, any two chosen values are equal.

**R7 · `let c = choose|c| P(c);` and `let x = l(c, e);`** change the **context**. When `exists|c| P(c)` is
known, also inside a spec fn, `choose` names one such `c`, and `P(c)` is known. A proof fn with a result
gives a name in the same way: its `ensures` hold of `x`. The verifier goes from two sizes to a shared
member only through such a lemma. Placeholders: `praised(v, p)`: all members of some crew say `p`;
`shared(c, e)` returns a guard in both crews.

| Experiment | Verifier |
|---|---|
| probe `assert(crew(c) && all_say(v, c, p1));` | ✓ known |
| probe `assert(c == e);` | ✗ unknown |
| probe `assert(exists\|x: nat\| c.contains(x) && e.contains(x));` | ✗ unknown |
| off R7 `let x = shared(c, e);` | ✗ postcondition `p1 == p2` |
| probe `assert(v[x as int] == p1);` | ✓ known |

**W3 · a contradiction, from an instance that you name** (R4 again). A whole crew is locked out of door
`d`, but every crew can open the doors below `n`, so `d >= n`. The verifier must be told which instance
of `opens_below` clashes. The assert may be an implication: then the instance is claimed only under its
hypothesis, and that hypothesis has to contain everything that the known fact asks for.

| Experiment | Verifier |
|---|---|
| probe `assert(!opens(keys, d));` | ✓ known |
| probe `assert(d < n ==> false);` | ✗ unknown |
| off W3 `assert(d < n ==> opens(keys, d));` | ✗ postcondition `d >= n` |

---

## Part 5 · `agreement`

Statement: the last state of every run is `safe`.

**R8 · a recursive call `l(…, k - 1);`** changes the **context**: it is the induction hypothesis, the
lemma's own `ensures` one position earlier. It has two goals of its own: the lemma's `requires` at
`k - 1`, and a smaller `decreases`. The step from there to position `k` has the number `k - 1`, and the
fact about it is used only when its trigger term, here `fall[k - 1]`, is written somewhere.
Placeholders: the water `level` starts at 0, and `fall[j]: nat` is added between `level[j]` and
`level[j + 1]`.

| Experiment | Verifier |
|---|---|
| probe `r8_never_negative(level, fall, k - 1);` | ✗ termination `r8_never_negative(level, fall, k - 1);` · ✗ precondition `0 <= k < level.len()` |
| off R8 `r8_never_negative(level, fall, k - 1);` | ✗ postcondition `level[k] >= 0` |
| probe `assert(level[k] >= level[k - 1]);` | ✗ unknown |
| off R8 `assert(level[k] == level[k - 1] + fall[k - 1]);` | ✗ postcondition `level[k] >= 0` |

The first probe is the same call above the `if`, where `k` may be 0.

**W4 · R8 + W1:** the hut's invariant holds at every position of a run. The arguments of the second call
name `doings[k - 1]`, so no assert is needed.

| Experiment | Verifier |
|---|---|
| off W4 `w4_good_at(hs, doings, k - 1);` | ✗ precondition `w1_kept(hs[k - 1], hs[k], doings[k - 1]);` · ✘ `w1_good(tmp%)` |
| off W4 `w1_kept(hs[k - 1], hs[k], doings[k - 1]);` | ✗ postcondition `w1_good(hs[k])` |

**W5 · a claim about the last state of a run.** The invariant is known nowhere until W4 is called, and the
last position is `hs.len() - 1`. Placeholders: a run at whose end the book has a stamp of day 9 that
reports a visit on day 4; the claim is that nobody came on day 6.

| Experiment | Verifier |
|---|---|
| probe `w4_good_at(hs, doings, hs.len() as int);` | ✗ precondition `0 <= k < hs.len()` |
| off W5 `w4_good_at(hs, doings, hs.len() - 1);` | ✗ postcondition `!hs.last().book.contains(Line::Visit { day: 6 })` |

## Traps

- **A report is old.** After its promise for ballot `b`, an acceptor can vote at `b` or later. So
  `r == last[a]` and "`r` is the highest of all votes of `a`" are false later on. Which votes does the
  report still speak about correctly? R2 has the shape.
- **`None` says something too.** "`a` reported nothing" is also a statement about the votes of `a`.
  Without that half of the predicate `propose_safe` fails at `quorum_blocks`.
- **The bound in the fact about `last[a]` can be off by one.** An acceptor may have voted at `max_bal[a]`
  itself, and "below the bound" is strict. With a bound that misses that vote, `inv_step` fails.
- **`last[a]` need not be at `max_bal[a]`.** A promise raises `max_bal[a]` and leaves `last[a]` alone.
- **No `#[trigger]` at all in `inv` is a mistake you cannot see.** The six facts are then still true, but
  `propose_safe`, `inv_step` and `inv_safe` all fail (R3).
- **"Not chosen" is not enough.** A value that is not chosen at a lower ballot now may be chosen there
  later. That is why `blocks` also asks for a promise.
- **`v1 != v2` belongs to the hypothesis.** `safe_at` speaks only of the other values. Leave it out of
  the two asserts in `inv_safe`, and they fail.
- **`propose_safe` can be written shorter.** `if !none_choosable(s, bb, w) { quorum_blocks(s, q, bb, w); }`
  also verifies, as a proof by contradiction. It hides why Paxos works, so do the split once.
- **`a < 3` in the facts about messages is true but not needed,** and neither is "the reported ballot is
  below the bound" for a vote.
- **`#[trigger]` in the condition of the split.** Mark both `q.contains(a)` and `highest(q, r, k)`, as
  `max_vote_rule` does, or neither. With a mark on `q.contains(a)` only, Verus rejects the line: "trigger
  does not cover variable k".
- **Safety, not progress.** Nothing here says that a value is ever chosen. Two proposers that keep
  overtaking each other with higher ballots can go on forever.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a true fact that a step does not keep | add the fact that rules the bad old state out | R1 |
| "`r` is the highest one below a bound" | a spec fn with `match r { None => …, Some(m) => … }` and the bound as a parameter | R2 |
| a fact about every message of a kind | `forall\|…\| #[trigger] s.net.contains(Msg::V { … }) ==> …` | R3 |
| a complete invariant with reports | what is in the set, what the private copy says, what the report says | W1 |
| carry a nested claim to a new state | `assert forall\|…\| … implies #[trigger] P(t, ..) by { assert(P(s, ..)); }` | R4 |
| two reasons for one claim | `if exists\|…\| … { } else { l(..); }` | R5 |
| the fields of a step | `if let Step::V { x, y } = st { l(s, x, y); }` | R6 |
| a claim about all proposals after a step | first the new one, then `assert forall` with the carrying lemma | W2 |
| the majority behind `chosen` | `let q = choose\|q: Set<nat>\| …;` | R7 |
| a member of two majorities | `let x = quorums_intersect(q1, q2);` | R7 |
| a clash with a known `forall` | `assert(H ==> P(s, ..));` | W3 |
| induction over a run | `if k > 0 { l(tr, steps, k - 1); … steps[k - 1] … }` with `decreases k` | R8, W4 |
| the invariant in the last state | the lemma about every position, at `tr.len() - 1` | W5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# H078 · Raft-lite log matching: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and slices, maps, `exists` and `forall`. From this topic: a protocol as a
ghost state machine (`Init`, named steps, `Next`) over a set network and the three obligations of
an inductive invariant (M127), splitting `Next` with `if exists … { var … :| … }` (M127's R3),
a counterexample to induction (E108), and `InvAt`, the induction along a behavior (E107).
**New here:** designing the invariant yourself, a ghost history variable (`leaderLog`) that the
invariant talks about, an invariant over every log and every message in flight, naming a
rebuilt sequence as a slice of a known one, and one lemma per step.

The model in short. A **term** is an election round (a `nat`). Each node `n` has a log
`logs[n]`, a sequence of entries, where an entry is the term it was created in, and a current
term `currentTerm[n]`. `leaderOf[t]` is the node that won term `t`; a node **leads its current
term** when `leaderOf[currentTerm[n]] == n`. `leaderLog[t]` is a ghost record of the log `t`'s
leader had when it last led `t`: set at `BecomeLeader`, extended at every `Append`. While the
leader still leads `t` it is that leader's log; once the leader moves to a later term (by
`BecomeLeader` or by accepting a higher-term AE), `leaderLog[t]` stays as it was and the leader's
log goes on changing. So "a leader's log equals its term's leader log" holds only for a node that
leads its *current* term. An **AE** (AppendEntries) message `AE(src, t, prevIdx, prevTerm,
entries)` carries the sender's entries from index `prevIdx` on and `prevTerm`, its entry at
`prevIdx - 1` (0 when `prevIdx == 0`). A follower accepts an AE when its entry at `prevIdx - 1`
is `prevTerm` (the consistency check), and then replaces everything after its first `prevIdx`
entries with the AE's entries. **Log matching** (Safety): two logs with the same entry at index
`i` are equal up to and including `i`.

A simplification to know about: this `AcceptAE` truncates even when nothing conflicts, so a
stale or duplicated AE can shorten a log. Real Raft deletes only from the first conflicting entry
on and keeps entries it already has, because a stale AE must not erase committed entries. Log
matching holds under either rule; commitment (and so that danger) is out of scope here.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H078` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in a step lemma, + related location at one conjunct of `Inv` | that step breaks that conjunct in the next state, as far as the verifier can tell | a role missing from `Inv` (the SKELETON's checkpoints say which), or a missing proof line in that step (R1) |
| a postcondition could not be proved, reported at an `if` or `} else {` line | that branch of the split ends without `Inv(s')` | call that step's lemma there (W2) |
| assertion might not hold, on a sequence equation | one side is not known to equal the other: some piece of it is not pinned down | the role of `Inv` that pins it (prevTerm, entries, agreement of the leader logs) |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | a conjunct before it that gives `k in m` (in `Inv`, put the domain conjunct first) |
| upper bound below lower bound or above length of sequence | a slice `s[i..j]` whose bounds are not known | a length conjunct before the slice |
| index out of range | an index `s[i]` not known to be in range; in `Inv`, often an untyped bound variable (`forall n ::` is over all `int`s) | a length conjunct before it, or the type (`forall n: Node ::`) |
| Verification out of resource (InvStep) | the proof is too big for the resource limit | one lemma per step, called from the split (W2) |
| a precondition for this call could not be proved (related location: `Inv` in the callee's `requires`) | `Inv` of the argument is not known at that call | establish it first (`InvAt` at `k - 1` before `InvStep`) |

---

## Part 1 · `Inv`

Statement: none; `Inv(s)` is yours (a milestone with the hole `true // TODO`). It must hold at
`Init` (Part 2), be kept by every step (Parts 3 and 4), and give log matching (Part 5). Its
roles are named in its comment and in the SKELETON: the shape, `leaderOf` and `leaderLog` (only
`leaderLog` is ghost) having the same keys, the log of a node that leads its current term, what each entry of a node log says about
the entries before it, the same for every leader log, and what an AE in flight says. Working out
what each role says is the problem. The guide's chain (W1–W3) is a small version: there every
value is tied to the part of the chain before it by a history map, and that tie alone gives the
matching property (W3).

The SKELETON's checkpoints list, for each role, the step whose lemma fails without it and the
conjunct it reports. Use them backwards: when a step lemma fails at a conjunct, ask what that
step would need to know about the old state to keep that conjunct. That is a missing role (the
lesson of E108).

## Part 2 · `InitInv`

Statement: `Init(s) ==> Inv(s)`. Every log is empty, there are no leaders and no messages, so
every `forall` in a well-designed `Inv` holds with nothing to check: an empty body verifies.

## Part 3 · `AcceptStep`

Statement: from `Inv(s)` and one `AcceptAE(s, s', f, m)` step, prove `Inv(s')`. The follower's new
log is its first `p = m.prevIdx` entries followed by `m.entries`. Once `Inv` is right, everything
about it follows from one fact: the new log is the leader log of `m.t` up to `p + |m.entries|`.
The verifier can prove the pieces when asked (W1's probe: the consistency check makes the kept
part the leader log's), but it does not ask itself, and without a sequence equation in the proof
it never links the new log to the leader log. R1 is that step; R2 explains why it is needed.
Asserting only the kept-prefix equation also works, for the same reason.

### Naming a rebuilt sequence

**R1 · `assert t == L[..q];`** changes the **context**. A sequence built from pieces (a kept
prefix of one sequence plus a slice of another) is a new term to the verifier, and what it knows
about `L`, here `Before(L, h)`, a `forall` over `L`'s indices, does not reach the `ensures` about it.
Asserting that the built
sequence *is* a prefix of `L` makes the verifier compare the two element by element, and
afterwards facts about `L`'s prefixes apply to it. Placeholders: the guide's `Before(l, h)` (each
value `l[i]` is a key of the map `h`, and `h[l[i]] == l[..i]`), sequences `a` and `L` with
`a[..p] == L[..p]`, and `p <= q <= |L|`.

| Experiment | Verifier |
|---|---|
| probe `assert (a[..p] + L[p..q])[..p] == L[..p];` | ✓ known |
| probe `assert Before(L[..q], h);` | ✓ known |
| off R1 `assert a[..p] + L[p..q] == L[..q];` | ✗ postcondition `ensures Before(a[..p] + L[p..q], h)` |

The probes show the gap: the kept piece is known to be `L`'s, and the fact holds for `L[..q]`;
what is missing is that the built sequence and `L[..q]` are the same.

**R2 · an equation between two sequence terms** changes the **context**: a fact stated about one
term applies to the other only after the equation is known. The verifier proves a sequence
equation by itself when it is the goal (equal lengths, equal elements). But it does not rewrite a
sequence it finds inside `in`, or as the argument of a function (`Before(t, h)` here, your
own agreement predicate in the exercise), by an equation it was never asked about. Placeholders:
`L: seq<int>`, `i <= q <= |L|`, a set `seen` with `L[..i] in seen`.

| Experiment | Verifier |
|---|---|
| probe `assert (L + [x])[..i] == L[..i];` | ✓ known |
| probe `assert L[..q][..i] in seen;` | ✗ unknown |
| off R2 `assert L[..q][..i] == L[..i];` | ✗ postcondition `ensures L[..q][..i] in seen` |

The first probe is the prefix fact an append needs (an entry added at the end leaves every
earlier prefix alone): known with no step.

### Worked combination

**W1 · R1 + R2: `Sync` keeps the chain invariant.** The guide's machine has a main chain, a copy
and the history map `hist`; `ChainInv` is `Before` for both chains. `Sync(p, q)` checks that the
copy's value at `p - 1` is main's (or `p == 0`), keeps the copy's first `p` values and appends
main's values `p` to `q - 1`. The consistency check and `Before` on both chains make the kept part
main's own prefix. The probe shows the verifier proves that when asked; a passing probe means
"provable here", not "already used". Without any sequence equation in the lemma the `ensures`
fails: the verifier never asks itself how the new copy relates to main. The R1 step names the
whole new copy as `main[..q]`, and `Before(main)` then gives `Before(new copy)`. Asserting the
probe's kept-prefix equation in place of the step also verifies: once the verifier has it, it joins
the pieces itself. Either line is enough; the step's form is the one the exercise uses. In the exercise the same
two facts, with the leader log of `m.t` for main, need the roles of `Inv` that say where an AE's
`prevTerm` and `entries` come from, and that leader logs agree too.

| Experiment | Verifier |
|---|---|
| probe `assert c.copy[..p] == c.main[..p];` | ✓ known |
| off W1 `assert c'.copy == c.main[..q];` | ✗ postcondition `&& Before(c.copy, c.hist)` |

## Part 4 · `InvStep`

Statement: from `Inv(s)` and `Next(s, s')`, prove `Inv(s')`. One proof that handles all four
kinds of step runs out of resource ("Verification out of resource (InvStep)"), even with the
`if exists` split and the parameters named. Put each step in its own lemma, with
`requires Inv(s) && Step(s, s', params)` and `ensures Inv(s')`, and call it from its branch. With
the right `Inv`, the lemmas for `BecomeLeader`, `Append` and `SendAE` have empty bodies; the
`AcceptAE` one is the milestone `AcceptStep`.

**W2 · one lemma per step, called from the split** changes the **context**: in each branch, name
the step's parameters with `:|` (M127's R3) and call that step's lemma; its `ensures` becomes
known there, and only there. In the guide, `Add` needs no lemma (the probe: the verifier proves
it inline), while `Sync`'s proof needs W1's line, which lives in W1's lemma. Placeholders: the
guide's `ChainNext`, which is `Add(x)` for some `x` or `Sync(p, q)` for some `p, q`.

| Experiment | Verifier |
|---|---|
| probe `assert ChainInv(c');` | ✓ known |
| off W2 `W1_sync_keeps(c, c', p, q);` | ✗ postcondition `} else {` |

A missing call is reported at the branch whose path ends without it, here the `} else {` line.

## Part 5 · `InvSafe`

Statement: `Inv(s) ==> Safety(s)`. If every node log agrees with the leader logs, two logs with
the same entry `t` at index `i` both equal `leaderLog[t]` up to `i`, so they equal each other: the
verifier does this with an empty body once `Inv` has the agreement role.

**W3 · the matching property from `Before`.** No step: with `Before` on both chains, the same value
at index `i` maps to both prefixes before it, so they are equal, and so are the prefixes up to
`i`. Placeholders: the guide's chain, an index `i` in range of both with
`c.main[i] == c.copy[i]`.

| Experiment | Verifier |
|---|---|
| probe `assert c.main[..i + 1] == c.copy[..i + 1];` | ✓ known |

## Part 6 · `BehaviorSafe`

Statement: every state of every behavior is safe. This is E107's lemma for a new protocol: write
your own `InvAt(b, k)` (`requires IsBehavior(b) && 0 <= k < |b|`, `ensures Inv(b[k])`) by
induction on `k`, with `InitInv` at `k == 0` and `InvAt` at `k - 1` then `InvStep` otherwise. Then
`BehaviorSafe` is one `forall k | 0 <= k < |b| ensures Safety(b[k]) { … }` calling `InvAt` and
`InvSafe`. No new entry: E107's cheatsheet has the experiments.

## Traps

- **The stub's milestones pass for the wrong reason.** With `Inv` still `true`, `InitInv`,
  `AcceptStep` and `InvStep` verify with empty bodies, because any lemma that ends in `true` does.
  They are not done until `Inv` is. Only `InvSafe` and `BehaviorSafe` fail on the stub.
- **One proof for all four steps runs out of resource**, even when it is correct. The message is
  "Verification out of resource (InvStep)", not a failing conjunct. Write one lemma per step (W2).
- **Order the conjuncts of `Inv` for well-formedness.** `leaderLog[currentTerm[n]]` needs
  `currentTerm[n] in leaderLog` from a conjunct before it, and `leaderLog[m.t][i..j]` needs the
  bounds. Without them Dafny reports "element might not be in domain", "index out of range" or
  "upper bound below lower bound or above length of sequence" inside the predicate itself, before
  any lemma (and the lemmas fail too, since the predicate means nothing there).
- **Type the bound variables.** `forall n: Node :: …` (an untyped `n` used as `logs[n]` gives
  "index out of range"), `forall i: nat :: i < |l| ==> …`.
- **The guide's values are unique, entries are not.** In W1 every value appears once, so the
  history map can be keyed by the value and record the part strictly before it. In the exercise
  many entries share a term, so the history is per term (`leaderLog`), and an entry's tie to it
  has to say where in that leader log it sits.
- **Look at `AcceptAE`'s guard `m.src != f`.** Without it a node could accept its own old AE and
  shrink its log while it leads. The invariant has to say who sent each AE for this guard to help
  (the SKELETON's "sender" checkpoint).
- **A sequence equation is proved by itself, but not used by itself** (R1, R2, W1). A probe
  that verifies means the fact is provable there, not that the proof already uses it. When the
  verifier has a fact about `L[..q]` and a goal about a sequence built from pieces, assert that
  the two are equal.
- **`leaderLog[t]` is not "the leader's log now".** It froze when `t`'s leader moved on. A
  conjunct like "every `leaderOf[t]` has log `leaderLog[t]`" is false in reachable states; only a
  node that leads its current term holds its term's leader log.
- **Checking a SKELETON checkpoint** means one change to a working proof: copy the
  file, make the change in the copy and run `tools/check-file <copy>`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the missing fact is usually a role of `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove an invariant you design | `Inv`, then `InitInv`, one lemma per step, `InvStep`, `InvSafe`, `InvAt` | Parts 1–6 |
| find a missing role of `Inv` | read the failing step lemma's related location: the conjunct that step breaks | Part 1 |
| use a fact about `L[..q]` for a sequence built from pieces | `assert built == L[..q];` | R1 |
| make a fact about `t1` apply to `t2` inside `in` or a predicate | `assert t1 == t2;` | R2 |
| keep a log rebuilt from a kept prefix and a slice | the consistency check gives the prefix; name the result as a prefix of the source | W1 |
| keep `Inv` across `Next` | `if exists a :: StepA(…) { var a :\| StepA(…); StepALemma(…); } else …` | W2 |
| matching from a history tie | same value at `i` in both, each tied to one record: equal up to `i` | W3 |
| `Inv` along a behavior | E107's `InvAt(b, k)`, then a `forall` statement with `ensures` | Part 6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

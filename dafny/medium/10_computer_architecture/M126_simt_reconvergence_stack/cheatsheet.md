# M126 · SIMT reconvergence stack: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate or lemma **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences with update `s[i := v]` and append `s + t`, `forall`, sets. An inductive
invariant (Init ⇒ Inv, Inv ∧ step ⇒ Inv', Inv ⇒ safety), as in M123. **New here:**
strengthening a safety property that speaks only about the top of a stack into one about every
position: every pair (a two-binder `forall`) or every adjacent pair; noticing when a
generalization goes too far; set algebra on lane masks.

**Symbols.** GPUs run divergent branches in one warp with an immediate-post-dominator (IPDOM)
reconvergence stack. The immediate post-dominator of a branch is the first instruction that
every path from the branch must reach: there its two sides rejoin. The model is a subset: one
warp, no function calls, no barriers, and the reconvergence pc given by the branch itself (a
compiler computes it as the branch's immediate post-dominator; here it is any value, a
parameter of `Branch`, and there is no control-flow graph).

| Name | Meaning |
|---|---|
| warp, lane | a warp is 32 threads that run in lockstep; a lane is one of them, `Lane` = 0..31 (a subset type of `nat`) |
| mask | a `set<Lane>`, the lanes that take part. Hardware keeps a mask as a 32-bit word with bit `l` for lane `l`; `*` is then bitwise and, `-` is and-not, `<=` is "`a & ~b == 0`". Sets are used because bv32 masks inside quantified stack invariants run out of resource |
| `Entry(pc, rpc, mask)` | a stack entry: `pc` the next instruction (an index; the fall-through of a branch is `pc + 1`), `rpc` the reconvergence pc, where these lanes rejoin the lanes of the entry below, and `mask` its lanes |
| `st`, `Top(st)` | the stack, a `seq<Entry>`; `st[0]` is the bottom and `Top(st) = st[\|st\| - 1]` the entry that runs |
| `launch`, init | the launch mask, the lanes the warp started with. The initial stack is `[Entry(pc0, -1, launch)]` |
| `Branch(st, taken, target, rpc)` | the top's lanes in `taken` go to `target`, the others fall through to `pc + 1`. If one side is empty, only the top's pc moves. Otherwise the top becomes the reconvergence entry (`pc := rpc`, same mask and rpc) and the fall-through entry, then the taken entry, are pushed on it, both with reconvergence pc `rpc` |
| `Pop(st)` | drops the top once its pc has reached its rpc; never the bottom entry |
| `Advance(st, pc)` | the top's pc moves anywhere (straight-line code, jumps) |
| `Safe(st, launch)` | the frozen safety property, five lines: the stack is nonempty; the bottom mask is `launch`; the active lanes (the top mask) lie in `launch`; they never partly overlap a pending entry below; if the top shares a lane with the entry just below, that entry's pc is the top's rpc (the shared lanes resume exactly where the top reconverges) |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M126` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at a step lemma (`BranchOk`, `PopOk`, `AdvanceOk`), with related locations "this is the postcondition that could not be proved" and "this proposition could not be proved" | the last related location is the line of `Inv` that fails in the state after that step (when `Inv` calls `Safe`, there is one more related location, the call, and the last one is the line of `Safe`). The lemma's name tells you which step | record the fact that line needs about the deeper entries (R1, R2), or, if the line is false in a reachable state, generalize it less (R2) |
| the same at `InvSafe`, the related location a line of `Safe` | `Inv` does not imply that line of `Safe` | add the missing fact to `Inv`, or keep that `Safe` line |
| the same at `InitInv` | `Inv` is false for the one-entry stack `[Entry(pc0, -1, launch)]` | weaken the line it names |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `Inv`

Statement: write the body of `Inv(st, launch)` so that the frozen lemmas `InitInv`,
`BranchOk`, `PopOk`, `AdvanceOk` and `InvSafe` verify with their empty bodies. `true` fails
`InvSafe`; `false` fails `InitInv`; `Safe(st, launch)` itself fails `PopOk`.

### Generalizing a property of the top

**R1 · a two-binder `forall i, j :: 0 <= i < j < |s| ==> P(s[i], s[j])`** changes the
**context**: one fact relates every pair, so after a pop the new top is already known to relate
to every entry below it. The guide's peg holds plates, `s[0]` at the bottom; `Put` adds a plate
no wider than the top, `Take` removes the top. `PegSafe` says the top is no wider than any plate
below it. It holds in every reachable state, but it is not inductive: `Take` exposes the old
`s[|s| - 2]`, and `PegSafe` never said how that plate compares with the deeper ones (the
`R1_Gap` probes: the top against `s[0]` is known, the second plate against `s[0]` is not). `Put`
keeps `PegSafe` without help, because the new plate is below the old top, which was below
everything. Placeholders: `s: seq<int>` (widths), `x: int`.

| Experiment | Verifier |
|---|---|
| off R1 `&& (forall i, j :: 0 <= i < j < \|s\| ==> s[j] <= s[i])` | ✗ postcondition `ensures R1_Inv(Take(s))` · ✗ postcondition `&& (forall i :: 0 <= i < \|s\| - 1 ==> PTop(s) <= s[i])` |
| probe `assert PTop(Take(s)) == s[\|s\| - 2];` | ✓ known |
| probe `assert s[\|s\| - 1] <= s[0];` | ✓ known |
| probe `assert s[\|s\| - 2] <= s[0];` | ✗ unknown |

In the exercise, `Safe` plays the part of `PegSafe`. Copy its lines into `Inv` and only
`PopOk` fails, at the lines that compare the top with something. Each needs a version for the
entry that comes to the top after a pop.

**R2 · an adjacent-pair `forall j :: 0 < j < |s| ==> P(s[j - 1], s[j])`** changes the
**context**: it relates each entry to the one just below it, and to nothing else. The guide's
counter stack pushes `PTop(s) + 1` (`Up`) and pops (`Take`); `CSafe` says the top is one more
than the entry just below it. A safety line that compares the top with the entry *just below*
generalizes to every *adjacent* pair, and a pop leaves adjacent pairs adjacent. Generalizing
further, to every pair, states something false: `[5]`, `Up`, `Up` reaches `[5, 6, 7]`, where 7
is not 5 + 1. A conjunct that is false in a reachable state can never be inductive; in a lemma
it shows as a step lemma failing with the related location on that conjunct. Placeholders:
`s: seq<int>`; `AllPairs(s)` is the every-pair version.

| Experiment | Verifier |
|---|---|
| off R2 `&& (forall j :: 0 < j < \|s\| ==> s[j] == s[j - 1] + 1)` | ✗ postcondition `ensures R2_Inv(Take(s))` · ✗ postcondition `&& (\|s\| >= 2 ==> PTop(s) == s[\|s\| - 2] + 1)` |
| probe `assert AllPairs(Up(s));` | ✗ unknown |
| probe `assert AllPairs([5, 6, 7]);` | ✗ unknown |

In the exercise, decide for each line of `Safe` which kind it is: does it compare the top with
every entry below, or with the one just below? Generalize each by its own kind, and check the
result against a stack after two nested branches.

### Masks and the stack after a branch

**R3 · set operators** `a * b` (intersection), `a - b` (difference), `a <= b` (subset),
`a * b == {}` (disjoint) change the **context** with no step: the verifier compares sets member
by member. "Disjoint or contained", `a * b == {} || b <= a`, rules out exactly a partial
overlap (the last probe: `{1, 2}` and `{2, 3}` share 2, and neither contains the other).
Splitting `b` by a filter `t` gives two disjoint halves whose union is `b`, each inside
anything that contains `b`. Placeholders: `a b t: set<int>` with `b <= a`.

| Experiment | Verifier |
|---|---|
| probe `assert b * t <= a && b - t <= a;` | ✓ known |
| probe `assert (b * t) * (b - t) == {};` | ✓ known |
| probe `assert (b * t) + (b - t) == b;` | ✓ known |
| probe `assert {1, 2} * {2, 3} == {} \|\| {2, 3} <= {1, 2};` | ✗ unknown |

In the exercise, a full `Branch` leaves the old mask in place (the reconvergence entry) and
pushes its two halves. Note that "disjoint" is one of the two options of the relation: a mask
can be disjoint from another and still lie outside it.

**R4 · `s[|s| - 1 := x] + [y, z]`** (replace the top, then push two) changes the **context**:
its length, every index and every prefix are known with no step. So a step lemma about such a
step needs no body once the invariant is right, which is why the exercise's lemmas are frozen
with `{}`. Placeholders: `s: seq<int>`, `x y z: int`.

| Experiment | Verifier |
|---|---|
| probe `assert \|r\| == \|s\| + 2;` | ✓ known |
| probe `assert r[\|s\| - 1] == x && r[\|s\|] == y && r[\|s\| + 1] == z;` | ✓ known |
| probe `assert forall k :: 0 <= k < \|s\| - 1 ==> r[k] == s[k];` | ✓ known |
| probe `assert r[..\|r\| - 1] == s[\|s\| - 1 := x] + [y];` | ✓ known |

### Worked combination

**W1 · R1–R4 on a peg of coloured plates.** `CPSafe` speaks about the top only: it is no wider
than any plate below it (R1's kind), its colour differs from the plate just below (R2's kind),
and it is sound (a line about the top alone). `CPut` adds a sound, narrower plate of the other
colour, `CTake` pops, and `Shave` cuts the top down by `d` and puts a sound plate of the other
colour on it (R4's shape). `W1_Inv` states the width line for every pair, the colour line for
every adjacent pair and the soundness line for every plate (a one-binder `forall`: any plate can
come to the top); the copied `CPSafe` lines are gone, and `W1_Safe` gets them back. Each step's
off row fails at `W1_Safe`, at the `CPSafe` line that step stood for. The `W1_Gap` probe shows
why the top-alone line needs its `forall`: from `CPSafe` alone, the plate a `CTake` exposes is
not known to be sound. The last probe is the colour line generalized too far.

| Experiment | Verifier |
|---|---|
| off W1 `&& (forall i, j :: 0 <= i < j < \|s\| ==> s[j].w <= s[i].w)` | ✗ postcondition `ensures CPSafe(s)` · ✗ postcondition `&& (forall i :: 0 <= i < \|s\| - 1 ==> CTop(s).w <= s[i].w)` |
| off W1 `&& (forall j :: 0 < j < \|s\| ==> s[j].red != s[j - 1].red)` | ✗ postcondition `ensures CPSafe(s)` · ✗ postcondition `&& (\|s\| >= 2 ==> CTop(s).red != s[\|s\| - 2].red)` |
| off W1 `&& (forall i :: 0 <= i < \|s\| ==> s[i].sound)` | ✗ postcondition `ensures CPSafe(s)` · ✗ postcondition `&& CTop(s).sound` |
| probe `assert CTop(CTake(s)).sound;` | ✗ unknown |
| probe `assert forall i, j :: 0 <= i < j < \|Shave(s, d)\| ==> Shave(s, d)[j].red != Shave(s, d)[i].red;` | ✗ unknown |

Each line of `Safe` that mentions the top is one of W1's three kinds. The exercise adds a line
W1 has no counterpart for (the bottom mask is `launch`), and a relation that R3 is about.

## Traps

- **`Safe` is true in every reachable state, and still not an invariant.** With `Inv` =
  `Safe(st, launch)`, `BranchOk` and `AdvanceOk` pass and `PopOk` fails. A pop is the only step
  that exposes an entry that was not the top.
- **The failing lemma names the step.** Each step has its own lemma, so you need no copy lemma
  to find which step broke a line: read the lemma name, then the related location.
- **Generalizing too far fails `BranchOk`.** A line stated for every pair when it is true only
  for adjacent ones is false after two nested branches. The related location is that line of
  `Inv`. Draw the stack after a branch inside a branch and read off the pcs and rpcs.
- **"Disjoint or contained" does not mean contained.** `st[0].mask == launch` plus the relation
  between every pair still allows a mask that is disjoint from `launch`. If `InvSafe` fails at
  `Top(st).mask <= launch`, ask which line keeps the masks that come to the top inside it.
- **An empty mask is disjoint from every mask and inside every mask.** No line needs a special
  case for it.
- **Indices in a `forall` need their bounds.** `forall i, j :: 0 <= i < j < |st| ==> …` and
  `forall j :: 0 < j < |st| ==> … st[j - 1] …` are in range. Dropping `0 <` from the second gives
  "index out of range" at `st[j - 1]`, and InitInv and the three step lemmas fail at that line.
- **`Pop`'s guard `Top(st).pc == Top(st).rpc` is not needed by the invariant.** It is part of the
  model; the invariant would hold for any pop of a non-bottom entry.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** For an invariant it usually means a line needs a
  fact about the deeper entries that `Inv` does not state yet (R1).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one conjunct per line, so errors point at one | `&& A` / `&& B` / `&& C` | R1 |
| a line about the top against every entry below | the same relation for every pair: `forall i, j :: 0 <= i < j < \|st\| ==> R(st[i], st[j])` | R1 |
| a line about the top against the entry just below | the same relation for every adjacent pair: `forall j :: 0 < j < \|st\| ==> R(st[j - 1], st[j])` | R2 |
| a line about the top alone | the same line for every entry: `forall i :: 0 <= i < \|st\| ==> P(st[i])` | W1 |
| a line false in a reachable state | generalize less; check it on a stack after two nested branches | R2 |
| disjoint, subset, intersection, difference | `a * b == {}`, `b <= a`, `a * b`, `a - b` | R3 |
| no partial overlap | `a * b == {} \|\| b <= a` | R3 |
| replace the top and push | `s[\|s\| - 1 := x] + [y, z]` (known with no step) | R4 |
| find the step and the line that broke | the lemma name, then "this proposition could not be proved" | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

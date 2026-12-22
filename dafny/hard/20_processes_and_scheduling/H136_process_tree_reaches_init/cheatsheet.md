# H136 · Process tree: every process reaches init: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_more_fuel`, R2 `R2_rank`, R3 `R3_witness`, R4 `R4_index`, W1 `W1_walk`,
W2 `BInv` and `W2_at`, W3 `W3_all_reach`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes, sequences and sequence
update `s[i := v]`, `exists` and `forall`, `forall` statements, recursive ghost functions; a
protocol as a ghost state machine (`Init`, named steps, `Next`, `IsTrace`) and the three
obligations of an inductive invariant (M243); the slot table, zombies and reparenting to init
(M236). **New here:** a fuel-indexed function (a recursion bounded by a step budget) and the lemma
that more fuel never hurts; an induction on a rank that is not a parameter (`decreases rank[x]`);
a witness for an `exists`; and an invariant you design whose key conjunct is a rank.

**Symbols.** The kernel's process table is a sequence of slots, and a process's **PID** (process
identifier) is its slot index. `fork` creates a child in a free slot, so PIDs are **reused**: a
child can get a smaller PID than its parent. Linux's `exit` turns the process into a **zombie**:
it keeps its slot and its exit code until its parent reaps it with `wait`. Its children become
**orphans**, and the kernel hands them to the **init** process (Linux `forget_original_parent`).
Linux also records each task's `start_time`, the tick at which it was forked.

| Name | Meaning |
|---|---|
| `Free`, `Used(parent, status)` | a slot: unused, or a process with its parent's PID and its status |
| `Running`, `Zombie(code)` | a status: alive, or exited with exit code `code` and not yet reaped |
| `INIT` | 1, the init process; it never exits and is never reaped |
| `IsChild(s, p)` | slot `s` is used and its parent is `p` |
| `NoDangling(procs)` | every used slot other than `INIT` has a parent that is in range, used, and not itself |
| `St(procs, born, clock)` | a state: the slot table, each slot's fork tick, and the tick counter |
| `born[k]` | the tick at which the process in slot `k` was forked (Linux `start_time`); a `ghost` field, read only by specs and proofs; meaningless for a Free slot |
| `clock` | the kernel's tick counter; a fork happens at tick `clock` and advances it |
| fuel | a step budget `n: nat` passed to a recursive function: it stops after at most `n` steps, so it terminates even on a cycle |
| `Up(procs, p, n)` | the PID reached from `p` by following parent links at most `n` times, stopping early at `INIT` or at a PID with no process (out of range, or Free) |
| `Init(s)` | boot: only `INIT` is used (parent field 0, Linux's idle task, which is not modelled), every `born` is 0, `clock` is 1 |
| `Fork(s, s', p, c)` | running `p` forks a child into Free slot `c`, born at tick `clock`; `clock` advances |
| `Exit(s, s', p, code)` | running `p != INIT` becomes `Zombie(code)`; every child of `p` gets parent `INIT` |
| `Reap(s, s', p, c)` | running `p` reaps its zombie child `c`; slot `c` becomes Free |
| `Next`, `IsTrace` | one step of some kind; a run from `Init` with one `Next` step between neighbours |
| `Safety(s)` | `INIT` is used and running, `NoDangling`, no process has a zombie parent, and every used slot reaches `INIT` with some fuel |
| rank | a number attached to each element that strictly decreases along the links you follow, so following links must stop |

Each step is one atomic step under the kernel lock: no other process runs while it does. The
subset is fork, exit with reparenting, and reaping: no subreapers (`PR_SET_CHILD_SUBREAPER`), no
ptrace, no threads, no SIGCHLD. `INIT`'s own parent field is a modeling artifact (0 stands for
the idle task); `Safety` and `Up` never follow it.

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
related location (the `ensures`, or the conjunct of a predicate that could not be proved). Every
row is a result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H136` checks
that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the conjunct) | on the path ending at the marked line (the lemma's `{`, an `if`), what the verifier knows does not give that conjunct | the lemma call or the invariant conjunct that supplies it |
| a precondition for this call could not be proved (+ related locations: the `requires`, the conjunct) | the caller does not know the callee's `requires` there | an earlier call that gives it (the induction hypothesis) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order); a PID or a spot index can go anywhere | `decreases n` on the fuel, or `decreases` on a rank |
| decreases clause might not decrease | the written `decreases` (a rank) is not known to be smaller at the recursive call | the invariant conjunct that orders the rank |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not establish its `ensures` for the arbitrary element | a lemma call in the body |
| Verification out of resource | the verifier gave up; here usually a step that breaks the invariant, found too slowly | a lemma per step kind (see Traps) to see which conjunct fails |
| index out of range | a conjunct indexes `born` or `procs` before an earlier conjunct says the index is in range | put the shape conjunct first |

---

## Part 1 · `Inv`

**The domain.** "Every process reaches init" is a fact about whole chains of parent links, and a
single step can change many links at once (Exit reparents every child). Such a property is not
inductive by itself. The standard way out is a **rank**: a number per process that is strictly
smaller at the parent than at the child. Then following parent links must stop, and it can only
stop at `INIT`. The PID cannot be the rank, because PIDs are reused. Finding a number that is,
and that every step (Exit's reparenting included) keeps ordered, is the design work of this
problem.

Statement: write the inductive invariant `Inv`. The SKELETON names the solution's five roles:
shape, `INIT`, parents, the rank, and the clock. A rank is local (one parent at a time), so a
good `Inv` is kept by each step with no lemma of yours, and `Safety`'s chain property comes
later, from one induction on the rank (Part 3).

### A clock conjunct makes a new stamp the largest

**W2 · an invariant you design, with a clock conjunct:** a bakery's ticket machine. `BSafe` (no two
customers hold the same ticket) is what we want, but it is not inductive: nothing in it stops the
machine from printing a number a customer already holds. The conjunct "every ticket handed out is
below `next`" rules that out. With it, `BInv` is kept by every step with no step lemma: the
verifier opens `BNext`'s `exists` and each step's effect by itself, so the trace induction is just
the call at `k - 1` (R4). The exercise's clock role plays the same part for the stamp a fork
gives its child.

| Experiment | Verifier |
|---|---|
| off W2 `&& (forall i :: 0 <= i < \|b.tk\| ==> b.tk[i] < b.next)` | ✗ postcondition `forall i, j :: 0 <= i < \|b.tk\| && 0 <= j < \|b.tk\| && i != j && b.tk[i] != 0 ==> b.tk[i] != b.tk[j]` |
| probe `assert BInv(t[k - 1]);` | ✗ unknown |
| off W2 `W2_at(t, k - 1);` | ✗ postcondition `forall i, j :: 0 <= i < \|b.tk\| && 0 <= j < \|b.tk\| && i != j && b.tk[i] != 0 ==> b.tk[i] != b.tk[j]` · ✗ postcondition `&& (forall i :: 0 <= i < \|b.tk\| ==> b.tk[i] < b.next)` |

## Part 2 · `UpMono`

Statement: once `Up` has reached `INIT` with fuel `n`, it stays at `INIT` with any larger fuel
`m`. InvReach needs it: the induction hypothesis gives the parent just enough fuel, and the child
has more.

**R1 · more fuel never hurts, by `{:induction false}` and a recursive call** changes the
**context**. The proof is an induction on the fuel: in the case where the function takes a step,
the recursive call at the next argument with `n - 1` and `m - 1` is the induction hypothesis; in
every case that stops, the result is the same for any fuel and the definition alone finishes.
With `{:induction false}` Dafny assumes nothing for you, so the call is a real step. Before the
call, the `requires` at the smaller arguments is already known: the function unfolds one level
by itself (the probe). Placeholders: `Halve(x, n)`, which halves `x` at most `n` times and stops
once `x <= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert Halve(x / 2, n - 1) <= 1;` | ✓ known |
| off R1 `R1_more_fuel(x / 2, n - 1, m - 1);` | ✗ postcondition `ensures Halve(x, m) <= 1` |

In the exercise the recursive call goes to the parent `s[p].parent`, an arbitrary PID, so the
default termination measure (the parameters `s, p, n, m` in order) fails at the call: write
`decreases n` (R2).

## Part 3 · `InvReach`

Statement: under `Inv`, every used slot `p` reaches `INIT` with fuel `born[p] + 1`. This is the
heart of the proof: `Safety`'s chain property from `Inv`'s one-link rank.

**R2 · `decreases e` on a rank** changes the **goal list**. A lemma that recurses from `x` to
another index `to[x]` (in the exercise, from `p` to its parent) does not shrink its parameters:
the index can go up. Its termination goal is then unprovable with the default measure. Writing
`decreases d[x]` replaces it with "the rank at the call is smaller and stays `>= 0`", which the
rank conjunct gives (the probe: it is known before the call). The call is then the induction
hypothesis at `to[x]`, and the induction runs on the rank. Placeholders: the trail map
`to: seq<int>` (spot `k` points to `to[k]`, spot 0 is the campsite), painted numbers
`d: seq<nat>`, `Marked(to, d)` (every other spot points on the map to a smaller number), and
`Steps(to, d, x)`, the number of signposts from `x` to the campsite.

| Experiment | Verifier |
|---|---|
| off R2 `decreases d[x]` | ✗ termination `R2_rank(to, d, to[x]);` |
| probe `assert d[to[x]] < d[x];` | ✓ known |
| off R2 `R2_rank(to, d, to[x]);` | ✗ postcondition `ensures Steps(to, d, x) <= d[x]` |

### Worked combination

**W1 · R2 on a fuel function:** walking exactly `Steps(to, d, x)` signposts from `x` reaches the
campsite. Same induction as R2, with `Walk` (fuel) in the conclusion. The probe is the point: with
fuel `d[x]`, a bound and not the exact count, the walk from `to[x]` has more fuel than its own
`Steps`, and nothing says more fuel is fine. That is the job of an R1-style lemma. InvReach is in
the second situation: `born[p]` is a bound on the chain length, not the length, so it needs
UpMono after the recursive call.

| Experiment | Verifier |
|---|---|
| off W1 `decreases d[x]` | ✗ termination `W1_walk(to, d, to[x]);` |
| off W1 `W1_walk(to, d, to[x]);` | ✗ postcondition `ensures Walk(to, x, Steps(to, d, x)) == 0` |
| probe `assert Walk(to, x, d[x]) == 0;` | ✗ unknown |

## Part 4 · `InvAt`

Statement: `Inv` holds at every index `i` of a trace `tr`.

**R4 · induction over an index, by a recursive call at `k - 1`** changes the **context**. To show
a fact at every index of a sequence whose neighbours are linked, prove it at `k` from the fact at
`k - 1` (the call) and the link between `k - 1` and `k`; `k == 0` is the base case. With
`{:induction false}` the call is a real step. In the exercise the link is one `Next` step, and with
a good `Inv` the verifier checks that step by itself (as in W2): no step lemma, and `Init` gives
`Inv` at index 0 with no step either. Placeholders: `t: seq<int>` with `t[0] >= 1` and every
neighbour at least as large.

| Experiment | Verifier |
|---|---|
| off R4 `R4_index(t, k - 1);` | ✗ postcondition `ensures t[k] >= 1` |

## Part 5 · `InvSafety`

Statement: `Inv` gives `Safety`. Its first three conjuncts follow from `Inv` with no step (a
strict rank gives `parent != c`). The last one is an `exists` per used slot.

**R3 · a witness for `exists`** changes the **context**. The verifier never invents a value for
the bound variable: it tries only terms already in the proof. Mentioning `Halve(x, 0)` puts that
term in, and `exists n: nat :: Halve(x, n) <= 1` follows. A lemma call works the same way: its
`ensures` mentions `Up(s.procs, p, s.born[p] + 1)`, and that term is the witness. Placeholders:
`x: nat` with `x <= 1`.

| Experiment | Verifier |
|---|---|
| off R3 `assert Halve(x, 0) == x;` | ✗ postcondition `ensures exists n: nat :: Halve(x, n) <= 1` |

### Worked combination

**W3 · R3 inside a `forall` statement:** every spot of the trail reaches the campsite with some
fuel. `Reaches(to, x)` names the `exists n: nat :: Walk(to, x, n) == 0`. A
`forall x | 0 <= x < |to| ensures Reaches(to, x) { W1_walk(to, d, x); }` statement proves it for
an arbitrary spot: W1's `ensures` supplies the witness term. (The name is there for the trigger:
in `forall x :: 0 <= x < |to| ==> exists n: nat :: Walk(to, x, n) == 0` every term with `x` also
contains `n`, so Dafny finds no trigger for `x` and warns, which fails the checker. The
exercise's `Safety` has `s.procs[p]` to trigger on.) InvSafety is the same statement over the
used slots, with InvReach in the body.

| Experiment | Verifier |
|---|---|
| off W3 `W1_walk(to, d, x);` | ✗ forall postcondition `ensures Reaches(to, x)` · ✗ forall postcondition `exists n: nat :: Walk(to, x, n) == 0` |

## Part 6 · `Safe`

Statement (the frozen goal): every state of every trace satisfies `Safety`. One `forall` statement
over the indices, whose body calls InvAt and then InvSafety at that index (W3's shape again).

## Traps

- **The PID is not a rank.** `parent < c` fails as soon as a slot is reused: a process forked
  into slot 0 has a smaller PID than its parent.
- **A missing conjunct can show as "Verification out of resource" at InvAt**, not as an error:
  Exit hands orphans to `INIT`, and if `Inv` says too little about `INIT` the rank conjunct can
  be false afterwards. Depending on how you worded `Inv`, the verifier reports the rank conjunct
  at InvAt's `if i > 0`, or gives up before it says so. To see which step and which
  conjunct fail, write a lemma per step kind, e.g.
  `lemma ExitInv(s: St, s': St, p: int, code: int) requires Inv(s) && Exit(s, s', p, code) ensures Inv(s') {}`
  (and ForkInv, ReapInv the same way). Only the lemma of the step that breaks `Inv` fails, with a
  related location at the conjunct it breaks; with a good `Inv` all three verify.
- **Reap must not leave dangling parents.** If `Inv` lets a zombie be a parent, a Reap could
  free a zombie whose children then point at a Free slot.
- **`{:induction false}` on UpMono, InvReach and InvAt.** Dafny would otherwise try an induction
  of its own; with it, Dafny assumes no induction hypothesis, and you write the recursive call
  yourself (R1, R2, R4).
- **`decreases` is needed on UpMono and InvReach.** Their recursive call goes to a parent PID, which
  can be larger: UpMono gets `decreases n` (the fuel), InvReach `decreases s.born[p]` (the rank).
- **`born[p] + 1` is a bound, not the chain's length.** After the recursive call, InvReach needs
  UpMono to raise the parent's fuel to the child's (W1's probe shows the gap). The bound is not
  tight: if you restate the milestone with fuel `born[p]`, the same proof works (UpMono then goes
  from `born[q]` to `born[p] - 1`).
- **Conjunct order matters for well-formedness.** An index into `s.born` or `s.procs` needs the
  shape facts (lengths, `INIT` in range) earlier in the same `&&` chain, or Dafny reports "index
  out of range" inside `Inv` itself.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing conjunct (usually the step that breaks it), not a bug in the
  model.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| more fuel never hurts | `lemma {:induction false} L(x, n, m) requires F(x, n) == v && n <= m ensures F(x, m) == v`; when F steps, `L(next, n - 1, m - 1);` | R1 |
| recursion to an arbitrary index | `decreases n` (fuel) or `decreases rank[x]` (a rank) | R2 |
| induction on a rank | `decreases s.born[p]`, then the call at the parent | R2, W1 |
| fuel is a bound, not the count | the recursive call, then the more-fuel lemma from the parent's fuel to yours | R1, W1 |
| prove an `exists` | mention the witness term: `assert F(t) == …;`, or a lemma whose `ensures` mentions `F(t)` | R3 |
| a fact at every index of a trace | `if i > 0 { L(tr, i - 1); }` | R4 |
| an invariant kept by every step | one conjunct per line with a role comment; a clock conjunct makes a new stamp the largest | W2 |
| an `exists` for every element | `forall x \| R(x) ensures exists n :: … { L(x); }` | W3 |
| which step breaks Inv | a lemma per step kind with an empty body: its error names the conjunct | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

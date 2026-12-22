# H138 · Trap frames and context switch restore user registers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences, slices and sequence update `s[i := v]`, `exists` and `forall`; a
protocol as a ghost state machine (`Init`, named steps, `Next`, `IsTrace`) with an inductive
invariant stronger than its safety property (M244); the context switch of M239. **New here:**
a kernel stack of frames as a sequence, and what push and pop do to its bottom element; a
table of stacks indexed by thread, updated one entry at a time; an invariant that treats the
running thread and the others differently; and two inductions over a trace: one over every
index (the invariant), one over a stretch of the run where one kind of step cannot happen.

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
row is a result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H138` checks
that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the conjunct) | on the path ending at the marked line (the lemma's `{`, an `if`), what the verifier knows does not give that conjunct | the lemma call, the assert or the invariant conjunct that supplies it |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` there | an earlier call that gives it |
| index out of range (in a predicate, or a probe) | a predicate indexes a sequence whose length it has not stated before that index | put the length conjunct (`Shape(s)`) first |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not establish its conclusion for the arbitrary index | a lemma call in the body |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Inv`

**The domain.** A trap (an interrupt, an exception or a system call) stops the running code and
enters the kernel. On x86-64 the CPU and the kernel's entry code push the interrupted registers
as a **trap frame** (`pt_regs`) on the thread's own kernel stack. A trap taken while already in
the kernel (a timer interrupt during a system call) pushes a second frame on top: the stack depth
is the nesting depth. `iret` pops the top frame back into the registers; popping the LAST frame
lands in user mode. A context switch (xv6's `swtch`, Linux's `switch_to`) happens only inside the
kernel: it saves the kernel's own registers into the outgoing thread's `ctx` (xv6's
`struct context`) and loads the incoming thread's. The user registers are never in `ctx`: in this
model they stay in the bottom frame of each thread's kernel stack until that thread pops it, as
x86-64's user `pt_regs` do. (xv6-riscv differs here: `uservec` in `trampoline.S` saves the user
registers into a per-process trapframe page, and `userret` restores them before `sret`. The
model follows x86-64 and takes only `ctx`/`swtch` from xv6.) So the kernel can run any code, take
nested traps and switch threads in any order, and a thread still gets back exactly the registers
it had at its last entry from user mode. That is Safety, and RoundTrip says it without any
bookkeeping.

Statement: write the inductive invariant. Safety is not inductive: a state where the running
thread's stack holds one frame that differs from its `userRegs` satisfies Safety (`toUser` is
false), yet the next Iret returns to User mode with that frame. No run reaches that state, but
Safety does not say so. Inv must describe **every** thread's stack, because Switch makes another
thread the running one. The SKELETON gives three of the solution's five roles (Shape, the mode,
Safety's half); the errors those three leave, read as in R4, lead to the other two.

### Stacks of frames

**R1 · push `st + [f]` and pop `st[..|st| - 1]`** change the **context**, and the verifier
knows what they do to the bottom element `st[0]` with no step: a push onto a nonempty stack keeps
it, a push onto an empty stack makes `f` the bottom, and a pop that leaves at least one element
keeps it. The one fact you supply is the length: the top `st[|st| - 1]` is the bottom `st[0]`
exactly when the stack has one element, so a pop that **empties** a stack returns its bottom
frame. In the exercise that is the Iret back to User mode. Placeholders: `st: seq<seq<int>>`
(a stack of folders), a folder `f`.

| Experiment | Verifier |
|---|---|
| off R1 `requires \|st\| == 1` | ✗ postcondition `ensures st[\|st\| - 1] == st[0]` |
| probe `assert (st + [f])[0] == st[0];` | ✓ known |
| probe `assert st[..\|st\| - 1] == [];` | ✓ known |
| probe `assert st[..\|st\| - 1][0] == st[0];` | ✓ known |
| probe `assert ([] + [f])[0] == f;` | ✓ known |
| probe `assert st[\|st\| - 1] == st[0];` | ✗ unknown |

The last three probes are in `R1_keep`, where `|st| >= 2`: the pop keeps the bottom, and the top
is not known to be the bottom.

**R2 · a one-entry update of a table of stacks, `p[d := p[d] + [f]]`,** changes the **context**:
entry `d` is the pushed stack and every other entry is unchanged, both known with no step. So a
fact about every entry ("every nonempty pile's bottom folder is `first[e]`") is kept by a push
onto a nonempty pile, by R1. In the exercise, `kstack[cur := …]` is this update, and the table
facts of Inv survive it on their own. Every index in a predicate must be in range: state the
lengths first. A predicate whose lengths come too late is reported as "index out of range" at
each index. Placeholders: `p: seq<seq<seq<int>>>` with `|p| == 3`, `first: seq<seq<int>>`, a
desk `d`.

| Experiment | Verifier |
|---|---|
| off R2 `requires p[d] != []` | ✗ postcondition `ensures forall e :: 0 <= e < 3 && p[d := p[d] + [f]][e] != [] ==> p[d := p[d] + [f]][e][0] == first[e]` |
| probe `assert p[d := p[d] + [f]][d] == p[d] + [f];` | ✓ known |
| probe `assert forall e :: 0 <= e < 3 && e != d ==> p[d := p[d] + [f]][e] == p[e];` | ✓ known |
| probe `assert p[3] == p[3];` | ✗ index `assert p[3] == p[3];` |

### The running thread and the others

**R3 · a fact about every entry except the current one** changes the **context** when the
current entry changes. After `o' == o.(at := d)`, desk `d` is the current one, and "every other
desk's pile is nonempty" is the only thing that tells the verifier that `d`'s pile is nonempty,
so `busy <==> pile[at] != []` still holds. The old current desk joins the others: `busy` said
its pile is nonempty. In the exercise this is the Switch step: it makes another thread the
running one, and it has no guard on that thread's stack. Placeholders:
the guide's `Office` (`at`, `busy`, `pile`), a desk `d != o.at`.

| Experiment | Verifier |
|---|---|
| off R3 `requires forall e :: 0 <= e < 3 && e != o.at ==> o.pile[e] != []` | ✗ postcondition `ensures o'.busy <==> o'.pile[o'.at] != []` · ✗ postcondition `ensures forall e :: 0 <= e < 3 && e != o'.at ==> o'.pile[e] != []` |
| probe `assert o.pile[d] != [];` | ✓ known |

### Worked combination

**W1 · R1 + R2:** a pop from one entry of a table of piles. A pop that leaves a folder keeps every
bottom fact, and a pop that empties pile `d` hands back `first[d]`. Both follow from the one fact
about every pile's bottom: the body is empty.

| Experiment | Verifier |
|---|---|
| off W1 `requires forall e :: 0 <= e < 3 && p[e] != [] ==> p[e][0] == first[e]` | ✗ postcondition `forall e :: 0 <= e < 3 && q[e] != [] ==> q[e][0] == first[e]` · ✗ postcondition `ensures \|p[d]\| == 1 ==> p[d][\|p[d]\| - 1] == first[d]` |
| probe `assert \|p[d]\| >= 2 ==> p[d][..\|p[d]\| - 1][0] == first[d];` | ✓ known |

## Part 2 · `InvAt`

Statement: Inv holds at every index of a trace. This is where Dafny checks your Inv: if a step
breaks it, the error is here.

**R4 · a recursive call on `k - 1`** changes the **context**: it is the induction hypothesis,
the invariant at `t[k - 1]`. The trace predicate already links `t[k - 1]` to `t[k]` by a step,
and the verifier checks that each step keeps the invariant by itself, including the steps with
a parameter (`exists r :: …`). At `k == 0` the initial predicate gives it with no step. Dafny does
not do this induction on its own. When a conjunct is missing from your Inv, the error's related
location is the conjunct a step **broke**, not the missing one: ask which step breaks it, from
which state your Inv still allows. Placeholders: the guide's library book, `BOk`.

| Experiment | Verifier |
|---|---|
| off R4 `R4_trace(t, k - 1);` | ✗ postcondition `ensures BOk(t[k])` |

## Part 3 · `UserRegsKept`

Statement: while thread `c` is not running in User mode (indices `lo` up to `k - 1`), its
`userRegs` entry does not change. Only a Trap taken in User mode by the running thread writes it.

**R5 · induction along a segment of a run** changes the **context**. A field that only one kind
of step can change keeps its value over a stretch of the run where that step cannot happen. The
requires says "at every index from `lo` up to `k - 1`, the step cannot happen". The recursive call
at `k - 1` needs the same with a shorter range, which follows with no step, and it gives the
value at `k - 1`. The last link, from `k - 1` to `k`, is checked by the verifier. Placeholders:
the library book, whose `reader` only Lend changes, and Lend needs the book on the shelf.

| Experiment | Verifier |
|---|---|
| off R5 `R5_kept(t, lo, k - 1);` | ✗ postcondition `ensures t[k].reader == t[lo].reader` |

### Worked combination

**W2 · R5 between two returns:** the book is lent at `i` and `j` is the next index at which it is
on the shelf again. It came back with a due day of at least 14. Renew only moves the due day
later, so the segment induction carries a `>=` fact, not an equality. It runs from `i + 1` up to
`j` itself, so the Return into `j` is one of its steps. The loan at `i` needs no line, because the
requires mention `t[i]` and `t[i + 1]`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_later(t, lo, k - 1);` | ✗ postcondition `ensures t[k].due >= t[lo].due` |
| off W2 `W2_later(t, i + 1, j);` | ✗ postcondition `ensures t[j].due >= 14` |

## Part 4 · `Safe`

Statement: every state of every trace satisfies Safety.

**R6 · `forall k | R(k) { L(k); }`** changes the **context**: `L`'s ensures at every `k` in `R`
becomes known. The body is a single lemma call, so the statement needs no `ensures`. With an empty
body it concludes nothing, and Dafny also warns that it found no trigger (a warning, which the
checker counts as a failure). Placeholders: the library book, `BOk` at every index.

| Experiment | Verifier |
|---|---|
| off R6 `R4_trace(t, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> BOk(t[k])` |

## Part 5 · `RoundTrip`

Statement: if the thread `c` running at index `i` traps from User mode (User at `i`, Kernel at
`i + 1`), and `j` is the next index at which `c` runs in User mode, then `tr[j].regs ==
tr[i].regs`. The statement mentions only real fields. The ghost `userRegs` is what proves it.

**R7 · `assert BNext(t[j - 1], t[j]);`** changes the **context**. The trace predicate says every
link is a step, but as a `forall`: the verifier uses it only at terms already in the proof.
Mentioning the link puts it in, and the verifier then rules out by itself every step whose guard
fails. In the exercise the link into `tr[j]` is what shows that the step was the Iret that
emptied the stack, so `toUser` holds at `j`. Placeholders: the library book, an index `j > 0`
where the book is out with a due day other than 14 (so it was renewed, not lent, and was already
out at `j - 1`).

| Experiment | Verifier |
|---|---|
| probe `assert t[j - 1].where == Out;` | ✓ known |
| off R7 `assert BNext(t[j - 1], t[j]);` | ✗ postcondition `ensures exists k :: 0 <= k < j && t[k].where == Out` |

The probe passes by itself: any line that mentions `t[j - 1]` brings the link into the proof. The
assert of the link is the line that says why.

## Traps

- **Only the running thread in Safety, every thread in Inv.** Safety talks about `cur`, but
  Switch changes `cur`. An Inv about the running thread's stack alone is broken by the first
  Switch.
- **The error is on the conjunct a step broke, not on the missing one.** With roles 1, 2 and 5
  only, the errors point at role 2 and role 5. Ask which step breaks each, and from which state
  your Inv still allows (R4). Switch has no guard on the target's stack, and Iret trusts
  whatever frame it pops.
- **Shape first.** Every other role indexes `kstack`, `userRegs` or `cur`. Without Shape in front,
  each index is "index out of range". UserRegsKept also relies on Inv giving Shape: with the
  stub's `Inv` (`true`) it fails 5 times on Shape's body.
- **`ctx` is not the user registers.** Switch loads `ctx[t]`, the kernel registers saved when `t`
  was switched out. The user registers come back only from the bottom trap frame, by the Iret
  that empties the stack.
- **The link into `tr[j]` is not in the proof by itself.** RoundTrip needs one line that mentions
  `tr[j - 1]` (R7). The link out of `tr[i]` needs none: `tr[i]` and `tr[i + 1]` are already in the
  requires.
- **No `{:induction false}` here.** Dafny does not prove InvAt or UserRegsKept by automatic
  induction: without the recursive call each fails, so the milestones need no attribute.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing role in Inv, not a bug in the model.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the bottom of a stack after a push or a pop | nothing: `(st + [f])[0]` and `st[..\|st\| - 1][0]` are known when `st` keeps an element | R1 |
| the frame a pop that empties the stack returns | `\|st\| == 1` gives `st[\|st\| - 1] == st[0]` | R1 |
| a fact about every entry of a table of stacks | `forall t :: 0 <= t < N && st[t] != [] ==> st[t][0] == …`, lengths stated first | R2 |
| the current entry changes | a conjunct about every entry `t != cur` | R3 |
| a fact at every index of a trace | `if k > 0 { L(tr, k - 1); }` | R4 |
| a field unchanged over a stretch of a run | requires `forall m :: lo <= m < k ==> …`, `if k > lo { L(tr, …, lo, k - 1); }` | R5 |
| every state of a trace | `forall i \| 0 <= i < \|tr\| { L(tr, i); }` | R6 |
| use the step between two given states | `assert Next(tr[j - 1], tr[j]);` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

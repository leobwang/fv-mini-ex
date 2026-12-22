# M240 · vCPU exits: trap-and-emulate equals native: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma whose name
starts with **Rn** there (R1 is `R1_Price` with its test `R1_Test`, R2 `R2_Update`, R3
`R3_Pattern`, R4 `R4_Union`, R5 `R5_SpendFrom`, W1 `W1_Grows`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, functions, lemmas, sets; `match` with a wildcard case
(E055); tuples and `var (a, b) := …` (E054); a lemma with `{:induction false}` and a recursive
call (E017). **New here:** `match` on an `int` whose cases name constants, an update of several
fields of a datatype at once, a function returning a tuple bound with a `var` pattern, set union
`S + {x}`, and an induction whose recursive call changes a second argument (the EPT) as well as
the sequence.

**Symbols.** A **hypervisor** runs a guest operating system on a **virtual CPU (vCPU)**. With
Intel **VMX** (the hardware virtualization extensions) the guest's instructions run directly on
the CPU, in guest mode, until one of them needs the hypervisor. Then the CPU makes a **VM exit**:
it stops the guest and hands the hypervisor the exit's reason and details. The hypervisor
**emulates** the instruction (does what the hardware would have done), and a **VM entry**
resumes the guest. This is **trap-and-emulate**. Its correctness claim: the guest cannot tell
the difference, so a virtualized run ends where a native (bare-metal) run does.

| Name | Meaning |
|---|---|
| `G(rip, rax, rbx, rcx, rdx, halted, io)` | the guest vCPU: instruction pointer, four registers, halted flag, the `(port, value)` pairs written to I/O ports so far |
| `Mov(v)`, `Cpuid`, `Out(port)`, `Hlt`, `Load(gpa)` | `mov eax, v`; `cpuid`; `out port, eax`; `hlt`; `mov eax, [gpa]` |
| `gpa` | a guest-physical address: an address in the guest's own view of memory |
| `Len(i)` | the instruction's encoded length in bytes (5, 2, 2, 1, 7) |
| `CpuidLeaf(leaf)` | the virtual CPU's CPUID table: the `(rax, rbx, rcx, rdx)` that `cpuid` returns for `leaf = rax` |
| `Mem(gpa)` | the guest's memory: the value stored at `gpa` |
| `Native(g, i)` | what `i` does on bare metal; a halted guest does nothing |
| `ept` | the set of guest-physical addresses the **extended page tables** (EPT, the second-level page tables VMX uses for guest memory) map |
| `Hw(g, ept, i)` | the CPU in guest mode: `Ran(g)` for a halted guest; otherwise `Ran(Native(g, i))` for `Mov` and a mapped `Load`, and `Exit(ExitInfo(reason, len, qual))` for every other instruction |
| `reason` | Intel's exit reason: 10 CPUID, 12 HLT, 30 I/O instruction, 48 EPT violation (the `EXIT_REASON_…` constants, as in Linux's `asm/vmx.h`) |
| `len` | `VM_EXIT_INSTRUCTION_LEN`: the length of the instruction that exited |
| `qual` | the exit qualification: the port alone, for I/O; the faulting `gpa`, for an EPT violation (both model simplifications, below) |
| `HandleExit(g, ept, x)` | your exit handler: the guest state and EPT after handling exit `x` |
| `VStep(g, ept, i)` | one instruction virtualized: `Hw`, `HandleExit` on an exit, and after an EPT violation one VM entry that runs `i` again |
| `VRun(g, ept, prog)`, `NRun(g, prog)` | the program run front to back, virtualized (the EPT carries over) and natively |
| `Emulates` | a frozen test: for each instruction that exits, `VStep` returns the pair (`Native`'s guest state, the EPT unchanged, or with `gpa` added after a faulting load) |

Three model simplifications, all in the frozen `Hw`: for I/O, `qual` is the port alone (real
hardware puts the port in bits 31:16 of the qualification, beside the access size, the direction
and the string and REP bits, for both encodings of `out`); on an EPT violation the faulting
address is put in `qual` (real hardware reports it in a separate field,
`GUEST_PHYSICAL_ADDRESS`); and `len` is always filled in (real hardware leaves it undefined on an
EPT violation). The subset is these four exit reasons;
no interrupts, no MMIO emulation, no VMCS fields beyond `reason`, `len` and `qual`. Each exit is
handled with the vCPU stopped: nothing else runs meanwhile.

**Traps vs faults.** CPUID, HLT and OUT exit *instead of* running: the hypervisor does their work
and must move `rip` past them, by `len`. An EPT violation is a *fault*: the load did not happen,
and after VM entry the CPU runs it again from the same `rip`. That rerun moves `rip`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M240` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | in `Emulates`: the case of `HandleExit` for the instruction that `ensures` names; in `Equiv`: the recursive call |
| Warning: this branch is redundant | an earlier case already fits every value that reaches this one: a wildcard placed first, or a misspelled constant (a new variable) | the wildcard last; the constant's exact name |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| decreases clause might not decrease | the recursive call is not on a shorter `prog` (`Equiv` has `decreases \|prog\|`) | call `Equiv` on `prog[1..]`, inside `if \|prog\| > 0` |
| constructor _#Make3 does not exist in datatype _tuple#4 | a `var` pattern with three names for a 4-tuple (rejected before verification) | one name per part: four for `CpuidLeaf`, two for `VStep` |

---

## Part 1 · `HandleExit`

Statement: given the guest state `g`, the EPT `ept` and an exit `x`, return the guest state and
EPT after the hypervisor handles it. `HandleExit` never sees the instruction: only the exit's
`reason`, `len` and `qual`, and the guest's registers. It has no `ensures` of its own; the
frozen `Emulates` checks it, one `ensures` per instruction that exits, and `Equiv` depends on it.
`Emulates`'s `ensures` compare whole pairs, the guest state and the EPT, so a field set wrongly
(a register, `rip`, `io`), a lost instruction, or a wrong EPT fails them.

### Choosing the case

**R1 · `match n { case K => … case _ => … }` on an int** changes the **goal list**. The value at
`n` is the first case that fits, so each named constant (a `const`, or a literal) gets its own
value, and `case _` gives every other `n`. The wildcard goes last: placed first, it fits every
`n` and the cases below are never reached. A misspelled constant is a new variable, which also
fits every `n`. In both cases Dafny warns "this branch is redundant" on the cases below it, and
warnings fail the checker. Placeholders: the till codes `BUY`, `TEA`, `TREAT` (constants 1, 2,
3), `R1_Price(code)` their prices, `R1_Test` three checks.

| Experiment | Verifier |
|---|---|
| probe `case TAE => 0` | ✗ postcondition `ensures R1_Price(BUY) == 300` |
| off R1 `case TEA => 250` | ✗ postcondition `ensures R1_Price(TEA) == 250` |

The probe is the misspelling `TAE` for `TEA`, placed first: it fits every code, so every price
is 0. The editor also shows the warning on the cases below it. Without the step, `TEA` falls to
the wildcard. In the exercise the cases name `EXIT_REASON_CPUID`, … and the wildcard returns
`(g, ept)`.

### Building the new guest state

**R2 · `c.(f1 := e1, f2 := e2)`** changes the **context**: the result has `f1 == e1` and
`f2 == e2`, every field not named keeps `c`'s value, and every right-hand side is computed from
the old `c`. So one update can set four registers and `rip` together, each from the old state.
Placeholders: `c: Card`, with fields `stamps`, `free`, `spent`.

| Experiment | Verifier |
|---|---|
| probe `assert c.(stamps := c.stamps + 1, spent := c.spent + 300).spent == c.spent + 300;` | ✓ known |
| probe `assert c.(stamps := c.stamps + 1, spent := c.spent + 300).free == c.free;` | ✓ known |
| probe `assert c.(stamps := 0, free := c.free + c.stamps).free == c.free + c.stamps;` | ✓ known |
| probe `assert c.(stamps := 0, free := c.free + c.stamps).free == c.free;` | ✗ unknown |

The last two: `free := c.free + c.stamps` reads the stamps *before* the update resets them.

**R3 · a tuple result and `var (a, b) := F(x);`** changes the **context**: `a` is `F(x).0` and
`b` is `F(x).1`, and two tuples are equal exactly when every part is. In a function body,
`var (a, b) := F(x); e` does the same inside `e`. The pattern needs one name per part: four for
`CpuidLeaf`'s result, two for a `(G, set<int>)` pair. Placeholders: `R3_Split(cents)` = (euros,
remaining cents).

| Experiment | Verifier |
|---|---|
| probe `assert euros == R3_Split(cents).0;` | ✓ known |
| probe `assert R3_Split(cents) == (euros, rest);` | ✓ known |
| probe `assert 100 * euros + rest == cents;` | ✓ known |
| probe `assert rest == cents;` | ✗ unknown |

### Mapping a page

**R4 · `S + {x}`** changes the **context**: `x` is a member, every member of `S` still is, and
nothing else is new. Membership and `<=` (subset) follow with no step. The union equals `S` only
when `x` was already in `S`. In the exercise, `ept + {x.qual}` maps the faulting address, so the
retried `Load` finds it mapped and runs. Placeholders: `cafes: set<int>`, a café number `at`.

| Experiment | Verifier |
|---|---|
| probe `assert at in cafes + {at};` | ✓ known |
| probe `assert cafes <= cafes + {at};` | ✓ known |
| probe `assert at in cafes ==> cafes + {at} == cafes;` | ✓ known |
| probe `assert cafes + {at} == cafes;` | ✗ unknown |

## Part 2 · `Equiv`

Statement: from any guest state `g` and any EPT `ept`, the virtualized run of `prog` ends in the
same guest state as the native run. The EPT may differ at the end (pages were mapped); the
guest cannot see it. `Equiv` carries `{:induction false}`: Dafny would otherwise try the
induction by itself, and you write it.

### The induction

**R5 · the recursive call, when a second argument changes** changes the **context**: it gives
the lemma's `ensures` at exactly the arguments of the call. `Spend(t, s)` recurses on
`(t + price, s[1..])`, so the hypothesis needed is at that new `t`. At the old `t` it is a fact
about a run that never happens. The lemma is stated for every `t`, so a call at the new `t` is
allowed. In the exercise the second argument is the EPT: `VRun` continues from the pair `VStep`
returns. Placeholders: `Spend(t, s)` = `t` plus the prices of `s`, added front first;
`Total(s)` = the prices of `s` summed.

| Experiment | Verifier |
|---|---|
| probe `assert Spend(t, s) == Spend(t + R1_Price(s[0]), s[1..]);` | ✓ known |
| probe `R5_SpendFrom(t, s[1..]); assert Spend(t, s) == t + Total(s);` | ✗ assertion `assert Spend(t, s) == t + Total(s);` |
| off R5 `R5_SpendFrom(t + R1_Price(s[0]), s[1..]);` | ✗ postcondition `ensures Spend(t, s) == t + Total(s)` |

The first probe is the one-step unfolding, which needs nothing. The second is the call at the
old `t`, followed by the goal: it does not follow.

### Worked combination

**W1 · R1 + R2 + R3 + R4 + R5:** the set of cafés a card was used in only grows.
`Till(c, cafes, code, at)` is the card after `code` at café `at`, paired with the café set (a
match on the codes, R1, each case one update, R2, and a union, R4). `Visits` runs a list of
`(code, café)` pairs, carrying both parts. The lemma is about the set part of the result; its
recursive call is at the pair `Till` returns, named with a `var` pattern (R3, R5). Unlike the
exercise, W1 states an inclusion about the carried set, not an equality with another run.

| Experiment | Verifier |
|---|---|
| probe `assert cafes <= cafes1;` | ✓ known |
| off W1 `W1_Grows(c1, cafes1, s[1..]);` | ✗ postcondition `ensures cafes <= Visits(c, cafes, s).1` |
| probe `assert cafes1 <= Visits(c, cafes, s).1;` | ✓ known |

The first probe needs no step: `Till` unfolds through its match. The last one, after the step,
is the hypothesis together with one unfolding of `Visits`.

## Traps

- **Do not move `rip` on an EPT violation.** The load is retried after VM entry, and the retry
  moves `rip` by 7. Moving it in the handler too skips 7 bytes: `Emulates` fails at its `Load`
  `ensures`, and so does `Equiv`.
- **Map the page.** Returning `ept` unchanged makes the retried load exit again, and `VStep`
  then drops the instruction: the same two errors.
- **OUT's port is in the exit qualification.** VMX reports the port in `qual` for both
  encodings of `out` (immediate port, or `out dx, eax`); KVM reads it as
  `exit_qualification >> 16`. A handler never reads `g.rdx` for it: `Emulates` fails at its
  `Out` `ensures`, and so does `Equiv`.
- **Wildcard last, constants spelled exactly.** A wildcard first, or a misspelled
  `EXIT_REASON_…` name (a new variable), fits every reason: "Warning: this branch is redundant"
  on the cases below it, which fails the check, plus the two postcondition errors.
- **Every emulated instruction moves `rip` by `x.len` and returns `ept` unchanged.** CPUID, HLT
  and OUT are not rerun, and touch no guest memory.
- **`Emulates` needs nothing from you.** Its `{}` is frozen; it verifies once `HandleExit` is
  right, and its failing `ensures` names the instruction whose case is wrong. Fix `HandleExit`
  first: a wrong guest state fails `Equiv` too, but only `Emulates` says which case, and only
  `Emulates` checks the EPT.
- **The induction hypothesis is at the new EPT.** `Equiv(g1, ept, prog[1..])` is about a run
  from the old EPT, which `VRun` does not take after a faulting load: one postcondition error.
  `{:induction false}` is why the empty body fails at all.
- **Do not emulate the load.** A handler that does the load itself on an EPT violation
  (`rax := Mem(x.qual)`, `rip` moved by `x.len`, the EPT unchanged) gets the guest state right:
  the retry exits again and is dropped. `Equiv` verifies, but `Emulates` fails at its `Load`
  `ensures`, which asks for `ept + {gpa}`: the page must be mapped, or every later load from it
  exits again. Emulating the access is MMIO handling, which this subset excludes.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one case per exit reason | `match x.reason case EXIT_REASON_CPUID => … case _ => (g, ept)` | R1 |
| the wildcard | last; first, it makes the cases below redundant | R1 |
| set several fields at once | `g.(rax := a, rip := g.rip + x.len)`; every right-hand side reads the old `g` | R2 |
| the parts of a tuple | `var (a, b, c, d) := CpuidLeaf(g.rax); …` or `.0`, `.1` | R3 |
| a function result that is a pair | `(g.(…), ept)` | R3 |
| map one more address | `ept + {x.qual}` | R4 |
| induction on a sequence | `if \|prog\| > 0 { …; L(…, prog[1..]); }` | R5 |
| a hypothesis at a changed argument | call the lemma at the arguments the function recursed on | R5, W1 |
| the per-instruction step of `Equiv` | nothing: `VStep` unfolds by itself | |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

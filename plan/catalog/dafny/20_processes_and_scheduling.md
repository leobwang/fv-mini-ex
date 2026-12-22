# Dafny 20 · Processes and scheduling (OS)

Catalog section for `dafny/medium|hard/20_processes_and_scheduling/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (pilot: E135, E136, E137, M236. Learner on M236: solved in 5 verifier runs: 1 real run, which passed first time, plus 4 optional checkpoint runs. No hints, about 10-15 min. Nothing was misleading, and every checkpoint tried matched its stated error count and kind. Main complaint: the medium reads like a recipe.)

- **Slot-table types. Copy them verbatim from M236 into every process-table problem (M237, M238, H136, ...):** `const INIT: int := 1`, `datatype Status = Running | Zombie(code: int)`, `datatype Slot = Free | Used(parent: int, status: Status)`, the compiled `predicate IsChild(s: Slot, p: int) { s.Used? && s.parent == p }`, and `ghost predicate NoDangling(s: seq<Slot>)`. NoDangling says every Used slot `c != INIT` has `0 <= s[c].parent < |s|`, `s[c].parent != c` and `s[s[c].parent].Used?`. It does not constrain INIT, which is a modeling artifact that each GOAL states in one sentence. Each type or predicate has a one-line `//` comment above it inside BEGIN SPEC. The table is `procs: array<Slot>` with `requires INIT < procs.Length`. Whole-table facts are stated on `procs[..]` and `old(procs[..])`. Per-slot pre-states are `old(procs[k])`. A counter is a recursive `ghost function CountX(s: seq<Slot>, p: int, n: int): nat requires 0 <= n <= |s|` over a prefix, shaped like `CountChildren`, plus `returns (x: nat)`. The zombie-children set is E137's `ZombieChildren(s, p)` comprehension.
- **Single-process state machines.** These use E135's form: enumerated `PState = New | Ready | Running | Blocked | Zombie`, `Event = Admit | Dispatch | Preempt | Block | Wake | Exit`, `const Table: set<(PState, Event, PState)>`, and the "legal or ignored" ensures `(s, e, Step(s, e)) in Table || (Step(s, e) == s && forall t :: (s, e, t) !in Table)`. PState and Status both have constructors named `Running` and `Zombie`. Never put both in one file; that was not tested, so avoid it.
- **One kernel operation = one method.** A single-call medium (exit, waitpid, alloc_pid, context switch) is a `method` on the array with `modifies`. Its GOAL says "<Op> is one atomic step under the kernel lock: nothing else runs meanwhile." Multi-step protocol mediums use the frozen St/Init/Next/Safety/IsTrace/Safe shape from the Modeling rules. The pilot did not exercise that shape, so the first protocol writer measures it.
- **No crash, loss or leakage model.** Each GOAL names its real-interface subset and its exclusions in one sentence: "Linux's exit ... (forget_original_parent, then the zombie state)", "No subreapers, no ptrace, no SIGCHLD", "xv6-riscv push_off/pop_off".
- **File layout.** Top level, no module. Header `// ID | Title | time | tags`, then GOAL, then the GUIDE three-liner (`Entries R1–Rn[, W1]: ...`). Types go in their own BEGIN/END SPEC region. Then comes `/* SKELETON · <Name> ... */`, then the target's own SPEC region; E135, which has no separate type region, puts the SKELETON first. Give one SKELETON per learner-written function (E136 has two). A frozen test lemma such as E136's `Nesting` gets its own SPEC region with body `{}`.
- **Stubs and solutions.** A function stub is a wrong value plus `// TODO` (`s`, `i`, `{}`). A method stub is an empty body `{}`. The solution puts a `// WHY:` comment on each non-obvious line. HINTS H1-H3 come last, and H3 gives the key lines nearly verbatim.
- **SKELETON phrasing.** Numbered steps with entry IDs right-aligned. Say "no step" explicitly wherever automation closes a goal. A `Checkpoints.` paragraph quotes each exact message, where it lands and the error count, and ends with "Try a checkpoint on a copy: tools/check-file <copy>." Re-run every checkpoint.
- **Guides.** Each guide is `module <ID>Guide` with a "guide's own objects" block, Part R (one entry per construct, `// ◀ Rk` steps, `// ?` probes) and Part W. Guides never use Slot/Status/INIT/procs/IsChild/NoDangling/PState/Table/Irq. Placeholders so far:
  - E135: the door (`Door = Shut|Ajar|Locked`, `Act`, `Moves`).
  - E136: the buffer `Buf(n, full)` with `Tidy`.
  - E137: exam papers (`Paper = Blank|Marked(student, grade)`, `Grade = Pass|Fail(points)`).
  - M236: wiki pages (`Page = Gone|Live(up, views, retired)`, `HOME = 0`, `LinksTo`, `Linked`, `NoSelfLink`, `CountRetired`).
  Later in-place table guides may reuse the wiki pages. Otherwise pick a fresh everyday object of the same shape.
- **Measured automation (no step needed):**
  - Membership in a set-of-tuples table, including `forall t :: (s,e,t) !in Table`.
  - Unfolding a non-opaque ghost invariant (`Ok`) on both sides of `Ok(i) ==> Ok(F(i))`.
  - A comprehension's membership ensures.
  - `P(procs[..])` in a requires gives cell facts at `procs[p]`. As an ensures, it closes from the loop invariants.
  - The one-step unfolding `CountX(s, p, i+1) = CountX(s, p, i) + cell i`, with no lemma.
- **Measured traps (use them as checkpoints):**
  - A wildcard case placed first gives "this branch is redundant", a warning, so it fails.
  - A missing wildcard gives "missing case in match expression".
  - Reading a destructor before its discriminator gives "destructor 'parent' can only be applied ...".
  - A comprehension with no range gives "must be finite ...".
  - Testing the old depth instead of the new one gives a postcondition error.
  - A write placed before the loop gives "could not be proved on entry" on the "untouched" invariant.
  - `old(...)` in code, or an `if` that tests `old(procs[i])`, is rejected as a ghost context.
  - Counting in `procs[..]` instead of `old(procs[..])` gives "not maintained" plus the result postcondition error.
  - Calling a ghost counter in code is rejected. `|set ...|` is not connected to the counter.
  - An aggregate `forall` statement cannot count.
- **Learner feedback to carry forward:**
  - M236's step 3 gives all three invariants as near-syntactic templates, and its W1 is the same loop. Later mediums must follow the Modeling rule: give Inv in words, keep the lesson conjunct for H3 only, and make the W analog differ in shape (an early exit or state carried across slots) rather than mirror the exercise loop.
  - When a counter is unfolded over `old(procs[..])`, add one sentence explaining why the body's test on `procs[i]` matches: the "untouched" invariant gives `procs[i] == old(procs[i])`, and `old(procs[..])[i]` is `old(procs[i])`, so no assert is needed.
- **Card deviations to record.**
  - M236 adds the compiled `IsChild`, `CountChildren` and `returns (adopted: nat)`.
  - Its catalog row says 10-15 min but the file says 12-18. Set the row to 12-18.
  - The card's trap "rereading old(procs[p]) after writing" became "the zombie write after the loop", because `old` in code is rejected outright.
  - "The loop must not reparent p" needs no `k != p`. NoDangling's self-parent exclusion covers it.


**Scope:** How an OS kernel manages processes and CPUs, as Dafny state machines and verified methods with safety properties only. It covers the process table and its lifecycle (exit, wait, reap, PID allocation, the parent tree), schedulers (round-robin, CFS, per-CPU run queues and work stealing), sleep and wakeup, synchronous IPC, pipes, seL4-style capabilities, context switches and trap frames, and VM exits. The boundaries with neighbouring topics: "eventually" properties (starvation freedom, liveness of wakeups), EDF and rate-monotonic analysis belong to Lean 20/25. File-descriptor tables and path resolution belong to Dafny 21 and Verus 21. Generic class and dynamic-frames technique belongs to Dafny 04. Distributed message-passing protocols belong to Dafny 11.

**Libraries and features:** Dafny 4.11.0, core language only, with no standard libraries. The topic uses: datatypes with update syntax; tuple patterns in `match (s, e)`; map/set/multiset/seq with their comprehensions and the seq prefix operator `<=`; ghost predicates and functions; ghost datatype constructor parameters; lemmas with {:induction false}; array and array2 with modifies/old; a bodyless method that has only a modifies clause (an opaque callee); `:|`; and `exists n: nat` over fuel-indexed recursive functions.

**Modeling rules** (every problem in this topic states these):

- Safety only. Every theorem is an invariant or a 'never' property over reachable states. Bounded waiting is a counting safety property ('after exactly k head steps the task is at the head', 'a ready task has waited at most (N-1)*Q ticks'), never 'eventually'.
- Single big lock first. In every medium protocol problem each named step is one atomic transition under a global kernel lock. Fine-grained interleavings appear only in the futex and Chase-Lev hard problems, under sequential consistency, with one shared-memory access per step. The one exception is frozen and justified in the GOAL: Chase-Lev push is one step, because the thief never reads buf[i] for i >= bottom. There are no weak memory models.
- No crash model in this topic. Kernel state is never lost, processes leave only by the Exit step, and in-kernel channels (IPC endpoint, pipe buffer) neither lose nor reorder data. Any loss would be a modelled step.
- State-machine shape, frozen in every protocol problem: `datatype St`, `ghost predicate Init(s)`, `ghost predicate Next(s, s')` as a disjunction of named steps (each its own ghost predicate), a `ghost predicate Safety(s)`, `ghost predicate IsTrace(tr: seq<St>) { |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i+1]) }`, and `lemma Safe(tr) requires IsTrace(tr) ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])`. The learner writes Inv, the step lemmas and the trace induction. In mediums the SKELETON gives Inv in words, except the one conjunct that is the lesson of the problem, which is left to HINTS H3. In hard problems the learner finds Inv.
- Fixed small instances: process slot tables `array<Slot>` with INIT = 1 (it never exits and is never reaped); 3 CPUs as `qs: seq<seq<int>>` with |qs| == 3; 3 threads; 8 registers (rax, rbx, rcx, rdx, rsi, rdi, rsp, rip as indices 0..7); pipe capacity 4; round-robin quantum Q = 3. General N is a hard problem or a milestone.
- Time is an integer tick counter. vruntimes, quanta and waited times are ints or nats. No reals or floats.
- Named frozen subsets of real interfaces. Linux process lifecycle: exit makes the process Zombie(code) and reparents its children to INIT; waitpid(-1, WNOHANG) returns Reaped(pid, code), WouldBlock or NoChild (ECHILD); reap frees the slot; alloc_pid scans cyclically and never hands out PIDs below RESERVED after a wrap. pipe(7): always O_NONBLOCK, results Bytes(n) / Eof / EAGAIN / EPIPE (SIGPIPE ignored), with no reopen. VMX: exit reasons CPUID (10), HLT (12), I/O instruction (30) and EPT violation (48), each with VM_EXIT_INSTRUCTION_LEN and an exit qualification (the port for I/O, the gpa for EPT). seL4: rights {R, W, G}, Mint with a rights mask, Delete of leaves, Revoke; no badges and no untyped memory. Futex: Drepper's 'Futexes Are Tricky' mutex take 3 (the xchg version) with an atomic futex_wait check-and-sleep.
- Spec predicates and functions with unbounded quantifiers must be `ghost predicate`/`ghost function` (otherwise a resolution error). Frozen index arithmetic avoids `%`: wraparound positions are written as an if-then-else case split (the `%` version ran out of resource).
- Spec datatypes may carry ghost bookkeeping that the real kernel also keeps or that only the proof needs. It is frozen and named in the GOAL: born (task start_time) in the process tree, depth in capability derivation tree nodes, written/delivered histories in pipes, userRegs at kernel entry, waited ticks in round-robin, and pushed/taken in Chase-Lev.
- An opaque callee (a thread that runs arbitrarily) is a frozen bodyless method with only a `modifies` clause. That is accepted with no warning. A bodyless method with an ensures clause warns, so it fails under warnings-as-errors.
- Warnings are errors (unusual-indentation warnings included). Parenthesize multi-line `==>` right-hand sides in frozen contracts.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E135 | Process state transitions | easy | 2-3 min |  |
| E136 | Interrupt-disable nesting counter | easy | 1-3 min |  |
| E137 | Zombie children of a process | easy | 1-2 min |  |
| M236 | Exit reparents orphans to init | medium | 10-15 min |  |
| M237 | waitpid(-1, WNOHANG) on a slot table | medium | 10-15 min |  |
| M238 | Cyclic PID allocation | medium | 12-18 min |  |
| M239 | Context switch saves and restores registers | medium | 10-15 min |  |
| M240 | vCPU exits: trap-and-emulate equals native | medium | 10-15 min |  |
| M241 | Round-robin bounded waiting | medium | 15-20 min |  |
| M242 | CFS tick and monotone min_vruntime | medium | 15-20 min |  |
| M243 | Per-CPU run queues: each task in exactly one queue | medium | 10-15 min |  |
| M244 | Wait queue never loses a wakeup | medium | 15-20 min |  |
| M245 | Synchronous IPC endpoint (rendezvous) | medium | 15-20 min |  |
| M246 | Pipe: in order, EOF, EPIPE | medium | 10-15 min |  |
| M247 | Capability derivation never amplifies authority | medium | 15-20 min |  |
| M292 | Seqlock readers never accept a torn snapshot | medium | 12-18 min |  |
| H136 | Process tree: every process reaches init | hard | 45-90 min |  |
| H137 | Round-robin with time quanta: wait bound in ticks | hard | 60-90 min |  |
| H138 | Trap frames and context switch restore user registers | hard | 45-90 min |  |
| H139 | Capability revocation removes exactly the descendants | hard | 60-120 min |  |
| H140 | IPC Call/ReplyRecv with one-shot reply capabilities | hard | 45-90 min |  |
| H141 | Futex mutex: mutual exclusion and no lost wakeup | hard | 60-120 min |  |
| H142 | Chase-Lev work-stealing deque under SC | hard | 90-120 min |  |

#### E135 · Process state transitions

`process_state_transitions` · easy · 2-3 min

- **Spec:** Frozen `datatype PState = New | Ready | Running | Blocked | Zombie`, `datatype Event = Admit | Dispatch | Preempt | Block | Wake | Exit`, and `const Table: set<(PState, Event, PState)>` with the six legal moves (New-Admit->Ready, Ready-Dispatch->Running, Running-Preempt->Ready, Running-Block->Blocked, Blocked-Wake->Ready, Running-Exit->Zombie). The learner writes the body of `function Step(s: PState, e: Event): PState`, with the frozen `ensures (s, e, Step(s, e)) in Table || (Step(s, e) == s && forall t :: (s, e, t) !in Table)`, so illegal events are ignored.
- **Constructs:** match on a tuple `match (s, e)` with a wildcard case; set-of-tuples membership
- **Notes:** Probed (r1): the tuple-match body verifies, and the stub `s` fails. The table is deterministic, so the ensures pins Step completely. Trap: a wildcard case placed first.

#### E136 · Interrupt-disable nesting counter

`irq_disable_nesting` · easy · 1-3 min

- **Spec:** Frozen `datatype Irq = Irq(depth: nat, enabled: bool)` and `ghost predicate Ok(i) { i.enabled <==> i.depth == 0 }`, modelling nested local_irq_disable/local_irq_enable. The learner writes `function Disable(i: Irq): Irq` and `function Enable(i: Irq): Irq requires i.depth > 0`. The frozen ensures: depth goes up or down by exactly one, and `Ok(i) ==> Ok(result)`. A frozen test lemma checks that disable, disable, enable leaves interrupts disabled, and that one more enable re-enables them.
- **Constructs:** datatype update with two fields `i.(depth := i.depth + 1, enabled := false)` in a function body
- **Notes:** Trap: an Enable that always sets `enabled := true`; the test lemma catches it. A warm-up for the nesting depth in the trap-frames hard problem.

#### E137 · Zombie children of a process

`zombie_children_set` · easy · 1-2 min

- **Spec:** Frozen `datatype Status = Running | Zombie(code: int)` and `datatype Slot = Free | Used(parent: int, status: Status)`. These are the slot-table types the waitpid and exit mediums reuse. The learner writes the body of `ghost function ZombieChildren(s: seq<Slot>, p: int): set<int>`, with the frozen ensures `forall c :: c in ZombieChildren(s, p) <==> (0 <= c < |s| && s[c].Used? && s[c].parent == p && s[c].status.Zombie?)`. These are exactly the children that wait() may reap.
- **Constructs:** set comprehension over indices with discriminators `.Used?` and `.Zombie?`
- **Notes:** The stub `{}` fails. The comprehension needs `s[c].Used? &&` before `s[c].parent`, or the destructor is not well-formed. That is the one trap.

#### M236 · Exit reparents orphans to init

`exit_reparents_orphans` · medium · 10-15 min

- **Spec:** Slot table `procs: array<Slot>` with INIT = 1 and `procs.Length > INIT`. Frozen `ghost predicate NoDangling(s: seq<Slot>)`: every Used slot other than INIT has an in-range Used parent different from itself. The learner writes `method Exit(procs, p, code)` with modifies procs. It requires that p != INIT, that p is in range with slot p Used Running, that slot INIT is Used Running, and NoDangling(procs[..]). It ensures that slot p becomes `Used(old parent, Zombie(code))`; that every other slot whose old parent was p is now Used with parent INIT and its old status; that all other slots are unchanged; that no Used slot has parent p; and NoDangling(procs[..]).
- **Constructs:** for loop over an array with modifies, old(procs[i]) in a frame invariant, datatype update stored into an array, preserving a quantified predicate
- **Notes:** Fixed in review: NoDangling now excludes self-parents. Without that, a slot p with parent p made 'p becomes Used(old parent, Zombie)' and 'no Used slot has parent p' contradictory. INIT's own parent field may be p; then it becomes INIT, which is consistent. Traps: rereading old(procs[p]) after writing slot p; the loop must not reparent p itself. Models forget_original_parent.

#### M237 · waitpid(-1, WNOHANG) on a slot table

`waitpid_wnohang` · medium · 10-15 min

- **Spec:** The same slot table, plus `datatype WaitResult = Reaped(pid: int, code: int) | WouldBlock | NoChild`. The learner writes `method WaitAny(procs, p) returns (r)` with modifies procs; it requires p in range with slot p Used Running. Reaped(c, code) means old slot c was `Used(p, Zombie(code))`, c is the minimum of ZombieChildren(old(procs[..]), p), slot c is now Free, and every other slot is unchanged. WouldBlock means some Used slot has parent p, ZombieChildren is empty, and the table is unchanged. NoChild (ECHILD) means no Used slot has parent p, and the table is unchanged.
- **Constructs:** search loop with two running facts (has-a-child flag, no zombie child below i), a three-outcome postcondition on a result datatype, early return, frame via old(procs[..])
- **Notes:** NoChild needs that no child exists, and WouldBlock needs a child to exist, so neither constant answer passes. 'Lowest index' pins the choice. Trap: returning WouldBlock at the first live child, before a later zombie has been seen. The requirement that p be Running rules out c == p. Reuses ZombieChildren from the easy problem.

#### M238 · Cyclic PID allocation

`cyclic_pid_allocation` · medium · 12-18 min

- **Spec:** `used: array<bool>` is the PID bitmap (pid_max = used.Length), with `const RESERVED := 2` (as Linux's RESERVED_PIDS) and `RESERVED <= last < used.Length`. Frozen `ghost function ScanPos(last, p, n) = if p > last then p - last - 1 else p - RESERVED + n - last - 1`, which gives the scan order last+1 .. n-1, then RESERVED .. last. `method AllocPid(used, last) returns (pid)` with modifies used. If pid == -1, every PID in [RESERVED, n) is used and the bitmap is unchanged. Otherwise pid is in [RESERVED, n), old(used[pid]) was false, used[pid] is now true, nothing else changed, and every p in [RESERVED, n) with ScanPos(p) < ScanPos(pid) was used.
- **Constructs:** wraparound loop driven by a scan counter k, a 'first free in scan order' invariant over a frozen position function, modifies + old frame, -1 sentinel
- **Notes:** Re-probed with RESERVED (r3): the loop `p := if last+1+k < n then last+1+k else last+1+k-n+RESERVED` with `assert ScanPos(last, p, n) == k` verifies at 5M. The `%` form ran out of resource. Trap: off by one at the wrap (scanning last twice, or starting the wrap at 0). Models alloc_pid / idr_alloc_cyclic.

#### M239 · Context switch saves and restores registers

`context_switch_register_save` · medium · 10-15 min

- **Spec:** `regs: array<int>` of length 8 (rax, rbx, rcx, rdx, rsi, rdi, rsp, rip) and `saved: array2<int>`, with one row per thread and `saved.Length1 == 8`. The learner writes `method Switch(regs, saved, from, to)`, with from != to, both in range, and modifies regs, saved. It ensures that row `from` equals old(regs[..]), that regs[..] equals the old row `to`, and that every other row is unchanged. The learner also writes `method RoundTrip(regs, saved, a, b)`. It calls Switch(a, b), then a frozen bodyless `method RunThread(regs: array<int>) modifies regs` (B runs arbitrarily), then Switch(b, a). It ensures regs[..] == old(regs[..]), and that every row other than a and b is unchanged.
- **Constructs:** array2 row reads and writes, two loops (save, then load) with frame invariants on the other rows, modifies of two objects, reasoning across a call that has only a modifies clause
- **Notes:** Fixed in review: the draft's 'row b == the registers B ended with' refers to an intermediate state, which no postcondition can name. It was dropped. The bodyless RunThread with only modifies is accepted under warnings-as-errors (r2). Trap: loading before saving loses the outgoing registers. RoundTrip teaches that RunThread's frame keeps row a intact. regs (array) and saved (array2) cannot alias. Overlaps M33 only in using array2.

#### M240 · vCPU exits: trap-and-emulate equals native

`vcpu_exit_trap_and_emulate` · medium · 10-15 min

- **Spec:** VMX subset. Frozen guest state `G(rip, rax, rbx, rcx, rdx, halted: bool, io: seq<(int, int)>)` and `Instr = Mov(v) | Cpuid | Out(port) | Hlt | Load(gpa)`, with a frozen Len per instruction, a frozen CpuidLeaf table, guest memory Mem(gpa), and `Native(g, i)`; a halted guest does nothing. The frozen hardware `Hw(g, ept: set<int>, i)` returns `Ran(Native(g, i))` for Mov and for a mapped Load. Otherwise it returns `Exit(reason, len, qual)`: CPUID 10, HLT 12, I/O 30 with qual = port, EPT violation 48 with qual = gpa. The learner writes `function HandleExit(g, ept, x): (G, set<int>)`. It emulates CPUID/OUT/HLT and advances rip by x.len; on an EPT violation it maps qual and leaves rip unchanged. The frozen VStep runs Hw, applies HandleExit on an exit, and retries Hw once after reason 48. Frozen VRun and NRun fold over prog. The learner proves `lemma {:induction false} Equiv(g, ept, prog) ensures VRun(g, ept, prog) == NRun(g, prog)`.
- **Constructs:** match/if on exit reasons with the exit-qualification field, datatype update in a code hole, {:induction false} induction over an instruction sequence that generalizes the EPT state
- **Notes:** Reshaped in review: the 'fuel 2*|prog|' was replaced by one frozen retry inside VStep, and the port moved into the exit qualification. Probed (r6): with a correct HandleExit, Equiv needs one recursive call and the per-instruction case is automatic, so the work is HandleExit. Traps: advancing rip on reason 48 (the retried load advances it again); not mapping the page (the retry exits again and the load is lost); taking the port from the wrong place. Retimed from 15-20 to 10-15.

#### M241 · Round-robin bounded waiting

`round_robin_bounded_wait` · medium · 15-20 min

- **Spec:** Run queue `q: seq<int>`. Frozen `datatype Op = Dispatch | Block | Arrive(t: int)`: Dispatch rotates the head to the tail, Block removes the head, Arrive appends at the tail, and Dispatch and Block do nothing on an empty queue. The frozen function `Run(q, ops)` folds `Apply1`, and `HeadSteps(ops)` counts Dispatch and Block. The theorem: `lemma {:induction false} BoundedWait(q, ops, i)` requires i < |q| and HeadSteps(ops) == i, and ensures |Run(q, ops)| > 0 && Run(q, ops)[0] == q[i]. The task at position i gets the CPU after exactly i head steps, however many arrivals interleave.
- **Constructs:** {:induction false} induction on a seq of operations with a second helper lemma (zero head steps keep the head), seq slicing q[1..] + [q[0]], match on an op datatype
- **Notes:** The empty body fails (p6), and a two-lemma solution verified at 5M (p6b, without Block; Block is the same shape as the i-1 case). The SKELETON names the helper, and H3 gives its statement. A counting safety version of bounded waiting; the time-based bound is the round-robin hard problem, and the liveness form goes to Lean 20.

#### M242 · CFS tick and monotone min_vruntime

`cfs_tick_min_vruntime` · medium · 15-20 min

- **Spec:** Runnable vruntimes `vr: array<int>` (Length > 0) and `const SLICE := 4`. Frozen are a recursive `ghost function MinSeq(s: seq<int>): int` and `ghost predicate InWindow(s, m) { forall i :: 0 <= i < |s| ==> m <= s[i] <= m + SLICE }`. `method Tick(vr, minv, d) returns (k, minv')` has modifies vr and requires 0 <= d <= SLICE && InWindow(vr[..], minv). It ensures that k is the lowest index of a minimal old vruntime (the task pick_next_entity would choose); that vr[..] == old(vr[..])[k := old(vr[k]) + d] (update_curr with weight NICE_0); that minv' == max(minv, MinSeq(vr[..])), so min_vruntime never decreases; and InWindow(vr[..], minv').
- **Constructs:** argmin loop with a tie-breaking invariant, a second loop computing the minimum tied to a recursive spec through slice extensionality (s[..i+1][..i] == s[..i]), max, quantified window invariant
- **Notes:** Fixed in review: the draft's Place lemma stub was dropped, because max(v, minv) stays in the window with an empty body, which breaks the 'stub must fail' rule. The window fact is true: new vr[k] = oldmin + d <= MinSeq(new) + SLICE. The tier check (p5) found that the window lemma alone is automatic, so the work is the two loops and the MinSeq link. Weights other than NICE_0, sleeper credit and EEVDF lag are out of scope.

#### M243 · Per-CPU run queues: each task in exactly one queue

`per_cpu_runqueues_exactly_once` · medium · 10-15 min

- **Spec:** Three CPUs under one big run-queue lock: `datatype RQ = RQ(qs: seq<seq<int>>, tasks: set<int>)` with |qs| == 3. The frozen steps: Spawn(c, t) with t !in tasks appends t to qs[c] and adds it to tasks; Rotate(c) moves the head to the tail; Exit(c) pops the head and removes it from tasks; Steal(th, v) with th != v and |qs[v]| >= 2 moves the victim's tail to the thief's tail. Frozen are `ghost function All(qs) = multiset(qs[0]) + multiset(qs[1]) + multiset(qs[2])` and Safety ExactlyOnce: |qs| == 3 && forall t :: All(qs)[t] == (if t in tasks then 1 else 0). The learner proves the frozen trace theorem Safe.
- **Constructs:** multiset(seq) sums, seq split hints before a multiset equation, the topic's trace-induction pattern (first appearance), case analysis over parameterized steps
- **Notes:** Reshaped in review: q0/q1/q2 fields became qs: seq<seq<int>>, so Steal(th, v) is one generic case instead of 6. Probed (r7): the empty Steal and Exit lemmas fail; one split assert plus one All equation each verifies at 5M. This is the topic's first trace theorem, with an inductive Safety, so the cheatsheet teaches the Prefix induction. Lock-free stealing is the Chase-Lev hard problem.

#### M244 · Wait queue never loses a wakeup

`lost_wakeup_wait_queue` · medium · 15-20 min

- **Spec:** One sleeper and one waker; each step is atomic under the wait-queue lock. Sleeper pcs: S0 prepare_to_wait (enqueue self); S1 check cond (if true, dequeue and finish; else asleep := true); S2 sleeping until woken, then dequeue and finish. Waker pcs: W0 cond := true; W1 wake_up (clears asleep if the sleeper is enqueued); WDone. Safety: `NoLostWakeup(s) = !(s.w == WDone && s.asleep)`. The learner proves Safe(tr) for this protocol, where Safety is not inductive. They also prove `lemma BugTrace() ensures exists tr :: IsTraceBad(tr) && !NoLostWakeup(tr[|tr|-1])` for the frozen buggy order NextBad (check cond, then enqueue and sleep).
- **Constructs:** inductive invariant stronger than safety (pc-dependent conjuncts), trace induction, existential witness by a concrete seq of states
- **Notes:** The solution path was verified (p2b): Inv has 5 conjuncts, and the bug trace has 5 states. This is the topic's first 'Inv stronger than Safety' problem. The SKELETON gives the conjuncts in words except 'enqueued while S1/S2 or asleep', which H3 gives. Models Linux prepare_to_wait/schedule/finish_wait. The liveness version is Lean 25.

#### M245 · Synchronous IPC endpoint (rendezvous)

`synchronous_ipc_endpoint` · medium · 15-20 min

- **Spec:** Threads 0..2 with `datatype TS = Running(inbox: int) | BlockedSend(msg: int) | BlockedRecv`, and one endpoint `datatype Ep = Idle | SendQ(q: seq<nat>) | RecvQ(q: seq<nat>)` in the seL4/L4 style, where a queue is never empty. Send(t, m) by a Running t: if the endpoint is RecvQ, its head r becomes Running(m) and is dequeued (the endpoint becomes Idle when the queue empties); otherwise t becomes BlockedSend(m) and is appended to SendQ. Recv(t) is symmetric: the head sender s of a SendQ gives t Running(msg of s), and s becomes Running(0). Safety: a thread is BlockedSend iff it is in a SendQ, it is BlockedRecv iff it is in a RecvQ, and every queued id is in 0..2. The learner proves Safe(tr).
- **Constructs:** seq-as-queue membership after q[1..] and q + [t], a distinctness invariant, datatype with seq payloads, trace induction
- **Notes:** Without 'no duplicates in the queue' Safety is not inductive: a dequeued thread could still appear later in the queue while it is Running. H3 gives that conjunct. Call/ReplyRecv with reply capabilities is the hard IPC problem.

#### M246 · Pipe: in order, EOF, EPIPE

`pipe_in_order_eof_epipe` · medium · 10-15 min

- **Spec:** pipe(7) subset, always O_NONBLOCK, CAP = 4. `datatype Pipe = Pipe(buf: seq<int>, readers: nat, writers: nat, ghost written: seq<int>, ghost delivered: seq<int>, last: Res)` with `Res = None | Bytes(n: nat) | Eof | EAGAIN | EPIPE`. Init: buf empty, 1 reader, 1 writer, empty histories. Write(data) requires writers > 0. It returns EPIPE if readers == 0; otherwise it appends the first min(|data|, CAP - |buf|) bytes to buf and to written, or returns EAGAIN if that number is 0. Read(k) requires readers > 0 and delivers buf[..min(k, |buf|)] (appended to delivered). On an empty buf it returns Eof if writers == 0, otherwise EAGAIN. CloseRead and CloseWrite decrement a positive count and keep last. Safety: delivered <= written (seq prefix), |buf| <= CAP, last == Eof ==> delivered == written, and last == EPIPE ==> readers == 0. The learner proves Safe(tr).
- **Constructs:** ghost history fields, seq prefix `<=`, slicing buf[..m] / buf[m..], min, a non-inductive Safety strengthened by `delivered + buf == written`
- **Notes:** Probed (r5): with Inv = `delivered + buf == written && |buf| <= CAP && (last == Eof ==> buf == []) && (last == EPIPE ==> readers == 0)`, every step lemma proves with an empty body, while Safety alone is not inductive. So the whole lesson is that conjunct. It goes in H3, not in the SKELETON, and the time drops to 10-15. Fixed in review: the guards writers > 0 / readers > 0 and the frozen Close semantics, without which Eof could be followed by writes.

#### M247 · Capability derivation never amplifies authority

`capability_mint_no_amplification` · medium · 15-20 min

- **Spec:** seL4-style capability derivation tree (CDT) subset: `datatype Right = R | W | G`, `datatype Cap = Cap(obj: int, rights: set<Right>, parent: int)` (parent -1 marks an original cap; cap ids are >= 0), `type CSpace = map<int, Cap>`, and the frozen fuel ancestor `Up(cs, c, n) = if n == 0 || c !in cs || cs[c].parent == -1 then c else Up(cs, cs[c].parent, n - 1)`. Steps: CreateOriginal(dst, obj) with a fresh dst; Mint(src, dst, mask) with src in cs and dst >= 0 fresh adds `Cap(cs[src].obj, cs[src].rights * mask, src)`; Delete(c) only when no cap has parent c. Safety NoAmplify: for every c in cs and every n with Up(cs, c, n) in cs, c's rights are a subset of that ancestor's and their obj is equal. The learner proves Safe(tr).
- **Constructs:** fuel-indexed recursive function, induction on fuel for a local-to-global lemma, set subset `<=` and intersection, map freshness, trace induction
- **Notes:** Probed (r4): Inv = Local (each parent present, rights within the parent's, same obj) is preserved by Mint and leaf Delete with empty bodies, and Local ==> NoAmplify needs one 3-line fuel induction plus a forall statement. The key insight is not to carry NoAmplify itself as the invariant, which would need Up-stability lemmas. Freeze `dst >= 0` (dst == -1 breaks it). Revoke is the CDT hard problem.

#### M292 · Seqlock readers never accept a torn snapshot

`seqlock_reader_model` · medium · 12-18 min

- **Spec:** One writer and one reader share a sequence counter and K = 2 data words (Linux seqlock subset). The reader takes no lock, so each step is one shared-memory access, interleaved in any order under sequential consistency; the GOAL says that this is the exception to the topic's one-big-lock rule, and why. Frozen: `const K: int := 2`, `datatype WPc = WIdle | WBusy`, `datatype RPc = RIdle | RBusy | RDone`, `datatype St = St(seqno: nat, words: seq<int>, w: WPc, wi: nat, pend: seq<int>, r: RPc, s1: nat, got: seq<int>, ghost hist: seq<seq<int>>)`. hist is the ghost list of published versions. Init: seqno 0, |words| == K, both threads idle, `hist == [words]`. Writer steps: WBegin (idle: seqno + 1, now odd; wi := 0; pend := any K new words), WWord (words[wi] := pend[wi], wi + 1), WEnd (wi == K: seqno + 1, now even; idle; append pend to hist). Reader steps: RBegin (when not RBusy: s1 := seqno, got := []), RWord (append `words[|got|]` to got while |got| < K), RCheck (|got| == K: read seqno again; RDone iff `seqno == s1 && s1 % 2 == 0`, else RIdle, a retry). Next is the disjunction of the six named step predicates. `Safety(s) = (s.r == RDone ==> s.got in s.hist)`: every accepted read equals a published version. IsTrace has the topic's frozen shape. NextBad and IsTraceBad replace RCheck by RCheckBad, which accepts on `seqno == s1` alone. `Torn(s) = s.r == RDone && s.got !in s.hist && s.got != s.pend` (neither a published version nor the one being written). `Inv` is frozen (BUILD_SPEC §3.7), one commented conjunct per line: |words| == K; |hist| > 0; idle writer ==> seqno even and words == the last entry of hist; busy writer ==> seqno odd, wi <= K, |pend| == K, `words[..wi] == pend[..wi]`; busy reader ==> s1 <= seqno and |got| <= K; busy reader with s1 == seqno and s1 even ==> `got == words[..|got|]`; Safety. `InitInv` (Init ==> Inv) and `InvSafe` (Inv ==> Safety) are given already proved inside the spec. Holes: `lemma InvNext(s, s') requires Inv(s) && Next(s, s') ensures Inv(s')`; `lemma Safe(tr) requires IsTrace(tr) ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])`; `lemma TornRead() ensures exists tr: seq<St> :: IsTraceBad(tr) && Torn(tr[|tr| - 1])`.
- **Constructs:** optimistic read validated by a version counter, inductive invariant with parity and a stale snapshot (s1 <= seqno), ghost history with seq membership, whole-slice extensionality, trace induction, existential witness by an explicit run [R58]
- **Notes:** Shared row R58. InvNext's one non-automatic step is acceptance: the learner explains why equal, even counters make got a published version (even means the writer is idle, so words is the last entry of hist, and got is all of words). Inv is frozen as BUILD_SPEC §3.7 asks of a medium, unlike M244, M245 and M246, where the learner writes it; the lesson conjuncts are therefore readable in the spec, and the SKELETON asks what each one is for. Probed (sq2_min.dfy, 17 verified at 5M; stable under `measure-complexity --mutations 8`): `if RCheck(s, s') { assert s.words[..K] == s.words; }` closes InvNext, and Safe is a helper induction on the index plus a forall statement. With an empty InvNext the only failure is `got in hist`; the same happens with K = 4. Safe and TornRead also fail with empty bodies, each with the others filled. InitInv and InvSafe verify with empty bodies, so they are given (rule 6a). Dropping any one of the six conjuncts before Safety breaks the file, and so does Inv := Safety. The bug run has 7 states: WBegin, WWord, RBegin (s1 = 1, odd), RWord (new word 0), RWord (old word 1), RCheckBad; one assert of IsTraceBad on the literal list verifies it. TRAP: `seq` is a Dafny keyword, so the counter is `seqno` (a field named `seq` is a parse error, probed). Differs from M244 (a sleep/wake protocol, learner-written Inv) and from M216, where versions sit on each line and the reader never rereads a counter. Not modeled: several writers, a writer lock, memory barriers and reordering, counter wraparound; a retry always succeeding eventually is liveness, so it is not claimed.

#### H136 · Process tree: every process reaches init

`process_tree_reaches_init` · hard · 45-90 min

- **Spec:** State `S(t: map<int, Proc>, clock: nat)` with `Proc(parent: int, status: Status, ghost born: nat)` (task start_time). Init: t == map[INIT := Proc(INIT, Running, 0)] and clock == 1, with INIT = 1. Steps: Fork(p, c), where p is Running and c != INIT is any PID not in t (PIDs are reused), adds Proc(p, Running, clock), then clock++. Exit(p), for a Running p != INIT, makes p Zombie and reparents all its children to INIT. Reap(p, c) removes a Zombie child c of p. The frozen `Up(t, p, n)` stops at INIT or at a missing PID. Safety: INIT is present and Running, every p in t satisfies `exists n: nat :: Up(t, p, n) == INIT`, and no process has a Zombie parent. The learner proves Safe(tr) and must find the invariant.
- **Constructs:** rank invariant on a ghost field (born[parent] < born[child]), fuel monotonicity lemma, induction on a nat rank, map update and comprehension reasoning, trace induction
- **Milestones:**
  1. lemma UpMono(t, p, n, m): Up(t, p, n) == INIT && n <= m ==> Up(t, p, m) == INIT
  2. Inv (learner-defined: INIT Running with born 0 and the only born-0 entry; every other parent is present with a smaller born; zombies have no children; every born < clock) is preserved by Fork
  3. Inv is preserved by Exit (reparenting to the born-0 INIT keeps the rank) and by Reap (a zombie is childless)
  4. lemma InvReach(s, p): Inv(s) && p in s.t ==> Up(s.t, p, s.t[p].born + 1) == INIT, by induction on born, using UpMono
- **Notes:** Solution path: with PID reuse `parent < pid` is false, so the learner must find the start_time rank. Then InvReach is one induction, and the step lemmas are short (p1 showed this style of map invariant is near-automatic). Retimed from 60-90 to 45-90. Trap: without 'zombies are childless', Reap leaves dangling parents.

#### H137 · Round-robin with time quanta: wait bound in ticks

`round_robin_quantum_wait_bound` · hard · 60-90 min

- **Spec:** Fixed tasks {0, 1, 2}, quantum Q = 3. State: `ready: seq<int>`, `cur: int` (-1 idle), `left: nat`, `blocked: set<int>`, and `ghost waited: map<int, nat>` (ticks spent in ready since the task was last enqueued). Init: cur = 0, left = Q, ready = [1, 2], blocked = {}, all waited 0. Steps: Tick (cur != -1, left > 0: left--, waited++ for every task in ready). Expire (left == 0: if ready is non-empty, cur goes to the tail with waited 0 and the head becomes cur with left = Q; otherwise left := Q). Block (cur leaves for blocked at any left; the head is dispatched with left = Q, or cur := -1 and left := 0 if ready is empty). Wake(t) (t in blocked: t becomes cur with left = Q if idle; otherwise it is appended with waited 0). Safety: every t in ready has waited[t] <= (3 - 1) * Q. The learner proves Safe(tr).
- **Constructs:** position-weighted linear invariant over seq indices, distinctness and partition of {0,1,2} into ready/cur/blocked, index-shift lemma after removing the head, integer tick counters, trace induction
- **Milestones:**
  1. lemma ShiftHead(q, t): NoDup(q) && t in q[1..] ==> Idx(q[1..], t) == Idx(q, t) - 1
  2. Inv is preserved by Tick and by Wake (a new tail task: 0 + left + (|ready|-1)*Q <= 2*Q because the partition gives |ready| <= 2 when cur != -1)
  3. Inv is preserved by Expire and Block (everyone moves up one place; the fresh left = Q replaces the quantum ahead of them)
  4. Inv ==> Safety
- **Notes:** Model-checked (bfs_rr.py, 11227 states): Safety holds and is tight (max waited 6 = 2Q). The invariant `waited[t] + left + Idx(ready, t)*Q <= 2*Q && (cur != -1 || ready == [])`, plus the partition of the three tasks and NoDup(ready), holds everywhere. Solution path: those conjuncts, per-step lemmas, and ShiftHead. It differs from the medium, which counts head steps; this one counts time.

#### H138 · Trap frames and context switch restore user registers

`trap_frames_and_context_switch` · hard · 45-90 min

- **Spec:** Three threads, 8 registers as `seq<int>`. State: cur, mode (User | Kernel), regs, per-thread kernel stacks of saved frames `kstack: seq<seq<seq<int>>>`, per-thread switch contexts `ctx`, `ghost userRegs` (regs at the thread's last entry from user mode), and a flag `toUser`. Init: cur = 0 in User mode with regs == userRegs[0]; threads 1 and 2 are preempted, with kstack[t] == [userRegs[t]]. Steps: Trap pushes regs on kstack[cur] (from User it also records userRegs[cur] := regs) and sets mode Kernel. KernelWork(r) (Kernel only) and UserWork(r) (User only) set regs := r for any length-8 r. Iret (Kernel only) pops the top frame into regs; if the stack is then empty, mode becomes User. Switch(t) (Kernel only, t != cur, kstack[t] non-empty) does ctx[cur] := regs, regs := ctx[t], cur := t. toUser is true exactly after an Iret that empties the stack, and every other step sets it false. Safety: `toUser ==> regs == userRegs[cur]`. The learner proves Safe(tr).
- **Constructs:** stack-of-frames invariant (bottom frame == userRegs[t]), nesting depth as |kstack|, current-thread vs other-thread case split, seq-of-seq-of-seq updates, trace induction
- **Milestones:**
  1. Inv is preserved by Trap and Iret (stack discipline: a pop that empties the stack returns the bottom frame)
  2. Inv is preserved by Switch (switched-out threads keep non-empty stacks with intact bottom frames)
  3. Inv is preserved by KernelWork and UserWork (they touch only regs)
  4. Inv ==> Safety
- **Notes:** Model-checked (bfs_trap.py, registers abstracted, depth <= 3, 159936 states). Inv = WF lengths && (forall t :: kstack[t] != [] ==> kstack[t][0] == userRegs[t]) && (mode == User <==> kstack[cur] == []) && (forall t :: t != cur ==> kstack[t] != []). It holds everywhere. Fixed in review: Init gives the other threads a frame (otherwise they can never run), and the toUser reset rule is frozen (otherwise UserWork breaks Safety). Retimed from 60-120 to 45-90: each step lemma is a short case split, and the triple-nested seq updates are the main cost.

#### H139 · Capability revocation removes exactly the descendants

`capability_revocation_cdt` · hard · 60-120 min

- **Spec:** The CDT of the mint medium with `Cap(obj, rights, parent, ghost depth: nat)` and a frozen `WF(cs)`: every parent is present or -1, roots have depth 0, every other cap has depth = parent depth + 1, and rights and obj are within the parent's (local). A descendant d of c is one with d != c and `exists n: nat :: Up(cs, d, n) == c`. `method Revoke(cs, c) returns (cs')` requires WF(cs) and c in cs. It ensures that c in cs', that no descendant of c in cs is in cs', that every non-descendant of c in cs is in cs' with an unchanged entry, that cs' has no other keys, and WF(cs'). The implementation must delete one leaf descendant per loop iteration (`decreases |cur|`), as seL4's cteRevoke does.
- **Constructs:** loop over a shrinking map with :| choice, ghost depth used to find a leaf (a descendant of maximal depth), stability of Up under leaf deletion, map removal cardinality for termination
- **Milestones:**
  1. lemma UpStable(cs, k, d, n): (no cap has parent k) && d != k ==> Up(cs - {k}, d, n) == Up(cs, d, n)
  2. lemma LeafExists(cs, c): WF(cs) && some descendant of c exists ==> exists d :: d is a descendant of c && no cap has parent d (take a descendant of maximal depth; a child of it would be a deeper descendant)
  3. loop invariant: WF(cur); cur's keys are cs's keys minus some descendants of c; kept entries are unchanged; and the descendants of c in cur are exactly the cs-descendants still in cur
  4. after the loop: no descendant remains, so the postconditions follow
- **Notes:** Solution path: pick a max-depth descendant (a leaf because of depth), delete it, and use UpStable to keep the descendant relation for the rest; termination is by |cur|. The subtle part is existence of a maximum depth over a finite set: a helper loop over the set, or induction on its cardinality. Fallback if over budget: give LeafExists as a frozen, proved lemma in the problem.

#### H140 · IPC Call/ReplyRecv with one-shot reply capabilities

`ipc_call_reply_caps` · hard · 45-90 min

- **Spec:** seL4 subset: one endpoint, clients 0 and 1, server 2. Thread states: Running(inbox), BlockedSend(m), BlockedCall(m), BlockedReply, BlockedRecv. The server holds `replyCap: Option<nat>`. Call(c, m) by a Running client: if the server is BlockedRecv (and dequeued from RecvQ), the server becomes Running(m) with replyCap := Some(c) and c becomes BlockedReply; otherwise c becomes BlockedCall(m) and is appended to SendQ. Send(c, m) is the medium's plain send. ReplyRecv(r) by the Running server is one atomic step. It first replies: if replyCap == Some(c), then c becomes Running(r) and replyCap := None. Then it receives: from the SendQ head, where a BlockedCall head sets replyCap := Some(head) and becomes BlockedReply, and a BlockedSend head becomes Running; or, with an empty SendQ, the server blocks on RecvQ. Safety: ts[c] == BlockedReply iff replyCap == Some(c), so a reply can only go to a caller that is waiting for it; every client is in exactly one of Running, in SendQ, or BlockedReply; and the server is BlockedRecv iff it is in RecvQ. The learner proves Safe(tr).
- **Constructs:** Option-valued capability field, a queue plus capability-ownership invariant, a two-phase atomic step (reply, then receive) in one transition, trace induction
- **Milestones:**
  1. Inv (learner-defined: queue membership iff BlockedSend/BlockedCall, no duplicates, replyCap == None while the server is BlockedRecv, and the replyCap/BlockedReply link) is preserved by Call and Send
  2. Inv is preserved by the reply half of ReplyRecv (as an intermediate-state lemma)
  3. Inv is preserved by the receive half (a BlockedCall head becomes BlockedReply exactly when replyCap is set)
  4. Inv ==> Safety
- **Notes:** Fixed in review: 'a reply is only ever delivered to a BlockedReply thread' is a property of a transition, not of a state. It is now stated as the state iff above. 'At most one reply cap' was dropped as vacuous, because an Option holds at most one. Solution path: extend the medium endpoint invariant with the replyCap link, and split ReplyRecv through a frozen intermediate function. Retimed from 60-90 to 45-90.

#### H141 · Futex mutex: mutual exclusion and no lost wakeup

`futex_mutex_no_lost_wakeup` · hard · 60-120 min

- **Spec:** Drepper's 'Futexes Are Tricky' mutex, take 3, with lock word val in {0 free, 1 locked, 2 locked with possible waiters}, 3 threads, sequential consistency, and one atomic instruction per step. Lock: L0 c := cmpxchg(val, 0, 1); if c == 0 enter CS, else if c != 2 go to L1, else go to L2. L1: c := xchg(val, 2); if c == 0 enter CS, else go to L2. L2: futex_wait(val, 2) is an atomic check-and-sleep: if val == 2, go to Sleep, else go to L3. L3: c := xchg(val, 2); if c == 0 enter CS, else go to L2. Unlock: U0 old := atomic_dec(val); if old == 1, done; else U1 val := 0; U2 futex_wake(1) moves one sleeping thread, if any, to L3. State: val and per-thread pcs (`seq<Pc>`). Safety: at most one thread is at CS or U0; and if some thread is at Sleep, then val == 2, or some thread is at U1 or U2, or some thread is at L3. The learner proves Safe(tr).
- **Constructs:** multi-thread pc model with seq<Pc>, counting invariant over thread indices (owners <= 1), atomic check-and-sleep step, a nondeterministic choice of the woken thread, quantifier over 3 threads, trace induction
- **Milestones:**
  1. Inv ==> MutualExclusion (owners at CS or U0 number at most 1)
  2. Inv is preserved by the lock path (cmpxchg, xchg, futex_wait)
  3. Inv is preserved by the unlock path (dec, store 0, wake), including the window where val is 1 or 0 with sleepers
  4. Inv ==> NoLostWakeup
- **Notes:** Fixed in review. (1) The draft's 'mutex2' was the xchg algorithm, which is take 3; mutex2 uses a cmpxchg loop. (2) The draft's NoLostWakeup was false: bfs_futex.py found (val=1, Sleep, L3, CS), where one of two sleepers was woken but has not done its xchg yet. Adding 'or some thread at L3' makes it hold in all 978 reachable states. Solution path: Inv includes (owner at CS/U0 ==> val != 0), (val == 0 ==> no owner), at most one owner, and the NoLostWakeup disjunction itself, which is inductive together with those. Each step lemma is a case split on the stepping thread.

#### H142 · Chase-Lev work-stealing deque under SC

`chase_lev_work_stealing_deque` · hard · 90-120 min

- **Spec:** One owner and one thief on a Chase-Lev deque (Le et al. 2013 form) under sequential consistency. `buf: map<int, int>` is an unbounded array with no resize, with shared `top` and `bottom`. Pushed values are fresh ids from a ghost counter `next`. Owner push is one step: buf[bottom] := next; bottom := bottom + 1; next++. This is justified because the thief never reads buf[i] for i >= bottom. Owner pop: P1 b := bottom - 1; bottom := b. P2 t := top. P3: if t < b, take buf[b] and finish; if t == b, CAS(top, t, t + 1) (take buf[b] on success), then go to P4; if t > b, empty, go to P4. P4 bottom := b + 1. Thief steal: S1 t := top; S2 b := bottom (if t >= b, empty); S3 x := buf[t]; S4 CAS(top, t, t + 1) (take x on success). The ghost `taken: seq<int>` records every successful take. Safety: taken has no duplicates, every taken id is < next, and when both threads are idle, multiset(taken) + multiset(buf[top..bottom]) == multiset of 0..next-1. The learner proves Safe(tr).
- **Constructs:** interleaved owner/thief pc model with thread-local snapshots, CAS as an atomic conditional step, invariant over stale snapshots (t <= top), the last-element race, multiset bookkeeping, trace induction
- **Milestones:**
  1. Inv holds for owner-only steps (push, pop with t < b) with the thief idle
  2. thief steps preserve Inv even with a stale snapshot (a failed CAS changes nothing; a successful CAS means top == t since S1, so buf[t] == x and index t was never taken)
  3. the last-element race: owner at P3 with t == b and thief at S4 with the same t, where exactly one CAS succeeds
  4. Inv ==> Safety
- **Notes:** Reshaped in review: push is atomic (a frozen, justified reduction), ids are fresh (so 'taken at most once' becomes NoDup), and the pop steps follow Le et al. Solution path: Inv says top <= bottom + 1 during the owner's pop window and top <= bottom otherwise; a thief at S3/S4 with t == top has t < its b and buf[t] fixed; taken plus the live window plus the in-flight element is the pushed multiset. This is the largest model in the topic. If the pilot simulation exceeds 2 h, drop push (pre-filled deque, pop and steal only) and log the change.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| tuple match with a wildcard case; set-of-tuples membership in an ensures (easy E-state transitions) | yes | reviewer r1_pstate.dfy: `match (s, e) case (New, Admit) => Ready ... case _ => s` against `ensures (s, e, Step(s, e)) in Table \|\| (Step(s, e) == s && forall t :: (s, e, t) !in Table)` verified; the stub body `{ s }` fails (1 verified, 1 error) |
| bodyless method with only a modifies clause (opaque RunThread) | yes | reviewer r2_bodyless.dfy: `method RunThread(regs: array<int>) modifies regs` (no body) called from another method: '1 verified, 0 errors', no warning. A bodyless `method M() ensures false` gives 'Warning: This ensures clause is part of a bodyless method' -> 'Compilation failed because warnings were found' (r2c) |
| callee frame keeps another object intact (array vs array2, no aliasing) | yes | reviewer r2b_body.dfy: `ensures saved[0,0] == old(saved[0,0])` after a call to `RunThread(regs) modifies regs` verified |
| cyclic PID scan with RESERVED, written as a case-split ScanPos | yes | reviewer r3_cyclic_reserved.dfy: `ghost function ScanPos(last, p, n) { if p > last then p - last - 1 else p - RESERVED + n - last - 1 }` with loop `invariant forall p :: RESERVED <= p < n && ScanPos(last, p, n) < k ==> used[p]` and the first-free-in-scan-order ensures: 2 verified, 0 errors at --resource-limit 5000000 |
| wraparound scan position written with % | **no** | draft p9 first version: `(p - last - 1 + n) % n` -> possible division by zero + 'Verification out of resource (AllocPid)' (not re-run by the reviewer; the case-split form above is the one to freeze) |
| capability Local ==> NoAmplify needs exactly one fuel induction; Local is preserved by Mint and leaf Delete automatically | yes | reviewer r4_cap.dfy: draft's `lemma LocalGlobal(cs) requires Local(cs) ensures NoAmplify(cs) { }` fails (p7); with `lemma {:induction false} One(cs, c, n) ... { if n > 0 && cs[c].parent != -1 { One(cs, cs[c].parent, n - 1); } }` plus a forall statement it verifies; MintLocal and DeleteLocal prove with empty bodies (10 verified at 5M). This requires `dst != -1` (freeze ids >= 0) |
| seq prefix operator `<=`; pipe step lemmas automatic given the right Inv; Safety not inductive | yes | reviewer r5_pipe.dfy: `p.delivered <= p.written` resolves; with `Inv := delivered + buf == written && ...` the ReadInv/WriteInv/InvSafe lemmas prove with EMPTY bodies; `Safety(p) && Read(p, p', k) ==> Safety(p')` fails (5 verified, 2 errors). So the pipe lesson is the Inv conjunct, which goes in H3 and not in the SKELETON |
| vCPU trap-and-emulate model: Hw/HandleExit/VStep with one EPT retry; Equiv by a one-call induction | yes | reviewer r6_vcpu.dfy: `lemma {:induction false} Equiv(g, ept, prog) ensures VRun(g, ept, prog) == NRun(g, prog) { if \|prog\| > 0 { Equiv(VStep(..).0, VStep(..).1, prog[1..]); } }` verified at 5M; the empty {:induction false} stub fails (6 verified, 1 error) |
| per-CPU run queues as seq<seq<int>> (\|qs\| == 3): generic Steal(th, v) and Exit(c) preservation of ExactlyOnce | yes | reviewer r7_rq.dfy: empty step lemmas fail (2 errors); with `assert q == q[..\|q\|-1] + [q[\|q\|-1]]; assert All(r'.qs) == All(r.qs);` (Steal) and `assert q == [q[0]] + q[1..]; assert All(r'.qs) == All(r.qs) - multiset{q[0]};` (Exit) they verify at 5M |
| futex mutex (take 3) safety statement is actually true | **no** | reviewer bfs_futex.py (exhaustive model check, 3 threads, 978 states): mutual exclusion over {CS, U0} holds, but the draft's 'sleeper ==> val == 2 or a thread between dec and wake' is FALSE, e.g. (val=1, pcs=(Sleep, L3, CS)): one of two sleepers was woken and has not done its xchg yet. Adding 'or a woken thread at L3 (post-wait xchg)' makes it hold in every reachable state. The statement was fixed |
| round-robin quantum wait bound and its invariant | yes | reviewer bfs_rr.py (11227 reachable states, Q = 3, 3 tasks): Safety waited[t] <= 2*Q holds and is tight (max 6); the invariant `waited[t] + left + idx(t)*Q <= 2*Q && (cur != -1 \|\| ready == [])` holds in every reachable state |
| trap frames: Safety and the proposed invariant | yes | reviewer bfs_trap.py (registers abstracted to {0,1}, kstack depth <= 3, 159936 states): `toUser ==> regs == userRegs[cur]` holds, and so does Inv = (non-empty kstack[t] ==> kstack[t][0] == userRegs[t]) && (mode == User <==> kstack[cur] == []) && (t != cur ==> kstack[t] != []). This needs Init to give threads 1 and 2 a single frame [userRegs[t]] |
| map comprehension rewriting entries (reparent children to INIT) | yes | draft p1_proctable.dfy: `map c \| c in t :: if t[c].parent == dead then t[c].(parent := INIT) else t[c]` verified |
| non-ghost predicate with unbounded quantifier | **no** | draft p3_steal.dfy(6,2): Error: quantifiers in non-ghost contexts must be compilable ... Fixed by `ghost predicate`. |
| trace theorem fails with empty body; Inv + prefix induction proves it; counterexample trace as an existential | yes | draft p2_wakeup.dfy: empty `Safe` -> 1 error; p2b_wakeup_sol.dfy: Inv + `lemma Prefix(tr, i)` + forall statement, and `lemma BugTrace() ensures exists tr: seq<St> :: ...` with `var tr := [a,b,c,d,e]` -> 8 verified at 5M |
| fuel-indexed ancestor function, `exists n: nat`, monotonicity lemma, rank induction | yes | draft p4_tree.dfy: `function Up(t, p, n: nat)`, `exists n: nat :: Up(t, p, n) == INIT`, ReachInit by `decreases` + UpMono -> 11 verified at 5M (monotone PIDs; the born-rank variant is not probed) |
| tier honesty: simple process-table invariant (no dangling parent) under functional fork/exit/reap | **no** | draft p1: ExitPreserves, ReapPreserves, ForkPreserves proved with EMPTY bodies, so the functional medium was dropped (kept dropped) |
| {:induction false} seq lemma for round-robin rotation with arrivals | yes | draft p6_rr.dfy empty body: 2 errors; p6b_rr.dfy: BoundedWait + BoundedWait0 -> 7 verified at 5M (probe has Dispatch/Arrive only; Block is a third case of the same shape) |
| array2 row copy with frame over other rows; newtype; twostate predicate; ghost datatype constructor parameter; seq(N, _ => Idle) pc model | yes | draft p8_feat.dfy / p9_cyclic.dfy / p10_futex.dfy: `saved[t, r] := regs[r]` in `for r := 0 to regs.Length`; `datatype Cap = Cap(obj: int, parent: int, ghost depth: nat)`; the futex pc model resolves with no trigger warnings |
| warnings are errors | yes | draft p4/p9: 'Warning: unusual indentation in right-hand operand of ==>' -> 'Compilation failed because warnings were found and --allow-warnings is false'; reviewer r2c: bodyless-ensures warning likewise fails |

**Open questions for the topic pilot:**

- Trace-theorem boilerplate: each protocol problem carries its own frozen IsTrace/Safe pair, since Dafny problems are single files. Should every guide's Part W include a generic Prefix-induction entry, so later mediums do not pay the same 5 minutes again?
- Several mediums (pipe, capability mint, vCPU) have step lemmas that are automatic once Inv or HandleExit is right (probes r4, r5, r6). The lesson is the invariant conjunct or the handler. Is a 10-15 min medium whose only creative step is one conjunct acceptable, or should the pipe medium also model a second reader?
- irq_disable_nesting is very small even for an easy. Should it absorb preempt_count (spinlocks held) as a second counter, or stay as is?
- cfs_tick_min_vruntime omits weights and sleeper credit. Should a weighted variant with integer NICE_0_LOAD scaling be added, or left out to avoid integer-division noise?
- chase_lev_work_stealing_deque is the riskiest hard. Should the pilot build it before committing to 7 hards? The fallback is pop and steal only.
- Should capability_revocation_cdt keep the frozen ghost depth (planned), or derive a leaf from finiteness alone? The second is more faithful to seL4's MDB, but probably pushes the problem past 2 h.
- The overlap with Lean 25 (capability revocation, lost wakeup) is intentional: Dafny proves the safety halves and Lean the liveness halves. Should catalog/shared.md tag them as cross-language pairs, even though they are not Rnn problems?
- exec (an image replaced while the PID and parent are kept) from the brief is not covered. It seemed too thin for a medium on its own. Fold it into the waitpid medium as a fourth outcome, or leave it out?

<details><summary>Reviewer's changes to the draft</summary>

- futex_mutex_no_lost_wakeup: the safety statement was false. An exhaustive model check (bfs_futex.py) found (val=1, Sleep, L3, CS): one of two sleepers was woken but has not done its xchg yet. Added 'or some thread at L3' and checked that it holds in all 978 states. The algorithm is now named take 3 (xchg), not mutex2, and its exact pseudo-code and pcs are given in the statement.
- exit_reparents_orphans: the spec was contradictory when p's parent is p. NoDangling now excludes self-parents, and procs.Length > INIT is required.
- context_switch_register_save: dropped the unexpressible ensures 'row b == the registers B ended with' (an intermediate state), replaced it with a frame on the other rows, and checked that a bodyless RunThread with only modifies passes under warnings-as-errors.
- cfs_tick_min_vruntime: dropped the Place lemma stub, which proves with an empty body.
- pipe_in_order_eof_epipe: froze the writers > 0 / readers > 0 guards and the Close semantics. Probe r5 showed the step lemmas are automatic once Inv is right, so the key conjunct moves from the SKELETON to H3 and the time becomes 10-15 min.
- vcpu_exit_trap_and_emulate: replaced 'fuel 2*|prog|' with one frozen EPT retry inside VStep, and moved the port into the exit qualification. Probe r6 verified the model and a one-call induction, so the time becomes 10-15 min. Moved it after the context switch in teaching order.
- per_cpu_runqueues_exactly_once: queues are now qs: seq<seq<int>>, so Steal(th, v) is one generic case. Probe r7 confirmed the stubs fail and the hinted lemmas verify at 5M.
- capability_mint_no_amplification: added the CreateOriginal step and froze dst >= 0. Probe r4 showed Inv = Local is automatic and Local ==> NoAmplify takes one short induction, which confirms the tier.
- zombie_children_set: now over seq<Slot> (the medium slot-table types) instead of a map, so the waitpid medium reuses it; noted the `.Used? &&` well-formedness trap.
- cyclic_pid_allocation: re-probed with RESERVED (r3) and froze the exact ScanPos formula.
- trap_frames_and_context_switch: froze an Init that gives threads 1 and 2 a frame (otherwise Switch can never fire) and the toUser reset rule (otherwise UserWork breaks Safety). A model check confirmed Safety and Inv. Retimed to 45-90 min.
- ipc_call_reply_caps: replaced the transition-level 'reply only delivered to BlockedReply' and the vacuous 'at most one reply cap' with state predicates; made ReplyRecv's two phases precise; retimed to 45-90 min.
- round_robin_quantum_wait_bound: froze Init and the empty-ready behaviour of Expire and Block. A model check confirmed the bound is tight (2Q) and the invariant holds; added the partition conjunct the invariant needs.
- process_tree_reaches_init: froze Init (clock starts at 1, INIT the only born-0 entry); retimed to 45-90 min.
- chase_lev_work_stealing_deque: made push one atomic step (a justified reduction), made ids fresh so 'taken at most once' is NoDup, and aligned the pop steps with Le et al. 2013.
- Modeling rules: added an explicit 'no crash, no channel loss' rule, the opaque-callee rule, the Chase-Lev push reduction, quantum Q = 3, and 'the SKELETON withholds the lesson's Inv conjunct'.
- Counts unchanged: 3 easy, 12 medium, 7 hard. There are no duplicates against dafny/INDEX.md (M33 shares only array2, and M44's least predicate is not used). No existing problems are absorbed.

</details>

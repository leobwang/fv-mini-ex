# Verus 21 · Kernel services

Catalog section for `verus/medium|hard/21_kernel_services/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E143, E144, E145, M250. The learner solved M250 in 1 verifier run with no hints, in about 10-15 min. It then tested all 5 checkpoints on scratch copies and every one matched.)

- **Model shape:** so far there is no state machine and no channel, crash or leakage model. Every problem is a single-CPU exec fn with safety and functional ensures, and user values (`fd`, `set`, `src`, `n`) are arbitrary with no `requires`. Later state machines follow the catalog Modeling rules: a frozen struct plus spec fns `init`/`next_*`/`safety` and proof fns, never `state_machine!`. Mutable tables use `spec fn well_formed(&self)` in requires/ensures, or a learner-written closed `inv` in hards.
- **Frozen text. Copy it verbatim inside BEGIN SPEC:**
  - `pub const TASK_SIZE: u64 = 0x0000_7fff_ffff_f000;  // x86-64 TASK_SIZE_MAX = 2^47 - 4096`. It is a plain `const`, not `spec const`, because code tests it.
  - For user memory, M250's whole block: `pub const USER_LEN: u64 = 65536;`, `pub struct UserMem { pub bytes: Vec<u8>, pub mapped: Vec<bool> }`, `pub open spec fn byte(&self, a: int) -> Option<u8>`, the exec `pub fn get_user_u8(um: &UserMem, a: u64) -> (r: Option<u8>) ensures r == um.byte(a as int)` with its body, and `pub open spec fn access_ok(addr: u64, len: u64) -> bool { addr + len <= TASK_SIZE }`.
  - In copy problems `access_ok` is a spec fn (E143's exec `access_ok` is the warm-up). Exec code inlines `if n > TASK_SIZE || src > TASK_SIZE - n { return …; }`.
  - Errno: `#[derive(Clone, Copy)] pub enum Errno` with all 12 variants in E144's order, each with its `// number` comment. Exec `==` on Errno has no spec, so code tells variants apart with `match` and specs use `==`.
  - Signals: signal n is bit n-1 of a u64, with `spec fn bit(b: u64, i: u64) -> bool { (b >> i) & 1 == 1 }` and the trigger `#[trigger] bit(r, i)`.
  - A copied byte is always written `um.byte(src + k) == Some(out[k])`, never with `.unwrap()`. Results that count bytes use Linux's "bytes NOT copied" pair `(out, left)`.
- **Layout:**
  - Header line: `// ID | Title | time | constructs`. The time must equal the catalog Time column. E143 drifted: its header says `1-2 min`, the catalog says `1-3 min`. Fix one of them.
  - Then the GOAL, which names the Linux function, gives the model in prose and says where it is stricter than or a subset of Linux (M250: "stricter than Linux, which may stop short … zero-fills"). Then the standard GUIDE block.
  - The only import so far is `use vstd::prelude::*;` outside `verus!`. Add one explicit `use` line per lemma (div_mod) when needed.
  - `/* SKELETON · <fn>` goes directly above `// BEGIN SPEC`. HINTS H1-H3 go after `} // verus!`, and H3 is a near-solution.
  - The stub is a well-typed value that fails the ensures: `false // TODO`, `Err(Errno::EBADF) // TODO`, `0 // TODO`, `(Vec::new(), n) // TODO`. Solutions carry `// WHY:` comments.
  - Paths: `verus/easy/E14x_slug/` and `verus/medium|hard/21_kernel_services/<ID>_slug/`. The ANNOTATION_EFFECTS link is `../../` from easy folders and `../../../` from medium/hard folders.
- **Cheatsheet order:** Assumed/New here, then (in user-memory problems) a **The model** Name/Meaning table, then How to read, Reading the verifier output, one Part per fn, Traps, and `## Cheatsheet`. Say once that addresses in `[USER_LEN, TASK_SIZE)` pass `access_ok` but always fault.
- **SKELETON phrasing:**
  - Numbered steps, each ending with a right-aligned entry tag. Then `Checkpoints.` in the forms `Without step k: "<exact message>" on <code>` and `With <wrong form>: …`.
  - Strings used so far: "possible arithmetic underflow/overflow", "postcondition not satisfied", "precondition not satisfied", "invariant not satisfied before loop", "invariant not satisfied at end of loop body", "bitvector assertion not satisfied", and the note "value may be out of range of the target type".
  - Count failures per exit. A postcondition clause fails once at each return, so M250's `out.len() == i` checkpoint gives 4 errors, not the 3 it lists. Write "on the length clause (at both exits)".
  - Point scratch checkpoints at `./check -v --scratch <copy>`, not `tools/check-file <copy>`. `check-file` runs a scratch copy without `-v`, and the 25-line tail can cut the first error headers ("errors above the tail; ./check -v shows everything"). The learner lost 4 reruns to this.
- **Guide placeholders:** never the exercise's nouns. So far:
  - E143: pipe buffer `PIPE_BUF: u32 = 4096`, `used`/`n`/`cap`.
  - E144: a process table by pid with its own `PidErr { ESRCH, EINVAL }`.
  - E145: 32 interrupt lines, `on(w: u32, k: u32)`.
  - M250: an `Option<u32>` slot table, `slot(t: Seq<Option<u32>>, a: int)`, exec `read_slot`, `LIMIT: u64 = 1_000_000`.
  - Process tables and interrupt lines are now this topic's own domain (H142, M254/M255), so do not reuse them. Use non-kernel objects (shelves, parking bays, seats, timetables, inventories) and say in "Part W: … objects that are not the exercise's (…)" what stands in for what. The guide uses u32 where the exercise uses u64.
- **Measured facts. Cite these, don't re-probe:**
  - Arithmetic and guards:
    - An exec `+` gives an overflow error whose tree shows `x + y < 18446744073709551616`. An exec `-` uses the same message, with tree `0 <= c - y`.
    - The left side of `&&`/`||`, or an early return, guards what follows. `n > TASK_SIZE || src > TASK_SIZE - n` verifies.
    - `wrapping_add` turns the overflow into a wrong answer, which the `<==>` catches.
    - The u128 widening form and `checked_add` also verify.
  - Loops:
    - Loop isolation forgets a check made before the loop. Restating `src + n <= TASK_SIZE` in the invariant makes `src + i` safe, and it also supplies `access_ok(src, n)` at early returns inside the loop.
    - Without `out.len() == i` the forall invariant fails at the end of the body.
    - A `return false` inside a loop against an ensures with `!forall` finds the witness automatically, because the getter's result mentions `slot(lo + i)`.
  - Casts: `i32 as usize` is unknown for a negative value. Do the sign test before the cast. The tree prints a chained `0 <= fd < len` as `tmp%% <= tmp%%`.
  - `v[i]` without a length test gives "precondition not satisfied" pointing into `std_specs/vec.rs`.
  - Bit-vector solver:
    - `by (bit_vector)` sees only its own `requires`, so restate `r == …`.
    - The ordinary solver does not know `<<`, `|` or `&`, even on literals.
    - One bit_vector assert proves a 64-bit per-bit `<==>` forall.
  - `.unwrap()` of `None` is an arbitrary value, and trees show it as `x.0 =~= …`.
  - How trees print names: `old(param)`, `TASK_SIZE()`, `spec_vec_len(v)`, `v.view().index(k)`.
- **Calibration:**
  - M250's SKELETON listed every invariant verbatim, so solving it was transcription: 1 run and about 2 min of writing.
  - Later mediums should still give the invariant (catalog rule), but move one formula to H3. Have the SKELETON state that invariant's role ("every byte copied so far is the user byte at its address") without the formula.
  - Hards give only the safety property and the operation contracts.


**Scope:** Verus topic 21 covers kernel services at the system-call and device boundary: validating user pointers and syscall arguments, per-process descriptor and process tables, interrupt-nesting state, run-queue bookkeeping, virtio rings, IOMMU/DMA protection, ELF program loading, and hypervisor guest-memory isolation (KVM memslots, Xen grant tables). Neighbouring topics own the rest: page tables, W^X mappings, frame allocators and page refcounts go to topic 12; spinlocks, ticket locks and atomics go to topic 08; packet parsing goes to topic 14; path canonicalization and policy checkers go to topic 15; byte marshalling and generic bitmaps go to topic 10. Verus has no processes-and-scheduling topic, so the process table and the O(1) run queue belong here.

**Libraries and features:** vstd::prelude (Vec, Seq, Set, Map, Ghost, Tracked, Option/Result specs, u16/u64 wrapping_add/wrapping_sub/checked_add specs, u64::trailing_zeros spec, Vec::remove/push/set/clone, IndexMut on Vec<Vec<_>>, vec![x; n]); vstd::arithmetic::div_mod (lemma_fundamental_div_mod, lemma_div_is_ordered, lemma_mod_mod) for page-number arithmetic; by (bit_vector) for flag, mask and field reasoning; by (nonlinear_arith) only where a product of two variables appears; broadcast proof fn + broadcast group for count lemmas. #[verifier::type_invariant] is allowed only on structs updated by value. Spec-level state machines are plain structs plus spec fns init/next/inv and proof fns, never the state_machine! macro.

**Modeling rules** (every problem in this topic states these):

- Single CPU, no concurrency. Interrupts, device actions and guest actions are explicit transitions or exec calls. Spinlocks, ticket locks and atomics belong to topic 08 and are not used here.
- User address space is [0, TASK_SIZE) with frozen TASK_SIZE = 0x0000_7fff_ffff_f000 (x86-64 TASK_SIZE_MAX = 2^47 - 4096). When user bytes must be read, user memory is a frozen struct UserMem { bytes: Vec<u8>, mapped: Vec<bool> } covering [0, USER_LEN) with USER_LEN = 65536, plus spec fn um.byte(a: int) -> Option<u8>, where None means a fault and every a outside [0, USER_LEN) faults. The spec region provides a frozen exec getter get_user_u8(&um, a: u64) -> Option<u8>.
- Fault model: reading an unmapped byte faults with no side effects, and copies stop at the first fault. User memory does not change during a syscall because no other thread runs. A copied byte is specified as um.byte(a) == Some(out[k]), never as byte(a).unwrap(), because unwrap of None is an arbitrary value.
- Ranges [a, a+len) are always stated in int in specs. Exec code must reject or avoid u64/u16 wraparound. An exec addition that can overflow is a verification error, never an assumption.
- Errors are a frozen enum Errno with the Linux names, and a comment gives each number: EPERM 1, EIO 5, EBADF 9, ECHILD 10, EAGAIN 11, ENOMEM 12, EFAULT 14, EBUSY 16, EEXIST 17, EINVAL 22, ENFILE 23, EMFILE 24. When several errors apply, the precedence is frozen in the spec, either as a spec fn returning Option<Errno> or as ordered ensures clauses. When the order is a simplified subset of Linux's, the GOAL says so.
- Page size is 4096. Page numbers are addr / 4096 and offsets are addr % 4096, proved with the vstd div_mod lemmas.
- Fixed small instances: NOFILE = 8 fds per process, NFILE = 8 open files, NPROC = 8 processes, 2 processes, domains or devices where several appear, virtqueue size QSZ = 8 (which divides 65536), IOMMU tables of 16 IOVA pages and 32 physical frames, 64 scheduler priorities, an ELF image of IMG_LEN = 65536 bytes, and at most 32 KVM memslots.
- Named subsets are frozen in each GOAL. virtio 1.x split virtqueue: VIRTQ_DESC_F_NEXT = 1 and VIRTQ_DESC_F_WRITE = 2 only (no INDIRECT, no EVENT_IDX, no packed ring), with free-running u16 ring indices. ELF64 PT_LOAD headers: p_offset, p_vaddr, p_filesz, p_memsz and p_flags (PF_X = 1, PF_W = 2, PF_R = 4) only. Linux preempt_count layout: PREEMPT bits 0-7, SOFTIRQ bits 8-15, HARDIRQ bits 16-19, NMI bits 20-23. x86 local APIC: priority class = vector >> 4, vectors 0-31 reserved, ISR modeled as a stack, no TPR/PPR. KVM memslots: base_gfn, npages, userspace_addr. Xen grant table v1 subset: GNTMAP_readonly only, at most one mapping per grant. IOMMU: a single-level table indexed by IOVA page, perms READ = 1 and WRITE = 2, each frame mapped at most once.
- Devices, guests and user programs are adversarial. Every value they write is an arbitrary input: descriptor fields, avail/used ring indices and ids, iovec entries, phdr fields, syscall arguments. The spec must hold for all of them. The kernel or hypervisor validates and never takes honesty as a precondition.
- Safety only: invariants and never-properties. No liveness or eventually properties. A call that would block returns Ok(None). No timing is needed in this topic; any problem that needs it uses an integer cycle counter.
- A spec-level state machine is a frozen struct plus spec fns init, one next spec fn per transition, and the safety property. The learner proves Init => Inv, Inv && Next => Inv' and Inv => Safety as proof fns. Do not use state_machine! or tokenized_state_machine!: they expand to external_body, which --no-cheating rejects.
- Mutable kernel tables are specified with a well_formed spec predicate in requires/ensures, or with a learner-written closed inv in hard problems. #[verifier::type_invariant] may be used only on structs updated by value (fn op(self) -> Self), because at this version Verus rejects mutating a field of a type-invariant struct through &mut self.
- Medium problems give the needed loop or struct invariant in the SKELETON or H3. Hard problems make the learner find it: the learner writes a closed spec fn inv, and only the safety property and the operation contracts are frozen.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E143 | access_ok without wraparound | easy | 1-3 min |  |
| E144 | fget rejects bad descriptors | easy | 1-3 min |  |
| E145 | SIGKILL and SIGSTOP cannot be blocked | easy | 2-3 min |  |
| M250 | copy_from_user with faults | medium | 10-15 min |  |
| M251 | strncpy_from_user | medium | 15-20 min |  |
| M252 | mmap argument validation | medium | 10-15 min |  |
| M253 | F_DUPFD: lowest free descriptor | medium | 10-15 min |  |
| M254 | preempt_count across nested interrupts | medium | 15-20 min |  |
| M255 | APIC in-service priority stack | medium | 15-20 min |  |
| M256 | O(1) scheduler priority bitmap | medium | 15-20 min |  |
| M257 | Consuming an adversarial avail ring | medium | 10-15 min |  |
| M258 | virtio descriptor chain validation | medium | 15-20 min |  |
| M259 | IOMMU: DMA reaches only mapped pages | medium | 15-20 min |  |
| M260 | ELF PT_LOAD header checks | medium | 15-20 min |  |
| M261 | KVM memslot insertion and gfn -> hva | medium | 15-20 min |  |
| H140 | readv-style iovec gather | hard | 45-90 min |  |
| H141 | Descriptor tables with shared open-file refcounts | hard | 1-1.5 h |  |
| H142 | Process table: fork, exit, wait, reparent to init | hard | 1-1.5 h |  |
| H143 | virtqueue driver: driver xor device ownership | hard | 1-2 h |  |
| H144 | ELF loader: copy segments and zero bss | hard | 1-2 h |  |
| H145 | IOMMU domains: map, unmap, isolation | hard | 1-2 h |  |
| H146 | Hypervisor isolation with grant tables | hard | 1-2 h |  |

#### E143 · access_ok without wraparound

`access_ok_range_check` · easy · 1-3 min

- **Spec:** Implement Linux's access_ok: `fn access_ok(addr: u64, len: u64) -> (r: bool) ensures r <==> addr as int + len as int <= TASK_SIZE as int`, with frozen TASK_SIZE = 0x0000_7fff_ffff_f000 (x86-64 TASK_SIZE_MAX). The user range [addr, addr+len) must lie in user space, and the check itself must not overflow.
- **Constructs:** overflow-safe comparison (rearranged to `len <= T && addr <= T - len`), spec const
- **Notes:** The trap is the classic CVE pattern: `addr + len <= TASK_SIZE` is an overflow error in Verus. The reviewer probed it: the correct one-line body verifies, and the stub `false // TODO` fails. The GOAL mentions that the medium copy problems reuse this check. This differs from E05 saturating add because the bound is a domain constant and the result is an iff over int.

#### E144 · fget rejects bad descriptors

`fget_bad_fd` · easy · 1-3 min

- **Spec:** `fn fget(fds: &Vec<Option<u32>>, fd: i32) -> (r: Result<u32, Errno>)` returns Ok(f) iff 0 <= fd < fds.len() and fds[fd] == Some(f), and Err(Errno::EBADF) otherwise. The ensures states both directions, so a body that always returns EBADF fails.
- **Constructs:** i32 -> usize cast after a sign check, Result with the frozen Errno enum
- **Notes:** The trap is casting a negative fd to usize before the sign check: the cast has no known value (E44 teaches the cast rule generically; here it is the fd sign check). This warm-up introduces the Errno enum used by the rest of the topic.

#### E145 · SIGKILL and SIGSTOP cannot be blocked

`sigprocmask_unblockable` · easy · 2-3 min

- **Spec:** Signal n (1..=64) is bit n-1 of a u64 mask. `fn sig_block(blocked: u64, set: u64) -> (r: u64)` implements SIG_BLOCK. The frozen ensures, over frozen `spec fn bit(b: u64, i: u64) -> bool { (b >> i) & 1 == 1 }`, is: `forall|i: u64| i < 64 ==> (#[trigger] bit(r, i) <==> ((bit(blocked, i) || bit(set, i)) && i != 8 && i != 18))`, where bit 8 is SIGKILL = 9 and bit 18 is SIGSTOP = 19.
- **Constructs:** by (bit_vector) with a requires clause tying r to the exec expression
- **Notes:** The reviewer probed it in r4_tier.rs: a one-line mask body plus one `assert(forall ...) by (bit_vector) requires r == ...;` verifies. A stub returning 0 fails. The trigger is frozen as #[trigger] bit(r, i).

#### M250 · copy_from_user with faults

`copy_from_user_partial` · medium · 10-15 min

- **Spec:** Given frozen UserMem (spec byte(a) -> Option<u8>, exec get_user_u8), implement `fn copy_from_user(um: &UserMem, src: u64, n: u64) -> (r: (Vec<u8>, u64))` with Linux's 'bytes not copied' result. If !access_ok(src, n), then r == (empty, n). Otherwise r.1 <= n, r.0.len() == n - r.1, and for every k < r.0.len(), um.byte(src + k) == Some(r.0[k]). Also r.1 > 0 ==> um.byte(src + (n - r.1)) == None: the copy stopped exactly at the first fault.
- **Constructs:** loop with early break on fault, Option from the frozen getter, overflow-safe access_ok reuse, two-component tuple result
- **Notes:** The fault clause rules out returning (empty, n) for a readable range, and `== Some(r.0[k])` rules out garbage bytes (unwrap of None would be arbitrary). USER_LEN = 65536 is smaller than TASK_SIZE, so addresses in [USER_LEN, TASK_SIZE) pass access_ok but fault, which tests the stop-at-fault logic. Once access_ok has passed, src + i cannot overflow; the learner must carry `src + i <= src + n <= TASK_SIZE` in the invariant. The SKELETON gives the invariant `out.len() == i && forall k < i: byte(src+k) == Some(out[k])`.

#### M251 · strncpy_from_user

`strncpy_from_user` · medium · 15-20 min

- **Spec:** `fn strncpy_from_user(um: &UserMem, src: u64, count: u64) -> (r: Result<Vec<u8>, Errno>)` with frozen Linux semantics. Ok(s) means s.len() <= count, and every k < s.len() has byte(src+k) == Some(s[k]) with s[k] != 0. If s.len() < count, then byte(src + s.len()) == Some(0) (NUL found). s.len() == count means the string is unterminated within count bytes. Err(EFAULT) means some k < count has byte(src+k) == None while every byte before it is Some and nonzero. No other error is allowed.
- **Constructs:** three-way outcome spec, exists witness for the EFAULT case, scan loop with a nonzero-prefix invariant, u64 address arithmetic without overflow
- **Notes:** It differs from copy_from_user in the terminator search and the length-or-error convention. The overflow trap is that src + i can exceed u64 when src is near the top. Because every address >= USER_LEN faults, the scan stops by then: the learner proves `src + i <= USER_LEN` (or src >= USER_LEN and i == 0) in the invariant, so the add is safe without a requires on count. The EFAULT clause rules out a spurious error, and the Ok clauses rule out a truncated string.

#### M252 · mmap argument validation

`mmap_argument_check` · medium · 10-15 min

- **Spec:** `fn mmap_check(addr: u64, len: u64, prot: u32, flags: u32) -> (r: Result<(u64, u64), Errno>)` returns Err(e) exactly when the frozen spec fn mmap_errno(...) == Some(e). mmap_errno is stated over int and flag bits and checks, in order: len == 0 gives EINVAL; prot & !7 != 0 gives EINVAL; flags does not have exactly one of MAP_SHARED = 1 and MAP_PRIVATE = 2 gives EINVAL; ceil(len/4096)*4096 > u64::MAX gives ENOMEM; MAP_FIXED = 0x10 with addr % 4096 != 0 gives EINVAL; MAP_FIXED with addr + alen > TASK_SIZE gives ENOMEM. On Ok((a, alen)): alen == ceil(len/4096)*4096 (int), a == addr, and MAP_FIXED ==> a + alen <= TASK_SIZE.
- **Constructs:** Result with frozen error precedence, by (bit_vector) bridging the mask round-up `(len + 4095) & !4095` to the int ceiling, overflow-safe round-up and range check
- **Notes:** The precedence is a frozen, named subset of do_mmap's checks, not Linux's exact order, and the GOAL says so. The work is the bit_vector bridge between the exec mask round-up and the int spec of alen, plus the overflow guard before the add (probed in draft p2_bits.rs). Because alen is specified as an int ceiling, independent of the mask, the solution is not a transcription of the spec.

#### M253 · F_DUPFD: lowest free descriptor

`fcntl_dupfd_lowest_free` · medium · 10-15 min

- **Spec:** Fixed table `fds: &mut Vec<Option<u32>>` with fds.len() == NOFILE = 8. `fn dupfd(fds, oldfd: usize, minfd: usize) -> (r: Result<usize, Errno>)`: oldfd >= NOFILE or an empty slot gives EBADF; else minfd >= NOFILE gives EINVAL; else no empty slot in [minfd, NOFILE) gives EMFILE (and then every slot in [minfd, NOFILE) is Some). On every Err the table is unchanged. Ok(fd) means minfd <= fd < NOFILE, old[fd] is None, old[j] is Some for all minfd <= j < fd, and final == old.update(fd, old[oldfd]).
- **Constructs:** search loop with an 'all occupied before i' invariant, &mut Vec with old/final, errno precedence, not-found ==> none free
- **Notes:** The lowest-free clause rules out returning any free slot, and the EMFILE clause rules out a spurious EMFILE. alloc_fd (open) is the case minfd = 0, and the hard fd problem reuses it.

#### M254 · preempt_count across nested interrupts

`preempt_count_nesting` · medium · 15-20 min

- **Spec:** preempt_count is a u32 with frozen field spec fns preempt(p) = p & 0xff, softirq(p) = (p >> 8) & 0xff, hardirq(p) = (p >> 16) & 0xf and nmi(p) = (p >> 20) & 0xf. Implement `fn irq_enter(p) -> u32`, which requires hardirq(p) < 15 and adds 1<<16 with the other fields unchanged. Implement `irq_exit`, which requires hardirq(p) >= 1. Implement `fn in_interrupt(p) -> bool`, true iff softirq, hardirq or nmi is nonzero. Then implement `fn run(p: u32, ops: &Vec<bool>) -> u32` (true = enter, false = exit). It requires 0 <= hardirq(p) + balance(prefix) <= 15 for every prefix of ops. It ensures hardirq(result) == hardirq(p) + balance(ops) and the other three fields equal p's.
- **Constructs:** by (bit_vector) field lemmas with requires, recursive balance spec over Seq<bool>, loop invariant carrying the field equalities
- **Notes:** The single-step field lemma was probed (draft p2_bits.rs). The lesson: a carry out of the 4-bit HARDIRQ field would corrupt NMI, and the depth precondition rules it out. The SKELETON gives the loop invariant `hardirq(cur) == hardirq(p) + balance(ops[..i]) && softirq(cur) == softirq(p) && ...`; the learner proves the balance push lemma for subrange.

#### M255 · APIC in-service priority stack

`apic_in_service_priorities` · medium · 15-20 min

- **Spec:** The ISR is `isr: &mut Vec<u8>`, the in-service vectors with the innermost last. Frozen wf(s): every vector >= 32, and priority classes (v >> 4) strictly increase along s (pairwise i < j). `fn try_deliver(isr, v: u8) -> bool` accepts iff v >= 32 and (isr is empty or class(v) > class(last)), and then pushes v; otherwise the stack is unchanged. `fn eoi(isr) -> Option<u8>` pops the innermost (None iff empty). Both preserve wf. The frozen `proof fn depth_bound(s) requires wf(s) ensures s.len() <= 14` bounds the nesting depth.
- **Constructs:** Vec push/pop with a pairwise forall predicate, by (bit_vector) for 2 <= v >> 4 <= 15, induction lemma (class(s[i]) >= i + 2)
- **Notes:** Draft probe p7_tier.rs: depth_bound with an empty body fails. The exec ops are light; the induction for depth_bound (via class(s[i]) >= i + 2 plus class <= 15) is the main work. Named subset: no TPR/PPR, no level-triggered IRR.

#### M256 · O(1) scheduler priority bitmap

`o1_scheduler_bitmap` · medium · 15-20 min

- **Spec:** `struct RunQueue { bitmap: u64, queues: Vec<Vec<u16>> }` has 64 priorities (lower = more urgent) and frozen wf: queues.len() == 64 and bit(bitmap, p) <==> queues[p].len() > 0 for all p < 64. `fn enqueue(&mut self, p: usize, t: u16)` appends t to queue p. `fn pick_next(&mut self) -> Option<(usize, u16)>` returns None iff all queues are empty. Some((p, t)) means queue p was nonempty, every q < p was empty, t == old queues[p][0], queue p becomes old.subrange(1, ..), and the other queues are unchanged. Both preserve wf.
- **Constructs:** trailing_zeros spec, by (bit_vector) set/clear-bit lemmas with forall, nested Vec mutation (qs[p].push, remove(0)), struct well_formed predicate
- **Notes:** This is the Linux 2.6 O(1) / RT-class sched_find_first_bit scheme. The trailing_zeros spec and IndexMut push/remove were re-probed by the reviewer (r3_misc.rs), and the set-bit lemma was probed in draft p8.rs. The trap is clearing the bit only when the queue empties. std::mem::replace is unsupported.

#### M257 · Consuming an adversarial avail ring

`vhost_avail_ring_consume` · medium · 10-15 min

- **Spec:** This is the device (vhost) side of a split virtqueue with QSZ = 8. The inputs are `ring: &Vec<u16>` (len 8), `avail_idx: u16` (written by the guest, arbitrary) and `last_avail: u16`, plus Ghost(l): nat with last_avail == l % 65536. Let n = (avail_idx - last_avail) mod 65536 (int). `fn consume(ring, avail_idx, last_avail, Ghost(l)) -> (r: Result<(Vec<u16>, u16), Errno>)` returns Err(EIO) iff n > QSZ or some k < n has ring[(l + k) % 8] >= QSZ. Ok((heads, new_last)) means heads.len() == n, heads[k] == ring[(l + k) % 8] and heads[k] < QSZ for each k, and new_last == (l + n) % 65536 (the index that refines the unbounded counter l + n).
- **Constructs:** u16 wrapping_sub/wrapping_add, % 8 slot indexing, Ghost nat counter linked to a free-running u16 index, validation loop, Result
- **Notes:** This is vhost_get_vq_desc's 'Guest moved avail index' check (the subtraction must be wrapping, not a signed or u64 comparison) plus head range validation. The guest is adversarial, so there is no honest-driver precondition. The reviewer's tier probe (r6_ring.rs) shows that the slot arithmetic ((x % 65536) % 8 == x % 8) is automatic. The work is the loop invariant linking last_avail.wrapping_add(k) to (l + k) % 65536 and the all-heads-valid / first-bad-head cases of the Err iff.

#### M258 · virtio descriptor chain validation

`virtio_descriptor_chain` · medium · 15-20 min

- **Spec:** `struct Desc { addr: u64, len: u32, flags: u16, next: u16 }` is guest-written and arbitrary; desc.len() == QSZ = 8, and guest memory is [0, GMEM). The frozen spec fn walk(desc, head, i) gives the i-th index of the chain, following next while flags & NEXT. The frozen chain_ok(desc, head, k) holds when the chain has exactly k descriptors (the (k-1)-th lacks NEXT) with 1 <= k <= QSZ, every index visited is < QSZ, every [addr, addr+len) is within [0, GMEM) in int, and no device-readable descriptor follows a device-writable one. `fn validate_chain(desc: &Vec<Desc>, head: u16) -> Option<usize>`: Some(k) ==> chain_ok(desc, head, k), and None ==> forall k: !chain_ok(desc, head, k).
- **Constructs:** recursive spec over an index function, bounded loop (loop detection by counting to QSZ), overflow-safe range check, phase flag (seen_write) in the invariant
- **Notes:** Named subset: NEXT = 1, WRITE = 2, no INDIRECT. The None clause rules out always returning None. The trap is that a looping chain must be rejected after QSZ steps, as Linux's 'Looped descriptor' check does. The SKELETON gives the invariant 'the first i entries of the walk are valid and seen_write records whether one was writable'.

#### M259 · IOMMU: DMA reaches only mapped pages

`iommu_dma_range_check` · medium · 15-20 min

- **Spec:** `table: &Vec<Option<(u64, u8)>>` with len 16 maps an IOVA page to (frame, perms), with READ = 1 and WRITE = 2. `fn translate(table, iova: u64, write: bool) -> Option<u64>` returns Some(frame*4096 + iova%4096) iff iova/4096 < 16 and the page is mapped with the needed permission (translate_spec frozen). `fn dma_ok(table, iova: u64, len: u64, write: bool) -> (r: bool)` ensures r <==> (len > 0 && forall|a: int| iova <= a < iova + len ==> translate_spec(table, a, write) is Some). The spec is per byte; the implementation must check per page (at most 16 iterations, not len).
- **Constructs:** page arithmetic with / and % (vstd div_mod lemmas), loop over pages with an all-checked invariant, by (bit_vector) on perm bits, a witness byte for the reject direction
- **Notes:** Reviewer probes: per page ==> per byte is automatic (r4_tier.rs), but the reject direction is not (r5_iommu.rs). When page p in [iova/4096, (iova+len-1)/4096] is unmapped, the learner exhibits the byte max(iova, p*4096) and proves it lies in range with a/4096 == p. Traps: the last page is (iova+len-1)/4096, not (iova+len)/4096; iova + len can overflow u64 and must be handled before the page loop (e.g. reject when iova/4096 >= 16 or len > 16*4096). A trivial `false` fails the iff.

#### M260 · ELF PT_LOAD header checks

`elf_phdr_validation` · medium · 15-20 min

- **Spec:** `#[derive(Clone, Copy)] struct Phdr { p_offset, p_vaddr, p_filesz, p_memsz: u64, p_flags: u32 }`. `fn validate_phdrs(ph: &Vec<Phdr>, file_len: u64) -> bool` iff the frozen valid(ph, file_len) holds. Per segment, all in int: 0 < p_memsz, p_filesz <= p_memsz, p_offset + p_filesz <= file_len, p_vaddr + p_memsz <= TASK_SIZE, p_vaddr % 4096 == p_offset % 4096, and not both PF_W and PF_X. Pairwise for i < j: round_up(p_vaddr_i + p_memsz_i, 4096) <= round_down(p_vaddr_j, 4096), i.e. ascending and non-overlapping at page granularity.
- **Constructs:** overflow-safe sums and rounding, % congruence, pairwise property from adjacent checks (transitivity), flag bits
- **Notes:** Named ELF subset in the GOAL: PT_LOAD only. The exec code checks adjacent pairs and proves the pairwise spec. The adjacent-to-pairwise step echoes M06, but over page-rounded ranges, and the order of checks matters: p_vaddr + p_memsz must be bounded by TASK_SIZE before rounding up, or the round-up overflows. W^X rejection here is a load-time header check, unlike topic 12's page-table W^X. The hard elf_loader_image problem builds on valid.

#### M261 · KVM memslot insertion and gfn -> hva

`kvm_set_memslot` · medium · 15-20 min

- **Spec:** `struct Slot { base_gfn: u64, npages: u64, uaddr: u64 }` with frozen wf(slots): every uaddr % 4096 == 0, npages > 0, uaddr + npages*4096 <= TASK_SIZE and base_gfn + npages <= 2^52 (all int); guest gfn ranges pairwise disjoint; host ranges pairwise disjoint (a frozen isolation policy, stricter than KVM). `fn set_memslot(slots: &mut Vec<Slot>, new: Slot) -> Result<(), Errno>` requires wf(old) and old.len() < 32. It returns EINVAL if new breaks a per-slot condition, else EEXIST if new's gfn range overlaps an existing slot's, else EPERM if its host range overlaps one; on Err the slots are unchanged, and on Ok final == old.push(new). wf holds after. `fn gfn_to_hva(slots: &Vec<Slot>, gfn: u64) -> Option<u64>`: Some(h) ==> some slot i contains gfn and h == uaddr_i + (gfn - base_i)*4096; None ==> no slot contains gfn.
- **Constructs:** overflow-safe validation of untrusted u64 fields (npages*4096 bounded before multiplying), overlap-check loop whose invariant extends a pairwise predicate to a push, linear search with exists witness and not-found invariant, &mut Vec
- **Notes:** Reshaped from the draft's lookup plus injectivity lemma. The reviewer's probe (r4_tier.rs) shows the no-aliasing lemma verifies with an empty body, so it gave no work. It may stay in the spec as a frozen, already-proved corollary showing why the host-disjointness policy gives isolation. The work is the KVM_SET_USER_MEMORY_REGION checks: the per-slot overflow traps (uaddr + npages*4096 in u64) and preserving the two pairwise disjointness facts across push. The GOAL names the EPERM host-overlap rule as frozen policy, not KVM behaviour.

#### H140 · readv-style iovec gather

`readv_iovec_gather` · hard · 45-90 min

- **Spec:** Using frozen UserMem, `fn gather(um: &UserMem, iov: &Vec<(u64, u64)>) -> (r: Result<Vec<u8>, Errno>)` returns EINVAL if iov.len() > UIO_MAXIOV = 1024 or the total length (int sum) > MAX_RW_COUNT = 0x7fff_f000; else EFAULT if any segment fails access_ok. Both checks happen before any copying. Otherwise it copies segments in order and stops at the first faulting byte. With frozen spec fn flat_addrs(iov): Seq<int> (all addresses in order, len == total), Ok(out) means out.len() <= total, byte(flat_addrs[k]) == Some(out[k]) for k < out.len(), and out.len() < total ==> byte(flat_addrs[out.len()]) == None. If total > 0 and the very first byte faults, it returns Err(EFAULT) instead of Ok(empty), so Ok(out) with total > 0 implies out.len() > 0.
- **Constructs:** overflow-safe running sum over untrusted lengths, recursive Seq spec over a Vec of pairs, nested loops with a flattened-index invariant, early exit on fault, Result
- **Milestones:**
  1. flat_addrs(iov[..i+1]) == flat_addrs(iov[..i]) + the address range of segment i (push lemma)
  2. the running total stays <= MAX_RW_COUNT, so the u64 sum never overflows, given that each step checks len <= MAX_RW_COUNT - total
  3. inner-loop invariant: out == the gather of the first i segments plus j bytes of segment i
  4. a fault at (segment i, offset j) is the byte at flat index out.len()
- **Notes:** Solution path: validate in one loop (sum + access_ok), then a nested copy loop with the invariant out.len() == len(flat(iov[..i])) + j, and prove the push lemma by unfolding flat_addrs once. The frozen subset rejects over-long totals instead of truncating them as Linux import_iovec does, and the GOAL says so. This differs from copy_from_user in the untrusted length sum and the flattened two-level index.

#### H141 · Descriptor tables with shared open-file refcounts

`fd_refcounts_two_processes` · hard · 1-1.5 h

- **Spec:** `struct Kernel { fds: Vec<Vec<Option<u32>>>, refc: Vec<u32> }` has 2 processes x NOFILE = 8 slots and NFILE = 8 open files. The frozen wf: the shapes are right, every entry is < NFILE, and refc[f] == count(fds[0], f) + count(fds[1], f) for all f. The exec ops preserve wf and have frozen functional contracts. sys_open(pid) takes the lowest file with refc 0 (ENFILE if none) and the lowest free fd (EMFILE). sys_close(pid, fd) returns EBADF for a bad fd. sys_dup2(pid, old, new) returns EBADF for a bad fd; old == new is a no-op; otherwise it closes new, then installs. send_fd(from, fd, to) puts the same open file at the lowest free fd of the other process (SCM_RIGHTS). On Err the state is unchanged. The frozen safety lemma: wf ==> every referenced file has refc > 0, so a file is never freed while a descriptor points at it.
- **Constructs:** recursive count spec over Seq<Option<u32>>, a count-after-update lemma (broadcast group), nested Vec mutation, refcount overflow bound, errno precedence
- **Milestones:**
  1. count(s.update(i, x), f) == count(s, f) - [s[i] == Some(f)] + [x == Some(f)]
  2. count(s, f) <= s.len(), so refc <= 16 and the u32 increment never overflows
  3. wf is preserved by a single slot update with the matching refc adjustment (used by every op)
  4. the lowest-free search returns a slot with all lower slots occupied (reuse of the F_DUPFD idea)
- **Notes:** Solution path: prove the count-update lemma once by induction and expose it as a broadcast lemma. Then every op is one or two slot updates followed by refc +/- 1, and dup2 is close-then-install. The safety lemma follows from wf in a few lines. wf is given because the hard part is the counting, not finding the invariant. Use well_formed requires/ensures, not type_invariant (re-probed: &mut field mutation is rejected). These are open-file refcounts; topic 12 owns page/frame refcounts.

#### H142 · Process table: fork, exit, wait, reparent to init

`process_table_reparenting` · hard · 1-1.5 h

- **Spec:** There are NPROC = 8 slots of `struct Proc { state: PState /*Free|Running|Zombie*/, parent: usize, code: i32 }`, with pid = slot index and pid 0 = init. Frozen ops: fork(cur) needs cur Running; it takes the lowest Free slot and sets parent = cur (EAGAIN if none). exit(cur, code) needs cur Running and cur != 0; it makes cur a Zombie with code and reparents every child of cur to 0. wait(cur) reaps the lowest-pid Zombie child (sets it Free and returns Ok(Some((pid, code)))); it returns Ok(None) if cur has non-Free children but no zombie, and ECHILD if cur has no children. The frozen safety predicate: init is Running and every non-Free pid != 0 has a parent < NPROC that is Running. The learner writes closed spec fn inv and proves that each op preserves it and that inv ==> safety.
- **Constructs:** learner-found inductive invariant, enum state in a Vec<struct>, reparenting loop with invariant, lowest-index search, Result<Option<_>>
- **Milestones:**
  1. inv includes: a Zombie has no non-Free children, and parent indices are < NPROC
  2. after the reparent loop of exit, no slot has parent == cur, and every other field is unchanged
  3. reaping a Zombie child keeps safety because that zombie has no children
  4. fork's new slot was Free, so no non-Free process had it as a parent
- **Notes:** Solution path: inv = safety + 'Zombies have no non-Free children'. exit's loop invariant is 'slots < i have parent != cur; all slots differ from old only in parent, and only where old parent == cur'. Safety only: wait never blocks and returns Ok(None). Verus has no processes topic, so this belongs here.

#### H143 · virtqueue driver: driver xor device ownership

`virtqueue_driver_ownership` · hard · 1-2 h

- **Spec:** A split-virtqueue driver with QSZ = 8 single-descriptor buffers: `struct Virtq { desc: Vec<Desc>, free: Vec<u16>, avail: Vec<u16>, avail_idx: u16, last_used: u16, dev_owned: Vec<bool> }`. The frozen views are driver_owned() = the set of free entries and device_owned() = { i | dev_owned[i] }. add_buf(addr, len, write) -> Option<u16> takes a free descriptor, writes it, publishes it in avail[avail_idx % 8] and bumps avail_idx (wrapping); the head was driver-owned before and is device-owned after. get_used(used: &Vec<(u16, u32)>, used_idx: u16) -> Result<Option<(u16, u32)>, Errno> receives device-supplied, arbitrary values. It returns Ok(None) if used_idx == last_used. It returns Err(EIO) with the state unchanged if the id at used[last_used % 8] is >= QSZ or not device-owned. Otherwise the id moves back to the free list and last_used increments. The learner writes inv. Every op ensures the frozen safety: driver_owned and device_owned are disjoint, their union is {0..QSZ}, and desc entries change only at indices that were driver-owned.
- **Constructs:** learner-found struct invariant (distinct free list, set-vs-Vec length), Set views, u16 wrapping indices, validation of adversarial device input, &mut self ops
- **Milestones:**
  1. the free list has distinct entries < QSZ, so its set has free.len() elements
  2. free.len() + |device_owned| == QSZ
  3. popping the free list moves exactly one index from driver_owned to device_owned
  4. a rejected used id (out of range or not in flight) leaves every view unchanged, so a malicious device cannot cause a double free
- **Notes:** Solution path: inv = shapes + distinct free entries + (i in free <==> !dev_owned[i]) for all i < QSZ. Both ops are a pop/push on free plus one dev_owned flip; the Set-cardinality milestone is the main proof effort. The device is adversarial, as in confidential-computing hardening of virtio drivers. This is the driver side; vhost_avail_ring_consume is the device side and teaches index validation, not ownership. Named subset: no chains, no INDIRECT, no EVENT_IDX.

#### H144 · ELF loader: copy segments and zero bss

`elf_loader_image` · hard · 1-2 h

- **Spec:** Given `ph: &Vec<Phdr>` and `file: &Vec<u8>`, it requires the frozen valid(ph, file.len()) from the PT_LOAD-checks problem, plus p_vaddr + p_memsz <= IMG_LEN = 65536 for every segment. `fn load(ph, file) -> (mem: Vec<u8>)` ensures mem.len() == IMG_LEN and, for every a < IMG_LEN, mem[a] == image_byte(ph, file, a). The frozen image_byte is defined by recursion over the segment list, taking the last segment containing a. It is file[p_offset + (a - p_vaddr)] if a is in [p_vaddr, p_vaddr + p_filesz) of that segment, 0 if a is in its [p_vaddr + p_filesz, p_vaddr + p_memsz) (bss), and 0 outside every segment.
- **Constructs:** recursive segment-lookup spec, nested copy loops over Vec<Phdr>, vec![0u8; n], disjointness lemma derived from page-rounded ordering, int vs usize index arithmetic
- **Milestones:**
  1. valid ==> byte-level disjointness: at most one segment contains a given address (from the page-rounded ascending order)
  2. partial_image(i, a), the image using only segments < i, satisfies partial_image(ph.len(), a) == image_byte(ph, file, a)
  3. inner-loop invariant: after copying j bytes of segment i, mem agrees with partial_image(i+1, a) on [vaddr_i, vaddr_i + j) and with partial_image(i, a) elsewhere
  4. bss and gap bytes are 0 because mem starts as vec![0u8; IMG_LEN] and copies never touch them
- **Notes:** Solution path: start from vec![0; IMG_LEN] (probed), copy p_filesz bytes per segment, and prove the outer invariant mem[a] == partial_image(i, a) using the uniqueness lemma. image_byte is recursive (last containing segment), not choose, to avoid trigger trouble. The draft's separate byte-disjointness requires was removed because it follows from valid; it is now milestone 1.

#### H145 · IOMMU domains: map, unmap, isolation

`iommu_domain_isolation` · hard · 1-2 h

- **Spec:** There are two devices, each with an IOMMU table (a Vec of 16 Option<(frame: u64, perm: u8)>), and `owner: Vec<Owner>` of NFRAMES = 32 with Owner = Kernel | Free | Dev(d). Frozen ops: dma_map(dev, pg, frame, perm) returns EINVAL if pg >= 16 or frame >= 32, EEXIST if pg is mapped, EPERM if owner[frame] is not Free, and otherwise maps and sets owner[frame] = Dev(dev). dma_unmap(dev, pg) returns EINVAL if unmapped, and otherwise clears the entry and sets owner[frame] = Free. dma_access(dev, iova, len, write) -> bool has the per-byte contract of the DMA range-check problem. Frozen safety: for every d and pg, table[d][pg] == Some((f, _)) ==> f < 32 and owner[f] == Dev(d); and dma_access(dev, ...) true ==> every byte of the range translates into a frame owned by Dev(dev), never Kernel, Free or the other device. The learner writes inv.
- **Constructs:** learner-found invariant with a reverse-map (each Dev-owned frame is mapped by exactly one entry), two-table state with an ownership Vec, reuse of page arithmetic, Result errnos
- **Milestones:**
  1. inv: owner[f] == Dev(d) ==> exactly one pg with table[d][pg] mapping f, and no entry of the other table maps f
  2. dma_map preserves inv because the frame was Free and so mapped nowhere
  3. dma_unmap preserves safety: the frame it frees is mapped nowhere else
  4. the translate lemma: a permitted access lands in a frame owned by the device
- **Notes:** Solution path: inv = forward safety + 'a Free or Kernel frame appears in no table' + 'at most one mapping per frame'. Each op changes one table entry and one owner entry. It differs from the medium IOMMU problem because the table now changes, so isolation is an invariant, not a check. The frozen policy maps a frame at most once.

#### H146 · Hypervisor isolation with grant tables

`xen_grant_table_isolation` · hard · 1-2 h

- **Spec:** A spec-level state machine for two domains A and B in the Xen grant-table v1 subset. State { owner: Map<nat, Dom>, grants: Map<(Dom, nat), Grant { frame, grantee, readonly, mapped_at: Option<nat> }>, p2m: Map<(Dom, nat), (nat, bool)>, mem: Map<nat, u8> }. The frozen transitions are spec fns: grant_access (the granter must own the frame); map_grant (by the grantee, on an unmapped grant, at a free gfn; installs (frame, !readonly)); unmap_grant; end_access (only if not mapped, else a stutter that models EBUSY); guest_write(d, gfn, v) (needs a writable p2m entry and sets mem[frame]). Frozen safety: for every reachable state s and every guest_write step s -> s2 by d, any frame f with s2.mem[f] != s.mem[f] is owned by d or is the frame of an active non-readonly grant to d. The learner writes Inv and proves init ==> Inv, Inv && next ==> Inv', and Inv ==> safety.
- **Constructs:** plain struct + spec fn state machine (no state_machine! macro), Map with tuple keys and struct update, learner-found inductive invariant, per-transition preservation lemmas
- **Milestones:**
  1. Inv: every p2m entry (d, gfn) -> (f, w) is either d's own frame or backed by the unique grant to d whose mapped_at == Some(gfn), with w == !readonly
  2. end_access preserves Inv because it requires mapped_at == None
  3. map_grant/unmap_grant preserve Inv (they move one grant's mapped_at and one p2m entry together)
  4. Inv ==> write-isolation safety
- **Notes:** Solution path: state the Inv above plus 'owner is defined on every frame used in p2m'. Each preservation lemma is a short case split, since the transitions are one-line struct updates (probed in draft p10.rs). Most of the time goes into finding Inv. The state_machine! macro was re-probed and fails under --no-cheating, so this machine is written by hand. Named subset: v1 grants, GNTMAP_readonly, one mapping per grant, no transfer/copy ops. Unlike kvm_set_memslot, sharing here is intentional and controlled, and isolation is an inductive property.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| basic exec/spec: overflow-safe range check, checked_add spec, i32 -> usize cast after sign check, enum Errno + Result, Vec::set via &mut with old/final | yes | Draft p1_basic.rs: 8 verified. Re-verified by the reviewer in r3_misc.rs: `fn access_ok(addr: u64, len: u64) -> (r: bool) ensures r <==> addr as int + len as int <= TASK_SIZE as int { len <= T && addr <= T - len }` verified, with `spec const TASK_SIZE: u64 = ...;` (non_snake_case warning only) |
| spec const / exec const used in spec | yes | `spec const TASK_SIZE: u64 = 0x0000_8000_0000_0000u64;` referenced in an ensures (reviewer r3_misc.rs, 8 verified, 0 errors). `pub const PAGE: u64 = 4096;` usable in ensures (draft p2_bits.rs) |
| u16 wrapping_sub / wrapping_add specs | yes | Re-verified in r3_misc.rs: `fn pend(a: u16, l: u16) -> (r: u16) ensures r as int == (a as int - l as int) % 65536 { a.wrapping_sub(l) }`. Also r6_ring.rs: `(last.wrapping_add(k) % 8) as usize` ensures `s as int == ((last as int + k as int) % 65536) % 8`, verified |
| u16 ring slot arithmetic is automatic (tier note) | yes | r6_ring.rs: `proof fn auto_try(x: int) requires x >= 0 ensures (x % 65536) % 8 == x % 8 { }` verifies with an EMPTY body. `use vstd::arithmetic::div_mod::lemma_mod_mod; lemma_mod_mod(x, 8, 8192);` also works. So ring-slot arithmetic is never the hard part of a problem |
| by (bit_vector) on masks, shifts, field extraction (page round-up, preempt_count fields, signal masks) | yes | Draft p2_bits.rs: page round-up and preempt_count field lemmas. Reviewer r4_tier.rs: sig_block body `(blocked \| set) & !((1u64 << 8u64) \| (1u64 << 18u64))` with `assert(forall\|i: u64\| i < 64 ==> (#[trigger] bit(r, i) <==> ...)) by (bit_vector) requires r == (blocked \| set) & ...;` verified |
| bridging exec wrapping ops into bit_vector | yes | Draft p3b.rs: bit_vector `requires d as int == (if a >= b { a - b } else { a - b + 0x1_0000_0000_0000_0000int })` accepted. A plain SMT assert of a truncating cast of a negative int fails |
| u64::trailing_zeros spec (lowest set bit) | yes | Re-verified in r3_misc.rs: `fn lowest(x: u64) -> (r: u32) requires x != 0 ensures r < 64, bit(x, r as u64), forall\|j: u64\| j < r ==> !bit(x, j) { x.trailing_zeros() }` with `spec fn bit(b: u64, i: u64) -> bool { (b >> i) & 1u64 == 1u64 }` verified |
| bit_vector with forall + spec fn inside (set bit keeps other bits) | yes | Draft p8.rs set_bit: `assert(bit(r, i) && forall\|j: u64\| j < 64 && j != i ==> #[trigger] bit(r, j) == bit(b, j)) by (bit_vector) requires r == b \| (1u64 << i), i < 64;` verified |
| #[verifier::type_invariant] + use_type_invariant (read-only methods) | yes | Draft p4c.rs: `#[verifier::type_invariant] spec fn inv(self) -> bool`, `proof { use_type_invariant(self); }` verified |
| type_invariant struct mutated through &mut self | **no** | Re-verified in r2_tinv.rs: `fn clear(&mut self, i: usize) { proof { use_type_invariant(&*self); } self.slots.set(i, None); }` gives "error: this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind" |
| type_invariant struct updated by value (destructure + rebuild) | yes | Draft p4d.rs: `fn clear(self, i: usize) -> (r: Self) { proof { use_type_invariant(&self); } let FdTable { slots, refc, ghost_files } = self; let mut slots = slots; slots.set(i, None); FdTable { slots, refc, ghost_files } }` verified |
| tracked struct + Tracked<T>/Ghost<T> parameters | yes | Draft p4c.rs: `tracked struct DescToken { ghost idx: nat }`, `fn submit(Tracked(t): Tracked<DescToken>, Ghost(g): Ghost<nat>) -> (r: Tracked<DescToken>)` verified |
| closures with ensures, f.requires/f.ensures | yes | Draft p4c.rs: closure with ensures passed to `fn apply<F: Fn(u64) -> bool>(f: F, x: u64) requires f.requires((x,)) ensures f.ensures((x,), r)` verified (not used by any entry) |
| state_machine! macro (verus_state_machines_macros) | **no** | Re-verified in r1_sm.rs: `use verus_state_machines_macros::state_machine;` with a minimal state_machine!{ X { fields { pub n: int } init!{..} transition!{..} #[invariant] .. #[inductive(..)] .. } }. Without --no-cheating: "2 verified, 0 errors". With --no-cheating: "error: external_body/assume_specification not allowed with --no-cheating", originating in the macro. Draft: `use state_machines_macros::state_machine;` is E0432 unresolved. tokenized_state_machine! was not re-probed and is assumed to behave the same |
| plain spec-level state machine: struct with Map fields (tuple keys), struct-update syntax, enum Dom | yes | Draft p10.rs: `pub struct St { pub owner: Map<nat, Dom>, pub grants: Map<nat, Grant>, pub ept: Map<(Dom, nat), (nat, bool)> }`, `s2 == St { ept: s.ept.remove((d, g)), ..s }`, inductive step proof verified |
| broadcast proof fn + broadcast group + broadcast use | yes | Draft p6.rs: `broadcast proof fn count_bound(..) ensures #[trigger] count(s, f) <= s.len()`, `broadcast group kern_lemmas { count_bound }`, `broadcast use kern_lemmas;` verified |
| vstd::atomic_ghost struct_with_invariants (concurrency) | yes | Draft p6.rs: `use vstd::atomic_ghost::*;` + struct_with_invariants!{ ... AtomicBool<_, (), _> ... } compiles under --no-cheating. Not used in this topic (concurrency is topic 08) |
| Vec<struct> with #[derive(Clone, Copy)] field access in exec and spec | yes | Draft p6.rs: `struct Phdr { off: u64, filesz: u64, vaddr: u64, memsz: u64, flags: u32 }`, `p[i].filesz <= p[i].memsz` ensures `r <==> p@[i as int].filesz <= p@[i as int].memsz` |
| nested Vec mutation (run queues), IndexMut on Vec<Vec<u16>> | yes | Re-verified in r3_misc.rs: `fn enq(qs: &mut Vec<Vec<u16>>, p: usize, t: u16) ... ensures final(qs)@[p as int]@ == old(qs)@[p as int]@.push(t), forall\|k\| k != p ==> final(qs)@[k] == old(qs)@[k] { qs[p].push(t); }` verified. std::mem::replace is NOT supported (draft) |
| Vec::remove(0) spec, vec![0u8; n] | yes | Re-verified in r3_misc.rs: `fn deq(q: &mut Vec<u16>) -> (t: u16) ensures t == old(q)@[0], final(q)@ == old(q)@.subrange(1, old(q)@.len() as int) { q.remove(0) }` verified. vec![0u8; n] ensures all zeros (draft p11.rs) |
| vstd::arithmetic::div_mod lemmas, exec / and % by 4096 | yes | Re-verified in r3_misc.rs: `use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_div_is_ordered};`, calls `lemma_fundamental_div_mod(x, 4096); lemma_div_is_ordered(x, x + 1, 4096);` and `(a / 4096, a % 4096)` ensures `r.0 * 4096 + r.1 == a, r.1 < 4096`, verified |
| tier probe: APIC depth bound lemma is not automatic | yes | Draft p7_tier.rs: `proof fn depth_bound(s: Seq<u8>) requires strictly_inc(s) ensures s.len() <= 16 { }` -> postcondition not satisfied |
| tier probe: KVM no-aliasing lemma is automatic (draft's 'domain content' lemma) | yes | r4_tier.rs: `proof fn no_alias(sl: Seq<Slot>, i, j, g1, g2) requires wf(sl), contains(sl[i], g1), contains(sl[j], g2), g1 != g2 ensures hva(sl[i], g1) != hva(sl[j], g2) { }` verifies with an EMPTY body, because a product with the constant 4096 is linear. A sanity probe adding `, false` to the ensures fails, which confirms the probe really checks. kvm_memslot was reshaped as a result |
| tier probe: IOMMU per-page => per-byte lemma is automatic, converse is not | yes | r4_tier.rs: `dma_ok(per-page forall over iova/4096..=(iova+len-1)/4096) ==> forall a in [iova, iova+len): mapped(t, a/4096)` verifies with an EMPTY body. r5_iommu.rs: the converse (per-byte forall ==> page p in range mapped) fails with an empty body ('postcondition not satisfied'): it needs a witness byte max(iova, p*4096). iommu_dma_range_check was reshaped to an iff spec stated per byte |

**Open questions for the topic pilot:**

- Concurrency: the brief suggests a spinlock or ticket lock. vstd::atomic_ghost struct_with_invariants compiles under --no-cheating (draft probe), but BUILD_SPEC gives locks to Verus topic 08, so this catalog leaves them out. Should topic 21 get an IRQ-safe lock problem (spin_lock_irqsave combining preempt_count with an atomic lock), or does that stay in 08?
- state_machine! (and presumably tokenized_state_machine!) expands to external_body and fails the checker's --no-cheating; the reviewer re-confirmed this. Is a hand-written spec-fn state machine the convention for every Verus protocol/OS topic, or should tools/check.py exempt macro-generated items (a spec-change decision)?
- #[verifier::type_invariant] structs cannot be mutated through &mut self at this Verus version (re-confirmed). Should Verus topics adopt the by-value fn op(self) -> Self style for type-invariant problems, or keep well_formed predicates as this catalog does?
- TASK_SIZE is now the real x86-64 TASK_SIZE_MAX, 0x7fff_ffff_f000, instead of the draft's 2^47. Confirm that topic 12 (page tables) uses the same constant, so the two topics agree.
- mmap_argument_check freezes a simplified error-precedence order, not Linux's exact do_mmap order. Is a documented simplified order acceptable?
- Dropped candidate (kept dropped): array_index_nospec, the Spectre-v1 branch-free mask. The spec cannot rule out a branching implementation unless the exec expression is frozen. Re-add it as an easy lemma over a frozen mask spec fn if a Spectre problem is wanted, perhaps in topic 15.

<details><summary>Reviewer's changes to the draft</summary>

- kvm_memslot_translation is reshaped into kvm_set_memslot. The reviewer's probe showed that the draft's 'domain content' no-aliasing lemma verifies with an EMPTY body, because multiplying by 4096 is linear. The medium now centres on the KVM_SET_USER_MEMORY_REGION checks: per-slot overflow validation, EEXIST/EPERM overlap checks, and preserving the pairwise disjointness predicate across push. gfn_to_hva is kept.
- iommu_dma_range_check is reshaped. The reviewer's probe showed that the per-page => per-byte lemma is automatic, while the converse is not. dma_ok is now specified as an iff stated per byte (what is meant), the implementation must check per page, and the learner proves the reject direction with a witness byte. Overflow note added for iova + len.
- virtio_avail_ring_indices is replaced by vhost_avail_ring_consume. The draft required an honest driver (published.len() <= l + 8 and ring contents matching a ghost history), which violates the topic's own adversarial-guest rule. The new spec takes arbitrary avail_idx and ring entries and returns EIO for an index jump > QSZ (vhost's 'Guest moved avail index' check) or an out-of-range head. The reviewer's probe showed that ring-slot arithmetic is automatic, so the tier drops to 10-15 min.
- copy_from_user_partial and readv_iovec_gather: `out[k] == byte(..).unwrap()` is changed to `byte(..) == Some(out[k])`. unwrap of None is an arbitrary value, so the old spec did not pin the bytes down.
- readv_iovec_gather: UIO_MAXIOV is now an EINVAL check instead of a precondition (the user is adversarial), and the rule 'total > 0 and Ok implies out.len() > 0' is made explicit.
- strncpy_from_user: the draft's note required count <= USER_LEN. That is replaced by an invariant-based overflow argument (every address >= USER_LEN faults, so src + i <= USER_LEN), and the EFAULT clause is kept.
- TASK_SIZE is changed from 2^47 to the real x86-64 TASK_SIZE_MAX, 0x7fff_ffff_f000, so the domain constant is accurate.
- mmap_argument_check: the Ok-side alen and the ENOMEM overflow condition are now specified as an int ceiling, independent of the mask, so the solution must bridge mask and int by bit_vector and is not a transcription of mmap_errno.
- elf_loader_image: the separate byte-disjointness precondition is removed, since it follows from valid's page-rounded ordering, and deriving it is now milestone 1. The inner-loop milestone is corrected to refer to partial_image(i+1).
- iommu_domain_isolation: an EINVAL range check is added for pg/frame, and the safety now requires f < 32. The first milestone states the cross-device exclusion explicitly.
- process_table_reparenting: the safety now includes parent < NPROC. The Zombie-children invariant now says 'non-Free children', and the exit loop invariant is made precise.
- fd_refcounts_two_processes: 'state unchanged on Err' and 'lowest file with refc 0' are added, and the time is tightened to 1-1.5 h (wf is given).
- Order: the avail-ring medium now comes before the descriptor-chain medium because it is lighter.
- features_checked: the reviewer re-ran state_machine! (fails under --no-cheating, passes without it), type_invariant &mut mutation (rejected), trailing_zeros, wrapping_sub, Vec::remove, IndexMut push, div_mod imports, spec const and access_ok, and added tier probes for the KVM lemma, the IOMMU lemma, the u16 ring arithmetic and sig_block. The probes are in /private/tmp/claude-501/-Users-psixyzt-code-learn-fv-mini-ex/ddbeac06-29d7-4ce7-87d4-522fbd965e93/scratchpad/catalog/verus_21/ (r1_sm.rs, r2_tinv.rs, r3_misc.rs, r4_tier.rs, r4b.rs, r5_iommu.rs, r6_ring.rs).
- Counts are unchanged: 3 easy, 12 medium, 7 hard. Topic 21 absorbs no existing problems. Checked against verus/INDEX.md: no duplicates (elf_phdr_validation reuses the M06 adjacent-to-pairwise idea, but over page-rounded ranges with overflow ordering).

</details>

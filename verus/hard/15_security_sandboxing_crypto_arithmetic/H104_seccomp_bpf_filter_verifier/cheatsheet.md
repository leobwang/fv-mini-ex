# H104 · Seccomp classic-BPF filter verifier: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037), `u8`/`u32`/`u64`/`usize`, `Vec` and `v@`, `spec fn`, `proof fn`, enums with
`is` and `->` (`r is Some`, `s[pc]->Hop_0`), `(fuel - 1) as nat`. **New here:** an exec `match`
that mirrors a spec `match`, the 32-bit `usize` overflow check, a checker loop whose `false` exit
needs the failing entry as a witness, instantiating a `forall` from a `requires` by asserting its
trigger term, and an interpreter proof by induction whose hypothesis says the fuel covers the
instructions left, `fuel >= prog.len() - pc`.

**Symbols.** *Classic BPF* (cBPF) is the small bytecode that Linux's seccomp runs on each system
call; the filter's verdict says whether the call is allowed. *seccomp_data* is the 64-byte input
(syscall number, architecture, instruction pointer, six arguments; the last seven are 64-bit and
take two words each), here `data`, 16 `u32` words; a byte offset `k` names word `k / 4`. **A** is the accumulator, **M** (`mem`) the 16-word scratch
memory, **pc** the index of the next instruction. `step(prog, data, pc, a, mem)` runs one
instruction: `Step::Halt(k)` for `Ret(k)`, `Step::Fault` (pc outside `prog`, an unaligned load or
one at or past the end of `data`, an `M` index past `mem`), or `Step::Next(pc', A', M')`. A jump
that skips `j` goes to `pc + 1 + j`; the kernel's `pc += j` means the same, because its `pc` was
already incremented. `run(…, fuel)` repeats
`step` at most `fuel` times: `Some(k)` on a `Ret`, `None` on a fault or when the fuel runs out.
`insn_ok(n, pc, i)` is the static check of instruction `i` at index `pc` of an `n`-instruction
program, and `wf(prog)` is the whole check: 1 to 4096 instructions, the last a `Ret`, every
`insn_ok`. In the guide, a *hop list* `s: Seq<Op>` is a toy program (`Emit(k)` moves on, `Hop(k)`
skips `k` cells, `End` stops); `mv(s, pc)` is one move (`Stop`, `Bad`, `To(q)`), `go(s, pc,
fuel)` makes at most `fuel` moves and returns `Some(cell where it stopped)`, and `good(s)` is the
hop list's static check (`hop_ok` per cell). `lands(n, j, off)` says a jump from `j` by `off`
lands inside `n` entries.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H104` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `r == wf(prog@)`, ✘ `insn_ok(…)` (and ✘ `last() is Ret` when it points at the final match) | the tree marks every conjunct of `wf` left unproved on that exit, so a ✘ on `last() is Ret` does not mean the Ret test is wrong. At that exit the verifier cannot tell whether every instruction passes: at `true`, the loop did not keep "all checked so far pass"; at `return false`, no failing instruction is named | the forall invariant (R3), or a witness for the `false` exit: an assert of the failing term, or a helper whose `ensures` names it (R3) |
| postcondition not satisfied with ✘ `false` under a `Step::Fault` case | the verifier could not rule out a fault at `pc`: it never used `wf`'s forall at `pc` | assert the trigger term `insn_ok(prog.len() as int, pc, prog[pc])` (R5) |
| postcondition not satisfied on `run(…) is Some` | the induction step is missing: one move is not followed by the hypothesis on the rest | match on `step(…)` and call the lemma at the next pc (R6) |
| precondition not satisfied on `prog[pc]` | `pc < prog.len()` is not known in the loop body | restate `n == prog.len()` in the invariant (R4) |
| precondition not satisfied on a call (`check_insn(…)`, the lemma itself) | the caller does not know the callee's `requires` (`n <= 4096`, `pc2 < prog.len()`) | an invariant (R4), or the fact that supplies it (R5) |
| possible arithmetic underflow/overflow, ✘ `clip(usize, pc + 1) + clip(usize, k) < 4294967296` | the sum may overflow a 32-bit `usize`; Verus checks both widths | do the sum in `u64` (R2) |
| possible arithmetic underflow/overflow, ✘ `… < 18446744073709551616` | even in `u64` the sum is not known to fit: nothing bounds `pc` or `n` | a `requires` or invariant bound such as `n <= 4096` (R2) |
| could not prove termination on a recursive call | the decreases measure is not known to shrink (or to stay `>= 0`) at that call; with `decreases prog.len() - pc` this is the missing "next pc is larger" | the fact that the next pc is larger (and inside `prog`): R5 before R6 |
| `x.0 =~= y.0` with ✘ under an `Option` equality | how the tree prints `==` on two `Option`s: same variant and equal payload | the recursive call that proves it (W2) |
| `tmp%%`, `old(x)` | an already computed operand; a parameter as passed in (the tree writes `old` for every parameter) | nothing |
| note: recommendation not met (on `prog@[j]` or `s[pc]`) | printed next to a real error, not an error itself | fix the real error |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@[j]` as `v.view().index(j)`, and
`e as u64` as `clip(u64, e)`.

---

## Part 1 · `check_filter`

Statement: return exactly `wf(prog@)`. The kernel's `bpf_check_classic` and
`seccomp_check_filter` reject a filter that is empty or longer than 4096 instructions, does not end
in a `Ret`, loads `seccomp_data` at an unaligned or out-of-range offset, indexes `M` past 16 words,
or jumps past the end. `check_insn` (a milestone) is the per-instruction part.

### Mirroring a spec match

**R1 · an exec `match` on an enum value** changes the **context**: in each arm the verifier knows
the value is that variant with those fields (`o == Op::Hop(k)`), so an `ensures b == small(o)`
becomes that arm's own formula. Write one exec arm per spec arm; a `_ =>` arm covers the variants
not listed. Placeholders: `o: Op`, the spec `small`.

| Experiment | Verifier |
|---|---|
| off R1 `Op::Emit(k) => k < 10,` | ✗ postcondition `b == small(o),` · ✘ `small(old(o))` · ✘ `k < 10` |
| probe `assert(o == Op::Hop(k));` | ✓ known |

With the `Emit` arm gone, `Emit` falls into `_ => true`, which is wrong when `k >= 10`. In the
exercise `check_insn` matches on `i` with seven arms, one per `Insn` variant, and the tail of
`check_filter` matches `prog[n - 1]` against `Insn::Ret(_)`.

### Jump arithmetic that cannot overflow

**R2 · a `u64` sum bounded by a `requires`** changes the **goal**. Exec `+` on `usize` adds an
overflow goal, and Verus checks it for a 32-bit `usize` as well as a 64-bit one, so
`pc + 1 + (k as usize)` with `k: u32` can overflow. Widen every operand to `u64`: then the sum fits
once something bounds `pc` (here `n <= 1000`; in the exercise `n <= 4096`). Placeholders:
`pc n: usize`, `k: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `n <= 1000,` | ✗ overflow `(pc as u64) + 1 + (k as u64) < (n as u64)` · ✘ `clip(u64, clip(u64, pc) + 1) + clip(u64, k) < 18446744073709551616` |
| probe `let bad = pc + 1 + (k as usize);` | ✗ overflow `let bad = pc + 1 + (k as usize);` · ✘ `clip(usize, pc + 1) + clip(usize, k) < 4294967296` |

The kernel writes the same test without a sum: `k < n - pc - 1`, safe because `pc < n`.

### A checker loop

**R3 · a checker loop with an early `return false`** changes the **goal list**. For
`r == forall|j| … P(j)`, keep "every entry checked so far passes",
`forall|j: int| 0 <= j < i ==> P(j)`, as the invariant: after the loop, `true` follows from it at
`i == v.len()`. A `return false` has to prove that the forall is false, and the verifier does that
only from an entry where `P` fails, written as the forall's trigger term: `assert(!tiny(v@[i]))`.
A helper `fn` whose `ensures` mentions the term (`b == insn_ok(n, pc, i)`) supplies it as well,
which is why the exercise's loop needs no assert. Placeholders: `v: &Vec<u8>`, the spec `tiny`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i ==> #[trigger] tiny(v@[j]),` | ✗ postcondition `r == forall\|j: int\| 0 <= j < v.len() ==> #[trigger] tiny(v@[j]),` · ✘ `tiny(old(v).view().index(j))` |
| off R3 `assert(!tiny(v@[i as int]));` | ✗ postcondition `r == forall\|j: int\| 0 <= j < v.len() ==> #[trigger] tiny(v@[j]),` · ✘ `tiny(old(v).view().index(j))` |

**R4 · a `let` above a loop** is forgotten inside it, like the function's `requires`: the
**context** of the body is the invariant and the loop's own facts. `let n = v.len(); for i in 0..n`
needs `n == v.len()` restated, or `v[i]` is not known to be in bounds. In the exercise, restate the
length test `1 <= n <= 4096` too: `check_insn` requires it. Placeholders: as in R3.

| Experiment | Verifier |
|---|---|
| off R4 `n == v.len(),` | ✗ precondition `if v[i] >= 10 {` · ✗ postcondition `r == forall\|j: int\| 0 <= j < v.len() ==> #[trigger] tiny(v@[j]),` |

### Worked combination

**W1 · R2 + R3 + R4:** a jump-offset table `t: &Vec<u32>`, where `t[j]` jumps from `j` to
`j + 1 + t[j]`; check that every jump lands inside. The test is a `u64` sum (R2); the loop keeps
"every offset so far lands" (R3), with `n` and its bound restated (R4). The test is arithmetic, not
the trigger term `lands(…)`, so the `false` exit asserts the failing term (R3).

| Experiment | Verifier |
|---|---|
| off W1 `n == t.len(),` | ✗ precondition `if (j as u64) + 1 + (t[j] as u64) >= (n as u64) {` · ✗ postcondition `r == forall\|j: int\| 0 <= j < t.len() ==> #[trigger] lands(t.len() as int, j, t@[j]),` |
| off W1 `n <= 1000,` | ✗ overflow `if (j as u64) + 1 + (t[j] as u64) >= (n as u64) {` · ✘ `tmp% + clip(u64, tmp%) < 18446744073709551616` |
| off W1 `forall\|x: int\| 0 <= x < j ==> #[trigger] lands(n as int, x, t@[x]),` | ✗ postcondition `r == forall\|j: int\| 0 <= j < t.len() ==> #[trigger] lands(t.len() as int, j, t@[j]),` · ✘ `lands(spec_vec_len(old(t)), j, old(t).view().index(j))` |
| off W1 `assert(!lands(n as int, j as int, t@[j as int]));` | ✗ postcondition `r == forall\|j: int\| 0 <= j < t.len() ==> #[trigger] lands(t.len() as int, j, t@[j]),` · ✘ `lands(spec_vec_len(old(t)), j, old(t).view().index(j))` |

The exercise is W1 with an enum per entry (R1, in `check_insn`), a length test before the loop,
and the last-instruction match after it.

## Part 2 · `halts`

Statement: on a filter with `wf(prog)`, any 16-word `data` and any 16-word `mem`,
`run(prog, data, 0, 0, mem, prog.len())` is `Some`: the filter reaches a `Ret` without a fault
within `prog.len()` steps. A fault-free run of bounded length is a safety fact, not liveness.
`lemma_step_ok` and `lemma_halts_from` are milestones.

### Using wf's forall at one pc

**R5 · asserting a forall's trigger term** changes the **context**. `good(s)` contains
`forall|pc| … #[trigger] hop_ok(s.len(), pc, s[pc])`, and the solver uses that forall only for
`hop_ok` terms that occur. An `ensures` about `s[pc]->Hop_0` never mentions `hop_ok`, so the
forall stays unused. `assert(hop_ok(s.len() as int, pc, s[pc]));` creates the term: it is proved
from the forall, and afterwards `hop_ok`'s match unfolds at `s[pc]`. In the exercise the term is
`insn_ok(prog.len() as int, pc, prog[pc])`, and with it every case of `step` at `pc` is known to
be no fault. Placeholders: `s: Seq<Op>` with `good(s)`, `pc` inside `s`.

| Experiment | Verifier |
|---|---|
| probe `assert(pc + 1 + s[pc]->Hop_0 < s.len());` | ✗ unknown |
| off R5 `assert(hop_ok(s.len() as int, pc, s[pc]));` | ✗ postcondition `pc + 1 + s[pc]->Hop_0 < s.len(),` |

### Induction over the interpreter

**R6 · a recursive proof fn that follows the spec's `match`** changes the **goal list**. `go`
makes one move and recurses on the rest, so the proof matches on the same move, `mv(s, pc)`, and
in the `To(q)` arm calls itself at `q` with `(fuel - 1) as nat`: that call is the induction
hypothesis, and in the arm `mv(s, pc) == Move::To(q)` is known. The `decreases` clause adds, at
each call, the goal that its measure shrinks. Placeholders: `s`, `pc`, `fuel: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(mv(s, pc) == Move::To(q));` | ✓ known |
| probe `r6_forward(s, pc, fuel);` | ✗ termination `r6_forward(s, pc, fuel);` |
| off R6 `r6_forward(s, q, (fuel - 1) as nat);` | ✗ postcondition `go(s, pc, fuel) is Some ==> go(s, pc, fuel)->0 >= pc,` |

### Worked combination

**W2 · R5 + R6:** on a `good` hop list the fuel does not matter once it covers the cells left:
`go(s, pc, f1) == go(s, pc, f2)` for `f1, f2 >= s.len() - pc`. The induction works because the
hypothesis carries `f1, f2 >= s.len() - pc`: every move goes forward, so `f1 - 1 >= s.len() - q`
at the next cell. The measure is then free: `decreases s.len() - pc` (as written) and
`decreases f1` both verify. R5's assert gives `hop_ok` at `pc`, hence `pc < q < s.len()`: the
measure shrinks and the call's `requires` hold.

| Experiment | Verifier |
|---|---|
| off W2 `assert(hop_ok(s.len() as int, pc, s[pc]));` | ✗ termination `w2_fuel_free(s, q, (f1 - 1) as nat, (f2 - 1) as nat);` · ✗ precondition `0 <= pc < s.len(),` |
| off W2 `w2_fuel_free(s, q, (f1 - 1) as nat, (f2 - 1) as nat);` | ✗ postcondition `go(s, pc, f1) == go(s, pc, f2),` · ✘ `go(old(s), old(pc), old(f1)).0 =~= go(old(s), old(pc), old(f2)).0` |

The exercise splits W2 in two: `lemma_step_ok` is the R5 part (no fault, and a `Next` goes
forward inside `prog` and keeps 16 words of `M`), and `lemma_halts_from` is the R6 part with
`is Some` instead of an equality and one fuel instead of two. `halts` is `lemma_halts_from` at
`pc = 0`.

## Traps

- **"Always false" and "skip the last-instruction test" both fail.** The spec is `r == wf(prog@)`,
  so every clause of `wf` must be checked, and every `false` needs a failing clause.
- **`usize` is checked at 32 bits too** (R2). `pc + 1 + (k as usize)` with a `u32` offset can
  overflow there, even though every `pc` is below 4096. Sum in `u64`, or test `k < n - pc - 1`.
- **`requires` and `let`s above a loop are forgotten in it** (R4). Restate `n == prog.len()` and
  `1 <= n <= 4096`.
- **wf's forall is not used until its trigger term appears** (R5). `lemma_step_ok` with an empty
  body fails even though every case is "obvious".
- **The induction hypothesis must carry `fuel >= prog.len() - pc`.** That `requires` is what makes
  the fuel enough: a forward jump to `pc2 > pc` keeps `fuel - 1 >= prog.len() - pc2`. Without it,
  "postcondition not satisfied" (the fuel can run out). With it, either measure works:
  `decreases prog.len() - pc` (as given) or `decreases fuel`. Only the first reports "could not
  prove termination" when `lemma_step_ok` is missing; the second reports "precondition not
  satisfied" (`0 <= pc < prog.len()`) at the recursive call instead. `halts` is the case `pc = 0`.
- **`fuel - 1` is an `int`.** A `nat` parameter needs `(fuel - 1) as nat` (otherwise E0308,
  "mismatched types").
- **The last instruction matters for the proof too.** A non-jump instruction at the last index
  would step to `pc = prog.len()` and fault; `prog.last() is Ret` rules that out, and Verus uses
  it without help once `insn_ok` at `pc` is known.
- **The model leaves out the kernel's read-before-write check on `M`** (`check_load_and_stores`):
  `halts` holds for any 16-word `mem`, so no such check is needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an exec fn equal to a spec `match` | `match i { Insn::LdAbs(k) => …, …, Insn::Ret(_) => true }`, one arm per spec arm | R1 |
| a jump target test without overflow | `(pc as u64) + 1 + (k as u64) < (n as u64)` under `requires pc < n <= 4096` | R2 |
| `r == forall\|j\| P(j)` by a loop | `invariant forall\|j: int\| 0 <= j < pc ==> #[trigger] P(j)`; `return false` at the first failure | R3 |
| the witness for `false` | `assert(!P(i));`, or a helper fn with `ensures b == P(i)` | R3 |
| a `let` the loop needs | restate it in the invariant: `n == prog.len(), 1 <= n <= 4096` | R4 |
| use a `requires` forall at one index | `assert(insn_ok(prog.len() as int, pc, prog[pc]));` | R5 |
| induction that follows the interpreter | `match step(…) { Step::Next(pc2, a2, mem2) => { lemma(…, pc2, …, (fuel - 1) as nat); }, _ => {} }` | R6 |
| fuel that covers the instructions left | `requires fuel >= prog.len() - pc`, then `decreases prog.len() - pc` (or `decreases fuel`) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

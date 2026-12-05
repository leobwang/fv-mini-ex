# E132 · One synchronous shared-memory phase: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions with `ensures` (a body that is one expression); the type `seq<int>`,
sequence literals `[1, 2]`, length `|s|`, indexing `s[i]` (valid for `0 <= i < |s|`), and the seq
comprehension `seq(n, i => e)` (E035). **New here:** the GPU model of this topic (a thread block,
shared memory, barrier phases with synchronous semantics), a lambda precondition used as "one
thread per element", and a CUDA `if` guard written as an if-then-else inside the lambda.

**The model.** A thread block has `BLOCK = 128` threads, `tid = 0 .. BLOCK - 1`. Shared memory is
a `seq<int>` with one cell per thread. A barrier (`__syncthreads()`: no thread passes it until
every thread has reached it) cuts the kernel into **phases**. In the **synchronous** model every
thread reads the memory as it was before the phase and all writes land together at the barrier,
so a phase is a function from the old memory to the new one: a `seq` comprehension whose element
`tid` is what thread `tid` leaves in its cell. The model is sound only for a **race-free** phase:
no cell is written by one thread and read or written by another. A racy phase has no single
result on real hardware (R3 shows two different ones).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E132` checks that. To try a step of the
exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| index out of range, pointing at an `s[…]` inside a lambda | the index is not known to be in `0 .. \|s\| - 1` there: the lambda has no precondition, or a guard or the function's `requires` that would bound it is missing | `tid requires 0 <= tid < n =>`; an `if` guard around the access; the function's `requires` |
| all sequence indices must be in the domain of the initialization function, pointing at `seq` | the lambda's precondition is false for some `tid` with `0 <= tid < n` that `seq(n, …)` uses (for example `0 <= tid < s`: only the active threads) | make the precondition `0 <= tid < n`; restrict active threads with an if-then-else instead |
| a postcondition could not be proved on this return path, pointing at `seq` (+ related location: the `ensures`) | the sequence the body builds has the wrong length or a wrong element for some thread | compare element `tid` with the `ensures`, both branches |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `RedStep`

Statement: `RedStep(sh, s)` is the shared memory after one phase of a tree reduction with stride
`s` (Harris's CUDA reduction kernel 3, sequential addressing): `if (tid < s) sh[tid] += sh[tid + s];`
then `__syncthreads();`. The `requires` give `|sh| == BLOCK` and `0 <= s`, `2 * s <= BLOCK`. The
`ensures` give the length `BLOCK` and every element: `sh[tid] + sh[tid + s]` for an active thread
(`tid < s`), `sh[tid]` for an inactive one. The phase is race-free, so the synchronous model is
sound for it: thread `tid` writes only cell `tid`, and its extra read hits a cell in `s .. 2s - 1`,
which no thread writes.

### One thread per element

**R1 · `seq(n, tid requires 0 <= tid < n => e)`** changes the **context** twice. Inside `e`,
`0 <= tid < n` is known, so `e` may index a sequence of length `n` at `tid`. Afterwards the
verifier knows the length is `n` and that element `k` is `e` at `tid = k` for every `0 <= k < n`,
so `ensures` about both need no step. The length `ensures` comes first: the element `ensures`
indexes the function's result, which is well-formed only once its length is known. Read as a phase:
element `tid` is what thread `tid` leaves in its cell. Placeholders: `s: seq<int>`, the phase
`s[tid] = 2 * s[tid]` (each thread doubles its cell).

| Experiment | Verifier |
|---|---|
| probe `ensures forall k :: 0 <= k < \|s\| ==> R1_Double(s)[k] == 2 * s[k]` | ✓ known |
| off R1 `requires 0 <= tid < \|s\|` | ✗ index `=> 2 * s[tid])` |

### The guard of the active threads

**R2 · the function's `requires` and an `if` guard inside a lambda** change the **context**. The
function's `requires` is known everywhere in its body, lambdas included, and in
`if c then e1 else e2` the guard `c` is known while `e1` is checked. So a CUDA guard
`if (tid >= k)` becomes an if-then-else in the lambda, and that guard, with the `requires`, is what
keeps the index used by the active threads in range. In the exercise the guard is `tid < s`, and
with `2 * s <= BLOCK` it bounds `tid + s`. Placeholders: `s: seq<int>`, `k: int`, the phase
`s[tid] = (tid >= k) ? s[tid - k] : 0` (copy the cell `k` below, or 0).

| Experiment | Verifier |
|---|---|
| off R2 `requires 0 <= k` | ✗ index `seq(\|s\|, tid requires 0 <= tid < \|s\| => if tid >= k then s[tid - k] else 0)` |
| probe `assert \|seq(\|s\|, tid requires 0 <= tid < \|s\| => s[tid - k])\| == \|s\|;` | ✗ index `assert \|seq(\|s\|, tid requires 0 <= tid < \|s\| => s[tid - k])\| == \|s\|;` |

Without the `requires`, `k` may be negative and `tid - k` may reach past the end. Without the guard
(the probe), `tid - k` may be negative.

### Synchronous, not in place

**R3 · a sequence update `p[t := v]`** changes the **context**: `p[t] == v` afterwards and every
other element is unchanged. A chain of updates is a run of the threads one after another *in
place*: each update reads the current `p`, including cells that earlier threads already wrote. A
phase written as one `seq` comprehension over `s` is the *synchronous* model: every thread reads `s`.
The two agree on a race-free phase and can differ on a racy one. Placeholders: the memory
`m = [1, 2, 3, 4]`; `p` is `R2_ShiftUp(m, 1)` run in place (thread 0, then 1, 2, 3; it is racy:
thread 1 reads cell 0, which thread 0 writes); `q` is `R1_Double(m)` run in place (race-free: each
thread touches only its own cell).

| Experiment | Verifier |
|---|---|
| probe `assert R2_ShiftUp(m, 1) == [0, 1, 2, 3];` | ✓ known |
| probe `assert p == [0, 0, 0, 0];` | ✓ known |
| probe `assert p == R2_ShiftUp(m, 1);` | ✗ unknown |
| probe `assert q == R1_Double(m);` | ✓ known |

The racy shift gives `[0, 1, 2, 3]` synchronously and `[0, 0, 0, 0]` in place; on a GPU it could
give either, or a mix. The exercise's phase is race-free, so its seq comprehension is the answer
whatever order the threads run in.

## Traps

- **Indexing inside the lambda needs bounds.** `seq(BLOCK, tid => … sh[tid] …)` is rejected with
  "index out of range": the lambda alone does not know that `seq` calls it only with
  `0 <= tid < BLOCK`. Write `tid requires 0 <= tid < BLOCK =>`.
- **Inactive threads still have an element.** `seq(BLOCK, …)` needs a value for every `tid`, so the
  lambda's precondition must allow every `tid < BLOCK` ("all sequence indices must be in the domain
  of the initialization function" for `0 <= tid < s`). Select the active threads with the
  if-then-else, and give an inactive thread its old cell `sh[tid]`, not `0` (that is the
  postcondition error).
- **The guard is also the bound.** Without `if tid < s`, `sh[tid + s]` is out of range for
  `tid >= BLOCK - s`; the guard plus `2 * s <= BLOCK` is the whole proof that it is in range.
- **Synchronous semantics is a modeling choice.** It is the right meaning of a phase only when the
  phase is race-free, as this one is. A racy phase (R3's shift) has no single result.
- **`2 * s <= BLOCK`, not `s <= BLOCK`.** The `requires` bounds `2 * s` because the active threads
  read up to cell `2s - 1`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a phase: one element per thread | `seq(BLOCK, tid requires 0 <= tid < BLOCK => e)` | R1 |
| what Dafny knows about `seq(n, f)` | length `n`; element `k` is `f(k)` for `0 <= k < n` | R1 |
| CUDA `if (c) x = e1;` for thread `tid`'s own cell | `if c then e1 else s[tid]` inside the lambda | R2 |
| an index used only by active threads | keep it in the then-branch of the guard; the guard and the `requires` bound it | R2 |
| synchronous semantics | every read in the lambda is from the pre-phase `s`, never from the result | R3 |
| run threads one after another in place (to compare) | `p := p[t := v];` per thread | R3 |
| probe inside a function body | `assert F;` in front of the expression | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
| try a step of the exercise | edit a copy, run `tools/check-file <copy>` | |

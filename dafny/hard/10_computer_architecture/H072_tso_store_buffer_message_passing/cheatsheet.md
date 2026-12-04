# H072 · TSO store buffers and message passing: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma (or method) **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and slices `s[..k]`, `s[k..]`, maps. From this topic: an inductive
invariant with frozen obligations, a litmus test as Option-valued steps over an event list, and
the TSO store buffer with its `Lookup` (M125). **New here:** induction on a sequence from the back
under `{:induction false}`, extensionality asserts for slices of `[w] + r` and for rebuilding a
sequence, map update facts, induction along an Option-valued run, and designing an invariant for
a FIFO buffer in front of memory (Part B's `Inv` is yours: only `Init`, the steps and `Bad` are
frozen).

**Symbols.** `W(a, v)`: a pending write, address `a` gets value `v`. `sb: seq<W>`: a store
buffer, oldest write first. `m: map<nat, int>`: memory; `Mem(m, a)` reads it (0 if `a` was never
written); `m[a := v]` is `m` with `a` set to `v`. `Apply(m, sb)`: memory after the whole buffer
drains. `Lookup(sb, m, a)`: what a load of `a` returns. `X = 0`, `Y = 1`: the addresses of x and
y. `pc0`, `pc1`: instructions run by T0, T1 (2 = done). `r0`, `r1`: T1's registers. `Bad`: T1
done with `r0 == 1` and `r1 == 0`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H072` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures`. Reported at `if … {` when the failing path is that branch | a recursive call (R1, R4), an extensionality assert (R2), or a lemma call |
| Related location: this proposition could not be proved | points into the body of a predicate used by the failing goal, at the part that does not hold. For `ensures Inv(MPStep(s, e).val)` it is the conjunct of `Inv` that fails in the next state | add the conjunct that conjunct needs in the current state |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (often `Inv(s)` of the state it passes) | establish it first (`RunInv` before `InvSafe`) |
| destructor 'val' can only be applied to datatype values constructed by 'Some' | `o.val` where `o.Some?` is not known | add `o.Some?` to the `requires`, or test it with `if` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Forward`

Statement: a load (`Lookup`, which searches the buffer from the back for the youngest write to `a`)
returns what memory would hold at `a` once the whole buffer had drained (`Apply`). Both functions
peel off the youngest write `sb[|sb| - 1]`, so one induction from the back proves it.

### Induction on a sequence

**R1 · `{:induction false}` plus a recursive call** changes the **context**. With automatic
induction off, the lemma's own `ensures` at a smaller argument is known only where the body calls
the lemma on it. The call is the induction hypothesis: make it on the argument the functions
recurse on. In the guide `Total` and `Sum` consume `q` from the front, so the call is on `q[1..]`;
`Apply` and `Lookup` peel off the back, so the exercise's call is on the other end. Without the
call the base case still verifies and the `if` branch fails. Placeholders: `c: int`,
`q: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(c, q) == Total(c + q[0], q[1..]);` | ✓ known |
| off R1 `R1_total_sum(c + q[0], q[1..]);` | ✗ postcondition `ensures Total(c, q) == c + Sum(q)` |

The probe shows that one unfolding is free: the verifier rewrites `Total(c, q)` by its body. What
it lacks is the fact about the smaller call, which only the recursive lemma call supplies.

### Map update

**R3 · `m[k := v]`** changes the **context**: `k` is a key with value `v`, and every other key
keeps its membership and value. Two maps are equal when they agree key by key, and the verifier
checks that with no step. A read at a key `j` that might be `k` is not known until you split on
`j == k`. Placeholders: `m: map<int, int>`, keys `k j`, values `v u`; the guide's `Get(m, k)`
reads with default `-1`.

| Experiment | Verifier |
|---|---|
| probe `assert Get(m[k := v], k) == v;` | ✓ known |
| probe `assert Get(m[k := v], j) == Get(m, j);` | ✗ unknown |
| probe `assert j != k ==> Get(m[k := v], j) == Get(m, j);` | ✓ known |
| probe `assert m[k := v][k := u] == m[k := u];` | ✓ known |
| probe `assert j != k ==> m[k := v][j := u] == m[j := u][k := v];` | ✓ known |

R3 has no `// ◀ R3` step to toggle: its lesson is what is known with no step, so it is probes
only. In `Forward` this is why reading `Apply(m, rest)[b := v]` at `a` needs no step: the verifier
splits on `b == a` by itself, matching `Lookup`'s own test.

## Part 2 · `DrainView` (and the milestone `ApplyCons`)

Statement: draining the oldest write into memory does not change `Apply`. `Drain` takes `sb[0]`
off the front while `Apply` peels writes off the back, so the two never meet in one unfolding.
The milestone `ApplyCons` moves one write from the front: `Apply(m[w.a := w.v], r) == Apply(m, [w] + r)`.

### Slices of a built sequence

**R2 · `assert (q + [x])[1..] == q[1..] + [x];`** changes the **context**. A function applied to a
built sequence (`q + [x]` in the guide, `[w] + r` in the exercise) unfolds to the function on a
slice of it. The verifier knows single elements of the built sequence (the probe), but not which
sequence the slice is. The assert makes it compare the two element by element
(extensionality); afterwards every fact about one is a fact about the other. Placeholders:
`c: int`, `q: seq<int>` with `|q| > 0`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert (q + [x])[0] == q[0];` | ✓ known |
| off R2 `assert (q + [x])[1..] == q[1..] + [x];` | ✗ postcondition `ensures Total(c, q + [x]) == Total(c + q[0], q[1..] + [x])` |

### Worked combinations

**W1 · R1 + R2: an element added at the far end.** `Total` consumes `q` from the front; prove
that an increment appended at the back is added last. Induct on `q` from the front (R1). The
recursive call is about `q[1..] + [x]`, so first say that this is the tail of `q + [x]` (R2).
`ApplyCons` is the same proof with the ends swapped: `Apply` peels from the back and the write
is added at the front.

| Experiment | Verifier |
|---|---|
| off W1 `assert (q + [x])[1..] == q[1..] + [x];` | ✗ postcondition `ensures Total(c, q + [x]) == Total(c, q) + x` |
| off W1 `W1_snoc(c + q[0], q[1..], x);` | ✗ postcondition `ensures Total(c, q + [x]) == Total(c, q) + x` |

**W2 · using a lemma stated on a built sequence for a plain one.** W1's `ensures` mentions
`Total(c, p + [x])`. To learn something about `Total(c, q)`, call W1 at `p = q[..|q| - 1]` and
the last element, then assert that `p + [x]` is `q`. Without the assert the verifier has a fact
about a term it never connects to `q`.

| Experiment | Verifier |
|---|---|
| off W2 `W1_snoc(c, q[..\|q\| - 1], q[\|q\| - 1]);` | ✗ postcondition `ensures Total(c, q) == Total(c, q[..\|q\| - 1]) + q[\|q\| - 1]` |
| off W2 `assert q[..\|q\| - 1] + [q[\|q\| - 1]] == q;` | ✗ postcondition `ensures Total(c, q) == Total(c, q[..\|q\| - 1]) + q[\|q\| - 1]` |

`DrainView` is W2 with `ApplyCons` for W1: its `ensures` speaks of `[sb[0]] + sb[1..]`.

## Part 3 · `Inv` (and the milestones `InitInv`, `NextInv`, `InvSafe`)

Statement: `Bad` (T1 done, `r0 == 1`, `r1 == 0`) is false at the start, but "not Bad" alone is not
kept by a step: some state that no run reaches steps into `Bad`. So `Inv` must describe the
reachable states closely enough that every enabled event keeps it (`NextInv`), the start state
has it (`InitInv`) and it excludes `Bad` (`InvSafe`). With `Inv` right, all three verify with
empty bodies; the work is choosing the conjuncts. A missing one shows up at `NextInv` with a
related location at the conjunct that fails in the next state, which tells you what that
conjunct needs.

### An invariant for a FIFO buffer

**W3 · buffer contents in program order, memory from the drained count, a remembered read**
changes the **goal list**: each conjunct of `CInv` is a goal in every obligation. The guide's core
writes ONE location: store number `k` puts the value `k` into the FIFO buffer, `Flush` writes the
oldest entry to `mem`, and an observer `Peek`s `mem` into `r`. Its three conjuncts:

- the buffer holds the stores issued and not yet flushed, in program order: `pc - |buf|` stores
  have been flushed, so `buf[i]` is store number `pc - |buf| + 1 + i`;
- memory holds what the last flush wrote, which is that drained count;
- a remembered read: `r` was read from `mem` earlier, and `mem` never goes down, so `r <= mem`.

| Experiment | Verifier |
|---|---|
| off W3 `&& (forall i :: 0 <= i < \|c.buf\| ==> c.buf[i] == c.pc - \|c.buf\| + 1 + i)` | ✗ postcondition `ensures CInv(CStep(c, a).value)` |
| off W3 `&& c.mem == c.pc - \|c.buf\|` | ✗ postcondition `ensures CInv(CStep(c, a).value)` · ✗ postcondition `ensures c.buf == [] ==> c.mem == c.pc` |
| off W3 `&& c.r <= c.mem` | ✗ postcondition `ensures c.r <= c.mem` |

Read the first row's related location: without the buffer conjunct the memory conjunct fails
after a `Flush`, because nothing says what the oldest entry is. The second: without the memory
conjunct the remembered read fails after a `Flush` (nothing says the flushed value is larger), and
so does the safety claim. MP has two addresses and a second core: work out what each of these
three ideas becomes for T0's program `x := 1; y := 1` and for T1's loads.

## Part 4 · `MPForbidden` (and your own `RunInv`)

Statement: no event list run from `MPInit` ends in `Bad`. `Inv` holds at the start and is kept by
every enabled event; carry it along the run by induction on the event list, then read off
`!Bad`.

### Induction along a run

**R4 · a recursive call on the next state and `acts[1..]`** changes the **context**. In the branch
`|acts| > 0`, the `requires CRun(c, acts).Some?` unfolds `CRun` one step, so the first step is
known to be `Some` (the probe) and its `.value` may be written. The recursive call on that state
and `acts[1..]` is the induction hypothesis, and it gives the `ensures` for `CRun(c, acts)`,
because that run is the run from the next state. Without the `.Some?` in the `requires`, `.value`
in the `ensures` is not even well-formed. Placeholders: `c: Core`, `acts: seq<Act>`.

| Experiment | Verifier |
|---|---|
| probe `assert CStep(c, acts[0]).Some?;` | ✓ known |
| off R4 `R4_run(CStep(c, acts[0]).value, acts[1..]);` | ✗ postcondition `ensures \|CRun(c, acts).value.buf\| <= CRun(c, acts).value.pc` |

`RunInv` is R4 with `Inv` for the simple bound. Like R4 it needs no step lemma: the invariant's
body unfolds, so the verifier proves the one step itself (a `NextInv(s, es[0])` call is harmless,
not needed). `MPForbidden` then calls it from `MPInit` when the run is `Some`.

## Traps

- **`{:induction false}` on `Forward`.** Without the attribute Dafny's automatic induction proves
  `Forward` with an empty body (measured), so the stub would already pass. With it, an empty body
  fails and the recursive call is yours to write. The attribute covers only `Forward` itself: a
  helper lemma with the same `ensures` and no attribute is proved by automatic induction, and
  calling it closes `Forward` (measured), so the checker cannot stop that shortcut. Do not take
  it: write the induction in `Forward`. `ApplyCons` and `DrainView` carry the attribute too;
  automatic induction does not prove them anyway.
- **Induct on the end the functions peel.** `Apply` and `Lookup` take the youngest write off the
  back. `Forward(sb[1..], m, a)` as the recursive call, or `ApplyCons(m, w, r[1..])`, leaves the
  same "postcondition could not be proved" error as no call at all.
- **`InitInv` and `NextInv` already verify in the stub.** Any lemma about `Inv = true` does. They
  are not done until `Inv` is; the stub's only Part B errors are at `InvSafe` and `MPForbidden`.
- **A buffer is a sequence, not a set.** x86-TSO forbids MP because T0's buffer drains in order
  and T1's loads run in order (this model executes them in program order). A buffer that may drain
  writes to different addresses out of order (SPARC PSO) lets T0's second write reach memory
  first, and then `Bad` is reachable; ARM and POWER also allow MP, for further reasons (reordered
  loads, and on POWER writes that reach other cores at different times), and they are not
  store-buffer models. So an `Inv` that says only which writes are pending, not in which order,
  is not inductive.
- **T1's buffer matters even though T1 never stores.** Its loads go through `Lookup(s.sb1, …)`,
  and `Drain(T1)` is an event like any other. The invariant must say what that buffer is.
- **`.val` needs `.Some?`.** In your `RunInv`, `ensures Inv(MPRun(s, es).val)` is rejected
  ("destructor 'val' can only be applied to datatype values constructed by 'Some'") unless the
  `requires` says `MPRun(s, es).Some?`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** The verifier found no proof with what it knows:
  look for the missing conjunct or step.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence from the back | `{:induction false}`, then `if \|s\| > 0 { L(s[..\|s\| - 1], …); }` | R1 |
| induction from the front | `if \|q\| > 0 { L(…, q[1..]); }` | R1 |
| unfold a function on a built sequence | `assert (q + [x])[1..] == q[1..] + [x];` (or the slice your function takes) | R2 |
| read a map after an update | known: `Get(m[k := v], k) == v`; other keys need `j != k` | R3 |
| map equality | known key by key, no step | R3 |
| move an element from one end to the other | induct from the end the function peels, plus R2 | W1 |
| use a lemma about `p + [x]` on a plain `q` | call it at `q[..\|q\| - 1]`, `q[\|q\| - 1]`; `assert q[..\|q\| - 1] + [q[\|q\| - 1]] == q;` | W2 |
| invariant for a FIFO buffer | contents = issued-not-drained stores in program order; memory from the drained count `pc - \|buf\|` | W3 |
| a value read earlier | a conjunct tying the register to a memory fact that never goes back | W3 |
| invariant along an Option run | `requires Inv(s) && Run(s, es).Some?`, recursive call on the next state and `es[1..]` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

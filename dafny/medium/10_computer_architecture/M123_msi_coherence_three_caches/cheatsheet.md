# M123 · MSI coherence: single writer, many readers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate or lemma **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, `match`, sequences and sequence update `s[i := v]`, `forall`. **New here:** an
inductive invariant for a state machine (Init ⇒ Inv, Inv ∧ step ⇒ Inv', Inv ⇒ safety),
strengthening an invariant that is true but too weak, a ghost history variable, and the witness a
`forall` on the left of `==>` needs.

**Symbols.** The model is MSI, the textbook snooping protocol, cut down to one memory word and
an atomic bus (a request and every reaction to it happen in one step; real buses have
transient states in between).

| Name | Meaning |
|---|---|
| `Cache` | the cache indices 0, 1, 2 (a subset type of `int`) |
| `st[c]` | cache `c`'s state: `I` invalid (no copy), `S` shared (a read-only copy), `M` modified (the only copy, possibly newer than memory) |
| `data[c]` | cache `c`'s copy of the word; meaningless when `st[c] == I` |
| `mem` | memory's copy of the word |
| `last` | a `ghost` field: the value of the most recent store. The hardware has no such register; the proof uses it to say what "the right value" is |
| `WF(s)` | both sequences have 3 entries |
| `Owner(st)` | the index of a cache in `M`, or -1 when there is none (used by `Load`; banned in your code) |
| `Load(s, c)` | a pair (new state, value read); `Load(s, c).0` is the state, `Load(s, c).1` the value. A hit (S or M) reads `data[c]`. A miss (I) is a GetS: the M owner, if any, writes back to memory and drops to S; then `c` gets memory's value in S |
| `Store(s, c, v)` | a GetM: every other cache goes to I, `c` goes to M with data `v`, `last := v` |
| `Evict(s, c)` | an M copy is written back to memory; `c` goes to I |
| `Next(s, op)` | one step: `LoadOp(c)`, `StoreOp(c, v)` or `EvictOp(c)`, by any cache |
| `SWMR(s)` | single writer, many readers: if some cache is M, every other cache is I |

An **inductive invariant** `Inv` is a predicate with three obligations: it holds initially
(`InitInv`), every step keeps it (`InvStep`), and it implies what you want (`InvSafe`,
`LoadSeesLast`). Then it holds in every reachable state, and so does what it implies.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M123` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, with related locations "this is the postcondition that could not be proved" (the lemma's `ensures`) and "this proposition could not be proved" (a line inside `Inv`) | the second related location is the **conjunct** of `Inv` that fails: in the new state for `InvStep`, in `s` for `InitInv` | strengthen `Inv` with the fact that conjunct needs (R3), weaken that conjunct to when it is true, or add an `assert` to the lemma (R4) |
| the same, with only the `ensures` as related location (`InvSafe`, `LoadSeesLast`) | `Inv` is too weak to imply that `ensures` | add the missing fact to `Inv` (R2) |
| index out of range | an index in a predicate body that the verifier cannot show is in range | `requires WF(s)` on that predicate (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Inv`

Statement: write the body of `Inv(s)` (it may assume `WF(s)`) so that the frozen lemmas
`InitInv`, `InvSafe` and `LoadSeesLast` verify with their empty bodies, and `InvStep` can be
proved (Part 2). `true` fails `InvSafe` and `LoadSeesLast`; `false` fails `InitInv`.

### Well-formed invariants

**R1 · `requires WFw(w)` on a predicate** changes the **context** of its body: the verifier
knows there that both sequences have `K` (= 2) entries, so `w.tag[c]` and `w.copy[c]` are in range for
every `c: Slot`. Without it every index in the body is an error. In return, every use
`R1_Agree(w)` must prove `WFw(w)`, which is why the guide's lemmas require it. In the exercise
the `requires WF(s)` of `Inv` is frozen, so your conjuncts may index `s.st[c]` and `s.data[c]`
for any `c: Cache`. Placeholders: `w: WT`, two write-through caches; `K` is the constant 2, the
number of caches; `Slot` is 0, 1 (the indices below `K`).

| Experiment | Verifier |
|---|---|
| off R1 `requires WFw(w)` | ✗ index `forall c: Slot :: w.tag[c] == Valid ==> w.copy[c] == w.mem` |

### Strengthening: what the invariant must say

**R2 · a conjunct over the ghost field** changes the **context** of every lemma that assumes the
invariant. The guide's caches are write-through: a write updates memory at once and drops the
other copy. "Every valid copy agrees with memory" (`R1_Agree`) pins what a read returns, but to
memory's value: no property of the hardware alone says a read returns the last write. The
conjunct `w.mem == w.last` ties the hardware to the ghost field, and then `R2_Value` follows. The
probe shows what the verifier knows without help: the read returns `w.mem`. Placeholders: `w: WT`,
`c: Slot`; `Rd(w, c)` is the pair (new state, value read).

| Experiment | Verifier |
|---|---|
| off R2 `&& w.mem == w.last` | ✗ postcondition `ensures Rd(w, c).1 == w.last` |
| probe `assert Rd(w, c).1 == w.mem;` | ✓ known |

In the exercise, `SWMR` plays the part of `R1_Agree`: a property of the hardware alone. It is
inductive by itself, and it says nothing about values, so `LoadSeesLast` fails until `Inv` says
where `last` is. The exercise's caches are write-back, so the guide's `w.mem == w.last` does not
carry over as it is: work out when memory holds `last`.

**R3 · Inv ∧ step ⇒ Inv'** changes the **goal list**: one goal per conjunct of the invariant in
the new state, and the error's related location names the conjunct that broke. A conjunct can
break because *another* one is missing. "Every valid copy holds `last`" is true in every reachable
state, but a miss copies memory into the slot (the probe), so the copies conjunct survives a read
only if memory holds `last` too. Comment out the step: the errors point at the copies line, not
at the line that is missing. `W1_Step` uses the same invariant, so it breaks as well.
Placeholders: `w: WT`, `c: Slot`.

| Experiment | Verifier |
|---|---|
| off R3 `&& w.mem == w.last` | ✗ postcondition `&& (forall c: Slot :: w.tag[c] == Valid ==> w.copy[c] == w.last)` · ✗ postcondition `ensures R3_Inv(Rd(w, c).0)` · ✗ postcondition `ensures R3_Inv(WNext(w, op))` |
| probe `assert Rd(w, c).0.copy[c] == w.mem;` | ✓ known |

In the exercise the same happens to your conjunct about the copies, until a conjunct about
memory holds it up. A conjunct that is not true in every reachable state shows up the same way,
at its own line: then weaken it to the states where it is true.

## Part 2 · `InvStep`

Statement: if `WF(s)` and `Inv(s)`, then `Inv(Next(s, op))`, for every operation `op`. `Next` is
a `match` over `op` that the verifier unfolds by itself, and so are `Load`, `Store`, `Evict` and
`Owner`: with a good `Inv` most cases need nothing.

### A witness for a forall on the left

**R4 · `assert P(t);` before a goal `(forall i :: Q(i)) ==> R`** changes the **context**. Such a
goal is proved from `R`, or by showing the `forall` false, and that needs one `i` where `Q` fails.
The verifier never invents that `i`: it tries only terms already in the proof. After lamp `k` is
switched on, "every lamp is off" is false, but the term `on[k := true][k]` appears nowhere until
the step asserts it. The probe shows that even the `exists` form is not known without it.
Placeholders: `on: seq<bool>` with 3 entries, `k: Idx` (0..2), `meter: int`;
`Dark(on, meter)` says: if every lamp is off, the meter reads 0.

| Experiment | Verifier |
|---|---|
| probe `assert exists i: Idx :: on[k := true][i];` | ✗ unknown |
| off R4 `assert on[k := true][k];` | ✗ postcondition `ensures Dark(on[k := true], meter)` |

In the exercise: which step puts a cache in the state your memory conjunct's `forall` rules out,
and which term names that cache in the new state?

### Worked combination

**W1 · R1–R3 + a case split on the step:** `R3_Inv` holds after every step of the write-through
machine. `WNext` is a `match` over the operation, and the lemma's own `match op` gives one goal
per operation: a place to put a line that only that case needs. Here no case needs one, because
no conjunct of `R3_Inv` has a `forall` on its left. The probes show what a case knows: in the
read case the invariant gives the value read; in the write case `last` has moved to `v`, so the
new memory equals the new `last` but not the old one. `if op.WrOp? { … }` is a shorter way to
reach a single case.

| Experiment | Verifier |
|---|---|
| probe `assert Rd(w, c).1 == w.last;` | ✓ known |
| probe `assert WNext(w, op).mem == w.last;` | ✗ unknown |
| probe `assert WNext(w, op).last == v;` | ✓ known |

## Traps

- **`SWMR` alone is inductive, so `InvStep` passes.** That does not make it the right `Inv`:
  `LoadSeesLast` still fails. An invariant has to be strong enough for what it must imply, not
  only preserved.
- **Memory is not always current.** A conjunct `s.mem == s.last` with no condition fails
  `InvStep`, with the related location on that line. Find the step that makes it false, and the
  states in which it is still true.
- **The error names the conjunct that broke, not the one that is missing** (R3). If the copies
  conjunct fails in `InvStep`, look for what a miss copies into the cache.
- **Which operation broke it?** The error sits on `InvStep`'s `ensures` for all three operations
  at once. To test one, add a copy lemma for that step below, for example
  `lemma TryStore(s: Sys, c: Cache, v: int) requires WF(s) && Inv(s) ensures Inv(Store(s, c, v)) {}`,
  and check the file with `tools/check-file <copy>`; delete it afterwards. It reports the same
  related location as `InvStep` when the store case is the one that fails.
- **A `forall` on the left of `==>` needs a witness** (R4). With the solution's `Inv`, an empty
  `InvStep` fails with the related location on the memory conjunct. Writing that conjunct with
  `exists` instead of `forall` needs the same kind of line.
- **Other phrasings verify too.** The same facts can be split or stated differently (for example
  against `mem` instead of `last` where the two are known equal).
- **Why `Owner` is banned.** A conjunct `Owner(s.st) < 0 ==> s.mem == s.last` passes `InvStep`
  with an empty body: the verifier computes `Owner` on the new state by itself, so you never meet
  the witness (R4). Spelling the three caches out by hand (`s.st[0] != M && s.st[1] != M && …`)
  dodges it the same way and would have to be rewritten for any other number of caches; quantify
  over `Cache` instead. `./check` reports a use as "banned for this problem: Owner".
- **`last` is ghost.** It exists only for the proof. Here everything is ghost anyway (the model
  functions are `ghost function`s), so you can use it freely in `Inv`.
- **`Init` leaves `data` arbitrary.** An `Inv` that says something about the copies of `I`
  caches fails `InitInv`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** For an invariant it usually means the step
  needs a fact the invariant does not state yet (R3), not that the protocol is wrong.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| index sequences in a predicate | `requires WF(s)` on the predicate | R1 |
| one conjunct per line, so errors point at one | `&& A` / `&& B` / `&& C` | R3 |
| a property of the hardware alone is not enough | add a conjunct tying the hardware to the ghost field | R2 |
| find the conjunct a step broke | the related location "this proposition could not be proved" | R3 |
| a conjunct breaks because another is missing | add the conjunct the broken one relies on | R3 |
| a conjunct false in some reachable state | guard it: `(condition) ==> fact` | R3 |
| refute a `forall` on the left of `==>` | `assert` the counterexample at the right index, in the new state | R4 |
| one goal per operation | `match op case LoadOp(c) => … case StoreOp(c, v) => … case EvictOp(c) =>`, or `if op.StoreOp? { … }` | W1 |
| the parts of a pair | `Load(s, c).0` (state), `Load(s, c).1` (value) | R2 |
| test one step on its own | a copy lemma `ensures Inv(Store(s, c, v))`, checked with `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

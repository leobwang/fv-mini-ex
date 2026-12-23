# M254 · preempt_count across nested interrupts: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037 R3), `u32`/`u64`, `Vec` and its view `v@`, `spec fn`, `proof fn`, calling an exec
fn (afterwards only its `ensures` are known). M037 R6's unfolding of a last-element spec fn on a
prefix, and E106 R2's `assert(F) by (bit_vector) requires A;`. **New here:** bit fields read with
`>>` and `&`, a field bound that rules out a carry and an overflow, a mask test proved with
`<==>`, and firing a frozen `forall` at `i + 1` by mentioning its trigger term.

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| `preempt(p)` | bits 0-7 of `p`: the preempt-disable depth |
| `softirq(p)` | bits 8-15: the softirq count |
| `hardirq(p)` | bits 16-19: how many hardirqs are nested (at most 15) |
| `nmi(p)` | bits 20-23: the NMI count |
| `upper(p)` | bits 24-31 (x86 keeps `PREEMPT_NEED_RESCHED` in bit 31) |
| `same_except_hardirq(a, b)` | `a` and `b` agree on `preempt`, `softirq`, `nmi` and `upper` |
| `HARDIRQ_OFFSET` | `0x1_0000` = `1 << 16`: one hardirq level, as in Linux |
| `IRQ_MASK` | `0x00ff_ff00` (bits 8-23) = Linux's `SOFTIRQ_MASK \| HARDIRQ_MASK \| NMI_MASK` |
| `balance(s)` | the number of `true`s minus the number of `false`s in `s: Seq<bool>` (peels off the last entry) |
| `ops[k]` | `true` = an interrupt arrives (`irq_enter`), `false` = it returns (`irq_exit`) |

A 16th nested hardirq would carry out of the 4-bit HARDIRQ field into NMI, so every operation's
`requires` keeps the depth in `[0, 15]`. Single CPU: the only changes to `p` are the calls.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M254` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (tree `p + HARDIRQ_OFFSET() < 4294967296 ✘`, or `0 <= p - HARDIRQ_OFFSET() ✘`) | the exec `+` or `-` may leave `u32`; the ordinary solver cannot turn a field bound into a bound on `p` | a bit-vector assert of the bound before the operation (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a `requires` is missing (the field bound, what `r` is), or the fact is false at 32 bits (a carry, a wrong mask) | add the `requires`; check the mask and the operation |
| requires not satisfied (on an assert's `requires r == …`) | that `requires` of a `by (bit_vector)` assert is not known at that point: `r` was computed some other way | make the `requires` say how `r` was really computed |
| postcondition not satisfied (`failed this postcondition`) | at that return the clause is not known; for a field clause, usually no bit-vector assert stated it | a bit-vector assert of the clause (R2, R3), or an invariant that carries it (W1) |
| precondition not satisfied (`failed precondition` on `hardirq(p) < 15` or `hardirq(p) >= 1`) | at the call the depth bound for `cur` is not known: the restated `requires` has not fired at `i + 1` | unfold `balance` (R4) and mention it at `i + 1` (R5) |
| assertion failed (tree `tmp%% <= tmp%%`) | an assert is not known; the tree prints a chained `0 <= a <= 15` as `tmp%% <= tmp%%` | the invariant that supplies it (the restated `requires`) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | the unfolding step (R4) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes a named constant as `HARDIRQ_OFFSET()`, `v.len()` as `spec_vec_len(v)`,
and every parameter as `old(…)`.

---

## Part 1 · `irq_enter`

Statement: given `hardirq(p) < 15`, return `r` with `hardirq(r) == hardirq(p) + 1` and every other
field of `p` unchanged.

### Ruling out the overflow

**R1 · a field bound rules out overflow** through a bit-vector assert, and changes the **context**.
Exec `g + ONE_CAR` adds the goal `g + 2^32 < 2^64`. `cars(g) < 7` implies it: bits 32-34 are not
all 1, so the add cannot carry out of the word. The ordinary solver does not know what `>>` and `&`
compute, so it cannot see that. A `by (bit_vector)` assert whose `requires` is the field bound
proves the bound on `g` before the add, and afterwards the overflow goal is easy. Placeholders:
`g: u64` with `requires cars(g) < 7`, `ONE_CAR = 1 << 32`. Which bound on the word a field bound
gives depends on where the field sits: work it out from the field's bits.

| Experiment | Verifier |
|---|---|
| probe `assert(g < 0xffff_ffff_0000_0000);` | ✗ unknown |
| probe `assert(g < 0xffff_ffff_0000_0000) by (bit_vector);` | ✗ assertion `assert(g < 0xffff_ffff_0000_0000) by (bit_vector);` |
| off R1 `assert(g < 0xffff_ffff_0000_0000) by (bit_vector) requires cars(g) < 7;` | ✗ overflow `g + ONE_CAR` · ✘ `g + ONE_CAR() < 18446744073709551616` |

The second probe fails because the bit-vector solver sees only its own `requires`, not the
function's: without `cars(g) < 7` there it knows nothing about `g`.

### The fields after the add

**R2 · field facts after an add** change the **context**: one bit-vector assert proves "the field
is one higher and the other fields are unchanged". Its `requires` says what the new word is and
restates the field bound. Without the bound the statement is false: at `cars(g) == 7` the add
carries out of the 3-bit field into `flags`, which is exactly how a 16th nested hardirq would
corrupt NMI. Placeholders: `g h: u64` with `h == g + ONE_CAR`.

| Experiment | Verifier |
|---|---|
| probe `assert(cars(h) == cars(g) + 1);` | ✗ unknown |
| probe `assert(flags(h) == flags(g)) by (bit_vector) requires h == g + ONE_CAR;` | ✗ assertion `assert(flags(h) == flags(g)) by (bit_vector) requires h == g + ONE_CAR;` |
| off R2 `assert(cars(h) == cars(g) + 1 && tickets(h) == tickets(g) && flags(h) == flags(g)) by (bit_vector) requires h == g + ONE_CAR, cars(g) < 7;` | ✗ postcondition `cars(h) == cars(g) + 1,` · ✗ postcondition `tickets(h) == tickets(g),` · ✗ postcondition `flags(h) == flags(g),` · ✘ `cars(old(h)) == cars(old(g)) + 1` · ✘ `flags(old(h)) == flags(old(g))` |

The fact may name an open spec fn that bundles several field equalities: the bit-vector solver
unfolds it and the field fns by itself. A `requires` such as `h == g + ONE_CAR` may use the
constant's name. If the word was computed with a different operation than the one the
`requires` states, the failure is "requires not satisfied" at that `requires`, not a bit-vector
failure.

## Part 2 · `irq_exit`

Statement: given `hardirq(p) >= 1`, return `r` with `hardirq(r) == hardirq(p) - 1` and every other
field unchanged.

The same two entries, for a subtraction. R1: a lower bound of 1 on the field gives a lower bound
on the word that makes `p - HARDIRQ_OFFSET` safe (the tree of the missing step is
`0 <= p - HARDIRQ_OFFSET() ✘`). R2: the field assert must restate `hardirq(p) >= 1` itself. `p >= HARDIRQ_OFFSET` is weaker: with an empty
HARDIRQ field and a higher bit set, the subtraction borrows from NMI, and the bit-vector assert
fails.

## Part 3 · `in_interrupt`

Statement: return Linux's test `(p & IRQ_MASK) != 0` (the first `ensures` pins `r` to it), and
prove that it is `true` exactly when `softirq`, `hardirq` or `nmi` of `p` is nonzero.

**R3 · a mask test `m != 0`**, with `m = g & MASK`, meets a `<==>` ensures, which changes the
**goal list**: both directions, "`m != 0` implies some field is nonzero" and back. `MASK` is the
union of the fields' bits (in the guide `0x7_ffff_ffff`, bits 0-34). A bit-vector assert with
`requires m == g & MASK` proves the `<==>`. Leaving a field out of the claim, or a bit out of the
mask, makes it false. Placeholders: `g: u64`, the fields `tickets` and `cars`.

| Experiment | Verifier |
|---|---|
| probe `assert(m != 0 <==> tickets(g) != 0 \|\| cars(g) != 0);` | ✗ unknown |
| probe `assert(((g & 0xffff_ffff) != 0 \|\| ((g >> 32) & 0x7) != 0) <==> tickets(g) != 0 \|\| cars(g) != 0);` | ✓ known |
| probe `assert(m != 0 <==> tickets(g) != 0 \|\| cars(g) != 0) by (bit_vector);` | ✗ assertion `assert(m != 0 <==> tickets(g) != 0 \|\| cars(g) != 0) by (bit_vector);` |
| probe `assert(m != 0 <==> tickets(g) != 0) by (bit_vector) requires m == g & 0x7_ffff_ffff;` | ✗ assertion `assert(m != 0 <==> tickets(g) != 0) by (bit_vector) requires m == g & 0x7_ffff_ffff;` |
| off R3 `assert(m != 0 <==> tickets(g) != 0 \|\| cars(g) != 0) by (bit_vector) requires m == g & 0x7_ffff_ffff;` | ✗ postcondition `b <==> tickets(g) != 0 \|\| cars(g) != 0,` · ✘ `b` |

Exec `m != 0` on a `u32` has a spec, so the returned `bool` is `m != 0` in spec code, and the
assert's fact is the postcondition.

The second probe is known without any bit-vector step: the ordinary solver treats `>>` and `&` as
unknown functions, so it matches the exec copy of the field fns to `tickets(g)` and `cars(g)` by
syntax, but it can never relate them to `g & MASK`. That is why the first `ensures` pins `b` to
the mask test: code that copies the field fns verifies the `<==>` but fails that clause.

## Part 4 · `run`

Statement: apply `ops` from `p`, one `irq_enter` or `irq_exit` per entry. The `requires` says the
depth `hardirq(p) + balance(prefix)` lies in `[0, 15]` for every prefix; the result has HARDIRQ
depth `hardirq(p) + balance(ops@)` and the other fields of `p`.

### Unfolding the balance

**R4 · `assert(log.subrange(0, i + 1).drop_last() =~= log.subrange(0, i));`** changes the
**context**, as in M037 R6: `net` (in the exercise, `balance`) peels off the last entry, and after
this step the verifier sees that the prefix of length `i + 1` is the prefix of length `i` plus
`log[i]`. Placeholders: `log: Seq<bool>`, `0 <= i < log.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(log.subrange(0, i + 1).drop_last() =~= log.subrange(0, i));` | ✗ postcondition `net(log.subrange(0, i + 1)) == net(log.subrange(0, i)) + if log[i] { 1int } else { -1int },` |

### Firing the bound at i + 1

**R5 · mentioning a trigger term** changes the **context**. A known `forall` with
`#[trigger] net(log.subrange(0, j))` is used only at the `j` whose term appears in the function.
The goal here mentions `net(log.subrange(0, i))`, so the bound at `j = i` fires by itself. The one
needed is at `j = i + 1`, and nothing mentions `net(log.subrange(0, i + 1))` yet: R4's step
mentions the prefix, not `net` of it. An assert that mentions it fires the bound there, and with
R4 it gives the goal. Placeholders: `log: Seq<bool>` with `log[i]` true and the bound
`net(prefix) <= 7` for every prefix.

| Experiment | Verifier |
|---|---|
| probe `assert(net(log.subrange(0, i)) < 7);` | ✗ unknown |
| off R5 `assert(net(log.subrange(0, i + 1)) <= 7);` | ✗ postcondition `net(log.subrange(0, i)) < 7,` |

The exercise's `requires` carries the same `#[trigger] balance(ops@.subrange(0, j))`, frozen.
Without a trigger Verus rejects that `forall` ("Could not automatically infer triggers").

### Worked combination

**W1 · R4 + R5 + a restated `forall`:** replay a gate log on a plain counter `c`, starting at `c0`.
The `requires` bounds the count after every prefix. Loop isolation hides it, so the invariant
restates it word for word. In the body: unfold `net` by one entry (R4) and mention the bound at
`i + 1` (R5); that makes `c - 1` safe. After the loop, `=~=` turns the prefix of length
`log.len()` into `log@`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j <= log.len() ==> 0 <= c0 + #[trigger] net(log@.subrange(0, j)) <= 7,` | ✗ assertion `assert(0 <= c0 + net(log@.subrange(0, i + 1)) <= 7);` · ✘ `tmp%% <= tmp%%` |
| off W1 `c == c0 + net(log@.subrange(0, i as int)),` | ✗ overflow `c = c + 1;` · ✗ overflow `c = c - 1;` · ✗ postcondition `c == c0 + net(log@),` · ✘ `c + 1 < 18446744073709551616` |
| off W1 `assert(log@.subrange(0, i + 1).drop_last() =~= log@.subrange(0, i as int));` | ✗ overflow `c = c - 1;` · ✗ invariant maintained `c == c0 + net(log@.subrange(0, i as int)),` · ✘ `0 <= c - 1` |
| off W1 `assert(0 <= c0 + net(log@.subrange(0, i + 1)) <= 7);` | ✗ overflow `c = c - 1;` · ✘ `0 <= c - 1` |
| off W1 `assert(log@.subrange(0, log.len() as int) =~= log@);` | ✗ postcondition `c == c0 + net(log@),` |

`c + 1` needs no step: the invariant's term `net(log@.subrange(0, i))` fires the bound at `i`,
which gives `c <= 7`. Only the step down needs the bound at `i + 1`.

The exercise is W1 with the counter replaced by the word `cur`: `irq_enter(cur)` and
`irq_exit(cur)` in place of `c + 1` and `c - 1`. Their `requires` (`hardirq(cur) < 15`,
`hardirq(cur) >= 1`) take the place of the overflow goals, and one more invariant,
`same_except_hardirq(cur, p)`, carries the other fields through the calls.

## Traps

- **The ordinary solver treats `>>`, `&` and `|` as unknown functions**, even on literals. It
  matches two bit expressions only when they are the same expression (R3's second probe). A fact
  that relates different ones, such as a bound on the word, the fields after an add, or a mask
  against the fields, comes from a `by (bit_vector)` assert (R1, R2, R3).
- **Copying the field spec fns into exec code is not Linux's test.** It matches the `<==>` by
  syntax but fails `r == ((p & IRQ_MASK) != 0)`.
- **A bit-vector assert sees only its own `requires`** (R1's second probe). Restate the depth bound
  and what `r` is in every one.
- **The depth bound is what prevents the carry** (R2). Without `hardirq(p) < 15` in the
  `requires`, `hardirq(p) + 1` and `same_except_hardirq(r, p)` are false at `hardirq(p) == 15`.
- **`irq_exit` needs `hardirq(p) >= 1`, not `p >= HARDIRQ_OFFSET`**: with an empty HARDIRQ field
  and a higher bit set, `p - HARDIRQ_OFFSET` is safe but borrows from NMI.
- **`p | HARDIRQ_OFFSET` is not `p + HARDIRQ_OFFSET`**: it sets bit 16 instead of adding one level.
  With it, the field assert's `requires r == p + HARDIRQ_OFFSET` fails ("requires not
  satisfied"); rewritten to `r == p | HARDIRQ_OFFSET`, the assert itself fails ("bitvector
  assertion not satisfied").
- **The restated `requires` fires only at its trigger** (R5). The precondition of `irq_enter(cur)`
  needs the bound at `i + 1`; mention `balance(ops@.subrange(0, i + 1))` before the call.
- **After `cur = irq_enter(cur)` only its `ensures` are known**, so the invariant must carry
  `same_except_hardirq(cur, p)`; the two calls' `ensures` chain it from one pass to the next.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `g + K` safe from a field bound | `assert(g < 0xffff_ffff_0000_0000) by (bit_vector) requires cars(g) < 7;` before the add | R1 |
| `g - K` safe from a field bound | `assert(g >= K) by (bit_vector) requires field(g) >= 1;` | R1 |
| field facts after an add | `assert(field(h) == field(g) + 1 && others(h, g)) by (bit_vector) requires h == g + K, field(g) < max;` | R2 |
| "some field is nonzero" | `let m = g & MASK;` + `assert(m != 0 <==> …) by (bit_vector) requires m == g & MASK;` | R3 |
| the same bit expression on both sides | known to the ordinary solver by syntax; nothing else about `>>`, `&` is | R3 |
| unfold a last-element spec fn on a prefix | `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i as int));` | R4 |
| a `forall` with `#[trigger] f(j)` at `j = i + 1` | `assert(… f(i + 1) …);` mentions the term | R5 |
| a `requires` inside the loop | restate it in the invariant, with its `#[trigger]` | W1 |
| prefix of length `len` is the whole sequence | `assert(v@.subrange(0, v.len() as int) =~= v@);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

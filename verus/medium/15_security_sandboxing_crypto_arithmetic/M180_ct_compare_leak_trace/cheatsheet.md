# M180 · Constant-time compare, specified by its trace: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants and loop
isolation, `u64`, `Seq` with `push` and `+`, `proof fn` and `proof { }` blocks, `old(x)`/`final(x)`
on a `&mut` parameter, a struct with a `closed spec fn view` inside a `mod`, a recursive spec fn
with `decreases`.
**New here:** a ghost leakage trace that only a trusted module can extend, "constant time" as an
`ensures` on that trace, a trace invariant built from a recursive trace spec fn, an
`<==>` invariant for an OR accumulator, a bit_vector fact with `<==>`, turning "every entry
agrees" into a sequence equality under a case, a leak proved by returning two inputs.

**Words.** *Constant time* means what an observer can measure (which instructions run, which
memory addresses are touched, when the code branches) does not depend on secret data. A *MAC
tag* is a short secret checksum: comparing a received tag with the expected one byte by byte and
returning at the first mismatch (`memcmp`) tells an attacker, through timing, how many leading
bytes were right, so they can guess the tag one byte at a time. A *declassification* is the one
point where a secret-derived value is deliberately made public: here the final yes/no answer.

**How the spec enforces constant time.** Every secret is a `ct::SecretBytes` (view `a@: Seq<u8>`)
or a `ct::SecretU64` (view `x@: u64`), with its data in a private field of `mod ct`. Outside
`mod ct`, exec code cannot read a secret (`a.v` is rustc error E0616), cannot use `a@` (spec mode
only) and cannot build one, so no `if`, loop bound or index can depend on secret bytes. Only the
length is public (`a.len()`). The observer's view is `leak.log()`, a ghost `Seq<ct::Ev>` in a
private field of `ct::Leak`: only `ct::load` (pushes `Ev::Load(i)`, the index touched) and
`ct::declassify_is_zero` (pushes `Ev::Declassify`) extend it, and no code outside `mod ct` can
build or reset a `Leak`. `declassify_is_zero` is also the **only** way to get an exec `bool` from a
secret. The second `ensures` fixes the trace to `ct_eq_trace(n)` then one `Declassify`, where
`ct_eq_trace(n)` = `Load(0), Load(0), Load(1), Load(1), …, Load(n-1), Load(n-1)`: a function of
`n = a@.len()` only. So an early exit (one `Declassify` per byte, and a trace that stops where the
bytes differ) cannot verify, and neither can a body that skips or reorders loads.
`early_exit(a, b, 0)` models that rejected compare as a spec fn, and Part 2 proves that it leaks.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M180` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on the `final(leak).log() == …` ensures | the trace at that return is not `old(leak).log() + ct_eq_trace(n).push(Declassify)`: a missing trace invariant, or a body that loads or declassifies a different number of times | the trace invariant (R2); exactly two loads per index and one declassify, after the loop |
| postcondition not satisfied … `at this exit` (on an early `return`) | the trace at that early return is wrong: an early exit needs a `Declassify`, which the trace does not allow | no early exit: accumulate, then declassify once |
| invariant not satisfied at end of loop body (on the `acc@ == 0 <==> …` invariant) | the new `acc` is not known to be zero exactly when the bytes agree so far; usually the bit fact is missing | call the bit lemma on the views before `acc` is overwritten (R4) |
| postcondition not satisfied on `r == (a@ == b@)`, tree `old(a).view() == old(b).view() ✘` | after the loop every byte agrees when `acc@ == 0`, but the sequence equality is not written under that case | `assert(acc@ == 0 ==> a@ == b@);` (R5) |
| assertion failed (on a bit fact such as `(x \| y) == 0 ==> x == 0`) | the default solver does not know what `\|`, `^`, `&` compute | `by (bit_vector)` (R3) |
| postcondition not satisfied on an ensures about `early_exit(…)`, with good witnesses | the default unfolds a recursive spec fn one level; a compare that gets past byte 0 needs two | `reveal_with_fuel(early_exit, 2);` (R6) |
| unsupported for bit-vector: expression conversion Call(… view …) | a secret's view `acc@` inside a bit_vector formula | state the fact in a lemma on plain `u64` words and pass the views to it (R4) |
| precondition not satisfied on `ct::load(…)` (`i < a@.len()`) | inside the loop the verifier does not know `n == a@.len()` or `a@.len() == b@.len()` (loop isolation) | restate both in the invariant |
| error[E0616]: field `v` of struct `ct::SecretBytes` is private (or field `log` of `ct::Leak`) | exec code read a secret, or touched the trace | work with the `ct` fns only |
| cannot call function `vstd::view::View::view` with mode spec | exec code used `a@` (for example `let s = a@;`) | `@` is for specs and proofs; branch only on `declassify_is_zero` |
| error[E0369]: binary operation `==` cannot be applied to type `vstd::seq::Seq<u8>` | exec code compared two views (`if a@ == b@ { … }`): a `Seq` exists only in specs, so rustc has no exec `==` for it | the same: branch only on `declassify_is_zero` |
| disallowed: constructor for an opaque datatype | `ct::Leak { … }` or `ct::SecretU64 { … }` outside `mod ct` | `ct::zero()`, or a `ct` fn on existing secrets |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `….log() =~= ….log().add(…) ✘` followed by `datatype is opaque here` | a failed `==` between two sequences, compared entry by entry; the note only says the tree cannot split it further. It is not about the closed `log()` or the private fields, and it is not an extra error | find the real cause: a missing trace invariant (R2), an extra or missing `load`/`declassify_is_zero` (R1), a missing lemma call (R4) |

In the trees Verus writes `final(leak)` as `mut_ref_future(old(leak))` and `old(leak)` as
`mut_ref_current(old(leak))`, `s + t` as `s.add(t)`, and a failed sequence equality as `=~=`.

---

## Part 1 · `ct_eq`

Statement: given two secret byte strings `a`, `b` of the same length `n`, return
`r == (a@ == b@)`, and extend the leakage trace by exactly `ct_eq_trace(n)` followed by one
`Declassify`, using only the `ct` fns (see *How the spec enforces constant time*).

### The trace

**R1 · a call that extends the trace, `toy::fetch(b, i, t)`,** changes the **context**: its
`ensures` says the new `t.log()` is the old one with one event pushed, and nothing else about the
tape changes. Outside the module nothing else can touch the tape, so the log is exactly the calls
made, in order. `open_is_zero` (the exercise's `declassify_is_zero`) is logged the same way.
Placeholders: the guide's `toy::Buf` `b` with `b@.len() == 2`, its tape `t: &mut toy::Tape`,
events `toy::Obs::Touch(i)` and `toy::Obs::Open`.

| Experiment | Verifier |
|---|---|
| off R1 `let _w0 = toy::fetch(b, 0, t);` | ✗ postcondition `final(t).log() == old(t).log().push(toy::Obs::Touch(0)).push(toy::Obs::Touch(1)).push(toy::Obs::Open),` · ✘ `(mut_ref_future(old(t))).log() =~= (mut_ref_current(old(t))).log().push(Touch(0)).push(Touch(1)).push(Open)` |
| probe `let _w2 = toy::fetch(b, 0, t);` | ✗ postcondition `final(t).log() == old(t).log().push(toy::Obs::Touch(0)).push(toy::Obs::Touch(1)).push(toy::Obs::Open),` |
| probe `assert(t.log().len() == old(t).log().len() + 2);` | ✓ known |

A load that the result does not even use still shows in the trace: the trace is what the code
does, not what it computes.

**R2 · a trace invariant `t.log() == old(t).log() + scan(i as nat)`** changes the **goal list**:
the trace is a loop invariant like any other, with `old(t)` the tape at the start of the function
(not of the loop). After one pass the log is `(L + scan(i)).push(e)`, and the invariant wants
`L + scan(i + 1)`, which unfolds one level to `L + scan(i).push(e)`. An `==` between sequences
written in an invariant or `ensures` is proved entry by entry, so that regrouping needs no step.
Placeholders: `scan(n)` = `Touch(0), …, Touch(n - 1)`, one read per index (the exercise's
`ct_eq_trace` has two per index).

| Experiment | Verifier |
|---|---|
| off R2 `t.log() == old(t).log() + scan(i as nat),` | ✗ postcondition `final(t).log() == old(t).log() + scan(b@.len()),` |
| probe `assert(t.log() == old(t).log() + scan(i as nat).push(toy::Obs::Touch(i as nat)));` | ✓ known |

### The accumulator

**R3 · `assert(F) by (bit_vector);` with `<==>`** changes the **goal**: the default solver knows
nothing about `|`, `^` or `&`, so even "an OR is zero exactly when both sides are" fails without
it. bit_vector proves both directions on the 64-bit words. The exercise needs one more operation
inside the OR. Placeholders: `x y: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert((x \| y) == 0 ==> x == 0);` | ✗ unknown |
| off R3 `assert((x \| y) == 0 <==> (x == 0 && y == 0)) by (bit_vector);` | ✗ postcondition `(x \| y) == 0 <==> (x == 0 && y == 0),` |

**R4 · an accumulator invariant `acc@ == 0 <==> forall|k: int| 0 <= k < i ==> P(k)`** changes the
**goal list**: `acc` stays zero exactly while every element scanned so far passes. Keeping it
needs the bit fact for the new `acc`, from a `u64` lemma called in a `proof` block on `acc@` and
the new word's view **before** `acc` is overwritten (afterwards `acc@` is the new value).
bit_vector cannot mention a view, so the lemma takes plain `u64` words. Placeholders: `b: &toy::Buf`,
the secret accumulator `acc: toy::Word`, `P(k)` = `b@[k] == 0`, the lemma `r3_or_zero` from R3.

| Experiment | Verifier |
|---|---|
| off R4 `acc@ == 0 <==> forall\|k: int\| 0 <= k < i ==> b@[k] == 0,` | ✗ postcondition `acc@ == 0 <==> forall\|k: int\| 0 <= k < b@.len() ==> b@[k] == 0,` · ✘ `acc.view() == 0` |
| off R4 `proof { r3_or_zero(acc@, w@); }` | ✗ invariant maintained `acc@ == 0 <==> forall\|k: int\| 0 <= k < i ==> b@[k] == 0,` |
| probe `assert(acc@ == 0 ==> b@[i as int] == 0);` | ✓ known |

### The answer

**R5 · `assert(c ==> s == zeros(s.len()));`** changes the **context**. A sequence `==` is proved
entry by entry only where it is written in an `assert` or `ensures` itself. When it sits inside
`c == (…)` (as in the exercise's `r == (a@ == b@)`), the direction "c, hence every entry agrees,
hence the sequences are equal" needs the equality written under the case `c`. The other direction
(equal sequences have equal entries) is automatic. Placeholders: `s: Seq<u8>`, `c: bool` with
`c <==> forall|k| 0 <= k < s.len() ==> s[k] == 0`, `zeros(n)` = `n` zero bytes.

| Experiment | Verifier |
|---|---|
| probe `assert(s == zeros(s.len()) ==> c);` | ✓ known |
| off R5 `assert(c ==> s == zeros(s.len()));` | ✗ postcondition `c == (s == zeros(s.len())),` · ✘ `old(s) == zeros(old(s).len())` |

### Worked combination

**W1 · R1 + R2 + R3 + R4 + R5:** a constant-time "is this buffer all zeros?" (checking that a key
was wiped): fetch every byte once, OR them into one secret word, open it once. The trace is
`scan(n)` then one `Open`, whatever the bytes. One buffer and an OR of bytes: the exercise has
two buffers, two loads per index, and ORs in a *difference* of the two bytes.

| Experiment | Verifier |
|---|---|
| off W1 `t.log() == old(t).log() + scan(i as nat),` | ✗ postcondition `final(t).log() == old(t).log() + scan(b@.len()).push(toy::Obs::Open),` · ✘ `(mut_ref_future(old(t))).log() =~= (mut_ref_current(old(t))).log().add(scan(old(b).view().len()).push(Open))` |
| off W1 `acc@ == 0 <==> forall\|k: int\| 0 <= k < i ==> b@[k] == 0,` | ✗ assertion `assert(acc@ == 0 ==> b@ == zeros(b@.len()));` · ✗ postcondition `r == (b@ == zeros(b@.len())),` |
| off W1 `proof { r3_or_zero(acc@, w@); }` | ✗ invariant maintained `acc@ == 0 <==> forall\|k: int\| 0 <= k < i ==> b@[k] == 0,` |
| off W1 `assert(acc@ == 0 ==> b@ == zeros(b@.len()));` | ✗ postcondition `r == (b@ == zeros(b@.len())),` · ✘ `old(b).view() == zeros(old(b).view().len())` |
| probe `if !toy::open_is_zero(&acc, t) { return false; }` | ✗ postcondition `final(t).log() == old(t).log() + scan(b@.len()).push(toy::Obs::Open),` |

The last probe is an extra early check: its second `Open` is what an early-exit loop would add
on every byte, and the trace forbids it.

The exercise follows the same plan with a different identity: `acc | (x ^ y)` is zero exactly
when `acc` is zero and `x == y` (`x ^ y` is zero exactly when `x == y`). Its trace invariant uses
`ct_eq_trace`, and its loop body loads `a[i]` then `b[i]`.

## Part 2 · `early_exit_leaks`

Statement: `early_exit(a, b, i)` is the answer (`.0`) and the trace (`.1`) of a compare that loads
and declassifies byte by byte from `i` on and returns at the first mismatch. Return two secrets
`w.0`, `w.1` and one guess `w.2`, all of the same length, where the two answers are the same and the
two traces differ. So the trace is not a function of the public length: it tells the attacker more
than the answer does.

**R6 · `reveal_with_fuel(find7, 2);` before a tuple of witnesses** changes the **context**. "There
are inputs with the same answer and different traces" is a `proof fn` that *returns* such inputs:
its `ensures` is then about concrete sequences, and the verifier only has to unfold the spec fn on
them. By itself it unfolds a recursive spec fn one level; from this line on, two. Placeholders:
`find7(s, i)` = a search for the byte 7 from `i` on that stops at the first hit, with its answer and
trace; the witnesses `w.0`, `w.1`.

| Experiment | Verifier |
|---|---|
| probe `assert(find7(seq![7u8, 0], 0).0);` | ✓ known |
| probe `assert(find7(seq![0u8, 7], 0).0);` | ✗ unknown |
| off R6 `reveal_with_fuel(find7, 2);` | ✗ postcondition `find7(w.0, 0).0 == find7(w.1, 0).0,` · ✗ postcondition `find7(w.0, 0).1 != find7(w.1, 0).1,` |
| probe `return (seq![7u8, 0], seq![7u8, 1]);` | ✗ postcondition `find7(w.0, 0).1 != find7(w.1, 0).1,` |

The last probe's two searches both stop at byte 0, so they leave the same trace. The exercise is R6
with a compare in place of a search: it runs longest when the mismatch is last.

## Traps

- **There is no way to branch on the bytes, and that is the point.** `let s = a@;` is "cannot call
  function `vstd::view::View::view` with mode spec"; `if a@ == b@ { … }` is rustc's
  "error[E0369]: binary operation `==` cannot be applied to type `vstd::seq::Seq<u8>`"; `a.v` is
  E0616. The only exec `bool` from a secret is `declassify_is_zero`, and each call is a
  `Declassify` in the trace.
- **One `Declassify`, after the loop.** An early `return false` inside the loop needs a declassify
  per byte: "postcondition not satisfied … at this exit" on the trace `ensures`, and the trace
  invariant fails too.
- **Two loads per index, nothing more.** Loading `a[i]` twice (instead of `a[i]` and `b[i]`) gives
  the right trace but the wrong `acc`: the `acc` invariant fails. `Load(i)` does not record which
  buffer, so loading `b[i]` before `a[i]` also verifies.
- **The default solver knows nothing about `|` and `^`** (R3). Without the lemma call, the `acc`
  invariant is "not satisfied at end of loop body".
- **Call the lemma before `acc = ct::or(…)`.** Afterwards `acc@` is the new value, and the lemma
  would speak about the wrong word.
- **Never write a view inside a bit_vector formula.** `acc@` there is "unsupported for bit-vector";
  pass the views to a `u64` lemma (R4).
- **Restate `n == a@.len()` and `a@.len() == b@.len()` in the invariant.** Loop isolation hides
  the `requires`, and `ct::load(b, i, leak)` needs `i < b@.len()`.
- **`r == (a@ == b@)` needs one assert** (R5): the sequence equality is not proved entry by entry
  inside `r == (…)`.
- **A leak needs the same answer.** One right secret and one wrong before its last byte also give
  different traces, but the answer already tells those apart. Take two wrong secrets, wrong at
  different indices.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a secret byte, logging the index | `let x = ct::load(a, i, leak);` | R1 |
| the trace so far, as an invariant | `invariant leak.log() == old(leak).log() + trace(i as nat)` | R2 |
| prove a bit fact with both directions | `assert((x \| y) == 0 <==> (x == 0 && y == 0)) by (bit_vector);` | R3 |
| "acc is zero exactly while all agree" | `invariant acc@ == 0 <==> forall\|k: int\| 0 <= k < i ==> …` | R4 |
| use the bit fact on secret words | `proof { lemma(acc@, x@, y@); }` before `acc` is overwritten | R4 |
| a sequence equality under a case | `assert(c ==> s == t);` | R5 |
| the one public answer | `ct::declassify_is_zero(&acc, leak)` as the last expression | W1 |
| "x and y differ" as a word that is zero iff they are equal | `ct::xor(&x, &y)` | Part 1 |
| show that inputs with a property exist | a `proof fn` that returns them: `reveal_with_fuel(f, 2);` then a tuple of `seq![…]` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

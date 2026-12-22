# M100 · Fork two half-sums: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `Vec` and its view `v@`, `Seq`
and `subrange`, `spec fn`, `proof fn`, `proof { }` blocks. From E074 (*Join a spawned thread*):
`spawn` with a closure that has an `ensures`, `h.predicate`, `join`. **New here:** cutting a `Vec`
with `split_off`, a thread that owns a whole `Vec`, a pair of handles with separate promises, and an
overflow bound that comes from a lemma about a spec fn.

**Terms.** **Fork-join** is the pattern "start threads on parts of the work (fork), wait for all of
them (join), combine the results". A **`JoinHandle<T>`** `h` is the object that waits for a thread
whose result has type `T`. `h.predicate(x)` is what is promised about any result `x`.

**Why no lock.** The two threads share nothing: `split_off` makes two separate `Vec`s, and each thread
owns one of them. So the proof has no invariant, only the promise of each thread. For the same reason
the memory model plays no role. It is **sequentially consistent** (all threads see one common order of
the operations on shared memory), but here there is no shared memory.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M100` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `forall … r.0.predicate(x) ==> …` | the closure behind that handle does not promise that much | give the closure an `ensures` (R2); check the order of the pair and the cut point (W1) |
| unable to prove post-condition of closure | the closure's body does not prove the closure's own `ensures` | fix the body |
| precondition not satisfied, at `split_off` | the cut point is not known to be at most the length | cut at a point that is, such as half of the length (R1) |
| possible arithmetic underflow/overflow, on an exec `+` or `-` | no number bounds the operands, even if their exact meaning is known | call the bound lemma in a `proof` block (R5) |
| postcondition not satisfied, on a clause with the spec fn of the whole sequence | nothing relates the two parts to the whole | call the cut lemma (R4) |
| could not prove termination | a lemma calls itself on an argument that is not known to be smaller | put the call under `if s.len() > 0` (R3) |
| E0596 ``cannot borrow `v` as mutable`` | `split_off` changes the `Vec`, and `v` is not `mut` | `let mut head = v;` (R1) |
| E0382 ``borrow of moved value: `v` `` | the `Vec` is used in exec code after a thread took it | read what you need before the `spawn` (R2) |
| E0597 `does not live long enough` | the closure borrows the `Vec`, but the thread may outlive the function | write `move \|\|` (R2) |
| ``cannot call function `…` with mode proof`` | a lemma called as a plain statement | wrap it in `proof { }` (R4) |
| The Verus types 'nat' and 'int' can only be used in ghost code | `as int` in a lemma call outside `proof { }` | wrap the call in `proof { }` (R4) |
| E0308 ``expected `int`, found integer`` | a literal passed to a lemma outside `proof { }` | wrap the call in `proof { }` (R4) |
| E0308 ``expected `int`, found `nat` `` | `s.len() / 2` is a `nat`, and the lemma's parameter is an `int` | `s.len() as int / 2` |
| note: recommendation not met | a spec-code use such as `v@.subrange(0, 3)` or `s.drop_last()` whose range condition is not known there. It is information, not an error, and it is printed only beside a real error in the same function | fix the real errors; the note goes with them (R1, R3) |

In the trees `old(v)` is the parameter `v` as it was passed in, `v.view()` is `v@`, and `clip(u32, e)`
is `e` as a `u32`. `mut_ref_current(x)` is the value of `x` just before a call that changes `x`, and a
name with `tmp%` in it is a value that Verus named itself, such as an argument of the call.

---

## Part 1 · `spawn_halves`

Statement: given `v` with at most 1,000,000 elements, return a pair of handles. Any result of the
first thread is `sum(front(v@))`, and any result of the second is `sum(back(v@))`, where `front` is
the first `len / 2` elements and `back` is the rest.

### Cutting a Vec

**R1 · `let tail = head.split_off(at);`** cuts a `Vec` in two with one call. It adds the **goal**
`at <= head.len()`. Then the **context** has `head@ == old head@.subrange(0, at)`, and `tail@` is
the rest. `split_off` changes `head`, so rebind a parameter first: `let mut head = v;`. In proofs `v@`
still means the whole `Vec` as it was passed in, even after `v` has moved into `head`. Placeholders:
`v: Vec<u8>`, `at = 3`.

| Experiment | Verifier |
|---|---|
| off R1 `v.len() >= 3,` | ✗ precondition `let tail = head.split_off(3);` |
| probe `let bad = v.split_off(3);` | ✗ unknown |
| probe `assert(head@ + tail@ == v@);` | ✓ known |
| probe `assert(head@ == v@);` | ✗ assertion `assert(head@ == v@);` |
| probe `assert(tail.len() > 0);` | ✗ assertion `assert(tail.len() > 0);` |

Without the R1 step, the tree says `tmp% <= (mut_ref_current(tmp%)).view().len()`: the cut point 3 is
not known to be at most the length that `head` has before the call. Two notes, "recommendation not
met", stand at the two `ensures`. They ask the same question about the two `subrange`s and are not
errors.

The first probe is a Rust error, E0596. The last one fails because a cut at the full length leaves an
empty `tail`.

### A thread that owns its data

**R2 · `spawn(move || -> (x: T) ensures … { … })` with a `Vec` inside** moves the whole `Vec` into the
thread, so no other thread can touch it. The `ensures` may talk about `v@`, and it changes the
**context** of whoever holds the handle: `h.predicate(x)` implies those clauses about `x`, and nothing
else. The clauses are also **goals** for the closure's body, where the function's `requires` are
known. Placeholders: `v: Vec<u8>` with `v.len() > 0`; the thread returns `v[0]`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures x == v@[0],` | ✗ postcondition `forall\|x: u8\| #[trigger] h.predicate(x) ==> x == v@[0],` |
| probe `assert(v.len() > 0);` | ✓ known |
| probe `let n = v.len();` | ✗ unknown |
| probe `assert(v@.len() > 0);` | ✓ known |

The last two probes stand after the `spawn`. Exec code has lost `v` (E0382, "borrow of moved
value"), but a proof may still speak about the value that it had.

### Worked combination

**W1 · R1 + R2, twice:** a packet is a 4-byte header followed by a payload. One thread returns the
header's first byte, the other the payload's length. Each closure promises something about its own
part. The facts from `split_off` turn that into the function's `ensures` about the whole packet, with
no extra step.

| Experiment | Verifier |
|---|---|
| off W1 `ensures x == header@[0],` | ✗ postcondition `forall\|x: u8\| #[trigger] r.0.predicate(x) ==> x == v@[0],` · ✘ `x == old(v).view().index(0)` |
| off W1 `ensures n == payload@.len(),` | ✗ postcondition `forall\|n: usize\| #[trigger] r.1.predicate(n) ==> n == v@.len() - 4,` · ✘ `n == old(v).view().len() - 4` |
| probe `assert(payload@.len() == v@.len() - 4);` | ✓ known |

## Part 2 · `lemma_sum_bound`

Statement: for every sequence `s` of `u32`s, `0 <= sum(s) <= s.len() * u32::MAX`.

### A bound by induction

**R3 · the lemma calls itself on `s.drop_last()`**, which changes the **context**: its `ensures` for
the shorter sequence become known. The verifier unfolds `zeros(s)` one level by itself, to
`zeros(s.drop_last())` plus 0 or 1. Without the call it knows nothing about that smaller count. The
call adds the **goal** that the `decreases` measure gets smaller, which needs `s.len() > 0`.
Placeholders: `zeros(s)`, the number of 0 bytes in `s: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| probe `r3_zeros_bound(s.drop_last());` | ✗ termination `r3_zeros_bound(s.drop_last());` |
| off R3 `r3_zeros_bound(s.drop_last());` | ✗ postcondition `0 <= zeros(s) <= s.len(),` |

The probe stands outside the `if`, where `s` may be empty. The note "recommendation not met" printed
with it says the same about `s.drop_last()`.

## Part 3 · `add_halves`

Statement: given `a == sum(front(s))` and `b == sum(back(s))` for a ghost sequence `s` of at most
1,000,000 elements, return `sum(s)` as a `u64`.

### From the parts to the whole

**R4 · a lemma about a `Ghost` parameter.** `Ghost(s): Ghost<Seq<u8>>` brings a sequence that only
proofs may read. The running code has two counts, and `s` says what they count. The call
`proof { lemma_zeros_cut(s, 4); }` changes the **context**: it relates the counts of the two parts to
`zeros(s)`. Placeholders: `a`, `b`: the counts of `s.subrange(0, 4)` and of the rest.

| Experiment | Verifier |
|---|---|
| probe `let n = s.len();` | ✗ unknown |
| probe `lemma_zeros_cut(s, 4);` | ✗ unknown |
| off R4 `proof { lemma_zeros_cut(s, 4); }` | ✗ postcondition `r == (zeros(s) != 0),` |
| probe `assert(a + b == zeros(s));` | ✓ known |

The first two probes are rejected before verification: "cannot call function `vstd::seq::Seq::len`
with mode spec", and E0308 "expected `int`, found integer". The second message does not mention the
missing `proof { }`, but that is the cause.

### An overflow bound from a lemma

**R5 · `proof { bound(s); }` before `a + b`** changes the **context**. Exec `a + b` has the overflow
**goal** `a + b < 2^32`. Knowing `a == zeros(s)` exactly does not help, because the verifier has no
upper bound on `zeros(s)` until the lemma supplies one. Then the lengths, bounded by `requires`, bound
the counts. Placeholders: `a == zeros(s)`, `b == zeros(t)`, two sequences of at most 1000 bytes.

| Experiment | Verifier |
|---|---|
| probe `assert(a <= s.len());` | ✗ assertion `assert(a <= s.len());` |
| off R5 `proof { r3_zeros_bound(s); r3_zeros_bound(t); }` | ✗ overflow `a + b` · ✘ `a + b < 4294967296` |
| probe `assert(a + b <= 2000);` | ✓ known |

### Worked combination

**W2 · R3 + R4 + R5:** how many bytes are *not* zero, from the length `n` and the counts `a` and `b`
of the two parts. The cut lemma makes `a + b` the count of all of `s`. The bound says that this is at
most `n`, so neither subtraction goes below 0.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_zeros_cut(s, 4);` | ✗ overflow `n - a - b` · ✗ postcondition `r == s.len() - zeros(s),` |
| off W2 `r3_zeros_bound(s);` | ✗ overflow `n - a - b` · ✘ `0 <= n - a` |

The exercise has a sum in place of the difference, and one bound on the whole `s` is enough there too.

## Traps

- **The verifier does not see which thread does the work.** Calling `seq_sum` on both halves before the
  spawns, and only handing the two numbers to the threads, verifies too, but nothing runs in parallel.
  Call `seq_sum` inside the closures.
- **A closure without an `ensures` promises nothing** (R2), even if its body is right.
- **The order of the pair matters.** `(h1, h0)` breaks both clauses.
- **`front` rounds down.** For an odd length the back half is the longer one, so cut at `len / 2`,
  which is what `split_off(left.len() / 2)` does.
- **Exact is not bounded** (R5). `a == sum(front(s))` pins `a` down, and still `a + b` may overflow as
  far as the verifier knows. `a.wrapping_add(b)` avoids the overflow error, but then the
  postcondition fails for the same reason.
- **`s.len() / 2` is a `nat`** in proof code. The lemma wants an `int`: `s.len() as int / 2`.
- **`join` can return `Err`**, and then nothing is known. That is why the given `par_sum` returns an
  `Option`. Your functions do not join, so they do not need one.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a parameter you may change | `let mut head = v;` | R1 |
| cut a `Vec` at `at` | `let tail = head.split_off(at);` (goal: `at <= head.len()`) | R1 |
| give a `Vec` to a thread | use it in a `move \|\|` closure | R2 |
| promise something about the result | `spawn(move \|\| -> (x: T) ensures P(x, v@), { … })` | R2 |
| two threads, two promises | return `(h0, h1)`; `ensures` with `r.0.predicate`, `r.1.predicate` | W1 |
| a bound on a recursive spec fn | `if s.len() > 0 { lemma(s.drop_last()); }` | R3 |
| relate two parts to the whole | `proof { cut_lemma(s, m); }` | R4 |
| exec `+` or `-` on values known only through a spec fn | call its bound lemma first | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# M189 · Landlock policies only restrict: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `spec fn`, `proof fn`, `if`/`else`,
`Seq` with `len`, `last`, `drop_last`, `push`, `take`, `subrange`, `insert`, and `=~=` on
sequences.
**New here:** a recursive `proof fn` as an induction on a sequence, a `by (bit_vector)` lemma on
plain `u64` words called at spec values, prefix transitivity through `=~=` on two prefixes, and
what `drop_last()` of a `push` or an `insert` is.

**Words.** *Landlock* is Linux's unprivileged sandbox. A process creates a *ruleset* that names
the rights it *handles* (`landlock_create_ruleset`), adds `LANDLOCK_RULE_PATH_BENEATH` rules to it
(`landlock_add_rule`: "these rights on this directory and everything beneath it"), and calls
`landlock_restrict_self`. From then on, a handled right on a file is allowed only if some rule
on the file or one of its ancestor directories grants it; a right the ruleset does not handle is
left alone. Every later `landlock_restrict_self` adds one more *layer*, and the kernel requires
every layer to allow. ABI v1 has 13 filesystem rights, one bit each (`EXECUTE` = bit 0 …
`MAKE_SYM` = bit 12), so a set of rights is a `u64` mask: `x & y` is the intersection, `x | y` the
union, `!y` the complement, and `subset(x, y)` is `x & !y == 0` ("no bit of `x` outside `y`"). A
path is its components; `is_prefix(q, p)` compares whole components, so `/home/al` is not a
prefix of `/home/alice` (a string prefix would be, which is a classic sandbox bug).
`s.insert(i, r)` is `s` with `r` at index `i` and the entries from `i` on moved up by one.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M189` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | the facts known at the end of the proof fn do not give that clause | the missing recursive call (R2), `=~=` (R3, R4) or helper call (R1) |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known at the call | call it after the fact it needs (W1: after the recursive call) |
| assertion failed, on a plain `assert` of a bit fact | the default solver knows nothing about `&`, `\|`, `!` | prove it `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the bit fact is false at 64 bits, or its hypothesis is neither on the left of `==>` nor in the attached `requires` | add the hypothesis to the formula (R1) |
| unsupported for bit-vector: expression conversion Call(…) | a call it cannot inline, such as `s.len()`, inside a `by (bit_vector)` formula (a non-recursive spec fn like `subset` is inlined and fine) | a lemma on plain `u64` words, called at those values (R1) |
| Verus prints nothing and keeps running | a `by (bit_vector)` formula that mentions a recursive spec fn call, such as `granted(rules, q)`, hangs: measured over 60 s with no output | stop it (Ctrl+C), then as the row above |
| could not prove termination | a recursive call on a sequence that is not shorter (`rules` instead of `rules.drop_last()`) | recurse on `drop_last()` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … | information about a `forall`, not an error | nothing |

In the trees of a proof fn, Verus writes each parameter `x` as `old(x)` (its value at the
start), and `s.take(n)` as `s.subrange(0, n)`.

---

## Part 1 · `granted_beneath`

Statement: if `q` is a prefix of `p` (a directory and a path beneath it), every right some rule
grants on `q` is also granted on `p`. `granted` peels off the **last** rule, so the proof is an
induction on `rules.drop_last()`.

### Bit facts on plain words

**R1 · `assert(F) by (bit_vector)` in a proof fn on `u64` words** changes the **goal**: `&`, `|`
and `!` mean nothing to the default solver, so a plain `assert` of a true bit fact fails.
`by (bit_vector)` proves `F` on the 64-bit words, seeing only `F` and an attached `requires`, not
the function's own `requires`. So a hypothesis goes into that attached `requires` or on the left
of `==>`. A non-recursive spec fn such as `subset(x, y)` it inlines, but it rejects a call it
cannot inline, such as `s.len()`, and hangs on a recursive one such as `granted(…)`. So a bit
fact about `granted(…)` is a lemma on plain words `a, b, c`, called at the `granted` values. Placeholders:
`a b c: u64`, AND instead of the exercise's OR.

| Experiment | Verifier |
|---|---|
| off R1 `assert((a & c) & !(b & c) == 0) by (bit_vector) requires a & !b == 0;` | ✗ postcondition `(a & c) & !(b & c) == 0,` · ✘ `old(a) & old(c) & !(old(b) & old(c)) == 0` |
| off R1 `assert(a & !b == 0 ==> (a & c) & !b == 0) by (bit_vector);` | ✗ postcondition `(a & c) & !b == 0,` · ✘ `old(a) & old(c) & !old(b) == 0` |
| probe `assert((a & c) & !b == 0);` | ✗ unknown |
| probe `assert((a & c) & !b == 0) by (bit_vector);` | ✗ unknown |

The first probe is the default solver; the second is bit_vector without the hypothesis, which it
cannot see in the function's `requires` ("bitvector assertion not satisfied").

### Induction

**R2 · a recursive call on `s.drop_last()`** changes the **context**: the proof fn's own
`ensures`, for the shorter sequence, become known (the induction hypothesis). The
`decreases s.len()` makes each recursive call a termination goal, met because `drop_last()` is
shorter. A recursive spec fn such as `total(s)` unfolds one level by itself, onto
`total(s.drop_last())`, but nothing is known about that until the call. Placeholders:
`s: Seq<u32>`, `total(s)` the sum.

| Experiment | Verifier |
|---|---|
| off R2 `r2_total_bound(s.drop_last());` | ✗ postcondition `total(s) <= s.len() * 0xFFFF_FFFF` |
| probe `assert(total(s.drop_last()) <= (s.len() - 1) * 0xFFFF_FFFF);` | ✗ unknown |

The probe sits before the call: there the hypothesis is not known yet.

### A prefix of a prefix

**R3 · `assert(s.take(n) =~= u.take(n));`** changes the **context**. From "`u` starts with `t`"
and "`s` starts with `u`", the verifier does not see that `s` starts with `t`: the goal is an
equality of sequences inside a spec fn's body, which it does not compare entry by entry by itself.
The `=~=` makes it compare `s` and `u` on their first `n = t.len()` entries; afterwards the two
prefixes are equal. In the exercise the prefix is `p.subrange(0, n)` and the middle path is `q`.
Placeholders: `s u t: Seq<u8>`, `starts_with(s, t)`, written with `take`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.take(t.len() as int) =~= u.take(t.len() as int));` | ✗ postcondition `starts_with(s, t)` · ✘ `old(s).subrange(0, old(t).len()) == old(t)` |
| probe `assert(s.take(t.len() as int) == t);` | ✓ known |

The probe shows the other way to say it: an `==` between sequences written in an `assert` itself
is also proved entry by entry.

### Worked combination

**W1 · R1 + R2:** `low_and(s, t)` ANDs the entries of `s` below `t`, so a higher threshold ANDs
in more entries and leaves fewer bits: `low_and(s, t2)` is a subset of `low_and(s, t1)` when
`t1 <= t2`. No entries: all ones on both sides, one bit_vector fact. Otherwise the recursive call,
then R1's lemma at the two shorter values and `s.last()`. The exercise has OR instead of AND (so
its lemma's identities differ, and its base case is `0`), and a path prefix instead of a
threshold (so it also needs R3).

| Experiment | Verifier |
|---|---|
| off W1 `assert(0xFFFF_FFFF_FFFF_FFFFu64 & !0xFFFF_FFFF_FFFF_FFFFu64 == 0) by (bit_vector);` | ✗ postcondition `low_and(s, t2) & !low_and(s, t1) == 0` |
| off W1 `w1_low_and_shrinks(s.drop_last(), t1, t2);` | ✗ precondition `a & !b == 0` · ✗ postcondition `low_and(s, t2) & !low_and(s, t1) == 0` |
| off W1 `r1_and_keeps(low_and(s.drop_last(), t2), low_and(s.drop_last(), t1), s.last());` | ✗ postcondition `low_and(s, t2) & !low_and(s, t1) == 0` |

Without the recursive call, R1's lemma is called without its `requires` known: two errors.

## Part 2 · `add_rule_never_revokes`

Statement: inserting a rule at any index `0 <= i <= rules.len()` keeps every right that was
granted on `p`. The same induction as Part 1, with a case split on where the new rule lands.

**R4 · `assert(s.push(x).drop_last() =~= s);`** changes the **context**. A fold that peels off the
last entry unfolds `f(s.push(x))` onto `f(s.push(x).drop_last())`, and the verifier does not see
by itself that this sequence is `s`. After the `=~=` it is, and `f(s)` is the term the goal
mentions. The last entry itself, `s.push(x).last() == x`, it does see. For an insert:
`s.insert(i, x).drop_last()` is `s` when `i == s.len()` (the insert is a push), and
`s.drop_last().insert(i, x)` when `i < s.len()` (W2). Placeholders: `s: Seq<u32>`, `x: u32`, the
sum `total`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `total(s.push(x)) == total(s) + x` |
| probe `assert(s.push(x).last() == x);` | ✓ known |

**W2 · R2 + R4 on an insert:** inserting `x` anywhere adds `x` to the total. At the end, the
insert is a push. Before the end, the last entry is still the last one (the probe), the recursive
call covers the shorter sequence at the same `i`, and R4's `=~=` says what dropping the last entry
of the insert gives. The exercise has subset instead of `==`, so each branch also calls Part 1's
helper.

| Experiment | Verifier |
|---|---|
| off W2 `assert(s.insert(i, x).drop_last() =~= s);` | ✗ postcondition `total(s.insert(i, x)) == total(s) + x` |
| probe `assert(s.insert(i, x).last() == s.last());` | ✓ known |
| off W2 `w2_total_insert(s.drop_last(), i, x);` | ✗ postcondition `total(s.insert(i, x)) == total(s) + x` |
| off W2 `assert(s.insert(i, x).drop_last() =~= s.drop_last().insert(i, x));` | ✗ postcondition `total(s.insert(i, x)) == total(s) + x` |

## Part 3 · `stack_never_grants`

Statement: if the stack with one more layer `l` allows a request, the stack without it already
did, so `landlock_restrict_self` can only take rights away. `allowed` peels off the last layer, so
this is R4 alone: one `=~=` on `layers.push(l).drop_last()`, and the unfolded `allowed` of the
longer stack contains `allowed(layers, p, req)`. No induction is needed.

## Part 4 · `add_rule_keeps_access`

Statement: if the stack whose newest layer is `l` allows a request, the same stack with one more
rule in `l` allows it too. `add_rule(l, i, r)` is `l` with `r` inserted at index `i` of its rules
and the same `handled`. The rule goes into the newest layer because `landlock_add_rule` fills a
ruleset before `landlock_restrict_self` enforces it; a layer already enforced does not change.

No induction and no new construct. R4's `=~=` at both pushed stacks leaves the same older layers
on both sides, so only the last layer is left to compare. Part 2's lemma, called at `l.rules`,
says its old grant is a subset of its new one. The request's handled bits, `req & l.handled`,
are a subset of the old grant, so they are a subset of the new one: a second R1 lemma on plain
words, with both hypotheses on the left of `==>`.

## Traps

- **bit_vector sees only its own formula** and an attached `requires`. Write the helper's
  hypotheses on the left of `==>`, and never put `granted(…)` inside the formula: a recursive
  spec fn call there makes Verus hang with no output. Call the helper at the `granted` values.
- **`granted` and `allowed` peel off the last element.** The induction is on `rules.drop_last()`,
  and the rule that may add rights is `rules.last()`, not `rules[0]`.
- **The base case is a bit fact too.** `0 & !0 == 0` is unknown to the default solver ("assertion
  failed" on a plain assert); the helper's `a & !a == 0` at `a = 0` gives it.
- **`i == rules.len()` is its own case.** The recursive call needs `i <= rules.len() - 1`, and
  there the insert is a push, whose `drop_last()` is `rules` itself (R4). The same `a & !a == 0`
  then gives `g & !(g | r.access) == 0`.
- **Part 2 is about one rule list, Part 4 about the stack.** Its lemma gives a subset of grants;
  the step to `req & l.handled & !granted(…) == 0` is a bit fact of its own, so without the second
  helper `add_rule_keeps_access` still fails.
- **A recursive call on `rules`** instead of `rules.drop_last()` is "could not prove termination".
- **Two prefixes must be compared** (R3): knowing `is_prefix(q, p)` and `is_prefix(r.path, q)`
  is not enough until an assert compares `p` and `q` on their first `r.path.len()` components.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit fact about `&`, `\|`, `!` | `assert(h ==> F) by (bit_vector);` or `… by (bit_vector) requires h;` | R1 |
| a bit fact about spec values | a `proof fn` on plain `u64` words, called at those values | R1 |
| `0 & !0 == 0`, `a & !a == 0` | inside the bit_vector helper | R1 |
| induction on a sequence | `if s.len() > 0 { lemma(s.drop_last(), …); }` with `decreases s.len()` | R2 |
| a prefix of a prefix is a prefix | `assert(p.subrange(0, n) =~= q.subrange(0, n));` | R3 |
| unfold a last-element fold on a push | `assert(s.push(x).drop_last() =~= s);` | R4 |
| unfold it on an insert, `i < s.len()` | `assert(s.insert(i, x).drop_last() =~= s.drop_last().insert(i, x));` | R4, W2 |
| subset of masks | `x & !y == 0` | |
| a subset of a subset is a subset | `assert(a & !b == 0 && b & !c == 0 ==> a & !c == 0) by (bit_vector);` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

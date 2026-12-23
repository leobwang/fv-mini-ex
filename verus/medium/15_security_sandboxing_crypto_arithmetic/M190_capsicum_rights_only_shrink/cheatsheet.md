# M190 · Capsicum rights only shrink: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `proof fn` and `proof { }`
blocks, a struct with private fields and `pub closed spec fn` observers,
`#[verifier::type_invariant]` with `use_type_invariant` (E064, E089).
**New here:** a `Ghost<T>` field (spec-only state in an exec struct), bit facts about masks with
`assert … by (bit_vector)`, with and without an attached `requires`, `use_type_invariant(&*self)`
and a field write through `&mut self` (whose invariant goal comes after the write), and a lemma
called under `if b` for an `ensures b ==> P`.

**Words.** *Capsicum* is FreeBSD's capability mode: a sandboxed process loses access to global
namespaces and can act only through the file descriptors it holds, each with a *rights* word, one
bit per operation (`CAP_READ`, `CAP_WRITE`, `CAP_SEEK`, …). `cap_rights_limit(2)` replaces a
descriptor's rights by a subset, and fails with `ENOTCAPABLE` if the new set is not a subset;
there is no call that adds rights. The model simplifies twice: its `limit` intersects
(`rights & mask`) instead of failing, and a set of rights is one `u64` mask (the real
`cap_rights_t` is two words carrying version and index bits). In the model, `subset(x, y)`,
defined as `x & !y == 0`, says that no bit of `x` lies outside `y` (`!y` is the bitwise complement, `&` the bitwise and). The ghost `max` is the original grant: the
rights the descriptor had when `new` created it. `new` is unrestricted: it models the `open()`
that happens before `cap_enter`, and any caller may use it to mint a fresh full grant on any fd
(in real capability mode `open()` is forbidden). The model has one derivation chain per handle
(a parent and the handles derived from it share `max`); there is no derivation tree and no
revocation.

**Why this proves "no amplification".** Verus checks the type invariant at every struct literal
and every field write, wherever it happens. So once `inv` says `subset(rights, max)`, every
`CapFd` that can ever exist satisfies it, whatever sequence of `new`, `limit` and `derive` calls
produced it, and `allows` turns it into the security property: a granted request lies inside that
handle's `max`. The claim is per handle: `limit` and `derive` never add a right, but a fresh `new`
on the same fd starts a new grant.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M190` checks that.
Some probes fail with a message that is not a proof goal (a struct literal or a field write that
breaks the invariant, a mode error); their rows read `✗ unknown` followed by Verus's message.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what is known at the return does not imply that clause; here usually a bit fact that no lemma supplied | call the lemma that states it (R3), before the write if it is about the old value |
| precondition not satisfied, pointing at a lemma's `requires` (tree `tmp% & !tmp% == 0 ✘`) | a lemma call whose hypothesis is not known there; `tmp%` is an argument, such as `self.max@` | `use_type_invariant` first (R1, R5), the other lemma first, or the call under `if b` (R6) |
| assertion failed (on a bit fact such as `x & !(x \| y) == 0`) | the default solver does not know what `&`, `\|`, `!` compute | `by (bit_vector)` (R3) |
| bitvector assertion not satisfied | the formula is false on fixed-width words **as written**: bit_vector sees only the formula and its own `requires`, not the function's `requires` or earlier facts | attach the hypothesis: `by (bit_vector) requires A;` (R4) |
| unsupported for bit-vector: expression conversion UnaryOpr(Field(…)) | a field (`self.rights`) or a ghost view (`self.max@`) inside a bit_vector formula | state the fact in a lemma on plain words and pass the fields as arguments (R5) |
| constructed value may fail to meet its declared type invariant (with `type invariant declared here` on `inv`) | a struct literal whose fields are not shown to satisfy `inv`; the tree writes the new value as `tmp%` | the lemma call that proves `inv` of the new fields, before the literal (R2) |
| value may fail to meet its declared type invariant after assignment | a field write through `&mut self` that leaves `inv` unproved for the new value | the lemma calls before the write, from the old value's `inv` (R5) |
| this type is not a datatype | `use_type_invariant(self)` with `self: &mut CapFd` | `use_type_invariant(&*self)` (R5) |
| cannot perform operation with mode spec, … Field … `max` … | exec code read a `Ghost` field (`let g = self.max@;`) | use it only inside `proof { }`, `ensures` or another `Ghost(…)` (R2, R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))` and `old(self)` as
`mut_ref_current(old(self))`; a parameter `x` appears as `old(x)`. A `|` inside an expression is the
bitwise or; a `|` at the start of a line only draws the tree.

---

## Part 1 · `inv`

Statement: `CapFd` has private fields `fd: u32`, `rights: u64` and `max: Ghost<u64>`, seen
through the observers `fd()`, `rights()` and `max()`. You write the body of its type invariant:
strong enough for `allows`'s second `ensures`, weak enough for every literal in `new` and `derive`
and for the write in `limit`.

### What the invariant gives a method

**R1 · `proof { use_type_invariant(self); }` on `&self`** changes the **context**: from that line
on, `inv` of the value you are handed is known. Before it nothing is known about the fields, even
though every value satisfies `inv`. A pub fn can export the fact to clients through its
`ensures`. In the exercise the only fact is `subset(self.rights, self.max@)`, so that is what
`inv` must say. Placeholders: the guide's `Sticky` with private fields `flags: u32` and
`pinned: Ghost<u32>`, and `inv` saying every pinned flag is set.

| Experiment | Verifier |
|---|---|
| probe `assert(self.pinned@ & !self.flags == 0);` | ✗ unknown |
| off R1 `proof { use_type_invariant(self); }` | ✗ postcondition `self.pinned() & !self.flags() == 0,` |

### What every literal must prove

**R2 · a struct literal `Sticky { flags: f, pinned: Ghost(p) }`** adds a **goal**: `inv` of the
new value, proved from what is known at the literal. `Ghost(p)` stores the spec value `p` in the
ghost field, and `s.pinned@` reads it back, in specs and proofs only. When `inv` is a bit fact, a
lemma call must come first (R3). The body cannot be too strong either: a line that a literal or a
field write cannot prove fails there. Placeholders: `r2_new(base, extra)` builds flags
`base | extra` with `base` pinned.

| Experiment | Verifier |
|---|---|
| probe `let early = Sticky { flags: base \| extra, pinned: Ghost(base) };` | ✗ unknown: constructed value may fail to meet its declared type invariant |
| probe `&&& self.flags == self.pinned@` | ✗ unknown: constructed value may fail to meet its declared type invariant (twice) · value may fail to meet its declared type invariant after assignment |

R2 has probes instead of a toggled step. The first probe builds the literal above the lemma call,
which is what commenting the call out does; the error is the same. The second sits inside `inv` and makes
it too strong: `r2_new` and `w1_with` build values with more flags than pinned, and `r5_set`
writes one.

## Part 2 · `new`

Statement: `new(fd, r)` returns a `CapFd` with `fd() == fd` and `rights() == max() == r`: the
original grant.

### Bit facts

**R3 · `assert(F) by (bit_vector);`** changes the **goal**: `&`, `|` and `!` on machine words mean
nothing to the default solver, so a plain `assert` of a true bit fact fails. `by (bit_vector)`
proves `F` on the fixed-width words themselves; afterwards `F` is known. Written as a lemma on
plain words, the fact can be called on any values, fields and ghost views included. Placeholders:
`x y: u32`, the fact "x is inside x | y".

| Experiment | Verifier |
|---|---|
| probe `assert(x & !(x \| y) == 0);` | ✗ assertion `assert(x & !(x \| y) == 0);` |
| off R3 `assert(x & !(x \| y) == 0) by (bit_vector);` | ✗ postcondition `x & !(x \| y) == 0,` |

In the exercise `new`'s literal needs `subset(r, r)`, which is `r & !r == 0`: one more lemma of
this kind. `subset` is an open spec fn, so the verifier unfolds it and matches the lemma's
`ensures`.

## Part 3 · `limit`

Statement: `limit(&mut self, mask)` is a simplified `cap_rights_limit` that intersects instead of
failing: `final(self).rights()` is `old(self).rights() & mask`, a subset of the old rights, with `fd` and `max` unchanged.

### A bit fact with a hypothesis

**R4 · `assert(F) by (bit_vector) requires A;`** changes the **goal**: the bit-vector solver sees
only `F` and the assert's own `requires`, never the function's `requires` or earlier facts. A fact
that needs a hypothesis repeats it there; Verus first checks that `A` is known at that point.
Placeholders: `a b c: u32` with `requires a & !b == 0`; the fact "a inside b stays inside b | c".

| Experiment | Verifier |
|---|---|
| probe `assert(a & !(b \| c) == 0) by (bit_vector);` | ✗ assertion `assert(a & !(b \| c) == 0) by (bit_vector);` |
| off R4 `assert(a & !(b \| c) == 0) by (bit_vector) requires a & !b == 0;` | ✗ postcondition `a & !(b \| c) == 0,` |

The probe's message is "bitvector assertion not satisfied": without the attached `requires` the
formula is false for some words. The exercise's transitivity lemma (a inside b, b inside c, so a
inside c) needs two attached facts.

### Writing a field through `&mut self`

**R5 · `use_type_invariant(&*self)` and `self.f = e;`** change the **context** and the **goal
list**. On `&mut self`, `use_type_invariant(&*self)` gives `inv` of the old value. The write
`self.flags = e;` adds a goal: `inv` of the value after the write. After it, `final(self)` has the
new field and the other fields unchanged (`old(self)` is `self` at entry). So prove the new `inv`
before the write, from the old one, with lemmas on plain words: a field or a ghost view cannot
appear inside a bit_vector formula, but can be passed to a lemma. A `Ghost` field is spec-only:
exec code cannot read it. Placeholders: `r5_set(&mut self, m)` sets the flags in `m`.

| Experiment | Verifier |
|---|---|
| probe `proof { use_type_invariant(self); }` | ✗ unknown: this type is not a datatype |
| off R5 `proof { use_type_invariant(&*self); }` | ✗ precondition `proof { r4_still_inside(self.pinned@, self.flags, m); }` |
| probe `proof { assert(self.flags & !(self.flags \| m) == 0) by (bit_vector); }` | ✗ unknown: unsupported for bit-vector: expression conversion UnaryOpr(Field(…)) |
| probe `self.flags = self.flags \| m;` | ✗ unknown: value may fail to meet its declared type invariant after assignment |
| off R5 `self.flags = self.flags \| m;` | ✗ postcondition `final(self).flags() == old(self).flags() \| m,` · ✘ `(mut_ref_future(old(self))).flags() == (mut_ref_current(old(self))).flags()` |
| probe `let g = self.pinned@;` | ✗ unknown: cannot perform operation with mode spec |

The fourth probe writes before the lemma call: the write's `inv` goal fails even though the same
write later succeeds.

## Part 4 · `derive`

Statement: `derive(&self, mask)` returns a second handle on the same `fd`, with the same `max` and
rights `self.rights() & mask`, a subset of the parent's.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a copy of a `Sticky` with more flags set and the same pinned flags.
The parent's `inv` first (R1), then the lemmas on the fields (R3 for "old flags inside new flags",
R4 for the new `inv`), then the literal with the parent's ghost value copied,
`pinned: Ghost(self.pinned@)` (R2). The exercise's identities differ: there rights shrink with
`&`, here flags grow with `|`.

| Experiment | Verifier |
|---|---|
| off W1 `use_type_invariant(self);` | ✗ precondition `r4_still_inside(self.pinned@, self.flags, m);` |
| off W1 `r3_in_union(self.flags, m);` | ✗ postcondition `self.flags() & !s.flags() == 0,` · ✘ `old(self).flags() & !(s.flags()) == 0` |

## Part 5 · `allows`

Statement: `allows(&self, req)` returns `b == subset(req, self.rights())`, and when it says yes,
`req` is also inside `self.max()`: never a right outside the original grant.

### A lemma for one branch

**R6 · `proof { if b { lemma(…); } }`** changes the **context** only on the branch where `b` holds.
When an `ensures` is an implication `b ==> P` and the lemma for `P` needs a fact that holds only
when `b` does, call it under `if b`: there its `requires` is known, and afterwards the verifier
knows `b ==> P`. Also, an exec bit test `q & x == 0` has the same meaning as the spec one, so
`b == (q & x == 0)` needs no proof. Placeholders: `r6_avoids(&self, q)` says whether `q` shares
no flag with `flags`; if so, it shares none with `pinned`.

| Experiment | Verifier |
|---|---|
| probe `assert(b == (q & self.flags == 0));` | ✓ known |
| probe `proof { r6_disjoint(q, self.flags, self.pinned@); }` | ✗ precondition `proof { r6_disjoint(q, self.flags, self.pinned@); }` · ✘ `q & tmp% == 0` |
| off R6 `proof { if b { r6_disjoint(q, self.flags, self.pinned@); } }` | ✗ postcondition `b ==> q & self.pinned() == 0,` · ✘ `old(q) & old(self).pinned() == 0` |

## Traps

- **`inv` = `true` gets you far, and then stops.** With it, `new` needs no proof, and `limit` and
  `derive` need only the shrink fact; `allows`'s `b ==> subset(req, self.max())` cannot be proved,
  because nothing relates `rights` to `max`. The invariant states exactly that relation, and no
  more: `rights == max` is too strong (the first `limit` breaks it).
- **`use_type_invariant(self)` on `&mut self`** is "this type is not a datatype". Write
  `use_type_invariant(&*self)` (R5).
- **Call the lemmas before the write.** After `self.rights = self.rights & mask;`, `self.rights` is
  the new value, and the write's invariant goal has already failed.
- **No fields inside bit_vector.** `assert(self.rights & !self.max@ == 0) by (bit_vector)` is
  "unsupported for bit-vector". Lemmas take plain `u64` words; pass `self.rights`, `mask` and
  `self.max@` as arguments. No ghost copies are needed.
- **bit_vector does not see the lemma's `requires`.** Transitivity needs both hypotheses in the
  assert's own `requires` (R4).
- **The default solver knows nothing about `&` and `!`**, not even `r & !r == 0`, so `new` needs its
  own lemma (R3).
- **`max` is ghost.** Exec code cannot read it; `derive` copies it as `Ghost(self.max@)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the invariant of `&self` | `proof { use_type_invariant(self); }` | R1 |
| the invariant of the old value, on `&mut self` | `proof { use_type_invariant(&*self); }` | R5 |
| build a value with a ghost field | `S { f: e, g: Ghost(p) }`, after the lemma that gives `inv` | R2 |
| copy a ghost field | `g: Ghost(self.g@)` | R2, W1 |
| a bit fact | `assert(x & !(x \| y) == 0) by (bit_vector);` in a `proof fn` on plain words | R3 |
| a bit fact with hypotheses | `assert(F) by (bit_vector) requires A, B;` | R4 |
| a bit fact about fields | `proof { lemma(self.f, m, self.g@); }` | R5 |
| change a field in place | the lemma calls, then `self.f = e;` | R5 |
| prove `b ==> P` from a lemma that needs `b` | `proof { if b { lemma(…); } }` | R6 |
| subset of masks | `subset(x, y)` = `x & !y == 0` | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

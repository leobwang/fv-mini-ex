# M258 · virtio descriptor chain validation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037 R3), `u16`/`u32`/`u64`, `Vec` and its view `v@`, `spec fn` (also recursive, with
`decreases`), `proof fn`, `Option` with `matches`/`is`, and `exists`. **New here:** a recursive
spec fn over an index table (`walk`) and the invariant that ties an exec index to it, flag tests
with `&` in spec and exec code, a range test `a + b <= LIMIT` that cannot overflow, an `assert`
that names a term so that a quantifier fires, a flag with an `exists` invariant, an order rule over
pairs, and a bounded search whose `None` means "no `k` works".

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| `QSZ` | 8: the queue size, so the descriptor table `desc` has 8 entries (`requires desc.len() == QSZ`) |
| `Desc { addr, len, flags, next }` | one descriptor, written by the guest: a buffer `[addr, addr + len)`, flag bits, and the table index of the next descriptor. Every field is arbitrary |
| `VIRTQ_DESC_F_NEXT` = 1, `has_next(d)` | `d.flags & 1 != 0`: the chain goes on at `d.next` |
| `VIRTQ_DESC_F_WRITE` = 2, `is_write(d)` | `d.flags & 2 != 0`: device-writable (the device fills the buffer); without it the buffer is device-readable |
| `GMEM`, `in_gmem(d)` | `0x4000_0000` (1 GiB); `d.addr + d.len <= GMEM` over `int`: the buffer lies in guest memory `[0, GMEM)` |
| `walk(desc, head, j)` | the table index of the `j`-th descriptor of the chain: `head` for `j = 0`, then `desc[walk(.., j - 1)].next` |
| `nth_desc(desc, head, j)` | `desc[walk(desc, head, j)]`, the `j`-th descriptor itself |
| `chain_ok(desc, head, k)` | the chain has exactly `k` descriptors, `1 <= k <= QSZ`: the first `k - 1` have NEXT and the `k`-th does not; every index visited is `< QSZ`; every buffer is in guest memory; no readable descriptor comes after a writable one |
| result `Some(k)` / `None` | `Some(k)`: `chain_ok(.., k)`. `None`: no `k` satisfies `chain_ok`. At most one `k` can, so the result is determined |

The guest is adversarial: `head` and every descriptor field are arbitrary. Nothing stops a guest
from writing a chain that loops (`next` pointing back), and such a chain has no last descriptor, so
no `k` works. Counting to `QSZ` is how the device notices (vhost's "Loop detected").

**The guide's objects** (defined at the top of [`guide.rs`](guide.rs); they stand in for the model,
and use `u32` where the exercise uses `u64`):

| Name | Meaning | Stands for |
|---|---|---|
| `Guest { peg, width, tag, to }` | one guest at a party: a coat on pegs `[peg, peg + width)`, a tag, and the seat the parcel goes to next | `Desc { addr, len, flags, next }` |
| `SEATS` = 6, `t: Seq<Guest>`, start seat `s` | the seat table and the guest who holds the parcel first | `QSZ`, `desc`, `head` |
| `pos(t, s, i)` | the seat holding the parcel after `i` passes: `s`, then `t[pos(.., i - 1)].to` | `walk(desc, head, j)` |
| `holder(t, s, i)` | `t[pos(t, s, i)]`, that guest's record | `nth_desc(desc, head, j)` |
| `VIP` = 4, `is_vip(g)` | `g.tag & VIP != 0` | `VIRTQ_DESC_F_WRITE`, `is_write(d)` |
| `PEGS` = 1_000_000, `coat_fits(g)` | `g.peg + g.width <= PEGS` over `int` | `GMEM`, `in_gmem(d)` |
| `all_fit(t, s, k)` | the coats of the first `k` holders all fit | the `in_gmem` clause of `chain_ok` |
| `first_zero(v, k)` (R7 only) | entry `k - 1` of `v` is its first zero, `1 <= k <= 8` | `chain_ok(desc, head, k)` |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M258` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(the same as `./check --scratch <copy>`). When it says "errors above the tail", run
`./check -v --scratch <copy>` to see every error.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, `at this exit` at a `return`) | at that return the context does not imply that clause. A clause fails once at each return it is not proved at | an invariant that carries the fact to the return (R5, R6, R7), or an `assert` that names the term a quantifier needs (R4) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | a missing companion invariant, or the R4 `assert` (an `exists` invariant needs its witness named) |
| possible arithmetic underflow/overflow (tree `d.addr + clip(u64, d.len) < 18446744073709551616 ✘`) | an exec `+` may pass the type's maximum | test the big operand first (R3) |
| precondition not satisfied (pointing into `std_specs/vec.rs`) | a `v[i]` read where `i < v.len()` is not known | an index test before the read, and the length restated in the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it (for the R4 assert: `idx == walk(..)` in the invariant) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`/`exists`, not an error | nothing |

In the trees Verus writes `v[k]` as `v.view().index(k)`, `v.len()` as `spec_vec_len(v)`, `x as u64`
as `clip(u64, x)`, `(k - 1) as nat` as `clip(nat, k - 1)`, a named constant as `QSZ()`, and every
parameter as `old(…)`.

---

## Part 1 · `validate_chain`

Statement: walk the chain from `head` through the table `desc`. Return `Some(k)` when the chain is
well formed and has `k` descriptors (`chain_ok(desc@, head, k)`), and `None` when no `k` works: an
index `>= QSZ`, a buffer outside `[0, GMEM)`, a readable descriptor after a writable one, or no
descriptor without NEXT among the first `QSZ` (a looping chain). Exec arithmetic must not overflow.

### Following the chain

**R1 · `cur == pos(t@, s, i as nat)`** in the invariant changes the **goal list**: it ties the exec
index `cur` to the recursive spec fn. After `cur = t[cur].to`, the invariant at `i + 1` mentions
`pos(t@, s, i + 1)`, which the verifier unfolds one level by itself into
`t[pos(t@, s, i)].to`, and that is the value `cur` now holds. In the exercise the same invariant is
`idx == walk(desc@, head, i as nat)`. Placeholders: the seat table `t: &Vec<Guest>`, the start seat
`s`, the parcel's holder `cur: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `cur == pos(t@, s, i as nat),` | ✗ postcondition `cur == pos(t@, s, n as nat)` |
| probe `assert(pos(t@, s, (i + 1) as nat) == t[cur as int].to);` | ✓ known |

### Testing a flag bit

**R2 · `g.tag & VIP != 0` in exec code** changes the **goal**: it is the very term the spec fn
`is_vip` uses, so the exec result equals the spec value and the `ensures` holds with no bit-vector
reasoning. The ordinary solver treats `&` as an unknown function: any other form of the same test
(`g.tag & VIP == VIP`, `g.tag / 4 % 2 == 1`) is a different term, and the two are not known to
agree. So write the WRITE and NEXT tests in exec code exactly as `is_write` and `has_next` write
them. Placeholders: `g: &Guest`, the bit `VIP = 4`.

| Experiment | Verifier |
|---|---|
| probe `assert((g.tag & VIP != 0) == (g.tag / 4 % 2 == 1));` | ✗ unknown |
| probe `return g.tag & VIP == VIP;` | ✗ postcondition `b == is_vip(*g)` · ✘ `is_vip(old(g))` |

### A range test that cannot overflow

**R3 · test the big operand first** changes the **goal list**: exec `g.peg + g.width as u32` adds the
goal `g.peg + g.width < 2^32`, which nothing proves for an arbitrary `g.peg`. After
`if g.peg > PEGS { return false; }` the verifier knows `g.peg <= PEGS`, and `PEGS + 65535` fits. In
the exercise `d.addr` is an arbitrary `u64` and `d.len` a `u32`: test `d.addr > GMEM` first, as the
left side of `||` or as its own early return. Placeholders: `g.peg: u32`, `g.width: u16`,
the limit `PEGS` (the exercise's `GMEM`).

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = g.peg + g.width as u32 <= PEGS;` | ✗ overflow `let bad: bool = g.peg + g.width as u32 <= PEGS;` · ✘ `g.peg + clip(u32, g.width) < 4294967296` |
| off R3 `if g.peg > PEGS { return false; }` | ✗ overflow `g.peg + g.width as u32 <= PEGS` · ✘ `g.peg + clip(u32, g.width) < 4294967296` |

### Naming the current descriptor

**R4 · `assert(*g == holder(t@, s, i as nat));`** changes the **context**: it puts the term
`holder(t@, s, i)` into the proof. A `forall` whose trigger is `holder(t, s, j)` (here inside
`all_fit`; in the exercise the `nth_desc(desc, head, j)` clauses of `chain_ok`) fires only at holders
that some line mentions. The exec read `t[cur as usize]` mentions `t@[cur]`, not `holder(.., i)`, so
the goal "no `k > i` has all coats fitting" gets no instance at `i` and the `return false` fails.
After the assert, `holder(.., i)` is in the proof and the verifier fires the quantifier there by
itself. The assert itself is proved from R1's invariant: `cur == pos(t@, s, i)` and
`holder(.., i) == t[pos(.., i)]`. Placeholders: `t`, `s`, `cur` as in R1, the pass count `i: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(*g == holder(t@, s, i as nat));` | ✗ postcondition `!ok ==> forall\|k: nat\| k > i ==> !all_fit(t@, s, k)` |

In the exercise the same assert, `assert(*d == nth_desc(desc@, head, i as nat));` right after the
table read, does two jobs: the `None` at the guest-memory test needs it, and so does the
`seen_write` invariant, whose `exists` needs the witness `j = i` named.

### Remembering a writable descriptor

**R5 · a flag with an `exists` invariant**, `seen <==> exists|j: int| 0 <= j < i && is_vip(v[j])`,
changes the **goal list**: the flag records whether some entry so far passed the test. Both
directions are used: `seen ==> exists` supplies a witness when the flag is set, and
`exists ==> seen` says a clear flag means "none so far". `seen = seen || b` keeps it at `i + 1`
(the witness is `j = i`). In the exercise the flag is `seen_write` and the test is `is_write` of
`nth_desc(desc@, head, j)`. Placeholders: `v: &Vec<Guest>`, the flag `seen`, the test result `b`.

| Experiment | Verifier |
|---|---|
| off R5 `seen <==> exists\|j: int\| 0 <= j < i && is_vip(v[j]),` | ✗ postcondition `seen <==> exists\|j: int\| 0 <= j < v.len() && is_vip(v[j])` · ✘ `seen` |
| probe `assert(b == is_vip(v[i as int]));` | ✓ known |

### The order rule

**R6 · an order rule over pairs**, `forall|j1, j2| j1 < j2 < i && P(s[j1]) ==> P(s[j2])`, changes the
**goal list** when it grows from `i` to `i + 1`: the only new pairs are `(j1, i)`, and one fact
covers all of them, "if some entry before `i` has `P`, then entry `i` has `P`". That is exactly
what the flag of R5 checks (`if seen && !b { stop }`). In the exercise the rule is the last clause of
`chain_ok` with `k` replaced by `i`. Placeholders: `s: Seq<bool>`, `P(x) = x`.

| Experiment | Verifier |
|---|---|
| off R6 `(exists\|j: int\| 0 <= j < i && s[j]) ==> s[i],` | ✗ postcondition `forall\|j1: int, j2: int\| 0 <= j1 < j2 < i + 1 && s[j1] ==> s[j2]` |

### A bounded search that can answer None

**R7 · `Some(k) ==> ok(k)` with `None ==> forall|k| !ok(k)`** changes the **goal list**. Here
`ok(k)` (`first_zero`) says the `k`-th entry is the first zero, `1 <= k <= 8`. The invariant "no
zero before `i`" proves both clauses: `Some(i + 1)` needs it for the entries before `i`, and the
`None` after the loop needs it at `i = 8`, where every `k <= 8` would need a zero that is not
there. The loop is bounded by the count, not by the data. In the exercise this is loop detection:
after `QSZ` descriptors that all have NEXT, the chain loops and `None` is right. `Some` there is
wrong. Placeholders: `v: &Vec<u32>` with 8 entries.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|j: int\| 0 <= j < i ==> v[j] != 0,` | ✗ postcondition `r matches Some(k) ==> first_zero(v@, k as nat)` · ✗ postcondition `r is None ==> forall\|k: nat\| !first_zero(v@, k)` · ✘ `!(old(v).view().index(j) == 0)` |
| probe `return Some(8);` | ✗ postcondition `r matches Some(k) ==> first_zero(v@, k as nat)` · ✘ `old(v).view().index(k - 1) == 0` |

### Worked combinations

**W1 · R1 + R3 + R4:** do the coats of the first `n` holders all fit? Follow the parcel (R1), test
each coat without overflow (R3), and name the holder right after the read (R4), so the early
`return false` finds its witness. The invariant `all_fit(t@, s, i as nat)` says "all fit so far".

| Experiment | Verifier |
|---|---|
| off W1 `cur == pos(t@, s, i as nat),` | ✗ assertion `assert(*g == holder(t@, s, i as nat));` · ✘ `g.peg == holder(t.view(), s, i).peg` |
| off W1 `all_fit(t@, s, i as nat),` | ✗ postcondition `ok <==> all_fit(t@, s, n as nat)` · ✘ `all_fit(old(t).view(), old(s), old(n))` |
| off W1 `assert(*g == holder(t@, s, i as nat));` | ✗ postcondition `ok <==> all_fit(t@, s, n as nat)` · ✘ `all_fit(old(t).view(), old(s), old(n))` |

Without R1's invariant the R4 assert itself fails: nothing links `cur` to `pos(.., i)` any more.

**W2 · R2 + R5 + R6:** do the VIPs sit last (no non-VIP after a VIP)? The flag `seen` records a VIP
so far (R5), the pair rule holds for the first `i` (R6), and a non-VIP while `seen` is set ends the
scan with `false`. The VIP test is written as `is_vip` writes it (R2).

| Experiment | Verifier |
|---|---|
| off W2 `forall\|j1: int, j2: int\| 0 <= j1 < j2 < i && is_vip(v[j1]) ==> is_vip(v[j2]),` | ✗ postcondition `0 <= j1 < j2 < v.len() && is_vip(v[j1]) ==> is_vip(v[j2])` · ✘ `is_vip(old(v).view().index(j2))` |
| off W2 `seen <==> exists\|j: int\| 0 <= j < i && is_vip(v[j]),` | ✗ postcondition `0 <= j1 < j2 < v.len() && is_vip(v[j1]) ==> is_vip(v[j2])` · ✗ invariant maintained `forall\|j1: int, j2: int\| 0 <= j1 < j2 < i && is_vip(v[j1]) ==> is_vip(v[j2])` |

Without the flag's invariant, both directions break: the `return false` has no witness of an
earlier VIP, and a clear flag no longer means "no VIP so far", so the pair rule is not kept.

The exercise is W1 and W2 on one walk, inside R7's bounded loop: follow `idx` (R1), test the index,
read and name the descriptor (R4), test its buffer (R3) and the order (R2, R5, R6), return
`Some(i + 1)` at the first descriptor without NEXT, and `None` after `QSZ` passes.

## Traps

- **A looping chain never ends.** The guest can point `next` back into the chain. Loop at most
  `QSZ` times and return `None` after the loop; `Some(QSZ)` there fails the `Some` clause (R7).
- **Test the index before the read.** `idx` is guest data: `desc[idx as usize]` needs `idx < QSZ`
  first ("precondition not satisfied"), and `desc.len() == QSZ` restated in the invariant.
- **`d.addr + d.len as u64` can overflow** for a guest-chosen `addr` (R3). Test `d.addr > GMEM` first.
- **The exec read does not mention `nth_desc(.., i)`** (R4). Without the assert the `None` at the
  guest-memory test, and the `seen_write` invariant, are not proved, though both are true.
- **Write the flag tests exactly as the spec does** (R2): `d.flags & VIRTQ_DESC_F_WRITE != 0`,
  `d.flags & VIRTQ_DESC_F_NEXT == 0`. Another form of the same test is a different term.
- **Readable after writable is an error, not the reverse.** Writable buffers come last: reject a
  descriptor without WRITE when `seen_write` is set (vhost's "Descriptor has out after in").
- **`Some(k)` counts descriptors, not passes.** The descriptor read in pass `i` is the `(i + 1)`-th,
  so the result at the last one is `Some(i + 1)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an exec index that follows a chain | `invariant idx == walk(desc@, head, i as nat)`, then `idx = d.next;` | R1 |
| test a flag bit as the spec does | `d.flags & VIRTQ_DESC_F_WRITE != 0` (the same term as `is_write`) | R2 |
| `a + b <= LIMIT` without overflow | `if a > LIMIT \|\| a + b as u64 > LIMIT { return …; }` | R3 |
| make a `forall` fire at the current element | `assert(*d == nth_desc(desc@, head, i as nat));` | R4 |
| remember whether one so far passed | `invariant seen <==> exists\|j: nat\| j < i && P(j)`, `seen = seen \|\| b;` | R5 |
| an order rule over pairs | `invariant forall\|j1: nat, j2: nat\| j1 < j2 < i && P(j1) ==> P(j2)` | R6 |
| `None` means no answer exists | `ensures r is None ==> forall\|k\| !ok(k)`; invariant "none ended before `i`"; loop to the bound | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

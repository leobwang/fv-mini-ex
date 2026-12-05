# E135 · Spend a send credit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs and `impl` blocks, `u32`,
`if`/`return`, `bool`, spec code on `int`. **New here:** a `&mut self` method with
`old(self)`/`final(self)` on a field, a `bool` result specified with `==` (both directions), the
underflow goal of an unsigned `-` and the early return that discharges it, and a spec `if` in an
`ensures`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E135` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply that clause | the missing field assignment (R1), or return the value the clause asks for there (R2) |
| postcondition not satisfied … `at this exit` | the failure is at that `return`, not at the end of the body | look at what that return gives back and what it changed (R2) |
| possible arithmetic underflow/overflow (✘ `0 <= … - 1`) | an exec `-` on `u32` may go below zero | return early in the zero case first (R3) |
| `if` and `else` have incompatible types, expected `int`, found `u32` | in an `ensures`, the `then` branch of a spec `if` is a subtraction (an `int`) and the `else` branch a bare `u32` field; Verus stops before it verifies | cast the `else` value: `old(self).free as int` (W1) |
| to dereference a mutable reference parameter in a postcondition, disambiguate by wrapping it in either `old` or `final` | a bare `self.free` in the `ensures` of a `&mut self` method | write `old(self).free` (at the call) or `final(self).free` (at the return) (R1) |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))` and `old(self)` as
`mut_ref_current(old(self))`. For a `bool` clause `b == (P)` the tree splits it into `b ==> P` and
`P ==> b`, and its ✔/✘ marks on the two directions are not reliable: trust the line the error
points to.

---

## Part 1 · `try_consume`

Statement: the named subset is InfiniBand Architecture Vol 1, RC (reliable connected) transport
only, with end-to-end flow control reduced to one counter. A send credit stands for one receive
WQE (work queue element: a buffer the responder has posted for an incoming SEND). `avail: u32` is
the number of credits the requester holds. `try_consume` returns `ok == true` exactly when a
credit was held at the call (`old(self).avail > 0`), and then `avail` is one less; on `false`,
`avail` is unchanged. The sender transmits only after `ok == true`, so it never sends without a
credit. The `==` (not `==>`) makes "never send" fail: a held credit must be spent.

### Fields of a `&mut self`

**R1 · `&mut self` and a field assignment `self.free = e;`** change the **context**: afterwards
`self.free == e`, and every other field keeps its value. In the `ensures`, `old(self)` is `self` at
the call and `final(self)` is `self` at the return; in the body `old(self)` still means the value
at the call. Placeholders: a `Lot` with `free`, `size: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `self.free = self.free + 1;` | ✗ postcondition `final(self).free == old(self).free + 1,` · ✘ `(mut_ref_future(old(self))).free == (mut_ref_current(old(self))).free + 1` |
| probe `assert(self.size == old(self).size);` | ✓ known |

### A `bool` result specified with `==`

**R2 · `ensures yes == (P)`** on a `bool` result changes the **goal list**: at every return the
value returned must equal `P`, in both directions. `true` may be returned only where `P` holds
and `false` only where it fails, so a function that always says no does not pass. (With
`yes ==> P` instead, `false` would always be allowed.) Placeholders: the `Lot` (here `&self`, so
the `ensures` reads `self.free` directly), `P` is `self.free >= 2`.

| Experiment | Verifier |
|---|---|
| probe `return false;` | ✗ postcondition `yes == (self.free >= 2),` |
| off R2 `return true;` | ✗ postcondition `yes == (self.free >= 2),` |

The probe is the exercise's stub in miniature: an unconditional `false` fails where `P` holds.
Without the step the `true` case falls through to `false`, with the same error.

### Subtracting from an unsigned field

**R3 · exec `a - b` on `u32`** adds an **underflow goal** `0 <= a - b` to the **goal list**. An
early return on the bad case changes the **context** for the code after it: there
`self.free != 0` is known, so `self.free - 1` stays in range. Placeholders: the `Lot`.

| Experiment | Verifier |
|---|---|
| off R3 `return;` | ✗ overflow `self.free = self.free - 1;` · ✘ `0 <= (mut_ref_current(self)).free - 1` |

Only the underflow is reported: after a failed check Verus assumes it and goes on, so the
`ensures` still verifies.

### Worked combinations

**W1 · R1 + R2 + R3:** a bus takes two spaces, so it parks only if two are free. The result
`parked == (old(self).free >= 2)` (R2), and a spec `if` gives `free` at the return:
`old(self).free - 2` when parked, `old(self).free as int` when not. The early return covers the
"not parked" case and guards the subtraction (R3); the assignment covers the parked case (R1).
Each return proves both clauses for the value it returns.

| Experiment | Verifier |
|---|---|
| probe `return true;` | ✗ postcondition `parked == (old(self).free >= 2),` · ✗ postcondition `final(self).free == if parked { old(self).free - 2 } else { old(self).free as int },` |
| off W1 `return false;` | ✗ overflow `self.free = self.free - 2;` · ✘ `0 <= (mut_ref_current(self)).free - 2` |
| off W1 `self.free = self.free - 2;` | ✗ postcondition `final(self).free == if parked { old(self).free - 2 } else { old(self).free as int },` |

The probe claims success without spending: both clauses fail at that exit. The exercise is W1
with one unit instead of two.

## Traps

- **Always returning `false` does not pass.** The `==` in `ok == (old(self).avail > 0)` demands
  `true` whenever a credit is held (R2's probe).
- **`self.avail - 1` needs the zero test first** (R3). Without it: "possible arithmetic
  underflow/overflow" at `avail == 0`.
- **The `false` return changes nothing.** Return before the assignment, so `final(self).avail` is
  `old(self).avail` there.
- **`old(self)` and `final(self)` in the `ensures`.** A bare `self.avail` there stops Verus before
  it verifies ("disambiguate by wrapping it in either `old` or `final`").
- **The spec `if` needs one type in both branches.** `old(self).avail - 1` is an `int` in spec
  code, so the `else` branch is `old(self).avail as int`; without the cast Verus stops with "`if`
  and `else` have incompatible types".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change one field of `&mut self` | `self.free = self.free + 1;` (the other fields keep their values) | R1 |
| a field at the call / at the return | `old(self).free` / `final(self).free` | R1 |
| specify a `bool` result exactly | `ensures yes == (P)` (both directions; "always false" fails) | R2 |
| an unsigned `-` that cannot underflow | `if self.free == 0 { return …; }` before `self.free - 1` | R3 |
| a field at the return that depends on the result | `final(self).free == if parked { old(self).free - 2 } else { old(self).free as int }` | W1 |
| try a SKELETON checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

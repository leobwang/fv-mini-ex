# M076 · Increment every node in place: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, recursive spec fns with `decreases`; Rust structs,
`Option`, `Box` and `match`. **New here:** a list built from `Option<Box<Node>>` with a recursive
`Seq` view, `match` on a `&mut` and writing a field in place, `*old(l)`/`*final(l)` on a `&mut` list,
recursion through `&mut node.next` with `decreases *l`, a `forall` in `requires` that fires only at
its trigger, and the index shift from a list to its tail (`drop_first`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M076` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows about `*final(l)` at the return does not imply that clause | the write (R1) or the recursive call (R2) that makes it true |
| precondition not satisfied, at a recursive call, `failed precondition` on the `forall` in `requires` | the callee needs the bound for every index of the tail, and the verifier does not see it | state the index shift: the tail's view is the old view's `drop_first()` (R4) |
| possible arithmetic underflow/overflow, on `node.val + 1` (or `4 * k.n`) | the field's bound is in a `forall` that has not fired at index 0 | an assert that the field is index 0 of the old view, before the arithmetic: `assert(nums(*old(l))[0] == k.n);` in the guide (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| recursive function must have a decreases clause | a recursive exec fn without `decreases`; reported before verification starts | add `decreases *l,` after the contract (R2) |
| could not prove termination (at a recursive call) | the call is not on a smaller list | recurse on `&mut node.next`, not on `l` (R2) |
| internal error: unsupported type for decreases &mut … | `decreases l` names the reference itself | `decreases *l` (R2) |
| cannot borrow `*(Verus spec l)` as immutable because it is also borrowed as mutable | a line mentions `*l` while the arm's `node` still borrows it | write `*old(l)` (the list at the start) instead |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M076` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M076`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `*old(l)` as `mut_ref_current(old(l))` and `*final(l)` as
`mut_ref_future(old(l))`; `mut_ref_current(k)` is the current value of the arm's `k`. `tmp%` is an
argument that was already computed (the `&k.rest` of a call).

---

## Part 1 · `incr_all`

Statement: a list is an `Option<Box<Node>>`: `None` is empty, `Some(n)` is a node holding `n.val`
followed by the list `n.next`. `lv(l)` is the sequence of its values. Given that no value is
`u64::MAX`, add 1 to every node's value in place, through `l: &mut Option<Box<Node>>`, so that
`lv(*final(l))` has the same length as `lv(*old(l))` and each entry is one more. In place: the
problem bans `take`, `replace`, `swap` and `new`, so no node can be built (`Box::new`) or moved out
from behind the `&mut`; only `val` fields can change.

The guide's own list, used as the placeholder in every entry below:
`struct Cell { n: u32, rest: Option<Box<Cell>> }`, a chain of cells (`None` is empty, `Some(k)` is a
cell holding the number `k.n: u32` followed by the chain `k.rest`), and `nums(c): Seq<u32>`, the
sequence of its numbers (`seq![k.n] + nums(k.rest)` for `Some(k)`). `nums` plays the exercise's `lv`,
`k` its `node`, `k.n` its `node.val`, `k.rest` its `node.next`.

### Writing a node in place

**R1 · `match l { Some(k) => …, None => … }` on a `&mut`, then `k.n = v;`** changes the
**context**. On `l: &mut Option<Box<Cell>>` the `Some` arm binds `k: &mut Box<Cell>`, and a field
write goes into the list itself (no copy, no rebuild). Afterwards the verifier knows `*l` is the old
list with that one field changed, and at the return `*final(l)` is that value. `*old(l)` stays the
list at the start, and the cell's other field is unchanged. Placeholders: `l: &mut
Option<Box<Cell>>`, the cell `k`, the view `nums`.

| Experiment | Verifier |
|---|---|
| off R1 `k.n = 7;` | ✗ postcondition `*old(l) is Some ==> nums(*final(l))[0] == 7` · ✘ `nums((mut_ref_future(old(l)))).index(0) == 7` |
| probe `assert(k.rest == old(l)->0.rest);` | ✓ known |

### Recursion through `&mut`

**R2 · a recursive call on `&mut k.rest`, with `decreases *l`** changes the **context** like any
call on a `&mut`: the callee's `requires` (about its old value, the current `k.rest`) is a **goal**
at the call, and afterwards its `ensures` about the new `k.rest` are known. The verifier also knows
that `*final(l)` is this cell with that new rest, so facts about the tail become facts about the
whole list with no line from you. A recursive fn needs `decreases`. On a `&mut` parameter write
`decreases *l`, which means the list at the start; `decreases lv(*old(l)).len()` also works. The
call on `&mut k.rest` is on a smaller list; a call on `l` itself is not. Placeholders: `l`, the
cell `k`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases *l,` | ✗ termination `fn r2_zero_all(l: &mut Option<Box<Cell>>)` |
| off R2 `r2_zero_all(&mut k.rest);` | ✗ postcondition `forall\|i: int\| 0 <= i < nums(*final(l)).len() ==> nums(*final(l))[i] == 0` · ✘ `nums((mut_ref_future(old(l)))).index(i) == 0` |
| probe `assert(nums(k.rest).len() == nums(old(l)->0.rest).len());` | ✓ known |
| probe `r2_zero_all(l);` | ✗ termination `r2_zero_all(l);` |

Without `decreases *l,` Verus stops before verifying: "recursive function must have a decreases
clause". Without the recursive call only the length postcondition still holds: the rest is
unchanged, so its length is too. The probe after the call shows the callee's `ensures` about the
new `k.rest`.

### The head's bound

**R3 · `assert(nums(*old(l))[0] == k.n);`** changes the **context**. A `forall` in `requires` is
used only at terms that match its trigger, here `nums(*old(l))[i]`. The field `k.n` is the same
number as `nums(*old(l))[0]`, but no line says so, so the bound on `k.n` is not known. The assert
mentions index 0: the verifier proves it by unfolding `nums` once, the `forall` fires at 0, and the
bound on `k.n` follows. Placeholders: `l` with every number below 1000, so `4 * k.n` fits in `u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(k.n < 1000);` | ✗ unknown |
| off R3 `assert(nums(*old(l))[0] == k.n);` | ✗ overflow `k.n = 4 * k.n;` · ✘ `4 * (mut_ref_current(k)).n < 4294967296` |

### The tail's bound

**R4 · `assert(nums(c->0.rest) =~= nums(c).drop_first());`** changes the **context**. A `forall`
about the whole list gives one about its tail only through an index shift: index `i` of the tail is
index `i + 1` of the list. The verifier does not find that shift by itself. Saying that the tail's
sequence is the list's sequence without its first element (`s.drop_first()`, compared element by
element with `=~=`) supplies it: each `nums(tail)[i]` is then `nums(c)[i + 1]`, a term the `forall`
fires on. Placeholders: `c: Option<Box<Cell>>` with `c is Some`, its tail `c->0.rest`.

| Experiment | Verifier |
|---|---|
| probe `assert(nums(c->0.rest).len() > 0 ==> nums(c->0.rest)[0] < 1000);` | ✗ unknown |
| off R4 `assert(nums(c->0.rest) =~= nums(c).drop_first());` | ✗ postcondition `forall\|i: int\| 0 <= i < nums(c->0.rest).len() ==> nums(c->0.rest)[i] < 1000` |

The same shift, written index by index, also works:
`assert forall|i: int| 0 <= i < nums(tail).len() implies nums(tail)[i] < 1000 by { assert(nums(tail)[i] == nums(c)[i + 1]); }`.

### Worked combinations

**W1 · R3 + R4** on a shared reference `c: &Option<Box<Cell>>` (no `old`/`final`): add up a list of
at most 1000 numbers, each below 1000, and bound the result. The head's bound (R3) is needed for the
result's bound, and the tail's bound (R4) for the recursive call's `requires`. The length bound
passes down by itself, since `nums(k.rest)` is one shorter.

| Experiment | Verifier |
|---|---|
| off W1 `assert(nums(*c)[0] == k.n);` | ✗ postcondition `s <= 1000 * nums(*c).len()` |
| off W1 `assert(nums(k.rest) =~= nums(*c).drop_first());` | ✗ precondition `forall\|i: int\| 0 <= i < nums(*c).len() ==> nums(*c)[i] < 1000` · ✘ `nums(tmp%).index(i) < 1000` |

W1 has no `&mut`. In the exercise the list is changed in place, so the `forall` is about the list
at the start, `*old(l)`, and the tail you pass down is the current `node.next`. Before any write to
it, that is still the old list's tail (R1's probe).

## Traps

- **`decreases l` is an internal error** on a `&mut` parameter ("unsupported type for decreases
  &mut …"). Write `decreases *l` (the list at the start) or `decreases lv(*old(l)).len()`.
- **The `requires` does not bound `node.val` by itself** (R3). The bound sits in a `forall` over
  `lv(*old(l))[i]`, and `node.val` is not such a term until an assert ties it to index 0.
- **The tail's bound needs the index shift** (R4). Without it the recursive call fails with
  "precondition not satisfied", even though every value of the tail is a value of the list.
- **Nothing is needed after the recursive call.** The callee's `ensures` about `node.next`, plus the
  head already bumped, give both postconditions; Verus connects `*final(l)` to the new `node.next`.
- **Write `*old(l)`, not `*l`, inside the `Some` arm.** While `node` borrows the list, a line that
  mentions `*l` is a borrow error. `*old(l)` is the list at the start, which is what the `requires`
  talks about.
- **Mutate, don't rebuild.** The exercise is about changing the nodes through `&mut`: match on `l`
  and write `node.val`. Taking the list out (`l.take()`, `std::mem::swap`) and rebuilding it, or
  building an incremented copy with `Box::new` and assigning it to `*l`, would also verify, so the
  problem bans `take`, `replace`, `swap` and `new` (`./check` reports "banned for this problem").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

`nums` is the list's view (the guide's `nums`; in the exercise, `lv`), `k` a node (`node`).

| Need | Write | Entry |
|---|---|---|
| change a node's field in place | `match l { Some(k) => { k.n = v; }, None => {} }` | R1 |
| the list at the start / at the return | `*old(l)`, `*final(l)` | R1 |
| recurse into the tail through `&mut` | `f(&mut k.rest);` | R2 |
| termination for a `&mut` list | `decreases *l,` (or `decreases nums(*old(l)).len(),`) | R2 |
| the head's bound from a `forall` over the view | `assert(nums(*old(l))[0] == k.n);` | R3 |
| the tail's bound from a `forall` over the view | `assert(nums(k.rest) =~= nums(*old(l)).drop_first());` | R4 |
| a shared-reference version | `match c { Some(k) => … f(&k.rest) …, None => … }` with `decreases *c,` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

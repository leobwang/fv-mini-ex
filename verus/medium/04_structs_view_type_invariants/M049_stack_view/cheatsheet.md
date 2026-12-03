# M049 · Stack with a Seq view: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `Vec` and its view `v@`,
`v.push(x)`, `spec fn`, structs and `impl` blocks. **New here:** `impl View` with a `closed spec fn
view` and the shorthand `s@`, `&mut self` methods with `old(self)`/`final(self)`, `Option` in
contracts (`r is None`, `r == Some(x)`), the contract of `Vec::pop`, reading the last element of a
`Vec`, the `Seq` operations `s.last()` and `s.drop_last()`, and extensional equality `=~=`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M049` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | the missing change to a field (R1, R2), or the right Vec operation (R4) |
| postcondition not satisfied, with ✘ `r is None` or ✘ `!(r is None)` | the function returned the wrong `Option` variant on some path | a guard that returns `None` exactly when the clause's condition holds (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range; `v.len() - 1` underflows when `v` is empty | a `requires` or an `if` guard that gives `v.len() > 0` (R5), or a bound in `requires` (R2) |
| precondition not satisfied (at `v[i]`) | the index is not known to be below `v.len()` | a guard on the length before the read (R5, W3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `s@` as `s.view()`, `old(self)` as
`mut_ref_current(old(self))` and `final(self)` as `mut_ref_future(old(self))`. In the body of a
`&mut self` method the current `self` is written `mut_ref_current(self)` (R2's first row). In a
`&self` method, where nothing changes, plain `self` is written `old(self)`: peek's clause
`r == Some(self@.last())` shows up as `r =~= Some(old(self).view().last())`.

`a =~= b` is **extensional equality**: for two `Seq`s, the same length and the same element at
every index (for an `Option`, the same variant with extensionally equal contents). An `==` between
such values in an `ensures` or `assert` is checked this way automatically, which is why the trees
print a clause you wrote as `r == Some(x)` as `r =~= Some(x)`; you do not have to write `=~=`
yourself in this problem.

---

## Part 1 · `view`

Statement: `struct Stack { items: Vec<u64> }`. Write the body of `closed spec fn view`, the `Seq<u64>`
the stack stands for, with the top of the stack as the last element. Every method's contract is
stated on the view only.

**R1 · `impl View for T { type V = …; closed spec fn view(&self) -> V { … } }`** changes the
**context**: `m@` is shorthand for `m.view()`, and inside the module that declares it the body of a
`closed` view is known, so a contract stated on `m@` is a fact about `m`'s fields. Outside the
module `closed` hides the body, and clients see only the contracts. Changing a field changes the
view accordingly. Placeholders: `Money { dollars, cents }` with the view `100 * dollars + cents` (a
`nat`, the amount in cents).

| Experiment | Verifier |
|---|---|
| probe `assert(m@ == 100 * d);` | ✓ known |
| off R1 `m.cents = 5;` | ✗ postcondition `m@ == 100 * d + 5` |

The probe shows the view's body at work: right after the struct literal, `m@` is known from the
fields alone.

## Part 2 · `new` (given)

Statement: return an empty stack, `s@ == Seq::<u64>::empty()`. There is no hole here: the body,
`Stack { items: Vec::new() }`, is given, and once the view is built from `items@` the empty Vec
gives the empty view. Its SKELETON is only a note, with the checkpoint that a wrong view breaks
it too. No new entry.

## Part 3 · `push`

Statement: `final(self)@ == old(self)@.push(x)`: the new top is `x`, the rest unchanged.

**R2 · a `&mut self` method** changes the **goal list**: its `ensures` relate the value at the end,
`final(self)`, to the value at the start, `old(self)`, and its `requires` speak about `old(self)`.
In the body `self` is the current value: assigning a field, or calling a `&mut` method on a field
(such as a Vec's `push`), changes it. Placeholders: `Money`, a method that adds one dollar.

| Experiment | Verifier |
|---|---|
| off R2 `old(self).dollars < 1000,` | ✗ overflow `self.dollars = self.dollars + 1;` · ✘ `(mut_ref_current(self)).dollars + 1 < 4294967296` |
| probe `assert(self@ == old(self)@);` | ✓ known |
| off R2 `self.dollars = self.dollars + 1;` | ✗ postcondition `final(self)@ == old(self)@ + 100` |
| probe `assert(self@ == old(self)@ + 100);` | ✓ known |

The first probe sits before the assignment: at the start of the body `self` is still `old(self)`.

## Part 4 · `pop`

Statement: on an empty stack return `None` and change nothing; otherwise return `Some(top)` and
remove the top: `final(self)@ == old(self)@.drop_last()`.

**R3 · `Option<T>` in a contract:** `r is None` and `r is Some` test which variant `r` is, and
`r == Some(x)` says it is `Some` with the value `x`. It changes the **goal list**: each clause
`P ==> …` is a goal on the paths where `P` holds, so the `None` path must be taken exactly when the
clauses say. Placeholders: `a b: u32`, a subtraction that returns `None` instead of underflowing.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = a - b;` | ✗ overflow `let bad: u32 = a - b;` · ✘ `0 <= a - b` |
| probe `return Some(0);` | ✗ postcondition `a < b ==> r is None` · ✘ `r is None` |
| off R3 `return None;` | ✗ overflow `Some(a - b)` · ✘ `0 <= a - b` |

The probe `return Some(0);` returns the wrong variant on the `a < b` path: the clause whose
condition holds there fails, and the tree marks its `r is None` part with ✘. (Rust also warns that
the `return None;` after it is unreachable; a warning is not an error.) Without the early
`return None` the code instead reaches `a - b` with `a < b` possible, and the underflow is the
error.

**R4 · `v.pop()`** changes the **context** with the Vec's own contract: on a non-empty `v` it returns
`Some(old(v)@.last())` and leaves `v@ == old(v)@.drop_last()`; on an empty `v` it returns `None` and
leaves `v` unchanged. `s.last()` is `s[s.len() - 1]` and `s.drop_last()` is `s` without it.
Placeholders: `v: &mut Vec<u32>` with at least two elements, popped twice.

| Experiment | Verifier |
|---|---|
| off R4 `let top = v.pop();` | ✗ postcondition `final(v)@ == old(v)@.drop_last().drop_last()` |
| probe `assert(top == Some(old(v)@.last()));` | ✓ known |
| probe `assert(v@ == old(v)@.drop_last());` | ✓ known |
| off R4 `v.pop();` | ✗ postcondition `final(v)@ == old(v)@.drop_last().drop_last()` |

## Part 5 · `peek`

Statement: `None` on an empty stack, otherwise `Some(self@.last())`; nothing changes (`&self`).

**R5 · reading the last element, `v[v.len() - 1]`,** adds two **goals**: `v.len() - 1` must not
underflow (`usize`), and the index must be below `v.len()` (the precondition of `[]`). Both need
`v.len() > 0`, from a `requires` or an `if` guard. The value read is `v@.last()`. Placeholders:
`v: &Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R5 `v.len() > 0,` | ✗ overflow `v[v.len() - 1]` · ✘ `0 <= tmp% - 1` |
| probe `assert(v@.last() == v[v.len() - 1]);` | ✓ known |

Only the underflow is reported, though Verus does not stop at the first failed check. A failed
check is assumed afterwards: once `0 <= v.len() - 1` is assumed, `v.len() >= 1` follows, so the
index check `v.len() - 1 < v.len()` passes. (With an index such as `v[i - 1]`, where the underflow
says nothing about `v.len()`, both errors are reported on the same line.) `tmp%` is the value of
`v.len()`.

## Part 6 · `len`

Statement: `n == self@.len()`. With the view built from `items@` the Vec's own `len()` is the
answer (R1). No new entry.

### Worked combinations

**W1 · R1 + R2:** push two values onto a `Split`, whose view is `front@ + back@` (two Vecs, `+`
concatenates). Pushing onto `back` pushes onto the view. An `==` between two `Seq`s in an `ensures`
is checked as `=~=` (extensional, element by element) automatically, so no `=~=` has to be written.

| Experiment | Verifier |
|---|---|
| off W1 `self.back.push(x);` | ✗ postcondition `final(self)@ == old(self)@.push(x).push(y)` |
| probe `assert(self@ == old(self)@.push(x));` | ✓ known |
| probe `self.front.push(y);` | ✗ postcondition `final(self)@ == old(self)@.push(x).push(y)` |
| off W1 `self.back.push(y);` | ✗ postcondition `final(self)@ == old(self)@.push(x).push(y)` |

The probe `self.front.push(y);` pushes onto the wrong field: the view's last element is `back`'s,
so it breaks the contract.

**W2 · R4 + R3 + R2:** remove the last element of a `Split`'s view. When `back` is empty the last
element is `front`'s, so pop `front` instead (an early return); otherwise pop `back`. Each pop's
`Option` is passed on as it is.

| Experiment | Verifier |
|---|---|
| off W2 `return self.front.pop();` | ✗ postcondition `r is None <==> old(self)@.len() == 0` · ✘ `(mut_ref_current(old(self))).view().len() == 0` |

Without the early return, a `Split` with only `front` elements pops the empty `back` and returns
`None` for a non-empty view.

**W3 · R3 + R5:** the first element of a `Split`'s view, if any. It is `front[0]` when `front` is
non-empty, else `back[0]` when `back` is non-empty, else `None`. Each `[0]` sits behind a guard that
makes the index valid.

| Experiment | Verifier |
|---|---|
| probe `assert(self@[0] == self.front[0]);` | ✓ known |
| off W3 `return Some(self.front[0]);` | ✗ postcondition `r is None <==> self@.len() == 0` · ✗ postcondition `self@.len() > 0 ==> r == Some(self@[0])` |
| off W3 `return None;` | ✗ precondition `Some(self.back[0])` · ✗ postcondition `r is None <==> self@.len() == 0` |

The exercise is simpler than W1–W3: its view is a single Vec's, so push, pop and len are each one
Vec call, and peek is W3's guard-then-read on the last element instead of the first.

## Traps

- **The top is the last element.** The view must put the top of the stack at the end of the `Seq`,
  where `push` adds and `last()`/`drop_last()` look. A view that reverses `items` breaks push,
  pop and peek (new and len still verify: the empty Seq and the length do not care about order).
- **`closed` hides the view only from other modules.** In this file the methods see its body, so
  facts about `items@` are facts about `self@` (R1). A client in another module would see only the
  contracts.
- **`old(self)` and `final(self)`.** In a `&mut self` method the `ensures` compare the end value
  `final(self)` with the start value `old(self)`; plain `self` in the body is the current value
  (R2).
- **`Vec::pop` returns `Option<u64>`** (R4): `Some(last)` on a non-empty Vec, `None` on an empty one.
  Its contract is already the shape the spec asks for; pass it on rather than unwrapping it.
- **`self.items.len() - 1` underflows on an empty stack** (R5): read the last element only behind a
  guard that the Vec is non-empty.
- **`r is None` / `r == Some(x)`** are how a contract talks about an `Option` (R3); `r is Some`
  tests the variant without naming the value.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| give a struct an abstract value | `impl View for T { type V = …; closed spec fn view(&self) -> V { … } }` | R1 |
| the abstract value of `s` | `s@` (same as `s.view()`) | R1 |
| relate a `&mut self` method's end and start | `ensures final(self)@ == … old(self)@ …` | R2 |
| a precondition of a `&mut self` method | `requires old(self).f < K` | R2 |
| change a field through `&mut self` | `self.f = …;` or `self.items.push(x);` | R2 |
| an `Option` in a contract | `r is None`, `r is Some`, `r == Some(x)` | R3 |
| return `None` on one path | `if c { return None; }` | R3 |
| remove and return the last element of a Vec | `v.pop()`: `Some(old(v)@.last())` and `old(v)@.drop_last()`, or `None` | R4 |
| read the last element of a non-empty Vec | `v[v.len() - 1]` (its value is `v@.last()`) | R5 |
| the last element of a Seq / all but it | `s.last()` / `s.drop_last()` | R4 |
| two Seqs equal element by element | `s1 == s2` in `ensures`/`assert` (checked as `s1 =~= s2`) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

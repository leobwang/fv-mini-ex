# E065 · Trait with laws: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **R1** here is function **r1_use_a_law** there,
**R2** is **impl Combine for Circ**, and **W1** is **w1_left_zero**. Toggle a step, save, and watch
the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, calling a lemma,
`assert`, and `assert(F) by (nonlinear_arith);` from E016. **New here:** a trait whose members
are `spec fn`s (abstract values) and `proof fn`s (laws: an `ensures` with no body), calling a law
in a proof fn generic over `M: Trait`, and proving the laws in `impl Trait for S`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E065` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at the `ensures` of a generic proof fn | the laws called so far, at the arguments given, do not imply that clause | call the missing law, at the arguments the goal needs (R1) |
| postcondition not satisfied, pointing at a law's `ensures` **in the trait**, with `at the end of the function body` on the impl's `proof fn` | that impl's body does not prove the law for its type | a step in the impl's `proof fn` (R2), often `by (nonlinear_arith)` |
| assertion failed | the asserted fact is not known there | the law call (R1) or the arithmetic step (R2) that supplies it |
| function is marked `open` but not marked `pub` | an `open spec fn` in an impl of a private trait or for a private struct | write plain `spec fn` (private trait), or make trait and struct `pub` |
| open/closed is required for implementations of non-private traits | a plain `spec fn` in an impl of a `pub` trait | `open spec fn` (body visible to users) or `closed spec fn` |

A failed law shows no ✔/✘ tree: the clause is one equation. Under `note: diagnostics via
expansion` Verus repeats it as it sees it, e.g. `op(op(old(a), old(b)), old(c)) == op(old(a),
op(old(b), old(c)))`: `op` is `Self::op`, and `old(a)` is the parameter `a` as it was passed in.

---

## Part 1 · `fold3`

Statement: for every type `M` that implements `Monoid`, and all `a, b, c: int`,
`M::op(M::id(), M::op(M::op(a, b), c)) == M::op(a, M::op(b, c))`. Here `M::op` and `M::id` are
`M`'s versions of the trait's `spec fn op(a: int, b: int) -> int` and `spec fn id() -> int`.

### Calling a law

**R1 · `T::law(args);`** changes the **context**. In a proof fn generic over `T: Combine`,
`T::f` and `T::zero` have no known body: no impl is visible there, so no fact about them holds
except the laws, the trait's `proof fn` members. Laws are not applied automatically. A call
`T::law_comm(p, q);` is a lemma call: the law's `ensures`, with `Self` read as `T`, becomes known
at that `p` and `q` only. Choose the arguments from the goal: here the goal swaps `T::f(x, y)`
and `z`, so the call is at `p = T::f(x, y)`, `q = z`. Placeholders: trait `Combine` with
`spec fn f(x, y)`, `spec fn zero()`, and laws `law_comm` (`f(x, y) == f(y, x)`) and
`law_zero` (`f(x, zero()) == x`).

| Experiment | Verifier |
|---|---|
| probe `assert(T::f(T::f(x, y), z) == T::f(z, T::f(x, y)));` | ✗ unknown |
| probe `assert(T::f(x, y) == x * (y + 1) + y);` | ✗ unknown |
| off R1 `T::law_comm(T::f(x, y), z);` | ✗ postcondition `T::f(T::f(x, y), z) == T::f(z, T::f(x, y)),` |
| probe `assert(T::f(x, y) == T::f(y, x));` | ✗ unknown |

The first probe sits above the call: the law is not known before it is called. The second asks
for `Circ`'s body (`x * (y + 1) + y`): a generic `T` does not see it, even though `Circ` is the
only impl in the file. The last sits after the call: the call gave commutativity at
`(T::f(x, y), z)`, not at `(x, y)`.

### Worked combinations

**W1 · R1 twice:** a fact that is not a law follows from two laws, for every `T` at once.
`T::f(T::zero(), x) == x` (zero is also a left identity): `law_comm` at `(T::zero(), x)` turns
`T::f(T::zero(), x)` into `T::f(x, T::zero())`, and `law_zero` at `x` finishes. Neither call alone
is enough.

| Experiment | Verifier |
|---|---|
| off W1 `T::law_comm(T::zero(), x);` | ✗ postcondition `T::f(T::zero(), x) == x,` |
| off W1 `T::law_zero(x);` | ✗ postcondition `T::f(T::zero(), x) == x,` |

`fold3` has the same shape: one law at a compound argument, then a second law.

## Part 2 · `law_assoc` (in `impl Monoid for Mul`)

Statement: `Mul`'s `law_assoc`, the trait's `ensures` with `Self::op(a, b)` read as `a * b`:
`(a * b) * c == a * (b * c)` for all `a, b, c: int`. `Mul`'s `law_id` (`1 * a == a` and
`a * 1 == a`) needs no step.

### Proving a law in an impl

**R2 · a `proof fn` in `impl Trait for S`** changes the **goal list**: the impl must give every
`proof fn` of the trait a body, and each body's goal is that law's `ensures` with `Self` read as
`S`. The `ensures` are not written again in the impl (and an impl cannot add `requires`). Inside
the impl, `S`'s `spec fn` bodies are known, so the goal becomes arithmetic about `S`'s
definitions. When the law fails, Verus points at the `ensures` in the **trait** and marks the
impl's body. Placeholders: `Circ`, with `f(x, y) = x * (y + 1) + y` and `zero() = 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(Self::f(x, y) == x * (y + 1) + y);` | ✓ known |
| off R2 `assert(x * (y + 1) + y == y * (x + 1) + x) by (nonlinear_arith);` | ✗ postcondition `Self::f(x, y) == Self::f(y, x),` |
| off R2 `assert(x * (0 + 1) + 0 == x) by (nonlinear_arith);` | ✗ postcondition `Self::f(x, Self::zero()) == x,` |

Both of `Circ`'s laws are products that Verus does not simplify by itself (`x * (y + 1)` against
`y * (x + 1)`, and `x * (zero() + 1)` with `zero()` unfolded inside the product), so each needs a
nonlinear step. Multiplying by a literal, as in `Mul`'s `law_id`, needs none.

## Traps

- **A law is a lemma, not a rewrite rule.** In a generic proof fn nothing about `M::op` is known
  until you call a law, and then only at the arguments of that call (R1).
- **Generic code sees no impl.** `fold3` cannot use `a * b`, even though `Mul` is the only impl in
  the file: it must hold for every `M` (R1).
- **Pick the argument from the goal.** `law_id` is needed at the term `M::id()` is combined with,
  not at `a` (R1, W1).
- **The impl's obligation is reported at the trait.** A failing law in `impl Monoid for Mul`
  points at the `ensures` inside `trait Monoid` (R2).
- **Some laws verify with an empty body.** `Mul`'s `law_id` multiplies by the literal 1, which
  Verus does by itself; `law_assoc` multiplies variables and needs `by (nonlinear_arith)` (R2).
  `vstd::arithmetic::mul::lemma_mul_is_associative(a, b, c)` proves it too.
- **`open` and `pub` go together.** Here the trait and `Mul` are private, so the impl writes plain
  `spec fn`. With a `pub trait`, an impl's spec fns must be `open spec fn` (or `closed`), and
  `open` needs the struct to be `pub` too.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| declare an abstract value in a trait | `spec fn op(a: int, b: int) -> int;` | |
| declare a law in a trait | `proof fn law(a: int) ensures Self::op(a, Self::id()) == a;` | |
| use a law in a generic proof fn | `M::law(x);` at the arguments the goal needs | R1 |
| derive a new fact from several laws | one law call per step, compound arguments allowed | W1 |
| give a type the trait's values | `impl Tr for S { spec fn op(a: int, b: int) -> int { a * b } … }` | R2 |
| prove a law for that type | `proof fn law(a: int) { … }` in the impl, no `ensures` | R2 |
| a law that multiplies variables | `assert(x * (y + 1) + y == y * (x + 1) + x) by (nonlinear_arith);` | R2 |
| spec fns in an impl of a `pub` trait | `open spec fn` (trait and struct `pub`) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

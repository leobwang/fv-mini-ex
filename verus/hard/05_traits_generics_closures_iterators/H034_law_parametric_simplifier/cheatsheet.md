# H034 · Simplifier correct for every lawful algebra: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, except **R9**,
which is the impl `Combine for Duo<C, D>`; **W1** is **w1_both**. The guide's own objects are a
`Tree` (`Leaf(w)` or a `Pair` of two Boxed subtrees), a trait `Combine` with an associated type `W`,
two laws and two exec methods, the generic spec fn `total::<C>(t)`, the spec fns `mirror` and
`prune`, two impls, `Highest` (max) and `Headroom` (min of `255 - w`), and the generic pair impl
`Duo<C, D>`. Toggle a step, save, and watch the same errors appear. Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `spec fn`, `proof fn`, `match`, `Box`;
M061: a trait with `spec fn` members and method contracts, `impl Trait for S`, a generic client;
M063: laws as `proof fn` members of a trait, called generically. **New here:** a trait with an
associated type and static spec fns (no `self`); a generic spec fn over a recursive enum, called
with a turbofish; a law as the justification of one rewrite; a proof by structural induction that
is generic in the trait; exec recursion over a Box enum, by value and by reference; literal
patterns; a generic impl over two component impls, whose laws follow from theirs; a generic lemma
applied at a concrete impl; a `Ghost` parameter.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H034` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on a generic lemma's `ensures` | for an unknown algebra, the laws called so far and the induction hypotheses do not give the clause | the missing law call (R1, R2) or recursive call (R3) |
| postcondition not satisfied, pointing at an `ensures` in the trait, `at the end of the function body` of an impl's fn | that impl's body (a law or an exec method) does not establish the trait's ensures with the impl's spec fn bodies | fix the body; in a generic impl, call the components' laws (R9); for a law that is false for the impl, the impl cannot exist |
| could not prove termination | a recursive call whose argument is not a field of the `decreases` value | recurse on a child (`*l`), not on the value itself (R3) |
| recursive function must have a decreases clause | a recursive fn (spec, proof or exec) has no `decreases`. Verus stops before verifying | add `decreases e` after `END SPEC` |
| error[E0283]: type annotations needed … cannot infer type of the type parameter `A` | a generic fn called with no argument of type `A` (a lemma, or `eval`) | write the turbofish: `smart_add_ok::<A>(…)`, `eval::<A>(x)` |
| possible arithmetic underflow/overflow | an exec `+` or `*` on a machine integer may leave its range | `wrapping_add`/`wrapping_mul` when the spec is modular (R7) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, a turbofish disappears: `total::<Highest>(t)` prints as `total(old(t))`. For an enum,
`p.0` is the first field and `x is Pair` tests the variant; a ✘ on `prune(old(l), old(r)) is Pair`
means the code returned the wrong shape in some case.

---

## Part 1 · `simp_preserves` (and the milestones `smart_add_ok`, `smart_mul_ok`)

Statement: for every algebra `A`, `eval::<A>(simp(e)) == eval::<A>(e)`. `A` is a type parameter: its
`lit`, `add` and `mul` have no body, and the only facts about them are the three laws `add_zero`,
`mul_one` and `mul_zero`, which every impl has proved.

### Laws are the only facts

**R1 · a law called as `C::law(x)`** changes the **context**: afterwards the law's `ensures` holds at
`x`. In generic code `C::W` is an unknown type and `C::base`, `C::join` are names with no body, so
nothing about them is known without a law; a chain of rewrites needs one law call per rewrite. The
laws take no `self`: call them on the type, `C::zero_join(a)`. Placeholders: trait `Combine` with
`type W`, `spec fn base(w)`, `spec fn join(a, b)`, laws `zero_join(a)` (`join(base(0), a) == a`) and
`join_comm(a, b)`.

| Experiment | Verifier |
|---|---|
| probe `assert(C::join(C::base(0), a) == a);` | ✗ unknown |
| off R1 `C::zero_join(a);` | ✗ postcondition `C::join(C::join(C::base(0), a), b) == C::join(b, a),` |
| off R1 `C::join_comm(a, b);` | ✗ postcondition `C::join(C::join(C::base(0), a), b) == C::join(b, a),` |

### A law justifies a rewrite

**R2 · split on the rewrite's condition, call the law in the rewritten case.** `prune(l, r)` is
`Pair(l, r)` except that a left `Leaf(0)` is dropped. To show it keeps the value, split on
`l == Tree::Leaf(0)`, the same condition as `prune`'s own `if`. In the other case `prune` is the
`Pair` and `total` unfolds by itself. In the rewritten case `total::<C>(l)` unfolds by itself to
`C::base(0)` (one level on a known constructor), and the law `zero_join` at `total::<C>(r)` closes
the goal. Placeholders: `prune`, `total::<C>(t)` (the value of `t` under `C`).

| Experiment | Verifier |
|---|---|
| probe `assert(total::<C>(l) == C::base(0));` | ✓ known |
| off R2 `C::zero_join(total::<C>(r));` | ✗ postcondition `total::<C>(prune(l, r)) == C::join(total::<C>(l), total::<C>(r)),` |

`smart_add_ok` is this shape with the condition on the right child, and `smart_mul_ok` has two
rewritten cases, each with its own law.

### Induction on the expression

**R3 · a proof by structural induction**, `decreases t` and a `match t`, changes the **goal list**:
one goal per arm. In the `Pair(l, r)` arm the recursive calls on `*l` and `*r` are the induction
hypotheses: each adds its `ensures` for that child to the context. `decreases t` accepts them
because a field of `t` is smaller than `t`; a call on `t` itself is not. Write every call with the
turbofish `::<C>`: no argument has type `C`, so Rust cannot infer it. Placeholders: `mirror(t)`
(swap the children of every `Pair`) and the goal `total::<C>(mirror(t)) == total::<C>(t)`.

| Experiment | Verifier |
|---|---|
| probe `r3_mirror_ok::<C>(t);` | ✗ termination `r3_mirror_ok::<C>(t);` |
| off R3 `r3_mirror_ok::<C>(*l);` | ✗ postcondition `total::<C>(mirror(t)) == total::<C>(t),` |
| off R3 `r3_mirror_ok::<C>(*r);` | ✗ postcondition `total::<C>(mirror(t)) == total::<C>(t),` |
| off R3 `C::join_comm(total::<C>(*l), total::<C>(*r));` | ✗ postcondition `total::<C>(mirror(t)) == total::<C>(t),` |

In `simp_preserves` the `Add` arm has the same three calls: the hypotheses on `*a` and `*b`, then
`smart_add_ok::<A>` on the two simplified children in place of the law.

## Part 2 · `simplify` (and the milestones `smart_add_e`, `smart_mul_e`)

Statement: an exec `simplify(e)` whose result is `simp(e)`: simplify both children, then rewrite
the node as `smart_add` / `smart_mul` do.

### Recursion over a Box enum

**R4 · an exec fn that recurses over a Box enum by value** needs `decreases t`, as a proof does: it
changes the **goal list**, adding a termination goal at each recursive call. The
`match t` moves each child out of its Box with `*l`, and `Box::new` builds the new node. Each
recursive call's `ensures` is known afterwards, so the results (`ml == mirror(*l)`) need no proof.
Placeholders: the exec `r4_mirror_e(t)` with `ensures m == mirror(t)`.

| Experiment | Verifier |
|---|---|
| probe `let again = r4_mirror_e(Tree::Leaf(w));` | ✗ termination `let again = r4_mirror_e(Tree::Leaf(w));` |
| probe `assert(ml == mirror(*l));` | ✓ known |

`decreases t` is a goal at each recursive call, as in a proof: the probe calls `r4_mirror_e` on a
tree as large as `t` (in the `Leaf(w)` arm, `t` is `Leaf(w)`), and Verus rejects it.

### Literal patterns

**R5 · a literal pattern in an exec match**, `Tree::Leaf(0) => …`, changes the **context**: in its
arm, `l == Tree::Leaf(0)` is known (the variant and the payload); in a later `_` arm, that it did not
match. So a `match` on the rewrite's condition lines up with the spec fn's `if`. Placeholders: the
exec `r5_prune_e(l, r)` with `ensures p == prune(l, r)`.

| Experiment | Verifier |
|---|---|
| off R5 `Tree::Leaf(0) => r,` | ✗ postcondition `p == prune(l, r),` · ✘ `prune(old(l), old(r)) is Pair` |
| probe `assert(l != Tree::Leaf(0));` | ✓ known |

Without the literal arm, the `_` arm builds a `Pair` also for `Leaf(0)`, where `prune` returns `r`:
the tree marks the variant test `is Pair` as the part not proved.

## Part 3 · `eval_e`

Statement: an exec `eval_e(alg, e)`, generic in `A`, whose result is `eval::<A>(*e)`.

### Generic exec code

**R6 · exec code generic over `c: &C`** calls the exec methods `c.base_e(w)`, `c.join_e(x, y)`, and
each one's `ensures` ties its result to `C`'s spec fn (the **context**). With `t: &Tree`, the
children in the match are `&Box<Tree>`, and a recursive call takes them as they are; in spec code
the child is `**l`. The values have type `C::W`, which need not be `Copy`: each is used once, moved
into `join_e`. Placeholders: `r6_total_e(c, t)` with `ensures v == total::<C>(*t)`.

| Experiment | Verifier |
|---|---|
| probe `let again = r6_total_e(c, t);` | ✗ termination `let again = r6_total_e(c, t);` |
| probe `assert(x == total::<C>(**l));` | ✓ known |

With `t: &Tree`, `decreases t` still compares the trees themselves: a call on `t` is not smaller.

## Part 4 · `Mod256`'s `lit_e`, `add_e` and `mul_e`

Statement: `Mod256` is bytes with `+` and `*` mod 256. Its `lit`, `add` and `mul` and its three laws
are frozen (each law verifies with an empty body, from those bodies); the impl writes the exec
methods. The frozen `Bools` impl above it has the same shape.

### Modular exec arithmetic

**R7 · `x.wrapping_add(y)`** (and `wrapping_mul`) has no overflow goal: its result is
`(x + y) % 2^bits`. A plain `x + y` on a machine integer adds the goal that it stays in range.
Placeholders: `x, y: u16`, so `2^bits` is 65536.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = x + y;` | ✗ overflow `let bad: u16 = x + y;` · ✘ `x + y < 65536` |

For `u8` the wrapping results are `(a + b) % 256` and `(a * b) % 256`, which are `add`'s and
`mul`'s bodies cast to `u8`.

## Part 5 · `Prod`'s laws

Statement: `Prod<A, B>` is the product of two algebras. Its value type is `(A::V, B::V)`, and its
`lit`, `add`, `mul` and exec methods (all frozen) work on each component. The impl proves the three
laws for every `A` and `B`.

### Laws of a generic impl

**R9 · a generic impl**, `impl<C: Combine, D: Combine> Combine for Duo<C, D>`, changes the **goal
list**: each law of the trait is one goal, for every `C` and `D`. Inside it `C` and `D` are unknown
impls, as in a generic lemma (R1), so the only facts about their `base` and `join` are their laws.
The goal `Self::join(Self::base(0), a) == a` is an equation between two pairs; it holds when each
component does, and two pairs with equal components are equal by themselves. So the proof is one
law per component: `C`'s at `a.0` and `D`'s at `a.1`. The failure points at the law's `ensures` in
the trait, with no `✘` part. Placeholders: `Duo<C, D>` with fields `c`, `d`, `W = (C::W, D::W)`.

| Experiment | Verifier |
|---|---|
| probe `assert(C::join(C::base(0), a.0) == a.0);` | ✗ unknown |
| off R9 `C::zero_join(a.0);` | ✗ postcondition `Self::join(Self::base(0), a) == a,` |
| off R9 `D::zero_join(a.1);` | ✗ postcondition `Self::join(Self::base(0), a) == a,` |
| off R9 `C::join_comm(a.0, b.0);` | ✗ postcondition `Self::join(a, b) == Self::join(b, a),` |
| off R9 `D::join_comm(a.1, b.1);` | ✗ postcondition `Self::join(a, b) == Self::join(b, a),` |

`Prod`'s `add_zero`, `mul_one` and `mul_zero` are this shape, each with its own law of `A` and of
`B`.

## Part 6 · `eval_both`

Statement: from the simplified `s` alone (with `s == simp(e)` for a ghost `e`), return `e`'s value
in the product algebra `Prod<Mod256, Bools>`.

### One lemma, at a concrete algebra

**R8 · a generic lemma at a concrete impl:** `r3_mirror_ok::<Highest>(t)` gives its `ensures` with
`C := Highest` (the **context**). At a concrete impl the bodies of `base` and `join` are known, but
`total` still unfolds only one level by itself: the value of a leaf computes, a `Pair` of two
leaves does not (that needs two levels). Placeholders: `Highest` (`base(w) == w`, `join` is max).

| Experiment | Verifier |
|---|---|
| probe `assert(total::<Highest>(Tree::Leaf(3)) == 3);` | ✓ known |
| probe `assert(total::<Highest>(Tree::Pair(Box::new(Tree::Leaf(3)), Box::new(Tree::Leaf(5)))) == 5);` | ✗ unknown |
| off R8 `r3_mirror_ok::<Highest>(t);` | ✗ postcondition `total::<Highest>(mirror(t)) == total::<Highest>(t),` |

### Worked combination

**W1 · R6 + R8 with a `Ghost` parameter:** `w1_both(m, Ghost(t))` gets `m == mirror(t)` for a tree
`t` that exec code never sees (`Ghost(t)` is spec only; reading it in exec code is an error).
`r6_total_e` on `m` gives the values of `mirror(t)`; one call of the generic lemma per impl, in a
`proof` block, turns each into `t`'s value.

| Experiment | Verifier |
|---|---|
| off W1 `r3_mirror_ok::<Highest>(t);` | ✗ postcondition `p.0 == total::<Highest>(t),` · ✘ `p.0 == total(old(t))` |
| off W1 `r3_mirror_ok::<Headroom>(t);` | ✗ postcondition `p.1 == total::<Headroom>(t),` · ✘ `p.1 == total(old(t))` |

`eval_both` uses one algebra instead of two: `eval_e` on `s` in `Prod<Mod256, Bools>`, then
`simp_preserves` at that product. The theorem applies there because `Prod` is an impl of the trait,
which needed its laws (R9). Two separate evaluations, as in W1, verify only with a further
induction: the ensures is about `eval` in `Prod`, and that it is the pair of the two `eval`s is not
known by itself. Without the theorem the tree splits the pair: `✘ r.0 =~= eval(old(e)).0` and
`✘ r.1 =~= eval(old(e)).1`.

## Traps

- **Write the turbofish on generic lemmas.** `smart_add_ok(simp(*a), simp(*b))` and
  `A::add_zero(eval(x))` give `error[E0283]: type annotations needed` ("cannot infer type of the
  type parameter `A`"): no argument has type `A`. Write `smart_add_ok::<A>(…)` and `eval::<A>(x)`.
- **`decreases e` goes after `END SPEC`**, before the body's `{`. Without it, a recursive
  `simp_preserves`, `simplify` or `eval_e` stops Verus before verification: "recursive function
  must have a decreases clause".
- **Recurse on a child, not on `e`** (R3): `simp_preserves::<A>(*a)`. A call on `e` itself gives
  "could not prove termination".
- **Both induction hypotheses are needed.** Leaving out the call on `*b` gives "postcondition not
  satisfied" on `simp_preserves`'s ensures, not a hint about which child.
- **The laws are right-sided.** `add_zero` says `add(a, lit(0)) == a`, and `simp` only rewrites a
  right child `Lit(0)` or `Lit(1)`. A rewrite of `0 + e` would need a left law, which the trait
  does not give.
- **An unlawful algebra cannot implement the trait.** A node count (`V = u64`, `lit(n) == 1`,
  `add(a, b) == a + b + 1`, the same for `mul`) fails all three laws: `proof fn add_zero(a: u64) { }`
  gives "postcondition not satisfied", pointing at `Self::add(a, Self::lit(0)) == a` in the trait.
  `simp_preserves` is false for it (`e + 0` has two nodes more than `e`: the `Add` node and the
  `Lit(0)` leaf), and the trait is what rules it out.
- **A generic impl's laws need the components' laws** (R9). `Prod`'s `proof fn add_zero(a) { }` fails
  at `add_zero`'s ensures in the trait: unlike `Mod256`, nothing about `A::add` is known without
  `A::add_zero`.
- **`a + b` on `u8` may overflow** (R7). `add_e` and `mul_e` use `wrapping_add`/`wrapping_mul`.
- **A closed `eval::<Mod256>(…)` of a nested expression does not compute by itself** (R8): it
  unfolds one level. `eval_both` never needs it: the lemma gives the equation for any `e`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a law at a value, in generic code | `C::zero_join(a);` (a static proof fn of the trait) | R1 |
| a rewrite keeps the value | `if <the rewrite's condition> { C::law(<value>); }` | R2 |
| induction on a Box enum | `decreases t` · `match t { Pair(l, r) => { lemma::<C>(*l); lemma::<C>(*r); … } }` | R3 |
| a generic spec fn or lemma, `C` not inferable | the turbofish: `total::<C>(t)`, `lemma::<C>(x)` | R3 |
| exec recursion by value | `decreases t` · `let ml = f(*l);` · `Tree::Pair(Box::new(mr), Box::new(ml))` | R4 |
| match a payload value | `match l { Tree::Leaf(0) => …, _ => … }` | R5 |
| generic exec over an impl value | `fn f<C: Combine>(c: &C, t: &Tree) -> (v: C::W)` · `c.join_e(x, y)` | R6 |
| modular `u8` arithmetic in exec code | `a.wrapping_add(b)`, `a.wrapping_mul(b)` | R7 |
| a generic lemma at a concrete impl | `proof { lemma::<Highest>(t); }` | R8 |
| a law of a generic pair impl | `proof fn zero_join(a: (C::W, D::W)) { C::zero_join(a.0); D::zero_join(a.1); }` | R9 |
| a value only the spec sees | `Ghost(t): Ghost<Tree>` parameter; use `t` in `requires`, `ensures`, `proof` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

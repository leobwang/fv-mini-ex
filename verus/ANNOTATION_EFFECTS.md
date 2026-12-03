# Verus annotations: what each one changes

Verus has no proof-state window. The verifier works out, at every point of a function, what it may
assume (the **context**) and what it must prove (the **goals**), and reports only the goals it could
not prove. This page says how each annotation changes the context, a goal, or the goal list. Each
problem's `cheatsheet.md` repeats the entries that problem needs, with experiments in its `guide.rs`.

## Seeing what the verifier knows

- **Probe with `assert(F);`** at a point. It verifies: `F` is known there. It fails: it is not (yet).
  This is the main way to look inside a proof. Delete the probe afterwards, or keep it as a step.
- A passing `assert(F);` adds `F` to the context for the lines after it. Probe one fact at a time.
- When a postcondition, an overflow check or an assertion built from a `spec fn` fails, `./check`
  (and the editor task) prints a ✔/✘ tree under `note: diagnostics via expansion`: the clause split
  into its parts, `✘` on the part not proved. In the tree `v.len()` is `spec_vec_len(v)`, `v[k]` is
  `v.view().index(k)`, and `old(v)` is `v` at the start of the function.
- `tools/guide_sync.py -v verus ID` runs every experiment in a problem's guide and prints the result.
- "Not satisfied" means the verifier found no proof with what it knows. The statement may well be
  true: look for the missing fact.

## Modes

| Kind | Runs? | Arithmetic |
|---|---|---|
| `fn` (exec) | yes, compiled | machine integers: every `+ - *` must stay in its type's range (an overflow goal) |
| `spec fn` | no, a mathematical definition | `int`/`nat`: unbounded, no overflow |
| `proof fn` | no, a lemma | `int`/`nat` |

`requires`, `ensures`, `invariant`, `assert` are spec code: `x + y` there is an `int`, never
overflowing. `x as int` and `x as u64` convert between them. A bare machine-integer variable stays
machine-typed in spec code, so a `Seq` index or `subrange` bound needs `i as int`, while `i + 1` is
already an `int`.

## Contracts

| Annotation | Changes the | Effect |
|---|---|---|
| `requires P` | context | `P` is known at the start of the function; every caller must prove `P` |
| `ensures Q` | goal list | `Q` must hold at every return; callers then know `Q` |
| `&mut v` parameter (or `&mut self`): `old(v)`, `final(v)` in `ensures` | goal list | `old(v)` is `v` at the start and `final(v)` is `v` at the return. Each `ensures` about `final(v)` is a goal at every return. A bare `v` in `ensures` is rejected before verification: "disambiguate by wrapping it in either `old` or `final`" |
| `ensures A, B, C` (several clauses) | goal list | one goal per clause. Each failing clause is reported on its own, marked `failed this postcondition` |
| `ensures b <==> P` on a `bool` result | goal list | two goals at every return: `b ==> P` and `P ==> b`. The failure is reported as one clause, and the tree splits it into the two directions, but its ✔/✘ marks are not reliable for a particular return: for a wrong `return false`, it can also mark `b ==> P ✘`. `return false` needs `!P`, that is, a counterexample |
| `ensures match r { Some(x) => A, None => B }`, `ensures r is Some ==> r->0 == e` | goal list | each return proves only the arm (or implication) for the value it returns. `r->0` of a `None` is an unknown value, so a payload clause goes under `r is Some ==>` |
| `r is V`, `r->V_0` (`r->Ok_0`, `r->Err_0`), `r matches V(x) ==> P(x)` | goal / context | spec tests of an enum value: `is` tests the variant, `->` reads a payload field (unknown on another variant), `matches` tests the variant and binds the payload for the rest of the clause |
| named result `-> (r: T)`, tuple result `-> (r: (A, B))` | | `r` exists only in `ensures` (`r.0`, `r.1` for a pair). In the body it is rustc error E0425, "cannot find value `r` in this scope": return an expression. A caller knows only what the ensures say about `r.0`, `r.1` |
| a call `f(x)` of an exec fn or of a std method with a vstd spec (`o.unwrap()`, `v.insert(i, x)`) | goal, then context | as for a lemma call: `f`'s `requires` at `x` is a goal at the call ("precondition not satisfied", pointing into the callee, or into `std_specs/…` for a library method). Afterwards `f`'s `ensures` at `x` are known, and nothing from its body |
| a call `f(&mut v)` | context | afterwards the caller knows about `v` only what `f`'s `ensures` say about `final(v)`, with `old(v)` meaning `v` before the call. Not even the length survives unless an `ensures` states it |
| `recommends P` on a spec fn (`s.last()`, `s[i]` in spec code) | | not a goal: a use outside `P` still verifies. When the function has a real error, Verus adds `note: recommendation not met` at each such use |
| `pub open spec fn` / `pub closed spec fn` (in a `mod`) | context | outside the module, an open fn's body is known and a closed fn is only a name: facts about it come only from the `ensures` of the module's lemmas. `reveal` on a closed fn is rejected. Inside the module both bodies are known |
| `#[verifier::opaque]` on a spec fn | context | its body is unknown everywhere, also inside its own module, until `reveal(f)`. A known fact `f(x)` still proves the goal `f(y)` without a reveal when `x == y` is known (the same arguments, or provably equal ones), but nothing else about `x` follows from it |

## Spec functions and unfolding

| Annotation | Changes the | Effect |
|---|---|---|
| a call of a non-recursive spec fn | context | its body, with the arguments put in, is known wherever the call appears. No step is needed |
| a call of a recursive spec fn (default fuel 1) | context | each call that appears in the function (assert, ensures, even `let z = f(c);`) is unfolded one level. The calls that this unfolding produces stay folded until a line mentions them, so `ensures tri(2) == 3` needs `assert(tri(0) == 0); assert(tri(1) == 1);` |
| `assert(f(c) == f(c));` (a trivially true assert) | | Verus sends it to the solver, but the solver simplifies it to `true` before matching, so it mentions nothing and unfolds nothing. The same holds for `f(c) <= f(c)` and `f(c) == 0 \|\| true`. To mention a term, write an assert that is not trivially true, such as `assert(f(c) >= 0)` or `assert(f(c) == v)` |
| `reveal_with_fuel(f, k);` | context | from this line on, the recursive `f` unfolds up to `k` levels instead of 1. A value `n` levels down needs fuel `n + 1` (`tri(3) == 6` needs 4). An assert above the line does not get the fuel. An `assert(..) by { }` below it inherits the fuel, and fuel revealed inside a `by { }` block or an `if` branch ends with it |
| `assert(F) by (compute);` | goal | Verus's interpreter evaluates `F` first: it unfolds spec fn calls to any depth and does the arithmetic. The solver proves what is left, and afterwards `F` is known. Variables are fine as long as every recursive call has closed arguments: `x + tri(3) > 5` under `x > 0` verifies. A false closed `F` gives "expression simplifies to `a == b`, which evaluates to false". A recursive call on a variable gives "assert_by_compute exceeded maximum recursion depth", reported at the spec fn's definition, not at the assert. Both errors stop the run before the results line |
| `assert(F) by (compute_only);` | goal | like `by (compute)`, but the interpreter alone must reach `true`. Anything left over (a variable, a fact from `requires`) gives "assert_by_compute_only failed to simplify down to true. Instead got: …" |
| `#[verifier::memoize]` on a spec fn | goal | `by (compute)` and `by (compute_only)` cache each call's value, so a doubly recursive fn evaluates in linear time. Without it, `fib(30)` ends the run with "assert_by_compute timed out" |
| `decreases e` on a recursive spec fn, proof fn or exec fn | goal list | each recursive call adds the goal that `e` at the call's arguments is smaller and `>= 0` (failure: "could not prove termination" at the call). Without the clause the fn is rejected before verification: "recursive function must have a decreases clause" |
| `decreases a, b` (lexicographic) | goal list | each recursive call must make `(a, b)` smaller in order: `a` smaller, or `a` equal and `b` smaller. `b` may grow when `a` shrinks |
| `decreases x` on a datatype value (`decreases self`, `decreases l`) | goal list | a recursive call on a field of `x` (a `Box`ed tail) counts as smaller. A call on `x` itself gives "could not prove termination" |

## Statements that add facts

| Annotation | Changes the | Effect |
|---|---|---|
| `assert(F);` | goal, then context | prove `F` here; afterwards `F` is known |
| `assert(F) by { … }` | goal | prove `F` using the block; the block's own facts stay inside it |
| `assert(F) by (nonlinear_arith) requires A;` | goal list, then goal | each `A` is first a goal at that point ("requires not satisfied" when it is not known). Then `F` is proved, with nonlinear reasoning (`x * y`) that Verus otherwise does not do, from `A` plus the type range of each machine-typed variable in `F` (`x: u32` gives `x < 2^32`). The function's `requires` and earlier facts are not visible |
| `assert(F) by (bit_vector) requires A;` | goal list, then goal | each `A` is first a goal, as for `nonlinear_arith`. Then the bit-vector solver proves `F` about fixed-width integers from `A` alone: the function's `requires` and earlier facts are not visible. A failure is "bitvector assertion not satisfied", also when `F` is false at the fixed width (`(x + 1) as u32 > x`). Afterwards `F` is known |
| a lemma call `l(x);` (`proof fn`) | context | `l`'s `requires` at `x` become a goal; its `ensures` at `x` become known |
| `assert forall\|x\| R(x) implies Q(x) by { … }` | context | prove `Q(x)` for an arbitrary `x`, then `∀ x. R(x) ⟹ Q(x)` is known |
| `assert forall\|x\| R(x) ==> Q(x) by { … }` (`==>` instead of `implies`) | context | inside the block `R(x)` is not known. Verus only warns: "using ==> in `assert forall` does not currently assume the antecedent". Write `implies` |
| `assert(s =~= t);` | context | compares two sequences (or sets, maps, multisets) element by element (extensionality); afterwards `s == t` is known |
| `==` between two `Seq`s (sets, maps, multisets) written directly in an `assert` or `ensures` | goal | proved element by element, as `=~=` would be (the tree prints it as `=~=`), when the `==` is written in the `assert`/`ensures` itself (also under `&&`). This does not happen when the equality is needed inside a function argument (`f(s.subrange(0, n)) == f(s)`), or when it was first bound to a variable (`let b = t == s; assert(b);`): there, write `assert(t =~= s);` first |
| `let x = choose\|x: T\| P(x);` | context | when `exists\|x: T\| P(x)` is known, `P(x)` is known for the chosen `x`, and nothing else is. Without the `exists`, `x` is an arbitrary `T` (note: "cannot prove that there exists values that satisfy the condition of the choose expression") |
| `calc! { (R) e1; { … } e2; (S) { … } e3; }` (`use vstd::calc_macro::calc;`) | goal | one goal per step (`e1 R e2`, `e2 S e3`), each proved with the outer context plus its own block. The chain then gives `e1 R e3`. A failing step is "assertion failed" on the `calc!`. A step relation that does not fit `R` is rejected: "inconsistent relation `<` with `==`" |
| `broadcast use group;` | context | a group of library lemmas becomes known, like `reveal`: from its line to the end of the enclosing block, and it also carries past a plain `{ }` block or a `proof { }` block in exec code. An assert above it does not see the facts, and an `if` branch or a `by { broadcast use g; }` block keeps them inside. Inside a fn body they do not reach the body of a later loop: repeat the line there. At module level it covers every fn in the file, including fns above the line and loop bodies |
| `broadcast proof fn l(x) ensures #[trigger] f(x) …` with `broadcast group g { l }` | context | after `broadcast use g;`, `l`'s `ensures` is known for every argument whose trigger term appears. A direct call `l(a);` is an ordinary lemma call. A plain `proof fn` in a group is rejected ("is not a broadcast proof fn") |
| `reveal(f);` | context | the body of an opaque `spec fn` `f` becomes known from this line to the end of the enclosing block. It does not leave an `if` branch or an `assert(..) by { }` block. It does carry past a plain `{ }` block or a `proof { }` block in exec code. It does not reach the body of a later loop: put it inside the body |

## Quantifiers and triggers

| Annotation | Changes the | Effect |
|---|---|---|
| a `forall` fact in the context (from `requires`, an invariant, an unfolded spec fn) | context | used only at terms that match its trigger. With trigger `p(s[i])`, `assert(p(s[k]));` adds the instance at `k`, while a goal that mentions only `q(s[k])` does not fire it |
| a goal `exists\|k\| P(k)` (also `s.contains(x)`, or `!forall …`) | goal | the verifier does not search for a witness. It proves the goal only when a term matching the trigger at some `w` with `P(w)` is already in the context: `assert(P(w));` supplies it |
| `#[trigger] e` inside a `forall`/`exists` | context | marks `e` as the term whose occurrences instantiate the quantifier. Needed when Verus finds none, which happens when the body reads the same sequence at the bound index and at a fixed or computed index (`s[j] <= s[0]`, `s[k] == s[n - 1 - k]`), or when an `exists` body is bare arithmetic (`3 * j == 6`) |
| `#[trigger] s[i] … #[trigger] s[j]` (several marked terms) | context | the marked terms form one trigger. Together they must mention every bound variable, else "trigger does not cover variable j" |
| `verus --triggers file.rs` | | changes nothing. For each quantifier without `#[trigger]` it prints the trigger Verus chose, including quantifiers inside vstd that the file uses (`seq.rs`), so look for the notes that point into your file |

## Branches and early exits

| Annotation | Changes the | Effect |
|---|---|---|
| `if c { … } else { … }` | context | `c` is known in the then branch and `!c` in the else branch, so an overflow goal in a branch is checked under its condition (`if x >= y { x - y } else { y - x }` verifies). `if a > u64::MAX - b { … } else { a + b }` is an overflow-safe test |
| `if c { return e; }` (early return) | context, goal list | the `ensures` is a goal at that return, and the code after the `if` knows `!c` |
| `match x { pat => …, y if g => …, _ => … }` | context | each arm knows its pattern and guard, and that every earlier arm did not match. In `Some(v) =>`, `o is Some` and `v == o->0` are known. A guard on the last arm is rejected: "Not supported: match where the last arm has a match guard" |
| `A && B`, `A \|\| B` in exec code | context | `B` is evaluated, and its goals checked, knowing `A` (for `&&`) or `!A` (for `\|\|`). So `i < v.len() && v[i] == 0` verifies, and the other order fails |
| `let v = e?;` on an `Option` or `Result` | goal list, then context | the line is a return point: the `ensures` must hold there with `r` being `None`/`Err` (Verus marks it `at this exit`). After the line, `e is Some` and `v == e->0` are known |
| `unreached()` | goal | adds the goal `false` (its `requires`), so it verifies only where the context rules the arm out. Otherwise it gives "precondition not satisfied", pointing at `pervasive.rs` |

## Loops

| Annotation | Changes the | Effect |
|---|---|---|
| `invariant J` | goal list | three goals replace the loop: `J` before the first pass, `J` kept by one pass (assuming `J` and the guard), and the code after the loop from `J` and the negated guard. Facts about variables the loop changes are forgotten unless they are in `J` |
| loop isolation | context | inside a loop the function's `requires` and earlier facts are **not** known: restate what the loop needs in `J` |
| `#[verifier::loop_isolation(false)]` on a fn | context | its loops also see the function's `requires` and the facts known before the loop about variables the loop does not modify. Nothing needs restating in the invariant |
| after a loop (loop isolation) | context | facts from before the loop about variables it does not modify are known again (`let n = v.len();` gives `n == old(v).len()` after the loop) |
| a variable the loop modifies, including a `&mut` Vec changed only by `set` | context | inside and after the loop, only the invariant describes it, even its length. Add `v.len() == n` (or `== old(v).len()`) to the invariant |
| `old(v)` in a loop invariant | goal list | `old(v)` is `v` at the start of the function, not of the loop. So `forall\|k\| 0 <= k < s ==> v[k] == old(v)[k]` carries an untouched part of `v` to the postcondition |
| `for i in lo..hi` | context, goal list | in the body `lo <= i < hi` is known; after the loop the invariants hold at `i = hi`; `i` exists only inside. Needs no `decreases`. When `lo <= hi` is not known, `i == lo` is not known at entry either, and an invariant that holds only at `i = lo` fails with "invariant not satisfied before loop". An early return on the empty case fixes it |
| `for x in it: v.iter()` with `invariant J` | goal list, context | the same goals as `for i in lo..hi`, without an exec index. The position is the ghost `it.index@`, and in the body `*x == v@[it.index@ as int]` is known |
| `decreases e` on a `while` or `loop` (required) | goal list | a loop without it is rejected before verification: "loop must have a decreases clause". At the end of every pass through the body, including the last one (the check comes before the loop condition is tested again), `e` must be smaller than at the start of the pass and still `>= 0`. Only paths that leave through `break` or `return` are exempt. So a counter that steps past the bound needs a measure such as `lim + s - x`, not `lim - x` |
| `return e;` inside a loop body | goal list | on that path the loop ends. The `ensures` is a goal there, proved from the invariant, the loop's range facts and the branch condition. No invariant goal arises for that path |
| `loop { … break; … }` with `invariant J` and `ensures E` | goal list, context | `J` and `E` must hold at every `break` ("loop invariant not satisfied", `failed this invariant` … `at this loop exit`). After the loop, `J` and `E` are known, and there is no guard to negate |
| `invariant_except_break P` | goal list | `P` must hold on entry and after each pass that goes round again, but not at a `break`, and it is not known after the loop |

## Machine integers and casts

| Annotation | Changes the | Effect |
|---|---|---|
| exec `x - y` on an unsigned type; unary `-x` on a signed type | goal list | `x - y` adds the underflow goal `0 <= x - y`. `-x` adds an overflow goal that fails only at the type's minimum (tree: `0 - x < 2147483648` for `i32`) |
| exec `x * y` of two variables | goal list | the overflow goal is not proved from bounds on `x` and `y`, because the solver does not multiply bounds: `w * h` with `w, h <= 10^6` fails until a `by (nonlinear_arith)` assert bounds the product. A variable times a literal is fine |
| `x * y` in spec or proof code (no `nonlinear_arith`) | context | the solver knows `p * q == q * p` and linear facts about a product as a whole (`x * y > 5` and `m >= 0` give `x * y + m > 5`). It does not know associativity (`p * q * r == p * (q * r)`) or product inequalities (`x > 0` does not give `x * x > 0`) |
| `/` and `%` by a literal vs by a variable | context | by a literal `k`, `x == k * (x / k) + x % k` and `0 <= x % k < k` are known. By a variable `d > 0` only bounds are known: `0 <= x % d < d`, and for `x >= 0` also `0 <= x / d <= x`. The equation `x == d * (x / d) + x % d`, `d * (x / d) <= x`, `x % d <= x` and `x < d ==> x % d == x` need a `vstd::arithmetic::div_mod` lemma such as `lemma_fundamental_div_mod(x, d)` or `lemma_small_mod` |
| exec `x / m`, `x % m` on unsigned integers | goal list | adds the goal `m != 0` ("possible division by zero"), with no overflow goal. Afterwards `x % m < m` is known |
| exec `/`, `%` on signed integers | goal list | exec `x / d` rounds toward zero, and exec `x % d` has the sign of `x`. The same text in spec code is floor division, with `0 <= x % d < d`: exec `-17 / 10` is `-1`, spec `-17 / 10` is `-2`. An `ensures r == x / d` about an exec `x / d` holds only where the two agree. The goal that exec signed `/` and `%` add is `d != 0 && !(x == MIN && d == -1)`, reported as "precondition not satisfied" with the tree `x.div_req(d)` (not "possible division by zero") |
| widening cast `x as u64` (from `u8`/`u16`/`u32`) | context | exact: `x as u64 == x`, so the old bound (`< 256`) is still known. The cast applies to the result only: `(a + a) as u64` keeps the `u32` overflow goal, so widen the operands, as in `(a as u64) + (a as u64)` |
| narrowing cast `x as u8` (from a wider type) | context | the result is in `u8`'s range, and equals `x` when `x` is known to fit. Otherwise its value is unknown (not known to be `x % 256`). There is no overflow error: the failure shows up later, with "note: recommendation not met: value may be out of range of the target type". `#[verifier::truncate]` only silences that note |
| `x.wrapping_add(y)`, `x.wrapping_mul(y)`, `x.checked_add(y)` | context | no overflow goal. A wrapping result is `(x + y) % 2^bits` (or `(x * y) % 2^bits`). A checked result is `Some(x + y)` exactly when `x + y <= MAX`, and `None` otherwise |
| exec `>>`, `<<`, `&` on machine integers | | no arithmetic meaning outside `by (bit_vector)`: `x >> 1 == x / 2`, `x & 1 == x % 2` and `x << 2 == x * 4` are all unknown. State the fact with a bit_vector assert |
| `e as nat` on an `int`; `n - 1` with `n: nat` | context | `e as nat` equals `e` only where `e >= 0` is known. For a negative `e` the value is unspecified, so `(0 - 1) as nat == 0` is not provable. `nat - nat` is an `int`, so passing `n - 1` to a `nat` parameter needs `(n - 1) as nat` (otherwise E0308 "mismatched types") |

## Ghost and proof code

| Annotation | Changes the | Effect |
|---|---|---|
| `proof { … }` inside an exec fn | context | ghost code: it may call proof fns and use `int`/`nat`, and the facts it adds (a lemma's `ensures`) stay known for the rest of the function. A proof fn called outside the block is rejected: "cannot call function `…` with mode proof" |
| `let ghost s = e;` | context | names the value of `e` at this point, for proof code only. Asserts after a later mutation can still refer to it (`v@ == s.update(0, 5)`) |
| `let ghost mut t = e;` with `proof { t = e2; }` | context | a proof-only variable that invariants and asserts may mention (`t == 2 * i`). Only a `proof` block can assign it; an exec assignment gives "cannot access spec-mode place in executable context" |
| `Ghost(n): Ghost<T>` parameter; argument `f(x, Ghost(e))` | goal, then context | `n` is a spec value usable in `requires`, `ensures` and asserts. At a call, `f`'s `requires` with `n := e` is a goal, and its `ensures` with `n := e` are known afterwards. Reading `n` in exec code gives "cannot access spec-mode place in executable context" |
| `Ghost<T>` struct field: `s.g = Ghost(e);`, `s.g@` | context | spec-only state carried in an exec struct. After the assignment, `s.g@ == e` is known |
| `tracked` parameter, `let tracked x = e;` | context | a proof-only value that cannot be copied: using it twice is E0382, "use of moved value". A plain `let` binds a spec value, which cannot go where a tracked one is expected ("expression has mode spec, expected mode proof") |

## Vec, slices, arrays and Option

| Annotation | Changes the | Effect |
|---|---|---|
| `v[i]` read on a `Vec` | goal, then context | adds the goal `i < v.len()` ("precondition not satisfied", pointing into `std_specs/vec.rs`). Afterwards the value read is `v@[i]` |
| `s[i]` or `s[i] = x` on a slice or array; `v[i] = x` on a `Vec` | goal, then context | adds the goal `i < s.len()`. On a slice or array, a failure reads "precondition not met: index in bounds for this access" (tree `tmp% < (length(s))`). After a write, `s@` is the previous `s@.update(i, x)` |
| `v.set(i, x)` | goal, then context | adds the goal `i < v.len()`. Afterwards `v@ == old v@.update(i, x)`: the same length, every other entry unchanged. `v.swap(i, j)` and `std::mem::replace` are "not supported", so swap with two temporaries and two `set`s |
| `Vec::new()`, `v.push(x)`, `vec![x; n]` | context | `Vec::new()` is empty. After a push, `v@ == old v@.push(x)`. `vec![x; n]` has length `n` and every entry `x` |
| `v.pop()`, `v.insert(i, x)` | context (insert: goal first) | on a non-empty `v`, `pop` returns `Some(old v@.last())` and leaves `v@ == old v@.drop_last()`. `insert` adds the goal `i <= v.len()`, then gives `v@ == old v@.insert(i, x)`: entries from `i` on move up by one |
| `&s[a..b]`, `v.as_slice()` | goal, then context | a sub-slice needs `a <= b <= s.len()`, and its view is `s@.subrange(a, b)`. `v.as_slice()` has view `v@` |
| arrays `[T; N]`, literals `[x; N]` | context | `a@.len() == N` is known with no `requires`. A literal's view is known entry by entry, and a write is an `update` |
| `o.unwrap()`, `o.take()` | goal; context | `unwrap` requires `o is Some` ("precondition not satisfied", pointing into `std_specs/option.rs`). `o.take()` returns the old value and leaves `None` in its place |
| `std::mem::swap(a, b)` | context | afterwards `a` holds `b`'s old value and `b` holds `a`'s |
| `std::collections::HashMap`: `new`, `insert`, `get`, `contains_key`, `remove` (view `m@: Map`) | context | `new` gives `Map::empty()`, and `insert`/`remove` update `m@` like `Map::insert`/`remove`. `get(&k)` returns `Some(v)` with `*v == m@[k]` exactly when the key is present. `contains_key(&k)` equals `m@.contains_key(k)`. `m[&k]` has a precondition that is not provable at this pin: use `get` |

## Seq, Set, Map and Multiset

| Annotation | Changes the | Effect |
|---|---|---|
| `Seq::new(n, \|i: int\| f(i))`, `s.map_values(\|x: T\| e)` | context | `Seq::new` has length `n` and `s[i] == f(i)`. `map_values` keeps the length, with `t[k] == f(s[k])`. A spec closure needs a typed parameter: `\|x\| …` can give E0282, "type annotations needed" |
| `s.filter(p)` | context | opaque: only library facts are known (the filter of an empty sequence is empty). `reveal(Seq::filter);` unfolds it one level |
| `s.to_multiset()` with `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | context | without the group, nothing about `to_multiset` is known. With it, `s.push(x).to_multiset() == s.to_multiset().insert(x)` and `s.to_multiset().len() == s.len()` are known, but nothing about concatenation: `vstd::seq_lib::lemma_multiset_commutative(a, b)` gives `(a + b).to_multiset() == a.to_multiset().add(b.to_multiset())` |
| `set![x, y]`, `map![a => 1, b => 2]` | context | set literals ignore order and duplicates, and `set![x, y].len() <= 2` is known, but `== 2` is known only with `x != y`. In a map literal a later equal key overwrites, so `m[a] == 1` needs `a != b` |
| `set_int_range(lo, hi)`, `lemma_len_subset(a, b)`, `s.unique_seq_to_set()` (`use vstd::set_lib::{…};`) | context | membership in `set_int_range(lo, hi)` and its size `hi - lo` (under `lo <= hi`) are known by default. Set sizes are never compared automatically: `lemma_len_subset(a, b)` (requires `a.subset_of(b)`) gives `a.len() <= b.len()`, and `s.unique_seq_to_set()` (requires `s.no_duplicates()`) gives `s.to_set().len() == s.len()`. `s.to_set().contains(x) <==> s.contains(x)` is automatic |

## Traits, structs and closures

| Annotation | Changes the | Effect |
|---|---|---|
| a trait with `spec fn` members and fn contracts; `impl Trait for S` | goal list | each impl fn must prove the trait's `ensures` with `S`'s spec fn bodies. A failure is reported at the trait's `ensures` line. An impl fn cannot add `requires` ("trait method implementation cannot declare requires clauses") |
| a call `c.m()` in a fn generic over `T: Trait` | goal, then context | the trait's `requires` at `c` is a goal, and its `ensures` are known afterwards. `T`'s spec fns have no known body there |
| `#[verifier::type_invariant] spec fn inv(self) -> bool`, `proof { use_type_invariant(self); }` | goal list; context | every struct literal adds the goal `inv` of the new value ("constructed value may fail to meet its declared type invariant"). `inv` is not assumed for an existing value until `use_type_invariant(x)` adds it to the context |
| `impl View for S { type V = …; closed spec fn view(&self) -> V { … } }`, `s@` | context | `s@` is `s.view()`. Inside the module the closed body is known, so contracts on `s@` become facts about the fields. A client works from the contracts on `s@` |
| `#[derive(PartialEq, Eq, Structural)]` | context | an exec `a == b` on the type returns spec `a == b` (same variant, equal fields). Without `Structural` the returned bool is unconstrained |
| closure call `f(x)` with `F: Fn(A) -> B` | goal, then context | adds the goal `f.requires((x,))` ("Call to non-static function fails to satisfy `callee.requires(args)`"), then `f.ensures((x,), r)` is known |
| closure literal `\|y: T\| -> (z: U) requires P ensures Q { … }` | context | where the closure is passed, `g.requires((y,))` is `P` and `g.ensures((y,), z)` gives `Q`. Without `ensures`, nothing is known about the result |

## Threads and atomics

| Annotation | Changes the | Effect |
|---|---|---|
| `open_atomic_invariant!(inv => p => { … })` | context, then goal | inside the block, `p` is owned and `Pred::inv(inv.constant(), p)` is known. At the end of the block it is a goal for `p`'s new value ("Cannot show invariant holds at end of block"). At most one atomic operation is allowed per block ("open_atomic_invariant cannot contain more than one atomic operation") |
| `spawn(move \|\| -> (r: T) ensures P(r) { … })`, `h.join()` | goal; context | the closure's `ensures` is a goal on its body ("unable to prove post-condition of closure"). The handle gives `h.predicate(v) ==> P(v)`. In the `Ok(v)` arm of `h.join()`, `h.predicate(v)` is known, and in `Err(_)` nothing is |

## Reading the verifier output

| Verus says | It means |
|---|---|
| postcondition not satisfied | at that return, the context does not imply the `ensures` clause marked `failed this postcondition` |
| invariant not satisfied before loop | the invariant is false at the start |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again |
| loop invariant not satisfied … failed this invariant … at this loop exit | at that `break`, the marked `invariant` or loop `ensures` clause is not known |
| possible arithmetic underflow/overflow | an exec `+ - *` or unary `-` may leave its type's range. A narrowing cast never gives this error: see `x as u8` |
| possible division by zero | the divisor of an exec unsigned `/` or `%` is not known to be nonzero. (For signed types the goal appears as "precondition not satisfied" with the tree `x.div_req(d)`, which also excludes `MIN / -1`) |
| assertion failed | the asserted fact is not known at that point |
| precondition not satisfied | the caller does not know the callee's `requires` (for `v[i]`: `i < v.len()`) |
| precondition not met: index in bounds for this access | a slice or array index (read or write) is not known to be `< len` |
| requires not satisfied | a `requires` of an `assert … by (nonlinear_arith)` or `assert … by (bit_vector)` is not known at that point |
| bitvector assertion not satisfied | the bit-vector solver could not prove `F` from the assert's own `requires`. Either `F` is false at that width, or it needs a fact that the solver cannot see |
| decreases not satisfied at end of loop | a pass of the loop body (any pass that reaches the end of the body, including the last) does not leave the measure smaller and still `>= 0` |
| loop must have a decreases clause | a `while` or `loop` has no `decreases`. Verus stops before verifying: add `decreases e` |
| recursive function must have a decreases clause | a recursive spec, proof or exec fn has no `decreases`. Verus stops before verifying |
| could not prove termination | at a recursive call: the `decreases` measure is not shown to be smaller at that call's arguments (or is not `>= 0`). Guard the call, or supply the missing fact |
| Resource limit (rlimit) exceeded | the solver gave up: split the proof with `assert`s, or hide a definition |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error; only the `verification results::` line counts |
| Could not automatically infer triggers for this quantifier | a `forall`/`exists`/`choose` has no usable trigger term. This is an error, not the low-confidence note: Verus stops before verifying. Mark one with `#[trigger]` |
| trigger does not cover variable j | the marked trigger terms together do not mention every bound variable |
| note: recommendation not met | a `recommends` (an index `s[i]` in spec code, `s.last()`, a `choose` with no known witness) is not known at that point. It is information, not an error, and it is printed only beside a real error in the same function |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast whose value may not fit, printed beside a failure that involves it. `#[verifier::truncate]` only silences it |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for that function, so more clauses may be unproved. Fix the listed ones and rerun, or pass `--multiple-errors N` |
| cannot call function `…` with mode proof / with mode spec | exec code called a proof fn outside `proof { }`, or called a spec fn, which exec code never may |
| The Verus types 'nat' and 'int' can only be used in ghost code | exec code used an `int`/`nat` expression (`x as int` outside `proof { }`) |
| cannot access spec-mode place in executable context | exec code read or assigned a ghost value (a `Ghost` parameter, a `let ghost` variable). Move the code into `proof { }` |
| expression has mode spec, expected mode proof | a spec value was given where a tracked one is needed. Bind it with `let tracked` |
| to dereference a mutable reference parameter in a postcondition, disambiguate by wrapping it in either `old` or `final` | a bare `&mut` parameter in `ensures`: write `final(v)` for the value at return, or `old(v)` for the value at the start |
| expected `,` | in a clause, a cast before `<` is parsed as a generic: write `((n - 1) as nat) < n` |
| integer literal out of range U(32) | in exec code a literal meets a `u32` operand that cannot hold it. Widen the operand |
| no method named `spec_bitxor` found for struct `vstd::prelude::int` | `^` is bitwise XOR, not a power. With an `int` operand (`2int ^ 64`) it is this error. With untyped literals or machine integers (`x < 2 ^ 64`, `x: u64`) there is no error: it typechecks as XOR, which has no meaning outside `by (bit_vector)`, so the proof just fails. Write a power of two as a literal (`0x1_0000_0000`) |
| cannot use `vstd::prelude::spec_chained_cmp` in executable context | `lo <= c <= hi` is spec-only. Exec code writes `lo <= c && c <= hi` |
| `X` is not supported | the std function `X` has no Verus spec (`core::mem::replace`, `slice::swap`). Rewrite it with supported calls |
| expression simplifies to `a == b`, which evaluates to false | `by (compute)` evaluated a closed term, and the asserted value is wrong |
| assert_by_compute exceeded maximum recursion depth | `by (compute)` met a recursive call on a variable, which it cannot evaluate. The error is reported at the recursive spec fn's definition, not at the assert. Use it only where recursive calls have closed arguments |
| assert_by_compute timed out | the evaluation took too long (a doubly recursive fn). Add `#[verifier::memoize]` to the spec fn |
| warning: using ==> in `assert forall` does not currently assume the antecedent | inside that `assert forall … by { }`, the left side is not known. Write `implies` |
| trait method implementation cannot declare requires clauses | an impl fn has a `requires`. Delete it: the trait's `requires` is inherited |
| constructed value may fail to meet its declared type invariant | a struct literal whose fields are not known to satisfy the `#[verifier::type_invariant]` predicate |
| Call to non-static function fails to satisfy `callee.requires(args)` | a closure call `f(x)` where `f.requires((x,))` is not known |
| Cannot show invariant holds at end of block / unable to prove post-condition of closure | at the end of an `open_atomic_invariant!` block, the invariant is not known for the new value. Separately: a closure's own `ensures` (for example one passed to `spawn`) is not proved by its body |

## Reading the ✔/✘ tree

| The tree shows | It means |
|---|---|
| `mut_ref_current(old(v))`, `mut_ref_future(old(v))` | `old(v)` and `final(v)` of a `&mut` parameter. `mut_ref_current(s)` is `s`'s current value |
| `old(x)` for a by-value parameter | `x` as passed in. The tree writes `old` for every parameter, not only `&mut` ones |
| `clip(u64, e)`, `clip(nat, e)` | `e as u64`, `e as nat` |
| `tmp%`, `let tmp%% = lo in … tmp%% <= tmp%%` | a temporary holding an argument or operand that was already computed (`l(x * x)` shows `tmp% > 0`). Chained comparisons such as `0 <= k < v.len()` expand into such `let`s |
| `!(A) ==> B`; `0 - x` | how the tree prints `A \|\| B` and unary `-x` |
| `s =~= t` followed by `datatype is opaque here` | a failed `==` between sequences, sets or maps, compared element by element. The tree cannot split it further, and the note is not a separate error |
| `function is opaque` under a clause | the failed clause is an opaque spec fn that was not revealed at that point: `reveal` it |
| ✘ under a failed `r == spec_fn(…)` (or `<==>`) | not a pointer to the bug: the tree expands the spec fn's branches, and it can put ✘ on branches the code gets right and ✔ on the wrong one. Confirm each case with a probe `assert(spec_fn(c) == v);` |
| a failed check, then later checks | after a failed assert or overflow check, Verus assumes the fact and goes on, so one missing fact gives one error, not a cascade (`v[v.len() - 1]` reports only the underflow). With several failures in one function, the tree may be printed for only one of them |

## Common moves

- **Unfold a recursive spec fn on a prefix** whose definition peels off the last element (`drop_last`):
  `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`.
- **Turn `v@.subrange(0, v.len() as int)` into `v@`:** `assert(v@.subrange(0, v.len() as int) =~= v@);`.
- **A running total cannot overflow:** keep a linear bound such as `acc <= i * K` in the invariant
  (a variable times a literal needs no `nonlinear_arith`).
- **Add a `u32` to a `u64`:** widen first, `acc + v[i] as u64`.
- **Facts that need induction** come from a `proof fn` that calls itself on a smaller argument.

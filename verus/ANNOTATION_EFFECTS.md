# Verus annotations: what each one changes

Verus has no proof-state window. The verifier works out, at every point of a function, what it may
assume (the **context**) and what it must prove (the **goals**), and reports only the goals it could
not prove. This page says how each annotation changes the context, a goal, or the goal list. Each
problem's `cheatsheet.md` repeats the entries that problem needs, with experiments in its `guide.rs`.

## Contents

- [Seeing what the verifier knows](#seeing-what-the-verifier-knows)
- [Modes](#modes)
- [Contracts](#contracts):
  [Clauses, results and calls](#clauses-results-and-calls),
  [`&mut` parameters: `old` and `final`](#mut-parameters-old-and-final),
  [Testing an enum value](#testing-an-enum-value),
  [Visibility across modules](#visibility-across-modules)
- [Spec functions and unfolding](#spec-functions-and-unfolding):
  [Unfolding a definition](#unfolding-a-definition),
  [Recursive spec functions over sequences](#recursive-spec-functions-over-sequences),
  [Opaque, `reveal`, `hide` and fuel](#opaque-reveal-hide-and-fuel),
  [Evaluating: `by (compute)`](#evaluating-by-compute),
  [Termination: `decreases` on a function](#termination-decreases-on-a-function),
  [Functions as values: `spec_fn`](#functions-as-values-spec_fn)
- [Statements that add facts](#statements-that-add-facts):
  [Asserts and lemma calls](#asserts-and-lemma-calls),
  [Witnesses: `choose`](#witnesses-choose),
  [Equality of sequences, sets and maps](#equality-of-sequences-sets-and-maps),
  [Products: `by (nonlinear_arith)`](#products-by-nonlinear_arith),
  [Bit operations: `by (bit_vector)`](#bit-operations-by-bit_vector),
  [Library lemmas: `broadcast use`](#library-lemmas-broadcast-use)
- [Quantifiers and triggers](#quantifiers-and-triggers):
  [Using and proving quantified facts](#using-and-proving-quantified-facts),
  [Choosing the trigger](#choosing-the-trigger),
  [When a trigger does not match](#when-a-trigger-does-not-match)
- [Branches and early exits](#branches-and-early-exits)
- [Loops](#loops):
  [Invariants and what a loop forgets](#invariants-and-what-a-loop-forgets),
  [`for` loops and iterators](#for-loops-and-iterators),
  [Guards, exits and termination](#guards-exits-and-termination)
- [Machine integers and casts](#machine-integers-and-casts):
  [Overflow and other arithmetic goals](#overflow-and-other-arithmetic-goals),
  [Casts](#casts),
  [Library operations on integers](#library-operations-on-integers),
  [Products in spec and proof code](#products-in-spec-and-proof-code),
  [Division and remainder](#division-and-remainder),
  [Bit operators](#bit-operators)
- [Integer lemmas from vstd](#integer-lemmas-from-vstd)
- [Ghost and proof code](#ghost-and-proof-code)
- [Tracked values and permissions](#tracked-values-and-permissions):
  [Binding, lending and moving](#binding-lending-and-moving),
  [Tracked collections and options](#tracked-collections-and-options),
  [Memory cells: `PPtr` and `PCell`](#memory-cells-pptr-and-pcell)
- [Ghost resources](#ghost-resources)
- [Vec, slices, arrays and Option](#vec-slices-arrays-and-option):
  [Reading and writing entries](#reading-and-writing-entries),
  [Growing, shrinking, copying](#growing-shrinking-copying),
  [Slices](#slices),
  [`Vec<Vec<T>>`](#vecvect),
  [Option, `HashMap` and comparisons](#option-hashmap-and-comparisons)
- [Seq, Set, Map and Multiset](#seq-set-map-and-multiset):
  [Building and reading a `Seq`](#building-and-reading-a-seq),
  [Membership and duplicates](#membership-and-duplicates),
  [Multisets](#multisets),
  [Sets](#sets),
  [Maps](#maps)
- [Traits, structs and closures](#traits-structs-and-closures):
  [Traits and generic code](#traits-and-generic-code),
  [Views, equality and `wf`](#views-equality-and-wf),
  [Type invariants](#type-invariants),
  [Closures](#closures)
- [Threads and atomics](#threads-and-atomics)
- [Reading the verifier output](#reading-the-verifier-output):
  [Goals that were not proved](#goals-that-were-not-proved),
  [Budget, notes and counts](#budget-notes-and-counts),
  [Triggers](#triggers),
  [Rejected before verification: clauses and modes](#rejected-before-verification-clauses-and-modes),
  [Rejected before verification: types and names](#rejected-before-verification-types-and-names)
- [Reading the ✔/✘ tree](#reading-the--tree):
  [How to read it](#how-to-read-it),
  [Names the tree prints](#names-the-tree-prints)
- [Common moves](#common-moves):
  [Sequences](#sequences),
  [Loops and arithmetic](#loops-and-arithmetic),
  [Organizing a proof](#organizing-a-proof)

## Seeing what the verifier knows

- **Probe with `assert(F);`** at a point. It verifies: `F` is known there. It fails: it is not (yet).
  This is the main way to look inside a proof. Delete the probe afterwards, or keep it as a step.
- A passing `assert(F);` adds `F` to the context for the lines after it. Probe one fact at a time.
- **A probe can pass because of a later line.** The solver works on the whole function, so a term in
  a later step can supply the trigger that the probe needs. To test whether a step is needed, comment
  the step out.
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

### Clauses, results and calls

| Annotation | Changes the | Effect |
|---|---|---|
| `requires P` | context | `P` is known at the start of the function; every caller must prove `P` |
| `ensures Q` | goal list | `Q` must hold at every return; callers then know `Q` |
| `ensures A, B, C` (several clauses) | goal list | one goal per clause. Each failing clause is reported on its own, marked `failed this postcondition` |
| `ensures b <==> P` on a `bool` result (or `ensures b == P`) | goal list | two goals at every return: `b ==> P` and `P ==> b`. The failure is reported as one clause, and the tree splits it into the two directions, but its ✔/✘ marks are not reliable for a particular return: for a wrong `return false`, it can also mark `b ==> P ✘`. `return false` needs `!P`, that is, a counterexample. In a caller's `if h(x) { … } else { … }`, the then branch knows `P` and the else branch `!P` |
| `ensures b ==> P` on a `bool` result (one direction) | goal list; context of the caller | weaker than `b <==> P`: a body that always returns `false` verifies, and a caller learns nothing in its else branch |
| `ensures match r { Some(x) => A, None => B }`, `ensures r is Some ==> r->0 == e` | goal list | each return proves only the arm (or implication) for the value it returns. `r->0` of a `None` is an unknown value, so a payload clause goes under `r is Some ==>` |
| named result `-> (r: T)`, tuple result `-> (r: (A, B))` | | `r` exists only in `ensures` (`r.0`, `r.1` for a pair). In the body it is rustc error E0425, "cannot find value `r` in this scope": return an expression. A caller knows only what the ensures say about `r.0`, `r.1` |
| a call `f(x)` of an exec fn or of a std method with a vstd spec (`o.unwrap()`, `v.insert(i, x)`) | goal, then context | as for a lemma call: `f`'s `requires` at `x` is a goal at the call ("precondition not satisfied", pointing into the callee, or into `std_specs/…` for a library method). Afterwards `f`'s `ensures` at `x` are known, and nothing from its body |
| `recommends P` on a spec fn (`s.last()`, `s[i]` in spec code) | | not a goal: a use outside `P` still verifies. When the function has a real error, Verus adds `note: recommendation not met` at each such use |
| `&&& A` / `\|\|\| B` lists in a spec fn body | goal / context | the same as `A && B`, `A \|\| B`, one part per line. Under a failed `&&&` list the tree marks each part. From a known `\|\|\|` list, a fact that every case gives is known without a case split. A fact of one case is known only under a condition that rules out the others |

### `&mut` parameters: `old` and `final`

| Annotation | Changes the | Effect |
|---|---|---|
| `&mut v` parameter (or `&mut self`): `old(v)`, `final(v)` in `ensures` | goal list | `old(v)` is `v` at the start and `final(v)` is `v` at the return. Each `ensures` about `final(v)` is a goal at every return. A bare `v` in `ensures` is rejected before verification: "disambiguate by wrapping it in either `old` or `final`" |
| a call `f(&mut v)` | context | afterwards the caller knows about `v` only what `f`'s `ensures` say about `final(v)`, with `old(v)` meaning `v` before the call. Not even the length survives unless an `ensures` states it |
| `*final(p) == *old(p)` in `ensures` (nothing changed; for a method, `*final(self) == *old(self)`) | goal list | the whole value is compared, one tree line per field. It holds with no step on a path that returns before any write. The `*` is needed: `final(p) == old(p)` is rejected with "The result of `final` must be dereferenced". `final(p).f` and `final(p)@` need no `*` |
| `*old(o) is Some`, `*final(o) is None` for `o: &mut Option<T>` | | write the `*`: `old(o) is Some` is rejected ("expected type to be datatype"). `->` works without it (`old(o)->0`) |
| `s.f = e;`, `self.f.m(..)` or `g(&mut s.f)` on one field of a `&mut` struct | context | `s.f` changes as a local would: after a call it is known only through the callee's `ensures`. Every other field keeps its value, so `final(s).g == old(s).g` needs no step |
| a call on the whole struct, `h(s)` or `self.m(..)` with `m(&mut self)` | context | every field is known only through the callee's `ensures`, even a field that the callee never touches |
| `old(v)` in an `assert` or a `proof { }` block of the body | context | still the value at the start of the function, also after `v` was changed, so no ghost copy is needed. `lemma(*old(self), *self);` passes the entry state and the current state to a lemma about two states. Exec code cannot read `old(v)` |
| a parameter or local moved away (`let mut w = v;`, or into a `move` closure) | context | exec code can no longer use `v` (E0382, "use of moved value"), but `v@` in asserts, invariants and `ensures` still means the value at the move |

### Testing an enum value

| Annotation | Changes the | Effect |
|---|---|---|
| `r is V`, `r->V_0` (`r->Ok_0`, `r->Err_0`), `r matches V(x) ==> P(x)` | goal / context | spec tests of an enum value: `is` tests the variant, `->` reads a payload field (unknown on another variant), `matches` tests the variant and binds the payload for the rest of the clause. `r matches V(x)` alone is a plain test, the same as `is`. For a variant without fields, `j is Idle` and `j == J::Idle` prove each other |
| `j->mem`, `j matches V { mem } ==> P(mem)` on a variant with named fields | goal / context | the named form of `r->V_0`: `j->mem` (or `j->Run_mem`, with the variant name `Run`) reads the field, and is an unknown value on another variant |
| `o->0` on an `Option`; `(o->0).0` for a pair inside | | the payload, an unknown value when `o is Some` is not known. `o->0.0` does not parse ("expected identifier or integer"), because `0.0` is read as a float |
| `r matches V(x) && A ==> B(x)`; `A ==> r matches V(x) && B(x)` | | neither parses as meant. In the first, `x` is not in scope in `B` (E0425): write `r matches V(x) ==> (A ==> B(x))`. The second is rejected: "matches with && is currently not allowed on the right-hand-side of most binary operators". Put parentheses around the `matches … && …` part |

### Visibility across modules

| Annotation | Changes the | Effect |
|---|---|---|
| `pub open spec fn` / `pub closed spec fn` (in a `mod`) | context | outside the module, an open fn's body is known and a closed fn is only a name: facts about it come only from the `ensures` of the module's lemmas. `reveal` on a closed fn is rejected. Inside the module both bodies are known |
| fields without `pub` in a `pub struct` of a `mod` | context | outside the module nobody can read a field (E0616) or write a struct literal ("disallowed: constructor for an opaque datatype"), so facts come only from the module's `ensures`. A `pub` fn's contract or a `pub open spec fn` cannot name such a field either, also inside the module ("disallowed: field expression for an opaque datatype"): use a `pub closed spec fn` that returns it |

## Spec functions and unfolding

### Unfolding a definition

| Annotation | Changes the | Effect |
|---|---|---|
| a call of a non-recursive spec fn | context | its body, with the arguments put in, is known wherever the call appears. No step is needed |
| a call of a recursive spec fn (default fuel 1) | context | each call that appears in the function (assert, ensures, even `let z = f(c);`) is unfolded one level. The calls that this unfolding produces stay folded until a line mentions them, so `ensures tri(2) == 3` needs `assert(tri(0) == 0); assert(tri(1) == 1);` |
| `assert(f(c) == f(c));` (a trivially true assert) | | Verus sends it to the solver, but the solver simplifies it to `true` before matching, so it mentions nothing and unfolds nothing. The same holds for `f(c) <= f(c)` and `f(c) == 0 \|\| true`. To mention a term, write an assert that is not trivially true, such as `assert(f(c) >= 0)` or `assert(f(c) == v)` |
| a constant: `const K: u64 = 25;`, `spec const K: int = 64;`, `spec fn k() -> int { 0xFF_FFFD }` | context | acts like its literal: `x * K` is linear and `x % K` is `%` by a literal. All three may stand inside `by (bit_vector)`. A plain `const` is for exec and spec code. A `spec const` exists only in spec code: an exec read gives "cannot read const with mode spec". `#[verifier::inline]` puts the body of a spec fn in place of each call, but a constant does not need it. Write one literal, not a product: `n * (0xFFFF_FFFF * 0xFFFF_FFFF)` is not treated as linear |
| the range of a recursive spec fn's result | context | a result of type `nat` is known to be `>= 0`, so `f(a) == f(b) - 5` gives `f(b) >= 5`. A body that ends in `% 7` gives `0 <= f(s) < 7`. For a result of type `int` nothing beyond one unfolding is known: for a sum over `u32` entries not even `total(s) >= 0`. Prove the bound in a lemma by induction |
| `f(0) * y` with a recursive `f` used only as a factor | context | the value of `f(0)` is not used inside the product, so `f(0) * y == y` is unknown, also at a loop entry ("invariant not satisfied before loop"). Mention the call alone first: `assert(f(0) == 1);` |
| `S { f: e, ..s }` (struct update, in spec or exec code) | context | the value has `f == e`, and every field not named equals that of `s`. So a step relation `t == S { f: e, ..s }` fixes all of `t`. In a relation written field by field, a field that is not mentioned is unknown afterwards, not unchanged |

### Recursive spec functions over sequences

See also [equality of sequences inside a function argument](#equality-of-sequences-sets-and-maps).

| Annotation | Changes the | Effect |
|---|---|---|
| a recursive spec fn that peels the last element, applied to `s.push(x)`, `s.update(i, x)` or `a + b` | context | the call unfolds one level, but the inner argument (`s.push(x).drop_last()`) is not known to equal `s`. Name the shorter sequence: `assert(s.push(x).drop_last() =~= s);`, `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` (for the last index: `=~= s.drop_last()`), `assert((a + b).drop_last() =~= a + b.drop_last());` (for `b.len() > 0`). `s.push(x).last() == x` is already known. One assert serves every such spec fn |
| the same after an exec `v.push(x)` | context | `f(v@)` is not linked to `f` of the old view until `assert(v@.drop_last() =~= old(v)@);`. In a loop, name the old view first: `let ghost prev = v@;` |
| a recursive spec fn that peels the first element (`s[0] + f(s.drop_first())`), applied to `seq![x] + s` or to a suffix | context | the same, with `drop_first`: `assert((seq![x] + s).drop_first() =~= s);`, and for a suffix `assert(s.subrange(k, n).drop_first() =~= s.subrange(k + 1, n));` with `n = s.len() as int` |
| the same fn, applied to `s.push(x)` | context | nothing about `f(s.push(x))` is known. The fact needs a lemma by induction, with `assert(s.push(x).drop_first() =~= s.drop_first().push(x));` in it |
| a recursive spec fn with an accumulator, `f(x, k) = f(step(x), k - 1)` | context | `f(x, k + 1)` unfolds to `f(step(x), k)`. That it equals `step(f(x, k))` needs an induction lemma. A loop invariant that states the remaining work, `f(c, (n - k) as nat) == f(x, n)`, needs no lemma; one that states the work done, `c == f(x, k)`, does |

### Opaque, `reveal`, `hide` and fuel

| Annotation | Changes the | Effect |
|---|---|---|
| `#[verifier::opaque]` on a spec fn | context | its body is unknown everywhere, also inside its own module, until `reveal(f)`. A known fact `f(x)` still proves the goal `f(y)` without a reveal when `x == y` is known (the same arguments, or provably equal ones), but nothing else about `x` follows from it |
| `reveal(f);` | context | the body of an opaque `spec fn` `f` becomes known from this line to the end of the enclosing block. It does not leave an `assert(..) by { }` block, nor an `if` branch unless both arms have it. It does carry past a plain `{ }` block or a `proof { }` block in exec code. It does not reach the body of a later loop: put it inside the body (in a fn with `#[verifier::loop_isolation(false)]` it does reach it) |
| `hide(f);` on a spec fn that is not opaque | context | the opposite of `reveal`: from this line on, `f`'s body is unknown and `f` is only a name. Facts about it then come only from the `ensures` of lemmas you call. Use it when a heavy body (`/`, `%`, products) that the proof does not need causes "Resource limit (rlimit) exceeded" |
| `reveal_with_fuel(f, k);` | context | from this line on, the recursive `f` unfolds up to `k` levels instead of 1. A value `n` levels down needs fuel `n + 1` (`tri(3) == 6` needs 4). An assert above the line does not get the fuel. An `assert(..) by { }` below it inherits the fuel, and fuel revealed inside a `by { }` block ends with it, as does fuel revealed in only one arm of an `if` |
| `reveal_with_fuel(f, k);`, `reveal(f);` or `broadcast use g;` inside the arms of an `if` | context | they hold on the paths that ran them, like an assert. In both arms: a goal after the `if` has them. In one arm only: the goal fails on the other path, but `c ==> …` verifies |

### Evaluating: `by (compute)`

| Annotation | Changes the | Effect |
|---|---|---|
| `assert(F) by (compute);` | goal | Verus's interpreter evaluates `F` first: it unfolds spec fn calls to any depth and does the arithmetic. The solver proves what is left, and afterwards `F` is known. Variables are fine as long as every recursive call has closed arguments: `x + tri(3) > 5` under `x > 0` verifies. A false closed `F` gives "expression simplifies to `a == b`, which evaluates to false". A recursive call on a variable gives "assert_by_compute exceeded maximum recursion depth", reported at the spec fn's definition, not at the assert. Both errors stop the run before the results line |
| `assert(F) by (compute_only);` | goal | like `by (compute)`, but the interpreter alone must reach `true`. Anything left over (a variable, a fact from `requires`) gives "assert_by_compute_only failed to simplify down to true. Instead got: …" |
| `by (compute)` or `by (compute_only)` on spec fns over `Seq` | goal | the interpreter runs `seq![…]` literals, `push`, `drop_first`, `drop_last`, `len` and indexing through every level of a recursion, so a simulation on a closed sequence is proved where a plain assert fails. It stops at an opaque fn: `pow2(5) == 32` by `compute` is "assertion failed", "simplified to `clip(nat, pow(2, 5)) == 32`" |
| `s.contains(x)` (or another `exists`) under `by (compute_only)`, `by (compute)` | goal | the interpreter cannot decide it: `compute_only` stops with "failed to simplify down to true", and `compute` makes Verus panic, with no results line. Use a recursive membership `spec fn` |
| `#[verifier::memoize]` on a spec fn | goal | `by (compute)` and `by (compute_only)` cache each call's value, so a doubly recursive fn evaluates in linear time. Without it, `fib(30)` ends the run with "assert_by_compute timed out" |

### Termination: `decreases` on a function

| Annotation | Changes the | Effect |
|---|---|---|
| `decreases e` on a recursive spec fn, proof fn or exec fn | goal list | each recursive call adds the goal that `e` at the call's arguments is smaller and `>= 0` (failure: "could not prove termination" at the call). Without the clause the fn is rejected before verification: "recursive function must have a decreases clause" |
| `decreases a, b` (lexicographic) | goal list | each recursive call must make `(a, b)` smaller in order: `a` smaller, or `a` equal and `b` smaller. `b` may grow when `a` shrinks |
| `decreases n, 1nat` and `decreases n, 0nat` on two fns that call each other (spec fns or lemmas) | goal list | they count as one recursion. Every fn of the cycle needs its own `decreases`, else "recursive function must have a decreases clause", even though none calls itself directly. Every call between them must make the measure smaller. The tuples are compared from the left, so a call to the partner at the same `n` must lower the second entry: with `decreases n` on both, that call gives "could not prove termination" |
| `decreases x` on a datatype value (`decreases self`, `decreases l`) | goal list | a recursive call on a field of `x` (a `Box`ed tail) counts as smaller. A call on `x` itself gives "could not prove termination" |
| `decreases t` with `t: &Tree`; `decreases *t` with `t: &mut Tree` | goal list | the tree is measured, not the reference. A call on a child bound by `match` (`l: &Box<Tree>`), or on `&t.kids[i]` in a `Vec<Box<Tree>>` with `i < t.kids.len()` known, counts as smaller. `*t` of a `&mut` parameter is the value at the start; without the `*`: "internal error: unsupported type for decreases" |
| `decreases e when C via l` with `#[via_fn] proof fn l(same parameters) { … }` | goal list, context | the termination goal of each recursive call is proved at the end of `l`'s body, under the branch condition of that call. At the top, `l` knows only `C`: reopen the branch with `if`. For arguments where `C` is false, the spec fn's value is unknown. `when C` and `via l` can each be used alone. `l` may not have `requires` ("use decreases_when in the spec function instead"), `ensures` or its own `decreases`, and one `l` cannot serve two spec fns ("same proof function used for two different decreases_by/recommends_by") |

### Functions as values: `spec_fn`

| Annotation | Changes the | Effect |
|---|---|---|
| `f: spec_fn(A) -> B` (a parameter of a spec or proof fn) | context | an arbitrary mathematical function, called as `f(x)`. Only "equal arguments give equal results" is known, so what is proved holds for every `f` |
| a closure passed as a `spec_fn`, `\|x: int\| e` | context | applying it gives `e` with the value put in for `x`, with no step. Pass a named spec fn `g` as `\|x: int\| g(x)`: the bare name is E0308 ("expected `FnSpec<…>`, found fn item") |
| two closures written differently | goal | not identified inside another function's argument: `assert((\|x: int\| x > 0) =~= (\|y: int\| y >= 1));` first. Without a step they are the same function only when their text agrees up to the name of the bound variable: `\|y: int\| y == x` and `\|y: int\| x == y` are different |

## Statements that add facts

### Asserts and lemma calls

| Annotation | Changes the | Effect |
|---|---|---|
| `assert(F);` | goal, then context | prove `F` here; afterwards `F` is known |
| `assert(F) by { … }` | goal | prove `F` using the block; the block's own facts stay inside it |
| a lemma call `l(x);` (`proof fn`) | context | `l`'s `requires` at `x` become a goal; its `ensures` at `x` become known |
| `if c { l(x); }` in proof code (a lemma call under a condition) | goal, then context | `l`'s `requires` is a goal only where `c` holds, and `c` helps to prove it. Afterwards `c ==>` (`l`'s `ensures`) is known. Without the `if`, the call gives "precondition not satisfied" when the `requires` needs `c`. If the lemma contradicts `c`, that branch is impossible: this is how to write a proof by contradiction |
| a lemma call per element, `assert forall\|i\| R(i) implies P(s[i]) by { l(s[i]); }` | context | `l` is used at every `i`, with its `requires` proved from `R(i)`. One call `l(s[0]);` outside gives the fact for `s[0]` only |
| a recursive call `l(s.drop_last());` inside `proof fn l` with `decreases s.len()` | goal list, then context | the induction hypothesis. The call adds the goals "`decreases` is smaller" and `l`'s `requires`; then `l`'s `ensures` for the shorter sequence is known, and nothing about it is known before the call. A parameter that is not in `decreases` may change (`l(s.drop_first(), z + s[0])`): the hypothesis holds for the value passed, so pass the one the goal needs. An extra `ensures` is one more goal, and it also strengthens the hypothesis |
| a recursive lemma call whose `ensures` is a `forall` (`forall\|f\| #[trigger] c(s, f) >= 0`) | context | the hypothesis about the smaller `t` fires only where `c(t, f)` appears. Name it: `assert forall\|f\| #[trigger] c(s, f) >= 0 by { assert(c(t, f) >= 0); }` |
| `proof fn l(x: A) -> (k: T) ensures P(k)`, `let k = l(x);` | goal, then context | a lemma can return a value. The caller knows `P(k)` and nothing else about `k`, which is enough as the witness for a goal `exists\|k\| P(k)` |
| `let ghost pre = *self;` … `proof { lemma(pre, *self); }` (a lemma about two states) | goal, then context | the lemma's `requires` about the old and the current value are goals at the call; then its `ensures` relate the two. The lemma is verified alone, so the exec fn's context stays small. For the value at the start of the fn no copy is needed: `lemma(*old(self), *self)` |
| `assert forall\|x\| R(x) implies Q(x) by { … }` | context | prove `Q(x)` for an arbitrary `x`, then `∀ x. R(x) ⟹ Q(x)` is known |
| `assert forall\|x\| R(x) ==> Q(x) by { … }` (`==>` instead of `implies`) | context | inside the block `R(x)` is not known. Verus only warns: "using ==> in `assert forall` does not currently assume the antecedent". Write `implies` |
| `assert forall\|x\| A(x) <==> B(x) by { if A(x) { … } if B(x) { … } }` | goal, then context | one block for both directions. Each `if` makes its side known, so that a lemma call or a witness for that direction can go under it |
| `assert forall\|x\| R(x) implies !P(x) by { if P(x) { l(x); } }`, or `R(x) && P(x) implies false by { l(x); }` | goal, then context | proves that no `x` satisfies `P`. Inside, `P(x)` is known, so `l`'s `requires` holds and its `ensures` must contradict a known fact. This is the usual step before `return None` when the `ensures` says "no `x` works" |
| `calc! { (R) e1; { … } e2; (S) { … } e3; }` (`use vstd::calc_macro::calc;`) | goal | one goal per step (`e1 R e2`, `e2 S e3`), each proved with the outer context plus its own block. The chain then gives `e1 R e3`. A failing step is "assertion failed" on the `calc!`. A step relation that does not fit `R` is rejected: "inconsistent relation `<` with `==`" |

### Witnesses: `choose`

| Annotation | Changes the | Effect |
|---|---|---|
| `let x = choose\|x: T\| P(x);` | context | when `exists\|x: T\| P(x)` is known, `P(x)` is known for the chosen `x`, and nothing else is. Without the `exists`, `x` is an arbitrary `T` (note: "cannot prove that there exists values that satisfy the condition of the choose expression") |
| `let (a, b) = choose\|a: A, b: B\| P(a, b);` | context | with several bound variables `choose` returns a tuple. When `exists\|a: A, b: B\| P(a, b)` is known with the same body, `P(a, b)` is known for the named pair |
| `choose\|x: T\| P(x)` as the body of a spec fn `f` | context | `P(f(…))` is known only once a witness is: `assert(P(w));` or a known `exists`. Without one, even the range of the value is unknown. `f(…) == k` also needs a fact that no other value fits, such as `forall\|a, b\| a < b ==> s[a] < s[b]` for a position in `s` |

### Equality of sequences, sets and maps

| Annotation | Changes the | Effect |
|---|---|---|
| `assert(s =~= t);` | context | compares two sequences (or sets, maps, multisets) element by element (extensionality); afterwards `s == t` is known |
| `==` between two `Seq`s (sets, maps, multisets, `ISet`s, `IMap`s) written directly in an `assert`, `ensures` or loop `invariant` | goal | proved element by element, as `=~=` would be (the tree prints it as `=~=`). Also under `&&`, `\|\|`, `==>`, inside `Some(..)`, and in a tuple. The next rows list where this does not happen |
| `==` between collections in any other place | goal | not compared element by element, so a true equality can fail: in the body of a spec fn that is the goal (an `inv` or `wf` clause), in a callee's `requires`, under `<==>`, in `r == (s == t)`, in `if c == seq![1, 2]` of a spec fn or proof, inside a function argument (`f(s.subrange(0, n)) == f(s)`), or when it was first bound to a variable (`let b = t == s; assert(b);`). The tree can show every part with ✔ and a note that the proof may be "flaky". Write `assert(s =~= t);` first. In a spec fn body, writing `=~=` in the definition also works, and where the spec fn is known it gives `==` |
| `==` between structs that hold a `Seq`, `S { a: s } == S { a: t }` | goal | the field is not compared element by element: first `assert(s =~= t);` for that field, or put `#[verifier::ext_equal]` on the struct |
| `self.g@ == e` where `g` is a `Ghost<..>` field or parameter holding a `Seq`, set or map | goal | not compared element by element, not even written directly in an `assert`, `ensures` or `invariant`, unlike `v@ == e` for a `Vec`. Write `self.g@ =~= e` there, or bind the value first (`let ghost d = self.g@;`) and use `d` |
| `s == t` or `s =~= t` between two `Seq<Seq<T>>` | goal | only one level: the inner sequences are compared as whole values, the tree stops at `datatype is opaque here`, and the assert fails even when all inner entries are known to agree. `assert(s =~~= t);` (deep extensionality) compares at every level. Or prove the rows first: `assert forall\|i\| … implies #[trigger] s[i] =~= t[i] by { }` |
| two spellings of one `Seq` inside a function argument, `f(s.take(k + 1).drop_last())` vs `f(s.take(k))` | goal | not identified: `assert(s.take(k + 1).drop_last() =~= s.take(k));` first. The same holds for `s.take(s.len() as int)` and `s`, `s.take(i) + s.skip(i)` and `s`, `s.subrange(0, k).push(s[k])` and `s.subrange(0, k + 1)`, a subrange of a subrange, `s.skip(k).drop_first()` and `s.skip(k + 1)`, `s.push(x).drop_first()` and `s.drop_first().push(x)`, `s.update(k, v).drop_last()` and `s.drop_last().update(k, v)`, `(a + b) + c` and `a + (b + c)`. The step is also needed before a lemma about `a + b` or `t.push(x)` applies. Known without a step: `a + Seq::empty()` and `a`, `s.remove(0)` and `s.drop_first()`, `s.remove(s.len() - 1)` and `s.drop_last()` |

### Products: `by (nonlinear_arith)`

| Annotation | Changes the | Effect |
|---|---|---|
| `assert(F) by (nonlinear_arith) requires A;` | goal list, then goal | each `A` is first a goal at that point ("requires not satisfied" when it is not known). Then `F` is proved, with nonlinear reasoning (`x * y`) that Verus otherwise does not do, from `A` plus the type range of each machine-typed variable in `F` (`x: u32` gives `x < 2^32`). The function's `requires` and earlier facts are not visible |
| what `by (nonlinear_arith)` sees | goal | visible: the type range of each machine integer, also of struct fields and `Seq` entries (`p.n * p.e <= 0xffff_ffff` for `u16` fields), and the body of a spec fn named in `F` (a recursive one unfolds one level), so `F` may use the names of the contract. With no `requires` at all, identities such as `(x + 1) * y == x * y + y` and inequalities such as `a * a + b * b >= 2 * a * b` are proved |
| a `let` name inside `by (nonlinear_arith)` or `by (bit_vector)` | goal | the definition of the name is not visible, only its type range. After `let q = e * s;`, `q > 0` fails until `q == e * s` is in the assert's `requires`, or the product is written out: the outer proof knows `q == e * s`, so a fact proved about `e * s` holds for `q`. For a widened copy `let x = a as u128;`, state the bound: `requires x <= 0xFFFF_FFFF_FFFF_FFFF` |
| `assert(a <= b) by (nonlinear_arith) requires n > 0, n * a <= n * b;` | goal | cancels a positive factor. With `n >= 0` it fails |
| `assert(F) by (nonlinear_arith) requires d > 0;` with `/` or `%` by the variable `d` in `F` | goal | works without a library lemma: `x == d * (x / d) + x % d`; `x / d <= y / d` from `x <= y`; `k / w < h` from `0 <= k < h * w`. If it ends in "Resource limit (rlimit) exceeded", use the `vstd::arithmetic::div_mod` lemmas |
| `assert(C ==> F) by (nonlinear_arith) requires A;` (the same for `by (bit_vector)`) | goal, then context | `F` is proved from `C` and `A`. `C` need not be known at that point, and afterwards the implication is known. With `bit_vector`, one assert per case (`y == 4 ==> x % y == x & 3`) covers a `y` with several possible values |
| `#[verifier::nonlinear]` on a fn | goal | nonlinear reasoning is on for the whole body, so a product's overflow goal can be proved from bounds on its factors. The query gets larger and can hit the resource limit. Some problems ban it (`BANNED: nonlinear`) |
| `old(x)` inside `by (bit_vector)` or `by (nonlinear_arith)` | | rejected before verification: "`old` is not supported in `bit_vector` assert" (or "`nonlinear_arith`"). Name the value first with a `let` before the write, or a `let ghost` |

### Bit operations: `by (bit_vector)`

What the bit operators mean outside this assert is under [Bit operators](#bit-operators).

| Annotation | Changes the | Effect |
|---|---|---|
| `assert(F) by (bit_vector) requires A;` | goal list, then goal | each `A` is first a goal, as for `nonlinear_arith`. Then the bit-vector solver proves `F` about fixed-width integers from `A` alone: the function's `requires` and earlier facts are not visible. A failure is "bitvector assertion not satisfied", also when `F` is false at the fixed width (`(x + 1) as u32 > x`). Afterwards `F` is known |
| names in `F` | goal | every name bound outside is an arbitrary value of its type. After `let y = x & 31;` the fact `y == x % 32` fails until `requires y == x & 31` is added; between two widths, `requires c == a as u32`. A `let` inside the formula is seen. With no `requires`, `F` must hold for all values |
| `+ - * / %` in `F` | goal | allowed next to `&`, `\|`, `>>`, `<<`. They are exact `int` operations, not wrapping: `x + 1 > x` is proved for every `u32`. This turns a mask into arithmetic: from `requires r == up & !15u32` it proves `r == up / 16 * 16`. Write a wrap as a cast, `(x + 1u32) as u32`, or as `add(x, 1u32)`. A sum is an `int`, so `(x + 1) & 1` is rejected: write `add(x, 1u32) & 1` |
| `add(a, b)`, `sub(a, b)` in spec code | goal | `a + b` and `a - b` in the machine type of `a`, wrapping. Use them where an `int` does not fit: `x & sub(x, 1)` type-checks, `x & (x - 1)` in spec code is E0308. `add(a, b) == a + b` holds only with bounds that rule out a wrap (the ordinary solver knows this too). The wrap itself is known only `by (bit_vector)` |
| shifts in `F` | goal | a shift by the width or more gives 0, with no error: `x >> 32u32 == 0` holds for `x: u32`. So a missing `k < 32` shows up as "bitvector assertion not satisfied", and a fact about `1u32 << k` usually needs `k < 32` in the `requires`. A shift by a variable `k` is proved for all `k` at once. `x << 1u16 == 2 * x` fails until `x < 0x8000` is added. `>>` on a signed type copies the sign bit. An `int` shift amount is rejected ("bit-shift with possibly negative shift"): write `x >> ((j - o) as u64)` |
| casts and literals in `F` | goal | a narrowing cast is computed exactly: `x as u8 == x % 256` is proved here, but not outside. Widening casts and a multiplication by a literal link bit code to arithmetic: `((b0 as u32) << 8 \| (b1 as u32)) == (b0 as u32) * 256 + (b1 as u32)` for `b0, b1: u8`. An untyped literal takes the type of the other operand (`(va >> 39) & 0x1ff`) |
| a spec fn call in `F` | goal | a non-recursive open spec fn over fixed-width values is unfolded, also when it returns `int`, `nat` or a struct whose field is read (`sgn(x) < 0`, `mk(p).w`), so `F` can use the names that the `ensures` uses: `assert(low8(x) <= x) by (bit_vector);`. A recursive one is evaluated when its recursion depends on a literal (`step(x, 4)`). When it depends on a variable, the run either stops with "assert_by_compute exceeded maximum recursion depth" or does not return: prove the fact for plain words in a lemma |
| `if`, `bool` and `usize` in `F` | goal | a `bool` enters as a condition: `requires x == (if b { 1u8 } else { 0u8 })`, with suffixes on the literals. A formula with a `usize` is checked at 32 and at 64 bits, so one false fact can give two errors |
| `x.wrapping_add(y)` in `F` | context | the bit-vector solver understands the call, so write `requires d == x.wrapping_add(y)`. The ordinary solver knows `d == x.wrapping_add(y)` after the exec call, but not `d == add(x, y)` |
| what `by (bit_vector)` rejects | | a struct field `r.f` or `t.0`, a `Vec`, `Seq` or array entry, a view `s@`, a constructor (`P { … } == …`, `E::A(x)`), and any `int` or `nat` variable. Verus stops before verifying. Bind the value first, outside the assert (`let x = r.f;`), compare structs field by field, or prove the fact in a `proof fn` on plain `u64` parameters |
| `assert(forall\|i: u64\| i < 64 ==> (0u64 >> i) & 1 == 0) by (bit_vector);` | goal, then context | one assert for all bit positions. Afterwards the `forall` is an ordinary one: it is used only at terms that match its trigger, so choose a trigger term that the later goal mentions |
| `proof fn l(x: u16) by (bit_vector) requires A ensures E { }` | goal | the bit-vector solver proves the whole lemma from `A` alone. A failure is "bitvector assertion not satisfied". Callers use it as an ordinary lemma: `A` is a goal at the call |

### Library lemmas: `broadcast use`

| Annotation | Changes the | Effect |
|---|---|---|
| `broadcast use group;`, `broadcast use l;` (one `broadcast proof fn`) | context | the lemmas of the group, or the one lemma `l`, become known, like `reveal`: from its line to the end of the enclosing block, and it also carries past a plain `{ }` block or a `proof { }` block in exec code. An assert above it does not see the facts, a `by { broadcast use g; }` block keeps them inside, and so does an `if` branch unless both arms have the line. Inside a fn body they do not reach the body of a later loop: repeat the line there. At module level it covers every fn in the file, including fns above the line and loop bodies. In a fn with `#[verifier::loop_isolation(false)]`, both `broadcast use` and `reveal` do reach the loop bodies |
| `broadcast proof fn l(x, y) requires P ensures #[trigger] f(x) <= #[trigger] f(y)` with `broadcast group g { l }` | context | after `broadcast use g;`, `P` implies the `ensures` for all arguments whose trigger terms appear. Several `#[trigger]` marks form one trigger, which must mention every parameter. A direct call `l(a, b);` is an ordinary lemma call. A plain `proof fn` in a group is rejected ("is not a broadcast proof fn"). A module-level `broadcast use` of a recursive `l` in its own module is rejected ("found a cyclic self-reference in a definition"): put the line in the fn that needs it |
| `requires P` on a `broadcast proof fn` | context | the fact added at a matching term is `P ==>` the `ensures`. Where `P` is not known nothing is added, and no error points at the lemma: the goal that needed the fact fails |
| module-level `broadcast use m::g;` | context | covers the fns of that module only, not those inside another `mod`, even a nested one. Repeat the line there |

## Quantifiers and triggers

A **trigger** is a term in a quantifier's body. A known `forall` is used only at values for which a
term of that shape already appears in the function.

### Using and proving quantified facts

| Annotation | Changes the | Effect |
|---|---|---|
| a `forall` fact in the context (from `requires`, an invariant, an unfolded spec fn) | context | used only at terms that match its trigger. With trigger `p(s[i])`, `assert(p(s[k]));` adds the instance at `k`, while a goal that mentions only `q(s[k])` does not fire it |
| a goal `exists\|k\| P(k)` (also `s.contains(x)`, or `!forall …`) | goal | the verifier does not search for a witness. It proves the goal only when a term matching the trigger at some `w` with `P(w)` is already in the context: `assert(P(w));` supplies it |
| a known `exists\|k\| P(k)` or `s.contains(x)` (from `requires`, an invariant, an `ensures` after a call) | context | used without `choose`: the verifier names the witness itself, and its terms (such as `s[i]`) fire other quantifiers. `choose` is needed only when your proof must mention the witness |
| the same fact after the sequence changed (from `s` to `s.push(y)` or to another `t`) | context | the unnamed witness is not looked for in the new sequence. Name it, `let k = choose\|k\| P(k);`, and mention it there, `assert(t[k] == x);`, or assert that old entries are unchanged: `assert(forall\|k: int\| 0 <= k < s.len() ==> s.push(y)[k] == s[k]);`. From `s.drop_last()` to `s` no step is needed |
| a goal `exists\|g: spec_fn(int) -> int\| P(g)` or `exists\|tr: Seq<S>\| run(tr)` | goal | Verus does not invent a function or a sequence. Assert the body at a literal: `assert(P(\|i: int\| i + 1));`, `assert(run(seq![s0, s1, s2]));` |
| `return false;` under `ensures r <==> forall\|i\| … #[trigger] g(i) …` | goal | the counterexample `w` counts only if the trigger term appears at `w`: write `assert(!g(w));` before the return |
| an exec read `v[i]`, or a field read `v[i].a` | context | puts that term into the context, so it fires a `forall` triggered on `v[k]`, and it is the witness for a goal `exists\|k\| … v[k] == 3`. For a trigger `v[k].a`, only a read of the field `a` counts. For a trigger `is3(v[k])` with a spec fn `is3`, mention `is3(v[i as int])` in an assert |
| `let z = f(t);`, to fire a trigger | context | puts the term `f(t)` into the context, as an assert would: it fires a `forall` with trigger `f(x)`, and it can supply the witness for an `exists`. It must contain the whole trigger term: with trigger `p(s[i])`, `let z = s[2];` fires nothing and `let z = p(s[2]);` does. In exec code write `let ghost z = …;`. Inside an `assert(..) by { }` block the term stays in the block. A call with no `let`, `f(t);`, fires nothing |
| triggers and known equalities | context | a term matches a trigger also when it is only known to be equal to it. So `assert(s =~= s.drop_last().push(s.last()));` lets a fact with trigger `f(t.push(e))` apply to `f(s)` |
| a `forall` triggered on `m.contains_key(k)` or `s.contains(x)` | context | an equality such as `m == b.insert(c, v)` does not create the term at `c`: write `assert(m.contains_key(c));`. With a tuple in the trigger, `m.contains_key((d, r))`, a key held in one variable `g` fires it only when both `g.0` and `g.1` already appear, so a goal about `m[g]` fails even with `g.0 == 3` known: write `assert(m.contains_key((g.0, g.1)));` |
| a pair fact `forall\|i, j\| 0 <= i < j < n ==> R(s[i], s[j])` | context | the instance at `(p, q)` is added only when both `s[p]` and `s[q]` appear. With only one in sight nothing fires: write an assert that mentions both, best the instance itself, `assert(R(s[p], s[q]));`. After `v.push(x)` the longer version is proved with no step when `R(v[k], x)` is known for every old `k` |
| a `forall` after `s.push(x)` or about `s.drop_last()` | context | a fact about all `s[i]` carries over to the old indices of `s.push(x)` and to `s.drop_last()[i]` with no step; only the new index needs its own fact. The other direction is not automatic: a `forall` triggered on `s.drop_last()[i]` does not fire at `s[j]` |
| `forall\|j\| … #[trigger] g(s, j) …` where `g` is a spec fn around `s[…]`, after `s` changes | context | the old fact is about `g(old s, j)`, which the new goal about `g(new s, j)` does not mention, so it is not carried over. State the fact on the index itself (`s[k]`), or use `assert forall\|j\| … implies … g(new, j) … by { assert(… g(old, j) …); }`. The same holds for `self.p(i)` when a field of `self` changes |
| frame assert after a write: `assert(forall\|i, y\| 0 <= i < v.len() && i != j ==> #[trigger] p(old(v)@, i, y) == p(v@, i, y));` | goal, then context | says that a predicate `p` is unchanged away from the written cell `j`. It turns facts about `p` of the old sequence into facts about the new one, which a postcondition with an `exists` over positions needs. Put the trigger on the state whose terms are already present: the old one to carry a known `exists` over, the new one to use an old `forall` for a new goal |

### Choosing the trigger

| Annotation | Changes the | Effect |
|---|---|---|
| `#[trigger] e` inside a `forall`/`exists` | context | marks `e` as the term whose occurrences instantiate the quantifier. Needed when Verus finds none, which happens when the body reads the same sequence at the bound index and at a fixed or computed index (`s[j] <= s[0]`, `s[k] == s[n - 1 - k]`), or when an `exists` body is bare arithmetic (`3 * j == 6`) |
| `#[trigger] s[i] … #[trigger] s[j]` (several marked terms) | context | the marked terms form one trigger. Together they must mention every bound variable, else "trigger does not cover variable j" |
| `#![trigger t]` at the start of a quantifier body, right after `forall\|x\|` | context | the same as `#[trigger]` on `t`, without marking `t` in place. `t` need not be written in the body: `!exists\|i\| #![trigger s[i]] … && has(s, i, x)` applies at every `s[i]`, while without the line it applies only at terms `has(…)` |
| `#![trigger a, b]`; two lines `#![trigger a] #![trigger b]`; `#![auto]` | context | one line is one trigger made of all its terms, the same as marking each with `#[trigger]`: the fact is used only where both `a` and `b` appear. Several lines are separate triggers, and any one is enough. `#![auto]` accepts the trigger Verus chose and removes the note "automatically chose triggers"; the proof does not change |
| what `#[trigger]` marks | context | the whole call, index or field access that follows it, but not a comparison. `#[trigger] f(x) == s` marks `f(x)`. `#[trigger] s[i].len()` marks the length, and `#[trigger] t[i].0` the field, so a plain `s[i]` or `t[i]` does not fire them: write `(#[trigger] s[i]).len()`. Arithmetic needs brackets: `#[trigger] (g % 4)` |
| `s.contains(#[trigger] q[i])` vs `#[trigger] s.contains(q[i])` | context | the first fires wherever `q[k]` appears. The second needs the whole term `s.contains(q[k])` in the proof, so a goal about `q[k]` alone does not use it |
| a `forall` with no mark whose body has several candidate terms: `A(i) && s[i] > 0`, `odd(k) ==> v@[k] == 0` | context | Verus may choose only one of them. If it chooses `A(i)` or `odd(k)`, a goal that mentions only `s[t]` or `v@[3]` does not get the fact. Mark the term that the goal mentions (`#[trigger] v@[k]`), write one `forall` per part, or give both triggers with `#![trigger A(i)] #![trigger s[i]]`. `--triggers` shows the choice. A mark on one part of `A(j) && B(j)` has the same limit: the whole fact is used only where the marked term appears |
| a quantifier whose trigger is a spec fn call, `#[trigger] p(s, k)` | context, goal | only the call itself counts. A known body of `p` (`s[k] == x`) neither fires a `forall` triggered on `p(s, k)` nor proves an `exists` over it: write `assert(p(s, k));`. After an exec computation of the same value, `assert(j == f(d));` adds the term `f(d)` |
| what a trigger may be | | not a constructor: `s.contains(#[trigger] E::A(k))` gives "trigger must be a function call, a field access, or arithmetic operator", so mark the whole `s.contains(E::A(k))`. Not a term with a closure: "triggers cannot contain let/forall/exists/lambda/choose", so give the set a name with a spec fn |
| a `forall` in which no trigger is found | | rejected: "Could not automatically infer triggers". It happens when the variable occurs only beside or inside a nested `exists`/`forall`, in a cast (`s.contains(u as usize)`), in a chained comparison (`0 <= s[k] <= 9`), or in an index with arithmetic (`s[k + 1]`, also beside `s[k]`). Give the inner formula a name (`spec fn has(s, y) -> bool { exists\|i\| … }`), bind the variable at the element type (`forall\|u: usize\|`), write `0 <= s[k] && s[k] <= 9`, or mark `#[trigger] s[k]` |
| `verus --triggers file.rs` | | changes nothing. For each quantifier without `#[trigger]` it prints the trigger Verus chose, including quantifiers inside vstd that the file uses (`seq.rs`), so look for the notes that point into your file |

### When a trigger does not match

| Annotation | Changes the | Effect |
|---|---|---|
| a trigger with arithmetic or a call inside: `#[trigger] s[k + 1]`, `s[(p + k) % 8]`, `s[half(k)]` | context | matched by its shape, up to known equalities of its parts, not by its value: `s[n - 1]`, `s.last()` and `s[13]` do not fire the first, `s[p]` does not fire the second, and `s[(i - 1) / 2]` does not fire the third even when that is `half(i)`'s body. Verus never chooses arithmetic by itself. Write the term in the trigger's own shape (`let k = n - 2; assert(P(s[k + 1]));`, `assert(s[(n + 0int) % 8] > 0);`), state the fact on the plain index (`lo <= j < lo + k ==> v[j] == 0`), or name the index with a spec fn `at(p, k)` and mark that call |
| a lemma `ensures` about `s.subrange(0, j + 1)`, called at `j = k - 1` | context | gives facts about `s.subrange(0, k - 1 + 1)`. A plain equation such as `f(s.subrange(0, j + 1)) == e` still serves `f(s.subrange(0, k))`, but a `forall` whose trigger contains the subrange does not fire there. State the lemma at `k` and `k - 1`, or add `assert(s.subrange(0, k - 1 + 1) == s.subrange(0, k));` after the call |
| a trigger that contains the loop variable, in an invariant: `done(k, i)`, `f(#[trigger] s.subrange(x, i as int))` | goal list | in a `for` loop a true invariant can fail ("invariant not satisfied at end of loop body", or "loop invariant not satisfied … at this loop exit"). In a `while` loop, `done(k, i)` of the last pass does not match `done(k, i + 1)` of the next. Mark a term without the loop variable, such as `v@[k]`, or bind the end too: `forall\|x: int, e: int\| e == i && … ==> f(#[trigger] s.subrange(x, e))`. For `s.subrange(x, i)`, a `while` loop with an exec counter also works |
| a matching loop: trigger `s[i]` and a body that mentions `s[i + 1]`, or a law `f(a + b) == f(a) + f(b)` triggered on `f(a), f(b)` | goal | each use creates a new term that fires the fact again. In a large proof the solver may end in "Resource limit (rlimit) exceeded" instead of naming the failed clause. Use a term that the body does not create, or the whole relation: `#[trigger] step(s[i], s[i + 1])`, `#[trigger] s[i] <= #[trigger] s[i + 1]`, or `f(a + b)` |
| a `forall` about `s.drop_last()[i]` (as a recursive lemma call gives it), used for a goal about `s[i]` | context | does not fire: `s[i]` is not its trigger term. Bridge with the trigger on the term that the goal mentions: `assert(forall\|j: int\| 0 <= j < s.len() - 1 ==> #[trigger] s[j] == s.drop_last()[j]);`. With `#[trigger]` on the `drop_last` side the bridge never fires. The other direction, from `s` to `s.drop_last()`, needs nothing |
| an exec read `let x = g[u][k];` of a `Vec<Vec<T>>`, with facts stated over `g.deep_view()` | context | does not fire them, because the read is the term `g@[u]@[k]`. `assert(g.deep_view()[u as int][k as int] == x);` is the bridge. An assert on `g[u as int][k as int]` verifies but fires nothing |

## Branches and early exits

| Annotation | Changes the | Effect |
|---|---|---|
| `if c { … } else { … }` | context | `c` is known in the then branch and `!c` in the else branch, so an overflow goal in a branch is checked under its condition (`if x >= y { x - y } else { y - x }` verifies). `if a > u64::MAX - b { … } else { a + b }` is an overflow-safe test |
| after `if c { … } else { … }` | context | facts proved in one branch stay known under its condition: `c ==> A` and `!c ==> B`. After `if v > K { v = K; }` (no `else`) the facts of both paths are merged: `v <= K`, and `v` is the smaller of its old value and `K` |
| `if c { return e; }` (early return) | context, goal list | the `ensures` is a goal at that return, and the code after the `if` knows `!c` |
| `match x { pat => …, y if g => …, _ => … }` | context | each arm knows its pattern and guard, and that every earlier arm did not match. In `Some(v) =>`, `o is Some` and `v == o->0` are known. A guard on the last arm is rejected: "Not supported: match where the last arm has a match guard" |
| `if let Some(v) = o { … }` | context | inside, `o is Some` and `v == o->0` are known, as in a match arm. If the body leaves the function, `o is None` is known afterwards. If the body falls through, nothing about the variant is known afterwards |
| `match l { Some(k) => { k.f = e; … } … }` on `l: &mut Option<Box<T>>` | context | `k` is a `&mut Box<T>` into `*l`. A write to `k.f` changes that field of `*final(l)` and nothing else. After a call `g(&mut k.rest)`, `g`'s `ensures` about the new `rest` carry over to `*final(l)` with no step |
| `A && B`, `A \|\| B` in exec code | context | `B` is evaluated, and its goals checked, knowing `A` (for `&&`) or `!A` (for `\|\|`). So `i < v.len() && v[i] == 0` verifies, and the other order fails |
| `o.is_some()`, `o.is_none()`, `matches!(x, E::V { .. })` in exec code | context | the returned bool equals the spec test `o is Some`, `o is None`, `x is V`. The spec form is rejected in exec code: "cannot test variant in exec mode" |
| `let v = e?;` on an `Option` or `Result` | goal list, then context | the line is a return point: the `ensures` must hold there with `r` being `None`/`Err` (Verus marks it `at this exit`). After the line, `e is Some` and `v == e->0` are known |
| `unreached()` | goal | adds the goal `false` (its `requires`), so it verifies only where the context rules the arm out. Otherwise it gives "precondition not satisfied", pointing at `pervasive.rs` |
| a branch whose condition contradicts the context | goal list | every goal in it is proved, even `assert(false);`. Use that assert to test whether a branch is really dead |
| `if P { … }` in a proof whose goal is `!P` | goal | proof by contradiction: `P` is known in the branch. When the branch reaches `false`, only the case `!P` is left after it. `if exists\|x\| q(x) { let w = choose\|x\| q(x); … }` works the same way and proves `forall\|x\| !q(x)` |

## Loops

### Invariants and what a loop forgets

| Annotation | Changes the | Effect |
|---|---|---|
| `invariant J` | goal list | three goals replace the loop: `J` before the first pass, `J` kept by one pass (assuming `J` and the guard), and the code after the loop from `J` and the negated guard. Facts about variables the loop changes are forgotten unless they are in `J` |
| loop isolation | context | inside a loop the function's `requires` and earlier facts are **not** known: restate what the loop needs in `J` |
| `#[verifier::loop_isolation(false)]` on a fn, or directly before one `while` or `for` | context | the loops also see the function's `requires` and the facts known before the loop about variables the loop does not modify. Nothing needs restating in the invariant. With nested loops, an inner loop sees the outer invariant and the outer range. A later loop sees what an earlier loop's invariant gave at its exit |
| after a loop (loop isolation) | context | facts from before the loop about variables it does not modify are known again (`let n = v.len();` gives `n == old(v).len()` after the loop) |
| a variable the loop modifies, including a `&mut` Vec changed only by `set` | context | inside and after the loop, only the invariant describes it, even its length. Add `v.len() == n` (or `== old(v).len()`) to the invariant. The same holds for a `&mut [T]` slice, although a slice cannot change length: add `s@.len() == old(s)@.len()` |
| a loop that writes `v` or `self` only just before `return` (`v.set(i, x); return …;`) | context | the write counts: `v` is a variable the loop modifies, although no later pass sees it, so it is unknown in the loop and after it. `invariant v@ == old(v)@` (or `*self == *old(self)`) keeps it |
| a loop that writes only one field, `self.a = e;` or `s.a.push(x)` | context | the other fields keep their values inside and after the loop, with no invariant: `self.b == old(self).b` stays known. Inside the body other facts about them, such as a bound from `requires`, are still forgotten. If the loop calls a `&mut self` method instead, all of `self` is forgotten: state `self.b@ == old(self).b@` as an invariant |
| a `&mut v` parameter that the loop does not change | context | `v@ == old(v)@` is still known inside and after the loop, with no invariant. A `requires` about `old(v)` is still not known inside (loop isolation) |
| `old(v)` in a loop invariant | goal list | `old(v)` is `v` at the start of the function, not of the loop. So `forall\|k\| 0 <= k < s ==> v[k] == old(v)[k]` carries an untouched part of `v` to the postcondition |
| a loop inside a loop, an `if let` or a `match` arm | goal list, context | the inner body knows only the inner invariant and the inner guard or range. The function's `requires`, the outer invariant, the outer range (`i < n`), the pattern (`o == Some(v)`) and a `let` made before the inner loop are unknown there: restate what it needs in the inner invariant, and in the outer one too if it comes from `requires`. After the inner loop, outer facts about variables it does not modify are known again. The inner invariant must follow from the outer one at the start, and give the outer one back at the end |
| a second loop after a first one | context | the exit fact of the first loop (`i == n`) is an "earlier fact" too: it is not known inside the second loop unless its invariant repeats it. It is known again after the second loop |
| a lemma call before a loop | context | its `ensures` are not known inside the body, even when they are about constants. Call it again in the body, or put the fact in the invariant. After the loop they are known again |
| a closure `f` used inside a loop | context | its contract is forgotten there like any other `requires`: a call `f(x)` fails with "Call to non-static function fails to satisfy `callee.requires(args)`", or its result is unknown. Restate it as invariants: `forall\|x\| f.requires((x,))` and `forall\|x, y\| f.ensures((x,), y) ==> …`. A closure with no `requires` satisfies the first one |
| invariant `f(s, i) == f(s, 0)`, where the spec fn `f` takes the same step as the loop | goal list | "what is left to compute gives the final answer". One unfolding of `f` keeps it in each pass, and one more at the exit gives `f(s, 0)`. No lemma is needed |
| `t == w * i` in an invariant, at the entry with `i == 0` | goal | that a product with a factor equal to 0 is 0 is often found, but not always. If the entry fails with "invariant not satisfied before loop", write `assert(w * 0 == 0);` before the loop |
| `forall\|i: int\| 0 <= i < i ==> …` in the invariant of `for i in …` | goal list | the bound `i` hides the loop index, so the invariant is empty: it always holds and says nothing, with no warning. Use another name in the `forall` |

### `for` loops and iterators

A trigger that contains the loop variable is covered under
[When a trigger does not match](#when-a-trigger-does-not-match).

| Annotation | Changes the | Effect |
|---|---|---|
| `for i in lo..hi` | context, goal list | in the body `lo <= i < hi` is known; after the loop the invariants hold at `i = hi`; `i` exists only inside. Needs no `decreases`. When `lo <= hi` is not known, `i == lo` is not known at entry either, and an invariant that holds only at `i = lo` fails with "invariant not satisfied before loop". An early return on the empty case fixes it |
| the bound of the counter as an invariant | context | not needed in `for i in 0..n`: `invariant c == i` gives `c == n` after the loop. A `while c < n` needs `invariant c <= n`; without it the code after the loop knows only `c >= n` |
| `for x in it: v.iter()` with `invariant J` | goal list, context | the same goals as `for i in lo..hi`, without an exec index. The position is the ghost `it.index@`, and in the body `*x == v@[it.index@ as int]` is known |
| `for x in it: v.iter()`: `it.index@` | context | already an `int`, with `0 <= it.index@ < v.len()` known in the body, and only ghost code may read it. After the loop `it` no longer exists (E0425): the invariant holds with `it.index@` at `v.len()`. A counter with `invariant c <= it.index@` still fails its overflow check at `c + 1` until `assert(it.index@ < v.len());` mentions the exec length |
| `for p in it: xs.iter().zip(ys.iter())` | goal list, context | in the body `*p.0 == xs@[it.index@]` and `*p.1 == ys@[it.index@]`, with `it.index@` below both lengths. The loop stops at the shorter one, so a postcondition over all of `xs` needs `xs.len() == ys.len()` |
| `it.next()` called by hand on an iterator (`use vstd::std_specs::iter::IteratorSpec;`) | context | with `it.obeys_prophetic_iter_laws()` known, which holds for `v.iter()`, it returns the first item of `it.remaining()` and leaves the rest (`drop_first`), or returns `None` when nothing remains. Without the laws nothing is known |
| `loop { match it.next() { … } }` with `decreases it.decrease()->Some_0` | goal list | the loop forgets the laws: it needs `it.obeys_prophetic_iter_laws()` and `it.decrease() is Some` as invariants, else "decreases not satisfied at end of loop". A measure built from `it.remaining()` is rejected: "prophetic value not allowed for 'decreases' clause" |

### Guards, exits and termination

| Annotation | Changes the | Effect |
|---|---|---|
| `decreases e` on a `while` or `loop` (required) | goal list | a loop without it is rejected before verification: "loop must have a decreases clause". At the end of every pass through the body, including the last one (the check comes before the loop condition is tested again), `e` must be smaller than at the start of the pass and still `>= 0`. Only paths that leave through `break` or `return` are exempt. So a counter that steps past the bound needs a measure such as `lim + s - x`, not `lim - x` |
| `decreases a, b` on a loop | goal list | in each pass `a` gets smaller, or `a` stays and `b` gets smaller. `b` may jump up when `a` shrinks |
| after `while A && B` | context | only `!A \|\| !B` is known. With `A` being `i < v.len()`, the invariant `i <= v.len()` turns this into `i == v.len() \|\| !B` |
| the guard of a `while` | goal list | it is evaluated at the start of every pass from the invariant alone. An index `w[i]` or an exec product in it adds its goal there, and no assert can stand before it: put the bound it needs (`v.len() <= w.len()`) in the invariant |
| a `while` guard with exec calls | context, goal list | the callee's `ensures` turn the guard into spec facts: with `while k < n && k < s.len_exec()`, the body knows `k < s.len`, and the code after the loop knows the negation. If the call also changes state (`while next(&mut a)`), invariants are checked before the guard runs, so after the loop an invariant that the last call broke is not known. With a loop `ensures`, plain invariants must hold after that call too, else "loop invariant not satisfied … at this loop exit": put those under `invariant_except_break` |
| `while j < v.len() && v[j] != a` with invariant `forall\|t: int\| 0 <= t < j ==> v[t] != a` | goal list | a search loop. After it, `j == v.len()` or `v[j] == a`. The first case is ruled out only when `v@.contains(a)` is known, so keep that in the invariant |
| `return e;` inside a loop body | goal list | on that path the loop ends. The `ensures` is a goal there, proved from the invariant, the loop's range facts and the branch condition. No invariant goal arises for that path |
| `loop { … break; … }` or `while c { … break; … }` with `invariant J` and `ensures E` | goal list, context | `J` and `E` must hold at every `break` ("loop invariant not satisfied", `failed this invariant` … `at this loop exit`); in a `while`, `E` is also a goal where `c` is false. After the loop, `J` and `E` are known. A `while` with a `break` and no `ensures` gives only `J`: `!c` is not known |
| `break` in a `while` with a plain `invariant J` | context | after the loop only `J` is known, not the negated guard and not the test that led to the `break`. Use `invariant_except_break` with a loop `ensures E`, where `E` holds at the `break` and when the guard fails |
| `invariant_except_break P` | goal list | `P` must hold on entry and after each pass that goes round again, but not at a `break`, and it is not known after the loop |
| `continue` | goal list | in a `while` or `loop`, the invariants are goals there ("loop invariant not satisfied … at this continue"). In a `for` loop it is rejected: "for-loops do not yet support continue" |

## Machine integers and casts

### Overflow and other arithmetic goals

| Annotation | Changes the | Effect |
|---|---|---|
| exec `x - y` on an unsigned type; unary `-x` on a signed type | goal list | `x - y` adds the underflow goal `0 <= x - y`. `-x` adds an overflow goal that fails only at the type's minimum (tree: `0 - x < 2147483648` for `i32`) |
| exec `x * y` of two variables | goal list | the overflow goal is not proved from bounds on `x` and `y`, because the solver does not multiply bounds: `w * h` with `w, h <= 10^6` fails until a `by (nonlinear_arith)` assert bounds the product by a number (`x * y < n * m` does not help). For signed factors, bound both ends of both factors, because two negative factors give a large product. A known fact about the product itself (`q * n <= x`) is enough for `x - q * n`. A variable times a literal is fine |
| exec `(a as u128) * (b as u128)` with `a, b: u64`; `a as i128 * b as i128` | goal list | the overflow goal fails, although the product always fits. Put `assert((a as int) * (b as int) <= u64::MAX * u64::MAX) by (nonlinear_arith);` before it; the type ranges are enough. `(a * b) as i128` keeps the narrow goal |
| several operations in one exec expression: `x - y + z`, `(x as u64) * (y as u64) + (z as u64)` | goal list | one overflow goal per operation. `x - y + z` on an unsigned type can fail where `x - (y - z)` verifies. In the second, a bound `x * y <= u64::MAX` covers only the `*`. The tight bound `x * y <= u32::MAX * u32::MAX` (for `u32` operands), by `nonlinear_arith`, leaves room for the `+` |
| exec `a + b` on `usize` | goal list | checked for a 32-bit and a 64-bit `usize`: the tree shows `a + b < 4294967296` and `a + b < 18446744073709551616`. Even `v.len() + w.len()` fails. A test written with a subtraction, `p <= s.len() && s.len() - p >= w`, has no overflow goal left to fail. `v.len() <= usize::MAX` is always known, so `c < v.len()` gives `c != usize::MAX`, but it gives no `u32` bound: under `from + n <= q.len()` the `u32` sum `from + n` can still overflow |
| exec `x << k`, `x >> k` | goal list | adds the goal `k < width` ("possible bit shift underflow/overflow", tree `k < 32`). A masked amount `k & 31` needs `assert(k & 31u32 < 32u32) by (bit_vector);`. The shifted value has no overflow goal, and high bits are dropped: widen first, `(b as u16) << 8`. Inside `by (bit_vector)` there is no such goal, and a shift by the width or more gives 0 |
| exec `x / m`, `x % m` on unsigned integers | goal list | adds the goal `m != 0` ("possible division by zero"), with no overflow goal. Afterwards `x % m < m` is known |
| exec `/`, `%` on signed integers | goal list | exec `x / d` rounds toward zero, and exec `x % d` has the sign of `x`. The same text in spec code is floor division, with `0 <= x % d < d`: exec `-17 / 10` is `-1`, spec `-17 / 10` is `-2`. An `ensures r == x / d` about an exec `x / d` holds only where the two agree. The goal that exec signed `/` and `%` add is `d != 0 && !(x == MIN && d == -1)`, reported as "precondition not satisfied" with the tree `x.div_req(d)` (not "possible division by zero") |
| exec `x / d`, `x % d` with a variable `d > 0` | context | on unsigned integers they equal the spec `/` and `%` with no step. On signed integers, `/` does for `x >= 0`. `%` does for `x > 0`, and at `x == 0` only after a case split (`if x == 0 { … } else { … }`). For `x < 0` they are known as `-((-x) / d)` and `-((-x) % d)` |

### Casts

| Annotation | Changes the | Effect |
|---|---|---|
| widening cast: `x as u64` (from `u8`/`u16`/`u32`), `i8 as i32`, `u8 as i16`, `u64` or `i64` to `i128`, `u32 as usize`, `usize as u64` | context | exact, for negative values too: `x as u64 == x`, so the old bound (`< 256`) is still known, and `(x as i128) + (a as i128)` has no overflow failure for `i64` operands. The cast applies to the result only: `(a + a) as u64` keeps the `u32` overflow goal, so widen the operands, as in `(a as u64) + (a as u64)` |
| narrowing cast `x as u8` (from a wider type) | context | the result is in `u8`'s range, and equals `x` when `x` is known to fit. Otherwise its value is unknown (not known to be `x % 256`; `by (bit_vector)` proves that). Casts of equal values are equal, even when the value may not fit, so code that casts the value the spec computes matches `ensures r == (…) as u8`. There is no overflow error: the failure shows up later, with "note: recommendation not met: value may be out of range of the target type". `#[verifier::truncate]` only silences that note |
| a cast between signed and unsigned: `x as i32` from `u32`, `k as usize` from `i32` | context | equals the operand when it is known to fit (`x < 2^31`, `k >= 0`). Otherwise the value is unknown, not known to be `x - 2^32`, with the note "value may be out of range of the target type". This holds for a literal too: `(-1i32) as u32 == 0xFFFF_FFFF` is not known. The bit-vector solver knows it: `assert(x >= 0x8000_0000 ==> (x as i32) == x - 0x1_0000_0000) by (bit_vector);`. From an `i64` to `usize`, `x >= 0` is not enough, because `usize` may have 32 bits |
| `k as usize` with `k: u64` | context | a narrowing cast, because Verus checks both a 32-bit and a 64-bit `usize`: equal to `k` only when `k < 2^32`, or `k` is below an exec length such as `v.len()`. A bound on the ghost length `v@.len()` is not enough until `v.len()` is mentioned (`let n = v.len();`). Take a remainder before the cast: `(x % (v.len() as u64)) as usize` is exact, `x as usize % v.len()` is not known to equal it |
| `e as nat` on an `int`; `n - 1` with `n: nat` | context | `e as nat` equals `e` only where `e >= 0` is known. For a negative `e` the value is unspecified, so `(0 - 1) as nat == 0` is not provable. `nat - nat` is an `int`, so passing `n - 1` to a `nat` parameter needs `(n - 1) as nat` (otherwise E0308 "mismatched types") |
| `n + m`, `n * m`, `n + 1` with `n, m: nat` | | stay a `nat`, so no cast is needed. `n + a` with `a: u64` or `int` is an `int`: write `(n + a) as nat` where a `nat` is expected (E0308 otherwise) |

### Library operations on integers

| Annotation | Changes the | Effect |
|---|---|---|
| `x.wrapping_add(y)`, `x.wrapping_mul(y)` | context | no overflow goal. The result is `(x + y) % 2^bits` (or `(x * y) % 2^bits`). `x.wrapping_add(d) >= x` is not known. After `s = x.wrapping_add(y)`, `x + y == s + c * 2^bits` is known with no step for the carry `c = if s < x { 1 } else { 0 }` |
| `x.wrapping_sub(y)` on unsigned types | context | no underflow goal. The result is `(x - y) % 2^bits`: `x - y` when `x >= y`, else `x - y + 2^bits`. So `0u64.wrapping_sub(1)` is `u64::MAX`. `x.wrapping_add(d).wrapping_sub(d) == x` is known |
| `x.checked_add(y)`, `x.checked_sub(y)` | context | no overflow goal. The result is `Some` of the exact value when it lies in the type's range `MIN..=MAX`, and `None` otherwise |
| `x.saturating_add(y)` (also `_sub`, `_mul`) on unsigned types | context | no overflow goal. The result is exact when it fits, and the type's `MAX` otherwise (`0` for `saturating_sub`) |
| `x.checked_div(y)`, `x.checked_div_euclid(y)` on signed integers | context | no goal for the division. `None` when `y == 0` or the quotient overflows (`MIN / -1`). `checked_div` rounds toward zero (`-7 / 2` gives `Some(-3)`), and `checked_div_euclid` agrees with spec `/` (`Some(-4)`) |
| `x.max(y)`, `x.min(y)` on machine integers | context | the larger or smaller of the two, with no goal. `x.max(lo).min(hi)` is `<= hi`, but `>= lo` only when `lo <= hi` is known. `std::cmp::max(x, y)` is rejected ("`core::cmp::max` is not supported") |
| `x.trailing_zeros()` on `u8` to `u64` | context | the result `t` is at most the width, and equals the width exactly when `x == 0`. For `x != 0`, `(x >> t) & 1 == 1` is known, and `(x >> j) & 1 == 0` for every `j < t`. A spec fn such as `bit(x, j)` is not matched with these facts until a line names `bit(x, t)` |

### Products in spec and proof code

| Annotation | Changes the | Effect |
|---|---|---|
| `x * y` in spec or proof code (no `nonlinear_arith`) | context | the solver knows `p * q == q * p` when that is the whole assert (the swap is not reliable inside a larger goal: see the `q * d` row) and linear facts about a product as a whole (`x * y > 5` and `m >= 0` give `x * y + m > 5`). It does not know associativity (`p * q * r == p * (q * r)`) or product inequalities (`x > 0` does not give `x * x > 0`) |
| `(a + b) * d`, `s * (x - y)`, `(a + 1) * b`, `p * (q - 1)`, `(-c) * w` | context | not multiplied out with variable factors: none of `(a + b) * d == a * d + b * d`, `k * (i + 1) == k * i + k`, `(-c) * w == -(c * w)` is known, and neither is moving a literal (`2 * (p * h) == (2 * p) * h`). Each is proved `by (nonlinear_arith)` with no `requires`, or by `lemma_mul_is_distributive_add` / `_sub`. With a literal factor, `5 * (x - y)` is multiplied out |
| sign and size of a product | context | known: `x * y >= 0` for non-negative factors, and `x * y == 0` when `y == 0` is a known equation. Not known: `x * y > 0` from `x > 0 && y > 0`, and `x * y >= y` |
| `q * d` where the known fact is about `d * q` | context | `assert(p * q == q * p);` alone verifies, but the swap is not reliable inside a larger goal, or when a factor is a quotient, an `if` or a call. After `lemma_fundamental_div_mod(x, d)`, which speaks of `d * (x / d)`, even `assert((x / d) * d == d * (x / d));` fails, and so does `x == (x / d) * d + x % d`. From `x < a * n` and `x < b * n` the solver knows `x < min(a, b) * n`, but not `x < n * min(a, b)`. Keep the lemma's order, or swap with `assert(q * d == d * q) by (nonlinear_arith);` or `lemma_mul_is_commutative(q, d)` |

### Division and remainder

| Annotation | Changes the | Effect |
|---|---|---|
| `/` and `%` by a literal vs by a variable | context | by a literal `k`, `x == k * (x / k) + x % k` and `0 <= x % k < k` are known. By a variable `d > 0` only bounds are known: `0 <= x % d < d`, and for `x >= 0` also `0 <= x / d <= x`. The equation `x == d * (x / d) + x % d`, `d * (x / d) <= x`, `x % d <= x` and `x < d ==> x % d == x` need a `vstd::arithmetic::div_mod` lemma such as `lemma_fundamental_div_mod(x, d)` or `lemma_small_mod` |
| `%` by a literal `k`, combined | context | known with no lemma: `(x % k + y) % k == (x + y) % k`; `(x - k * t) % k == x % k`; `(x % 256) % 4 == x % 4` (4 divides 256); and `a % k == b % k` gives `a == b` when both lie in one window of `k` consecutive values (from `0 <= j, d < 4096` and `(t + j) % 4096 == (t + d) % 4096`, `j == d`). A `const SIZE` counts as a literal. Not known: `(x * (y % k)) % k == (x * y) % k` (use `lemma_mul_mod_noop_right`), and none of these for a variable `k` |
| `q * k + r == x` with `0 <= r < k` | context | for a literal `k`, `q == x / k` and `r == x % k` follow with no step; without the range of `r` they do not. For a variable `k`, `assert((q * k + r) / k == q) by (nonlinear_arith) requires 0 <= r < k;`, or `lemma_fundamental_div_mod_converse` |
| spec `/` and `%` with a negative divisor; `x / 0` | context | the remainder is always in `[0, \|d\|)`: `-7 / 2 == -4`, but `-7 / -2 == 4` and `7 / -2 == -3`. So `/` is floor division only for a positive divisor. About `x / 0` nothing is known, not even `== 0` |

### Bit operators

| Annotation | Changes the | Effect |
|---|---|---|
| `>>`, `<<`, `&`, `\|`, `^`, `!` on machine integers, in exec and spec code, also on literals and constants | | no arithmetic meaning outside `by (bit_vector)`: `x >> 1 == x / 2`, `x & 1 == x % 2`, `x << 2 == x * 4`, `x >> 12 <= x`, `!0u32 == u32::MAX`, `5u32 & 4u32 == 4u32` and `A \| B == 3` for two known constants are all unknown. State the fact with a bit_vector assert (or `by (compute)` for literals). On a signed integer, `>>` rounds down like spec `/`, while exec `x / 8` rounds toward zero |
| algebra of `\|`, `&`, `^`, `!` | | not known either outside `by (bit_vector)`: `a \| b == b \| a`, `x \| 0 == x`, `x ^ x == 0`, `(x ^ y) ^ y == x`, or a bound on `a ^ b`. For `!`, `assert(h + !h == 0xFFFFu16) by (bit_vector);` gives its value. `^` on two `bool`s is known: it is `a != b` |
| the same bit expression in exec code and in a spec fn (`x & 4 != 0` in both) | context | equal with no step, because both are the same term. This also holds when only the width differs (`(x >> i) & 1` and `((x as u64) >> (i as u64)) & 1`). Another form of the same test (`x & 4 == 4`) needs a bit_vector assert |
| `x >> k - y` | | parsed as `x >> (k - y)`: write `(x >> k) - y` for the other reading |

## Integer lemmas from vstd

Each is a `proof fn`: its conditions are goals at the call, then the fact is known. The lemmas are about
`int` (`x as int`), except where noted. Import with `use vstd::arithmetic::div_mod::*;`, `…::mul::*`,
`…::power2::*`, `use vstd::bits::*;`. For a literal divisor most of the `/` and `%` facts are known
without a call. For a variable divisor `m > 0`, only `m % m == 0`, `0 % m == 0` and the bounds are.

| Lemma | Needs | Gives |
|---|---|---|
| `lemma_fundamental_div_mod(x, d)` | `d != 0` | `x == d * (x / d) + x % d` |
| `lemma_small_mod(x, m)` (`nat`) | `x < m`, `0 < m` | `x % m == x` |
| `lemma_fundamental_div_mod_converse(x, d, q, r)` | `d != 0`, `0 <= r < d`, `x == q * d + r` (in this order) | `q == x / d` and `r == x % d`: the way to prove that a quotient or remainder is a given value. Without it, `t == h * w + c` with `0 <= c < w` does not give `t / w == h`. `x` and `q` may be negative |
| `lemma_mod_multiples_basic(k, m)`; `lemma_div_multiples_vanish(k, m)` | `0 < m` | `(k * m) % m == 0`; `(m * k) / m == k` (divisor first in the product) |
| `lemma_mod_multiples_vanish(k, b, m)` | `0 < m` | `(m * k + b) % m == b % m`. The product has the divisor first: for `k * m`, also `assert(k * m == m * k) by (nonlinear_arith);` |
| `lemma_mod_add_multiples_vanish(b, m)`, `lemma_mod_sub_multiples_vanish(b, m)` | `0 < m` | `(m + b) % m == b % m`, `(-m + b) % m == b % m` |
| `lemma_add_mod_noop(x, y, m)`, `lemma_mul_mod_noop(x, y, m)`, `lemma_mul_mod_noop_left(x, y, m)`, `…_right(x, y, m)` | `0 < m` | an inner `% m` may be dropped: `((x % m) + (y % m)) % m == (x + y) % m`, `(x % m) * (y % m) % m == (x * y) % m`, `(x % m) * y % m == x * y % m`, `x * (y % m) % m == x * y % m`. For products this is needed even with a literal `m` |
| `lemma_div_is_ordered(x, y, d)`; `lemma_multiply_divide_lt(x, d, c)` | `x <= y`, `0 < d`; `0 < d`, `x < d * c` | `x / d <= y / d`; `x / d < c` |
| `lemma_mul_is_associative(x, y, z)`, `lemma_mul_is_distributive_add(x, y, z)`, `…_sub(x, y, z)` | | `x * (y * z) == (x * y) * z`, `x * (y + z) == x * y + x * z`, `x * (y - z) == x * y - x * z`. None is known by itself for a variable factor |
| `lemma_mul_is_commutative(x, y)` | | `x * y == y * x`. Usually known without it, but not always when the product contains a quotient: after `lemma_fundamental_div_mod(a, d);`, `d * (a / d) == (a / d) * d` fails without this call |
| `lemma_mul_inequality(x, y, z)`; `lemma_mul_strict_inequality_converse(x, y, z)` | `x <= y`, `0 <= z`; `x * z < y * z`, `0 <= z` | `x * z <= y * z`; `x < y` |
| `pow2(e)` (`vstd::arithmetic::power2`, returns `nat`); `lemma2_to64()`, `lemma2_to64_rest()` | | by default no value is known, not even `pow2(0) == 1` or `pow2(e) > 0`. The first lemma gives `pow2(0)` to `pow2(32)` and `pow2(64)` as numbers, the second `pow2(33)` to `pow2(64)`. With a bound such as `t < 32`, the first also gives `pow2(t + 1) == 2 * pow2(t)` |
| `lemma_pow2_pos(e)`, `lemma_pow2_unfold(e)`, `lemma_pow2_adds(a, b)`, `lemma_pow2_strictly_increases(a, b)` (`nat`) | `unfold`: `e > 0`; the last: `a < b` | `pow2(e) > 0`, `pow2(e) == 2 * pow2(e - 1)`, `pow2(a + b) == pow2(a) * pow2(b)`, `pow2(a) < pow2(b)`. Every `/`, `%` lemma with divisor `pow2(e)` needs the first |
| `lemma_u64_shr_is_div(x, k)`, `lemma_u64_shl_is_mul(x, k)`, `lemma_u64_low_bits_mask_is_mod(x, n)` (also for other widths) | `k < 64`; for `shl` also `x * pow2(k) <= u64::MAX`; `n < 64` | `x >> k == x / pow2(k)`, `x << k == x * pow2(k)`, `x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64)`, where `low_bits_mask(n)` is `pow2(n) - 1`. For a variable shift: `by (bit_vector)` cannot mention `pow2`. `pow2(n) as u64` is exact only when `pow2(n)` is known to fit: call `lemma_u64_pow2_no_overflow(n)` first. `k` has the type of `x`, so write a computed shift as `(a + b) as u64` |

## Ghost and proof code

| Annotation | Changes the | Effect |
|---|---|---|
| `proof { … }` inside an exec fn | context | ghost code: it may call proof fns and use `int`/`nat`, and the facts it adds (a lemma's `ensures`) stay known for the rest of the function. A proof fn called outside the block is rejected: "cannot call function `…` with mode proof" |
| `let ghost s = e;` | context | names the value of `e` at this point, for proof code only. Asserts after a later mutation can still refer to it (`v@ == s.update(0, 5)`) |
| `let ghost mut t = e;` with `proof { t = e2; }` | context | a proof-only variable that invariants and asserts may mention (`t == 2 * i`). Only a `proof` block can assign it; an exec assignment gives "cannot access spec-mode place in executable context" |
| `Ghost(n): Ghost<T>` parameter; argument `f(x, Ghost(e))` | goal, then context | `n` is a spec value usable in `requires`, `ensures` and asserts. At a call, `f`'s `requires` with `n := e` is a goal, and its `ensures` with `n := e` are known afterwards. Reading `n` in exec code gives "cannot access spec-mode place in executable context" |
| a spec closure as a ghost argument: `f(Ghost(\|z: int\| z > 3), x)` for `Ghost(p): Ghost<spec_fn(int) -> bool>` | goal, then context | at the call, `p(x)` in `f`'s contract is `x > 3`, with no step. Inside `f`, `p` is only a name: all that is known about it comes from the `requires` |
| `-> (r: Ghost<int>)` with the body `Ghost(e)` | goal list, then context | an exec fn can return a spec value. In `ensures` it is `r@`. It has no overflow goal and exec code cannot read it |
| `Ghost<T>` struct field: `s.g = Ghost(e);`, `s.g@` | context | spec-only state carried in an exec struct. After the assignment, `s.g@ == e` is known |
| `proof { self.g@ = e; }` on a `Ghost<T>` field; `let ghost g = self.g@;` | context | the first is the same as `self.g = Ghost(e);`: afterwards `self.g@ == e`, and the other fields are unchanged. Until then the ghost field keeps its old value, whatever exec code did, so a predicate that links the two is not known in between. Outside `proof { }` the assignment is rejected, and a plain `let g = self.g@;` gives "cannot perform operation with mode spec" |
| `Ghost(seq![x])` in exec code, as in a struct literal; a spec literal such as `set![3nat]` in an exec statement | | rejected before verification: "unexpected ghost block attribute None"; "cannot use `…spec_literal_nat` in executable context". Bind it first: `let ghost h = seq![x];`, then `Ghost(h)`, or write `Ghost(Seq::empty().push(x))` |
| `assert` about `v` while a `&mut` borrow of it (`let r = &mut v[0];`) is still in use | | rejected before verification: E0502, "cannot borrow `(Verus spec v)` as immutable". Put the assert after the last use of `r` |

## Tracked values and permissions

A **tracked** value exists only in proofs and cannot be copied, so holding it is itself a fact: nobody
else has it. A **permission** is a tracked value that allows access to one memory cell.

### Binding, lending and moving

| Annotation | Changes the | Effect |
|---|---|---|
| `tracked` parameter, `let tracked x = e;` | context | a proof-only value that cannot be copied: using it twice is E0382, "use of moved value". A plain `let` binds a spec value, which cannot go where a tracked one is expected ("expression has mode spec, expected mode proof") |
| a tracked value that is not used again | | no error: a tracked value may be dropped, but not copied. A lost permission is noticed only by an `ensures` or a `wf()` that says where it is. After a move, spec code may still name the value (`let ghost l = f.id();`); only a second proof use is E0382 |
| `let tracked x = l(..);` in an exec fn, with `l` a `proof fn` | goal, then context | legal without `proof { }`, and binds the tracked result. A plain `let` gives "cannot call function `…` with mode proof" |
| `let tracked mut x = x;` for a parameter `Tracked(x): Tracked<T>` | context | makes the value changeable, so `&mut x` can be passed on. Without it: E0596, "cannot borrow `x` as mutable". `Tracked(mut x)` in the parameter list is rejected ("ill-formed unwrap_parameter header") |
| `let tracked t: T;` before a block, `t = e;` inside its `proof { }` | context | carries a tracked value out of the block, with what is known about it. If it is never assigned: E0381 |
| `f(Tracked(&p))`, `f(Tracked(&mut p))` (lending for one call) | goal, then context | `p` can be used again after the call. After `&`, `p` is unchanged. After `&mut`, only `f`'s `ensures` about `final(..)` are known, so `f` must also state that the `id()` is unchanged |
| a parameter `Tracked(t): Tracked<&mut T>` | context | `old(t)`, `final(t)` and a bare `t` work as for any `&mut` parameter. `t` is already a reference, so pass it on as `Tracked(t)`: `Tracked(&mut t)` is E0596 |
| `proof fn l(tracked p: &mut T)` | context | as for an exec `&mut`: afterwards only the `ensures` about `final(p)` is known. If `l` changes nothing, state `*final(p) == *old(p)`, also for its own recursive calls |
| `s.f.borrow()`, `s.f.borrow_mut()` on a field `f: Tracked<T>`, in proof code | context | lend the tracked value in place, as `&T` or `&mut T`, to a proof fn or an exec call (`q.write(Tracked(s.f.borrow_mut()), 8)`). After a change, `s.f@` is the new value, as the callee's `ensures` say; the other fields stay known |
| `s.f@` on a `Tracked<T>` field | | a spec copy, for contracts and asserts only. `s.f@.op(..)` with a `&mut self` proof fn gives "cannot take mutable borrow of ghost-mode place", and `&s.f@` as a tracked argument gives "expression has mode spec, expected mode proof": use `.borrow_mut()`, `.borrow()` |
| `let Tracked(x) = s.f;` (the pattern moves the value out) | context | works in `let` and in parameters. With `s` behind a `&` or `&mut` it is E0507, "cannot move out of", and rustc's hint `&s.f` is E0507 again: borrow, or exchange with `tracked_swap`. For an owned struct, `let S { f: Tracked(x), .. } = s;` takes it out. In a `match` arm the pattern `Some(Tracked(c))` is rejected (E0532): bind `Some(t)`, then `let Tracked(c) = t;` or `t.borrow()` |
| `s.f = Tracked(p);` | context | afterwards `s.f@ == p`, and `p` is moved. The old content of the field is dropped with no error |
| `tracked_swap(a, b)` (`use vstd::modes::tracked_swap;`) | context | `*a` and `*b` change places. It takes a tracked value out from behind a `&mut` when something else is left there; `let tracked p = *a;` is E0507, "cannot move out of `*a`". It is a proof fn, so call it inside `proof { }` |
| `proof fn l(tracked &self, …)` | | the body may lend the `Tracked` fields to other proof fns (`self.f.borrow()`). With a plain `&self` that is "expression has mode spec, expected mode proof". Exec code calls it as `proof { self.l(…); }` |
| `tracked struct Tok { ghost n: int }` with a private field in a `mod` | goal list | outside the module a literal is rejected: "disallowed: constructor for an opaque datatype". So a token can come only from the module's own proof fns |

### Tracked collections and options

| Annotation | Changes the | Effect |
|---|---|---|
| `m.tracked_insert(k, x)`, `m.tracked_remove(k)` on a tracked `Map` | goal, then context | move one entry in or out; the map changes as with the spec functions `insert`, `remove`. `tracked_remove` adds the goal `m.contains_key(k)` and returns the old `m[k]`. `tracked_insert` has no goal, and drops an old value at `k` with no error. `Map::tracked_empty()` makes an empty map. A local needs `let tracked mut` (E0596 otherwise) |
| `m.tracked_borrow(k)`, `m.tracked_borrow_mut(k)` on a tracked `Map` | goal, then context | lend the entry, with the goal `m.contains_key(k)`. After a change through `tracked_borrow_mut(k)`, only entry `k` differs. Two such borrows at once are E0499, even for different keys |
| `s.tracked_push(x)`, `s.tracked_pop()`, `s.tracked_pop_front()`, `s.tracked_borrow(i)` on a tracked `Seq` | goal, then context | the pops add the goal `s.len() > 0`, and `tracked_borrow` the goal `0 <= i < s.len()`. Afterwards the sequence is `old.push(x)`, `old.drop_last()` or `old.drop_first()`, and a pop returns the old last or first value. `let tracked y = s[i];` is rejected: an index is only a spec copy |
| `o.tracked_unwrap()`, `o.tracked_borrow()`, `o.tracked_take()` on a tracked `Option` | goal, then context | each adds the goal `o is Some` ("precondition not satisfied", tree `is_Some()`). `tracked_borrow` lends the content. `tracked_take` works through `&mut` and leaves `None`. `tracked_unwrap` takes `o` by value, so on `s.f.borrow_mut()` it is E0507: use `tracked_take` |

### Memory cells: `PPtr` and `PCell`

A failed goal here is reported as "precondition not satisfied", pointing into vstd.

| Annotation | Changes the | Effect |
|---|---|---|
| `let (p, Tracked(perm)) = PPtr::new(v);` (`vstd::simple_pptr`) | context | a new cell and its permission `perm: PointsTo<T>`: `perm.pptr() == p`, `perm.is_init()`, `perm.value() == v`. `PPtr::empty()` gives a cell with `perm.is_uninit()` |
| `p.read(Tracked(&perm))`, `p.borrow(..)`, `p.take(Tracked(&mut perm))`, `p.into_inner(Tracked(perm))` | goal, then context | goals: `perm.pptr() == p` and `perm.is_init()`. The result is `perm.value()`. `take` leaves the cell empty; `into_inner` also frees it and uses up `perm`. `read` needs `T: Copy` (E0277 otherwise) |
| `p.put(Tracked(&mut perm), v)`, `p.write(..)`, `p.free(Tracked(perm))` | goal, then context | all need `perm.pptr() == p`. `put` and `free` also need an empty cell; `write` does not, but needs `T: Copy`. After `put` or `write`, `perm.is_init()` and `perm.value() == v`. A cell that is never freed is not an error |
| `a.is_exclusive(&b)` on two `PCell` permissions; `a.is_distinct(&b)` on two `PPtr` permissions | context; goal, then context | `a.id() != b.id()`; `a.addr() != b.addr()`: two permissions held together are for different cells. `a` must be a tracked `&mut` (E0596 otherwise), and it is unchanged. `is_distinct` also has the goal that the type `T` of the content does not have size 0: known for `u32`, not for a generic `T` until `requires core::mem::size_of::<T>() != 0` is added |
| `PCell` of `vstd::cell::pcell`: `c.read(Tracked(&p))`, `c.write(Tracked(&mut p), v)` | goal, then context | the goal is that the permission `p` belongs to the cell: `p.id() == c.id()`. A read returns `*p.value()`. After a write, `*p.value() == v` and the id is unchanged |
| `PCell` of `vstd::cell::pcell_maybe_uninit`: `PCell::empty()`, `c.put(Tracked(&mut p), v)`, `c.take(Tracked(&mut p))`, `c.read(Tracked(&p))` | goal, then context | a cell that can be empty. Each access needs `p.id() == c.id()`. `put` also needs an empty cell (tree `mem_contents() == Uninit`), `take` and `read` a full one (`mem_contents() is Init`). After `put`, `p.value() == v`. `take` returns the value and leaves the cell empty. Exec code cannot ask whether the cell is full, because a permission is ghost: keep an exec flag, with an invariant such as `empty == p.is_uninit()` |

## Ghost resources

The types in `vstd::resource` (`ghost_var`, `map`, `set`, `frac`, `algebra`, `pcm`) split one ghost
value into tracked pieces that belong together when they have the same `id()` (or `loc()`). An
operation on two pieces has the goal that their ids are equal. Two separate `new` calls give ids about
which nothing is known, not even that they differ. Each call is proof code: in an exec fn it goes
inside `proof { }`.

| Annotation | Changes the | Effect |
|---|---|---|
| `let tracked (a, g) = GhostVarAuth::<T>::new(v);`, `a.agree(&g)`, `a.update(&mut g, w)` | goal, then context | two halves of one value: `a@ == v`, `g@ == v`, equal ids. Equal ids alone do not say that the values are equal: `agree` gives `a@ == g@` and changes nothing. `update` needs both halves, sets both to `w`, keeps the ids, and also gives that the old values were equal, so no `agree` is needed first |
| `GhostMapAuth::<K, V>::new(m)`, `a.insert(k, v)` | goal, then context | a ghost map: the authority `a` holds the map `a@`, and a `GhostPointsTo` `p` owns one key. `insert` has the goal `!a@.contains_key(k)`. Afterwards `a@` is the old `a@.insert(k, v)`, and the result is a `p` with `p@ == (k, v)` and the same id |
| `p.agree(&a)`, `p.update(&mut a, w)`, `a.delete_points_to(p)` for a `GhostPointsTo` `p` (`agree` also for a `GhostSubmap`) | goal, then context | goal: equal ids. Before the call nothing links the two. `agree` gives `a@.contains_key(p.key())` and `a@[p.key()] == p.value()`. `update` changes only that key, on both sides. `delete_points_to` uses `p` up and removes its key from `a@`; it does not say that the key was there, so call `agree` first if that matters |
| `p.persist()` on a `GhostPointsTo` | context | turns it into a value that can be copied with `duplicate()` but never updated |
| `s.split_points_to(k)`, `s.combine_points_to(p)`, `s.combine(t)` on a `GhostSubmap` | goal, then context | a submap `s` owns several keys. `split_points_to` needs `s@.contains_key(k)`; it returns the points-to of `k` and leaves `old(s)@.remove(k)`. The two `combine`s need equal ids and use up the argument. They add its entries, and also give that its keys were not in `old(s)@` |
| `GhostSetAuth::<T>::new(s)`, `a.insert(v)`, `a.delete_singleton(t)` | goal, then context | unique tokens: `insert` has the goal `!a@.contains(v)` and returns a `GhostSingleton` `t` with `t@ == v`. For two tokens of one set, `t.disjoint(&u)` gives `t@ != u@` |
| `FracGhost`: `g.split_to(q)`, `g.combine(h)`, `g.agree(&h)`, `g.bounded()`, `g.update(w)` | goal, then context | shares of one value. A split keeps the value and divides `frac()` (a `real`). `update` has the goal `g.frac() == 1`: you need every share. `frac() <= 1` is known only after `bounded()` |
| `impl ResourceAlgebra for T`, `impl PCM for T` | goal list | your own resource. The laws `associative`, `commutative`, `valid_op`, `op_unit` and `unit_valid` are goals about your `valid`, `op` and `unit`. A failure is "postcondition not satisfied" pointing into `resource/algebra.rs` or `pcm.rs`. With `op` a `match (a, b)` whose first two arms return the other piece when one is the unit, empty bodies often suffice |
| `Resource::alloc(v)`, `r.validate()`, `a.validate_2(&b)` | goal, then context | `alloc` has the goal `v.valid()` and gives a piece with value `v`. `r.value().valid()` is not known until `r.validate()`. `validate_2` needs equal `loc()`s and gives `op(a.value(), b.value()).valid()`: that is how two pieces that cannot coexist lead to a contradiction. No piece is used up. `a` must be a tracked `&mut`: on a piece held by `&` it is E0596 |
| `r.join(s)`, `r.split(a, b)`, `r.update(v)` on a `Resource` | goal, then context | `join` needs `r.loc() == s.loc()` and gives one piece with the value `op(r.value(), s.value())`; `validate` it to learn that this is valid. `split` needs `r.value() == op(a, b)`. `update` needs `frame_preserving_update(r.value(), v)`: every value that is valid together with the old one is valid together with `v`. All keep the `loc()` and use up their inputs |
| `r.extract()` on a `&mut Resource<P>` | context | returns the resource and leaves an unspecified one behind, even its `loc()`: assign something back |

## Vec, slices, arrays and Option

### Reading and writing entries

| Annotation | Changes the | Effect |
|---|---|---|
| `v[i]` read on a `Vec` | goal, then context | adds the goal `i < v.len()` ("precondition not satisfied", pointing into `std_specs/vec.rs`). Afterwards the value read is `v@[i]` |
| `&v[i]` on a `Vec<T>` whose `T` is not `Copy` (such as `Vec<Vec<u32>>`) | goal, then context | adds the goal `i < v.len()` and borrows the element: with `let q = &v[i];`, `q@ == v[i]@` is known. `let q = v[i];` is E0507, "cannot move out of index". `#[derive(Clone, Copy)]` on a small struct or enum allows the copy |
| `s[i]` or `s[i] = x` on a slice or array; `v[i] = x` on a `Vec` | goal, then context | adds the goal `i < s.len()`. On a slice or array, a failure reads "precondition not met: index in bounds for this access" (tree `tmp% < (length(s))`). After a write, `s@` is the previous `s@.update(i, x)` |
| `v.set(i, x)` | goal, then context | adds the goal `i < v.len()`. Afterwards `v@ == old v@.update(i, x)`: the same length, every other entry unchanged. `v.swap(i, j)` and `std::mem::replace` are "not supported", so swap with two temporaries and two `set`s |
| what `v.set(i, x)` does not mention | context | the new entry is not a witness by itself: to refute `forall\|k\| … v[k] != x`, write `assert(v@[i as int] == x);`. The fact that other entries are unchanged fires on `v[k]`, not on `old(v)[k]`, so a witness known only in the old Vec needs `assert(forall\|k: int\| 0 <= k < v.len() && k != i ==> #[trigger] old(v)@[k] == v@[k]);` |
| `v[i].f = x;` on a `Vec` of structs | goal, then context | adds the goal `i < v.len()`. Afterwards only field `f` of entry `i` has changed: `v@ == old v@.update(i, S { f: x, ..old v@[i] })` |
| arrays `[T; N]`, literals `[x; N]` | context | `a@.len() == N` is known with no `requires`. A literal's view is known entry by entry, and a write is an `update` |

### Growing, shrinking, copying

| Annotation | Changes the | Effect |
|---|---|---|
| `Vec::new()`, `v.push(x)`, `vec![x; n]` | context | `Vec::new()` is empty. After a push, `v@ == old v@.push(x)`. `vec![x; n]` has length `n` and every entry `x` |
| `vec![a, b, c]`; `vec![x; n]` against `Seq::new` | context | the list form has view `seq![a, b, c]`. The view of `vec![x; n]` equals `Seq::new(n as nat, \|i: int\| x)` entry by entry, so inside a spec fn argument write `assert(v@ =~= Seq::new(…));` first |
| `v.push(x)` with a fact "no `y` in `v` …" stated through `contains` | context | the fact is used at `x` only when `v@.contains(x)` is mentioned: write `assert(!v@.contains(x));` before the push, for example to keep `v@.no_duplicates()` |
| `v.pop()`, `v.insert(i, x)` | context (insert: goal first) | on a non-empty `v`, `pop` returns `Some(old v@.last())` and leaves `v@ == old v@.drop_last()`. `insert` adds the goal `i <= v.len()`, then gives `v@ == old v@.insert(i, x)`: entries from `i` on move up by one |
| `v.pop()` on a possibly empty `Vec` | context | in the `None` arm of a `match`, `old v@.len() == 0` is known and `v@` is unchanged. The Vec values themselves are not known to be equal there: `*v == *old(v)` fails, so state the contract on `v@`. In the `Some(x)` arm `x` is the old last element |
| `v.remove(i)` | goal, then context | adds the goal `i < v.len()`. Returns the old `v@[i]`, and `v@ == old v@.remove(i)`: later entries move down by one. For `i == 0` the result is also known to be `old v@.subrange(1, len)` and `old v@.drop_first()`, with no `=~=` step. `v.swap_remove(i)` has the same goal and result, but leaves `old v@.update(i, old v@.last()).drop_last()` |
| `v.split_off(n)`, `v.truncate(n)`, `v.clear()` | context (split_off: goal first) | `split_off` adds the goal `n <= v.len()`, keeps `old v@.subrange(0, n)` and returns `old v@.subrange(n, len)`. `truncate` with `n <= v.len()` keeps `subrange(0, n)`. `clear` leaves the empty sequence |
| `v.append(&mut w)`, `v.extend_from_slice(s)`, `vstd::slice::slice_to_vec(s)` | context | `v@ == old v@ + old w@` with `w` empty afterwards; `v@ == old v@ + s@`; a new Vec with view `s@`. Save the old views with `let ghost` if a later proof needs them. A sub-slice argument `&s[i..j]` adds the goal `i <= j <= s.len()`. `s.to_vec()` and `v.extend(w)` are "not supported", and `Vec::from(s)` is accepted but nothing is known about the result, not even its length |
| `v.clone()` on a `Vec` | context | on a `Vec` of integers the copy `u` has `u@ == v@`, and later writes to one leave the other alone. On a `Vec<Vec<u64>>`, `u@ == v@` is not known, because the rows are new Vecs. There `u.deep_view() == v.deep_view()` and `u[i][j] == v[i][j]` are known |
| `std::mem::swap(a, b)` | context | afterwards `a` holds `b`'s old value and `b` holds `a`'s. `std::mem::swap(&mut tmp, &mut rack[k])` moves a `Vec` out of a `Vec` (goal: `k < rack.len()`): the other entries and the length are unchanged. `std::mem::replace` and `std::mem::take` are not supported |

### Slices

| Annotation | Changes the | Effect |
|---|---|---|
| `&s[a..b]`, `&s[..m]`, `&s[m..]`, `v.as_slice()` | goal, then context | a sub-slice needs `a <= b <= s.len()` (tree: `s.index_req(tmp%)`), and its view is `s@.subrange(a, b)`; the last two are `s@.subrange(0, m)` and `s@.subrange(m, s.len())`. `v.as_slice()` has view `v@` |
| `s.split_at(m)`, `s.split_at_mut(m)` | goal, then context | adds the goal `m <= s.len()`. The parts have views `s@.subrange(0, m)` and `s@.subrange(m, s@.len() as int)`. The `_mut` parts can both be written; after their last use, `s@` is their views joined, with the new contents |
| `f(&mut v.as_mut_slice()[a..b])` | goal, then context | adds the goal `a <= b <= v.len()`. What `f` ensures about entry `j` of the sub-slice holds for `v[a + j]`, and the rest of `v` is unchanged |

### `Vec<Vec<T>>`

| Annotation | Changes the | Effect |
|---|---|---|
| `v[i][j]`, `v[i][j] = x`, `v[i].push(x)`, `f(&mut v[i])` | goal, then context | one goal per index: `i < v.len()`, then `j < v[i].len()` (tree `j < tmp%.view().len()`). After a write, `v@[i]@` is the old row with the `update` or `push`, or what `f`'s `ensures` say. `v.len()` and every other row are known unchanged |
| the row lengths of a rectangular table, `forall\|r\| 0 <= r < t.len() ==> #[trigger] t[r]@.len() == m` | context | fires at an exec read `t[i][j]`, and so does `(#[trigger] t[r]).len() == m`. With the trigger on `t[r].len()` it does not, and the read fails with "precondition not satisfied"; then first `assert(t[i as int].len() == m);` |
| `v.deep_view()` on a `Vec<Vec<T>>` | context | a `Seq<Seq<T>>`. Entry `i` equals `v[i]@` only entry by entry, so inside a spec fn argument it is not known: write `assert(v.deep_view()[i as int] == v[i as int]@);` first. After a `pop`, `assert(v.deep_view() =~= b.drop_last());` is enough, with `b` the old deep view. After `v.push(c)` with `cs == c@`, first name the new entry, `assert(v.deep_view()[b.len() as int] == cs);`, then `assert(v.deep_view() =~= b.push(cs));` |

### Option, `HashMap` and comparisons

| Annotation | Changes the | Effect |
|---|---|---|
| `o.unwrap()`, `o.take()` | goal; context | `unwrap` requires `o is Some` ("precondition not satisfied", pointing into `std_specs/option.rs`). `o.take()` returns the old value and leaves `None` in its place |
| `std::collections::HashMap`: `new`, `insert`, `get`, `contains_key`, `remove` (view `m@: Map`) | context | `new` gives `Map::empty()`, and `insert`/`remove` update `m@` like `Map::insert`/`remove`. `get(&k)` returns `Some(v)` with `*v == m@[k]` exactly when the key is present. `contains_key(&k)` equals `m@.contains_key(k)`. `m[&k]` has a precondition that is not provable at this pin: use `get` |
| `let r = m.entry(k).or_insert(v0); *r = e;` on a `HashMap` | context | `r` is a `&mut V` to the entry: the old value if `k` was present, otherwise `v0`, which is inserted even if nothing is written later. When `r` is no longer used, `m@ == old m@.insert(k, e)`: every other key is unchanged |
| `vstd::hash_map::HashMapWithView` | context | gives the same facts as `HashMap` for `insert` and `get` |
| exec `==` on types without `Structural` | context | integers, tuples of integers and `Option` of an integer: the spec `==`. `Vec<u8>`: write `ensures r <==> a@ =~= b@`, because `r == (a@ == b@)` is not compared entry by entry and fails. `core::cmp::Ordering`: nothing is known, use `match`. Generic `T: PartialEq`: only `T::obeys_eq_spec() ==> r == a.eq_spec(&b)` (`use vstd::std_specs::cmp::PartialEqSpec;`) |
| tests against a literal: `c.len() == 1 && c[0] == b'.'` for spec `c@ == seq![b'.']` | context | give the length and the entries. The equality inside a spec fn needs `assert(c@ =~= seq![b'.']);`. The negative case needs no step |

## Seq, Set, Map and Multiset

Equality between collections has its own table:
[Equality of sequences, sets and maps](#equality-of-sequences-sets-and-maps).

### Building and reading a `Seq`

| Annotation | Changes the | Effect |
|---|---|---|
| `Seq::new(n, \|i: int\| f(i))`, `s.map_values(\|x: T\| e)` | context | `Seq::new` has length `n` and `s[i] == f(i)`. `map_values` keeps the length, with `t[k] == f(s[k])`. A spec closure needs a typed parameter: `\|x\| …` can give E0282, "type annotations needed" |
| `s.subrange(a, b)`, `s.take(k)`, `s.skip(k)`, `Seq::new(n, f)`, `s.insert(k, x)` | context | lengths and entries are automatic, but only inside the range (`0 <= a <= b <= s.len()`, `0 <= i < n`, …). Outside it nothing is known, and no goal warns you |
| `s.update(i, x)` in spec code | context | the length and every entry `j != i` are unchanged, with no range needed. Entry `i` is `x` only when `0 <= i < s.len()` is known. In a chain the last update of an index wins |
| `s + t`, `s.push(x)`, `s.remove(i)`, `s.drop_first()`, `s.drop_last()`, `s.reverse()`, `seq![a, b, c]` | context | length and entries are known with no step (`s.remove(i)[j] == s[j + 1]` for `j >= i`, `(a + b)[a.len() + j] == b[j]`, `(a + b).last() == b.last()`). A fact about all entries, or all pairs, of `s` carries over to `s.push(x)` (given the fact for `x`) and `s.remove(i)` |
| `s.is_prefix_of(t)` | context, goal | means `s.len() <= t.len()` and `s =~= t.subrange(0, s.len())`, so `t[i] == s[i]` below `s.len()`. As a goal, `s.is_prefix_of(s + x)`, `s.is_prefix_of(s.push(x))` and transitivity need no step. A fact about `t[k]` that follows from one about `s[k]` needs a line that mentions `s[k]` |
| `s.flatten()` on a `Seq<Seq<T>>` | context | unfolds from the front: `s[0] + s.drop_first().flatten()`. For a push at the end, call `s.lemma_flatten_push(x);`, which gives `s.push(x).flatten() == s.flatten() + x` |
| `s.filter(p)` | context | known with no `reveal`: the filter of an empty sequence is empty, its length is at most `s.len()`, all its entries satisfy `p`, it contains every `s[i]` with `p(s[i])`, and `(s + t).filter(p) == s.filter(p) + t.filter(p)`. The step for `s.push(x)` and the exact entries are not. `reveal(Seq::filter);` unfolds it one level, from the last element. `reveal_with_fuel(Seq::filter, k);` goes deeper: a literal of `n` elements needs fuel `n + 1` |

### Membership and duplicates

| Annotation | Changes the | Effect |
|---|---|---|
| a goal `s.contains(x)` or `s.to_set().contains(x)` | goal | needs a witness: `assert(s[k] == x);` with `k` in range. This holds even for `s.push(x).contains(x)`, with `s.push(x)[s.len() as int]`. For `t.subrange(a, b).to_set().contains(y)` it is an entry of that very subrange, `assert(t.subrange(a, b)[k - a] == y);`: an assert about `t[k]` is not enough. `!s.contains(x)` follows from a `forall` over the entries with no step |
| `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` (also in `group_seq_properties`) | context | `s.push(x).contains(y) <==> s.contains(y) \|\| x == y`. Without it, neither `s.push(x).contains(x)` nor "an old entry is still contained" is known, only that nothing else got in |
| `s.insert(i, x).contains(e)` | goal | `contains` is an `exists` over positions, and the entries have moved. Knowing `s.contains(e)` is not enough: name the entry at its new position (`assert(s.insert(0, x)[j + 1] == e);`). From the new sequence back to `s` no step is needed |
| `(a + b).contains(e)` | goal | `a.contains(e)` or `b.contains(e)` does not give it. `vstd::seq_lib::lemma_seq_concat_contains_all_elements(a, b, e)` gives the `<==>` |
| `s.no_duplicates()` | context, goal | an open `forall`: `s[i] != s[j]` for `i != j`, both in range. It carries over to `s.remove(k)`, `s.drop_last()` and a `subrange`. For `s.push(x)` the verifier must know `!s.contains(x)`, or `forall\|i\| … s[i] != x`. When `x` is excluded only through another fact about `s.contains(..)`, write `assert(!s.contains(x));` first |
| `s.index_of(x)` | context | a position of `x`: `s[s.index_of(x)] == x` and its range are known once `s.contains(x)` is known, or a term `s[k]` equal to `x`. With `s.no_duplicates()`, `s.index_of(s[k]) == k` |
| `s.push(x).to_set() == s.to_set().insert(x)` | goal | needs `s.lemma_push_to_set_commute(x);` |

### Multisets

| Annotation | Changes the | Effect |
|---|---|---|
| `s.to_multiset()` with `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | context | without the group, nothing is known, not even that an empty `s` has the empty multiset. With it: `push(x)` and `insert(i, x)` add `x`, `remove(i)` takes out `s[i]`, `update(i, x)` does both, and `s.to_multiset().len() == s.len()`. So two `v.set`s that swap entries keep the multiset |
| `assert(t.to_multiset().count(x) > 0);` with the group in use | context | mentions the term that gives `t.contains(x) <==> t.to_multiset().count(x) > 0`. With `s.to_multiset() == t.to_multiset()` and `x = t[k]`, it gives `s.contains(t[k])`, so a bound on the entries of `s` carries over to `t[k]` |
| `(a + b).to_multiset()` | context | the group says nothing about concatenation. `vstd::seq_lib::lemma_multiset_commutative(a, b)`, which also works without the group, gives `(a + b).to_multiset() == a.to_multiset().add(b.to_multiset())`. For `(a + b).to_multiset() == (b + a).to_multiset()` call it as `(a, b)` and as `(b, a)` |
| the multiset after a `pop` | context | not given by the group: after `let x = v.pop().unwrap();`, `assert(old(v)@ =~= v@.push(x));` gives `old(v)@.to_multiset() == v@.to_multiset().insert(x)` |
| `no_duplicates` from `s` to `t` with equal multisets | goal | call `s.lemma_multiset_has_no_duplicates();` and `t.lemma_multiset_has_no_duplicates_conv();` |
| `a.add(b)` on `Multiset`s | context | `a.add(b).count(x) == a.count(x) + b.count(x)` is known with no `broadcast use`, and `==` directly in an `ensures` also proves reorderings (`a.add(b) == b.add(a)`) |

### Sets

| Annotation | Changes the | Effect |
|---|---|---|
| `set![x, y]`, `map![a => 1, b => 2]` | context | set literals ignore order and duplicates, and `set![x, y].len() <= 2` is known, but `== 2` is known only with `x != y`. In a map literal a later equal key overwrites, so `m[a] == 1` needs `a != b` |
| `s.insert(x)`, `s.remove(x)`, `a.union(b)`, `a.intersect(b)`, `a.difference(b)`, `a.filter(p)`, `a.map(f)`, `a.subset_of(b)` | context | membership is known with no step and no `reveal`: `a.difference(b).contains(x)` is `a.contains(x) && !b.contains(x)`, and `a.subset_of(b)` with `a.contains(x)` gives `b.contains(x)`. So is the size of `insert` (`s.len() + 1` when `!s.contains(x)`, else `s.len()`) and of `remove` (`s.len() - 1` when `s.contains(x)`). Other sizes are not: `vstd::set_lib` has `lemma_len_union(a, b)`, `lemma_len_intersect(a, b)` and, for disjoint sets, `lemma_set_disjoint_lens(a, b)` |
| `set_int_range(lo, hi)`, `lemma_len_subset(a, b)`, `s.unique_seq_to_set()` (`use vstd::set_lib::{…};`) | context | membership in `set_int_range(lo, hi)` and its size `hi - lo` (under `lo <= hi`) are known by default. Set sizes are never compared automatically: `lemma_len_subset(a, b)` (requires `a.subset_of(b)`) gives `a.len() <= b.len()`, and `s.unique_seq_to_set()` (requires `s.no_duplicates()`) gives `s.to_set().len() == s.len()`. `s.to_set().contains(x) <==> s.contains(x)` is automatic |
| `Set::<usize>::range(lo, hi)` (`use vstd::set_lib::*;`); `Set::new(p)` | context | like `set_int_range` for other integer types: membership `lo <= x < hi` and size `hi - lo` are known by default. A `Set` is finite, so `Set::new(p)` returns `Option<Set<T>>`, and using it as a `Set` is E0308: write `Set::range(lo, hi).filter(p)`. The infinite kind is `ISet` (`vstd::iset`), whose `finite()` is not proved by itself |
| `s != Set::empty()`; `exists\|x\| s.contains(x)` | goal | needs a named member: `assert(s.contains(x));` first. Without it even `set![a] != Set::empty()` fails. When only `s.len() > 0` is known, write `assert(s.contains(s.choose()));` |
| `s.choose()` on a `Set` | context | when `s.len() != 0`, `s.contains(s.choose())` is known, but not which element it is. `s != Set::empty()` alone does not give it. With `decreases s.len()`, a call on `s.remove(s.choose())` is an induction on a set; `decreases s` gives "could not prove termination" |
| `lemma_subset_equality(a, b)` (`vstd::set_lib`) | goal, then context | needs `a.subset_of(b)` and `a.len() == b.len()`, gives `a == b`: every member of `b` is then in `a` |
| `ISet::new(\|x: int\| P(x))`, `s.insert(x)` (`ISet`: a set that may be infinite) | context | `ISet::new(f).contains(y)` is `f(y)`. `s.insert(x).len() == s.len() + 1` needs `!s.contains(x)` and also `s.finite()`; a `Set` needs only the first. `Set` and `ISet` are different types |

### Maps

| Annotation | Changes the | Effect |
|---|---|---|
| `m.insert(k, v)`, `m.remove(k)` | context | `m.insert(k, v)[k] == v`, and `m.remove(k)` has no key `k`. Another key `j` keeps its value and membership, but this is known only once `j != k` is known. `insert` of a new key adds 1 to `m.len()`, `remove` of a present key subtracts 1. For an absent `k`, `m.remove(k) == m` is known. `m[k]` of an absent key is an unknown value, not an error |
| `Map::new(d, \|k: K\| f(k))` (`d: Set<K>`); `m.restrict(d)` | context | `Map::new` has domain `d`, and `m[k] == f(k)` only where `d.contains(k)` is known; `==` between two such maps is proved key by key when it is written in the `ensures` itself. `m.restrict(d)` keeps the entries of `m` whose key is in `d` |
| `a.union_prefer_right(b)` on `Map`s | context | the keys of both maps, with `b`'s value on a shared key. `a.insert(k, v).union_prefer_right(b) == a.union_prefer_right(b).insert(k, v)` is known only with `!b.contains_key(k)` |

## Traits, structs and closures

### Traits and generic code

| Annotation | Changes the | Effect |
|---|---|---|
| a trait with `spec fn` members and fn contracts; `impl Trait for S` | goal list | each impl fn must prove the trait's `ensures` with `S`'s spec fn bodies. A failure is reported at the trait's `ensures` line. An impl fn cannot add `requires` ("trait method implementation cannot declare requires clauses") |
| a call `c.m()` in a fn generic over `T: Trait` | goal, then context | the trait's `requires` at `c` is a goal, and its `ensures` are known afterwards. `T`'s spec fns have no known body there |
| a law: a trait `proof fn law(x: Self) ensures …`, called as `T::law(x);` | goal list; goal, then context | every impl must prove the law with its own spec fn bodies (an empty body is often enough), and a failure points at the law's `ensures` in the trait. In code generic over `T` the law is never applied by itself: its `requires` at the arguments is a goal at the call, and then its `ensures` is known for those arguments only. Laws, together with the `ensures` of exec methods, are the only facts about `T`'s spec fns. In `impl<A: Tr, B: Tr> Tr for Pair<A, B>`, call the laws of `A` and `B` on the parts |
| `T::op(a, b)`, `T::W` (a static spec fn, an associated type) | context | only names in code generic over `T`. For a concrete type (`Ad::op(2, 3) == 5`) the impl's body is known |
| a trait fn with a body (a default method) | goal list | verified once, in the trait, from the contracts of the other trait fns. An impl that does not write it inherits its contract, and a caller sees that contract with the impl's spec fn bodies |
| a call `b.m()` with `b: Box<dyn Trait>` | context | only the trait's `ensures` are known. After `v.push(Box::new(S { … }))` into a `Vec<Box<dyn Trait>>`, the facts about `v@[0]` are lost. Build the box in a fn with `-> (b: Box<dyn Trait>) ensures b.gr() == …` and push its result |
| `spec fn` in an impl of a `pub` trait | | must say `open` or `closed`: "open/closed is required for implementations of non-private traits" |
| `f::<T>(x)` when no argument mentions the type parameter `T` | | without `::<T>` rustc stops before verification with "type annotations needed" (E0282 or E0283) |

### Views, equality and `wf`

| Annotation | Changes the | Effect |
|---|---|---|
| `impl View for S { type V = …; closed spec fn view(&self) -> V { … } }`, `s@` | context | `s@` is `s.view()`. Inside the module the closed body is known, so contracts on `s@` become facts about the fields. A client works from the contracts on `s@` |
| a `spec fn wf(&self) -> bool` in the `requires` and `ensures` of every method | context, goal list | `wf` is known at the start and is a goal only at each return, so the states in between may break it. A caller knows `wf` of the new value only through `ensures final(self).wf()`: without it, the next call's `requires` fails. A method knows about the fields only what `wf` says: a fact that only the constructor's `requires` stated must be a clause of `wf`. In a loop, `wf` must be in the invariant, also in an impl of a trait method whose trait has it as `requires` |
| `#[derive(PartialEq, Eq, Structural)]` | context | an exec `a == b` on the type returns spec `a == b` (same variant, equal fields). Without `Structural` the returned bool is unconstrained |
| exec `a == b`, `a < b`, `a.cmp(&b)` for a generic `T: PartialEq` or `T: Ord` (`use vstd::std_specs::cmp::*;`) | context | nothing is known without `requires T::obeys_eq_spec()`, `T::obeys_partial_cmp_spec()`, `T::obeys_cmp_spec()`. With them, `==` returns `a.eq_spec(&b)`, not spec `a == b`; `<` is given by `a.partial_cmp_spec(&b)`, not by `cmp_spec`; and `cmp` returns `a.cmp_spec(&b)`. Symmetry is not known: `a == b` does not give `b.eq_spec(&a)`. Restate the `obeys` fact in every loop |
| a hand-written `impl PartialEq for S` | goal list | adds the goal `obeys_eq_spec() ==> r == self.eq_spec(other)`, reported in `std_specs/cmp.rs`. It fails until `impl PartialEqSpecImpl for S` defines both spec fns |

### Type invariants

A **type invariant** is a predicate `inv` that Verus checks each time a value of the struct is built or
changed.

| Annotation | Changes the | Effect |
|---|---|---|
| `#[verifier::type_invariant] spec fn inv(self) -> bool`, `proof { use_type_invariant(self); }` | goal list; context | every struct literal adds the goal `inv` of the new value ("constructed value may fail to meet its declared type invariant"). `inv` is not assumed for an existing value until `use_type_invariant(x)` adds it to the context |
| `use_type_invariant(&*self)` in a `&mut self` method; `(&self)` when `self` is taken by value | context | adds `inv` of the current value, which is not known even at entry. With `&mut self`, plain `use_type_invariant(self)` is rejected ("this type is not a datatype"); with a by-value `self` it moves `self` (E0382). After `self.m()` with `m(&mut self)`, call it again: the fact was about the old value. After `mem::swap(self, &mut tmp)` it speaks about the placeholder: call it before the swap. Inside a later loop the fact is not known; after the loop it is known again |
| `pub proof fn l(tracked x: &S) ensures P(x) { use_type_invariant(x); }` | context | `use_type_invariant` works only where `inv` is visible. This lemma exports the fact to clients |
| `self.f = e;` or `self.arr[i] = e;` (an array field) on such a struct | goal list | the whole invariant is a goal right after each write, not at the return, with the other fields as they are at that moment ("value may fail to meet its declared type invariant after assignment"). Call `use_type_invariant(&*self)` first, even when the line touches another field. When two fields depend on each other, assign them in an order that keeps `inv` true in between, or once: `*self = S { .. };` adds one goal, for the new value |
| `self.v[i] = x;` or `std::mem::swap(&mut self.v, &mut t)` on a `Vec` field of such a struct | goal list | `inv` is checked at the end of the call ("… after mutation"). For `self.v[i] = x` this is before `x` is stored, with the new entry unknown, so the write fails, even for a good `x`, when `inv` constrains that entry |
| `self.v.push(x)`, `self.v.set(i, x)` (another `&mut` call on a field of such a struct) | | rejected before verification: "this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind". Take the field out with `std::mem::swap(&mut self.v, &mut t);` (`inv` must allow the value left behind), change `t`, and put it back with `self.v = t;`. Or swap the whole struct out and rebuild it: `std::mem::swap(self, &mut tmp); let S { mut v, n } = tmp; v.push(x); *self = S { v, n };`. A fn of your own marked `no_unwind` is also accepted |

### Closures

A closure used inside a loop is covered under
[Invariants and what a loop forgets](#invariants-and-what-a-loop-forgets).

| Annotation | Changes the | Effect |
|---|---|---|
| closure call `f(x)` with `F: Fn(A) -> B` (or `f: &F`) | goal, then context | adds the goal `f.requires((x,))` ("Call to non-static function fails to satisfy `callee.requires(args)`"), then `f.ensures((x,), r)` is known. With two arguments, `f(x, y)`, the arguments form one tuple: `f.requires((x, y))`, `f.ensures((x, y), r)` |
| closure literal `\|y: T\| -> (z: U) requires P ensures Q { … }` | context | where the closure is passed, `g.requires((y,))` is `P` and `g.ensures((y,), z)` gives `Q`. Without `ensures`, nothing is known about the result |
| `f.ensures((x,), y)` | context | says that `y` is a possible result of `f` on `x`, not the only one: two calls `f(x)` are not known to be equal unless the `ensures` fixes the value |
| `requires forall\|x, r\| #[trigger] f.ensures((x,), r) ==> P(x, r)` on a closure parameter | goal; context | in the body, a call `r = f(x)` gives `P(x, r)`. The caller proves the `forall` from the closure's own `ensures`; a closure without `ensures` gives "precondition not satisfied" at the call |
| `(self.f)(x)` (a closure in a field) | goal, then context | like the closure call `f(x)`. `self.f(x)` without the brackets is E0599, "no method named `f` found". After `S { g }`, `s.g == g` is known, and with it every fact about `g` |
| `fn mk(..) -> (h: impl Fn(A) -> B)` (a fn that returns a closure) | context | a caller knows `h.requires` and `h.ensures` only as far as `mk`'s `ensures` state them, not from the closure's own contract |

## Threads and atomics

| Annotation | Changes the | Effect |
|---|---|---|
| `AtomicInvariant::new(k, v, ns)` | goal, then context | goal: `Pred::inv(k, v)` ("precondition not satisfied"; the tree does not open `inv`). Write `assert(Pred::inv(k, v));` just before it to see the part that fails. `v` moves into the invariant. Afterwards `inv.constant() == k` and `inv.namespace() == ns` are known |
| `open_atomic_invariant!(inv => p => { … })` | context, then goal | inside the block, `p` is owned and `Pred::inv(inv.constant(), p)` is known. At the end of the block it is a goal for `p`'s new value ("Cannot show invariant holds at end of block"). At most one atomic operation is allowed per block ("open_atomic_invariant cannot contain more than one atomic operation") |
| `open_atomic_invariant!` with no atomic operation inside | context, then goal | allowed: the block is then only used to look at the contents or change ghost state. Facts it proves about values held outside stay known after it. `proof { assert(P::inv(k, p)); }` as its last line repeats the end-of-block goal, with a tree that marks the failing part |
| `let (at, Tracked(perm)) = PAtomicU64::new(x);`, `at.load(Tracked(&perm))`, `at.store(Tracked(&mut perm), x)`, `at.fetch_add(Tracked(&mut perm), d)` | goal, then context | `new` gives `perm.view().patomic == at.id()` and `perm.view().value == x`. Each operation needs the permission of that atomic. Afterwards `perm.view().value` is the new value, and a `load` or `fetch_add` returns the old one. `fetch_add` also has the goal that the sum fits; `fetch_add_wrapping` does not |
| `struct_with_invariants!{ … fn wf(&self) -> bool { predicate { P } invariant on a with (k) is (v: u64, g: G) { I } } }` | context, goal | ties the atomic field `a` to its ghost state: `I` holds of the value `v` and the ghost value `g` at all times. `wf()` gives `P` directly, but `I` only through `atomic_with_ghost!`. `with (k)` names the other fields that `I` may use |
| `AtomicU64::new(Ghost(k), v, Tracked(g))` from `vstd::atomic_ghost` | goal, then context | goal: the invariant of `struct_with_invariants!` for `k`, `v` and `g`. `k` is the `with` field exactly as the struct has it, so a `Ghost<int>` field gives `Ghost(Ghost(m))` |
| `atomic_with_ghost!(&s.a => op(…); update prev -> next; returning ret; ghost g => { … })` | context, then goal | runs one atomic operation on such a field and returns the result of `op`. Needs `s.wf()`. In the block, the invariant is known for the old value `prev` and `g`. At its end it is a goal for the new value `next` and `g` ("Cannot show invariant holds at end of block"), so when the invariant ties the two, a changed value needs a changed `g`. The `update` and `returning` parts are optional; without them the names `prev`, `next`, `ret` are E0425 |
| the operation `op` in it | context (`fetch_add`, `fetch_sub`: also a goal) | `fetch_add(k)`: `next == prev + k`, with the goal that the result fits the type, checked with what the ghost block established. `compare_exchange(a, b)`: either `ret is Ok`, `prev == a` and `next == b`, or `ret == Err(prev)`, `next == prev` and `prev != a`; the block runs in both cases. `fetch_max(x)`, `fetch_min(x)`: `next` is the larger (smaller) of `prev` and `x`, and `ret == prev` |
| what stays known after `atomic_with_ghost!` | context | what the invariant says about a value you read (`r <= cap`). Nothing relates the values of two operations in a row: other threads may have run in between. The plain method `s.a.load()` promises nothing |
| `RwLock::<V, P>::new(v, Ghost(p))`, `let (v, h) = l.acquire_write();` … `h.release_write(w);`, `l.acquire_read()` (`vstd::rwlock`, `impl RwLockPredicate<V> for P`) | goal; context | `new` has the goal `p.inv(v)` and gives `l.pred() == p`. After an acquire only `l.pred().inv(v)` is known about the value, nothing from an earlier acquire. `release_write` has the goal `l.pred().inv(w)`; its error does not show which part fails, so put `assert(l.pred().inv(w));` above it. A lock that is never released is not an error |
| `spawn(move \|\| -> (r: T) ensures P(r) { … })`, `h.join()` | goal; context | the closure's `ensures` is a goal on its body ("unable to prove post-condition of closure"). The handle gives `h.predicate(v) ==> P(v)`. In the `Ok(v)` arm of `h.join()`, `h.predicate(v)` is known, and in `Err(_)` nothing is. A `Vec` that the closure uses moves into the thread: its `ensures` and later proof code may still say `v@`, exec use of `v` afterwards is E0382 |
| `hs.push(spawn(…))` in a loop | goal list | to use every closure's `ensures` after the loop, keep `hs.len() == i` and `forall\|j, r\| 0 <= j < i && #[trigger] hs[j].predicate(r) ==> P(r)` in the invariant |

## Reading the verifier output

### Goals that were not proved

| Verus says | It means |
|---|---|
| postcondition not satisfied | at that return, the context does not imply the `ensures` clause marked `failed this postcondition` |
| invariant not satisfied before loop | the invariant is false at the start |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again |
| loop invariant not satisfied … failed this invariant … at this loop exit | at that `break`, the marked `invariant` or loop `ensures` clause is not known. A `for` loop checks its invariants at the normal exit too: there the message can appear beside "invariant not satisfied at end of loop body" for the same clause, so fix that one |
| possible arithmetic underflow/overflow | an exec `+ - *` or unary `-` may leave its type's range. A narrowing cast never gives this error: see `x as u8` |
| possible division by zero | the divisor of an exec unsigned `/` or `%` is not known to be nonzero. (For signed types the goal appears as "precondition not satisfied" with the tree `x.div_req(d)`, which also excludes `MIN / -1`) |
| possible bit shift underflow/overflow | the shift amount is not known to be below the width of the shifted type |
| assertion failed | the asserted fact is not known at that point |
| precondition not satisfied | the caller does not know the callee's `requires` (for `v[i]`: `i < v.len()`) |
| precondition not satisfied, pointing into `pervasive.rs`, at `v.set(i, x)` | the goal `i < v.len()` of `set`. For `v[i]`, `v.remove(i)` and `v.split_off(n)` the message points into `std_specs/vec.rs` |
| precondition not met: index in bounds for this access | a slice or array index (read or write) is not known to be `< len` |
| requires not satisfied | a `requires` of an `assert … by (nonlinear_arith)` or `assert … by (bit_vector)` is not known at that point |
| bitvector assertion not satisfied | the bit-vector solver could not prove `F` from the assert's own `requires`. Either `F` is false at that width, or it needs a fact that the solver cannot see |
| expression simplifies to `a == b`, which evaluates to false | `by (compute)` evaluated a closed term, and the asserted value is wrong |
| decreases not satisfied at end of loop | a pass of the loop body (any pass that reaches the end of the body, including the last) does not leave the measure smaller and still `>= 0` |
| could not prove termination | at a recursive call: the `decreases` measure is not shown to be smaller at that call's arguments (or is not `>= 0`). Guard the call, or supply the missing fact |
| constructed value may fail to meet its declared type invariant | a struct literal whose fields are not known to satisfy the `#[verifier::type_invariant]` predicate |
| value may fail to meet its declared type invariant after assignment (or: after mutation (type invariant is checked at end of call to `…vec_index_mut`)) | after a field write, `inv` is not known for the new value. The ✘ marks the conjunct. If a conjunct about unchanged fields is not known either, call `use_type_invariant(&*self)` before the write. The second form is `self.v[i] = x`, where the check runs before `x` is stored, so `inv` must hold for any value of entry `i` |
| Call to non-static function fails to satisfy `callee.requires(args)` | a closure call `f(x)` where `f.requires((x,))` is not known |
| Cannot show invariant holds at end of block / unable to prove post-condition of closure | at the end of an `open_atomic_invariant!` block, the invariant is not known for the new value. Separately: a closure's own `ensures` (for example one passed to `spawn`) is not proved by its body |

### Budget, notes and counts

| Verus says | It means |
|---|---|
| Resource limit (rlimit) exceeded | the solver gave up: split the proof with `assert`s, or hide a definition. On a small function, on a postcondition or a loop, or beside another error it often hides a false goal or an ordinary missing fact, such as an `exists` goal with no witness or a call whose `requires` is not known: fix the other errors first, then assert the suspected fact. The prefix (`function body check:`, `while loop:`) says which part ran out, and no ✔/✘ tree is printed. A large proof gets smaller with a `match` on the case, or with one lemma per case |
| assert_nonlinear_by: Resource limit (rlimit) exceeded | one `by (nonlinear_arith)` assert is too hard, not necessarily false, often because of `/`, `%` or a product of three variables. Give each identity, product or bound its own assert, and use `vstd::arithmetic::div_mod` lemmas for `/` and `%` |
| assert_by_compute exceeded maximum recursion depth | `by (compute)` met a recursive call on a variable, which it cannot evaluate. The error is reported at the recursive spec fn's definition, not at the assert. Use it only where recursive calls have closed arguments |
| assert_by_compute timed out | the evaluation took too long (a doubly recursive fn). Add `#[verifier::memoize]` to the spec fn |
| NOTE: Verus failed to prove an assertion even though all of its sub-assertions succeeded … "flaky" | a real failure, although every line of the tree is ✔. Each part is provable alone, but the solver did not combine them. Usually a sequence equality (`assert(s =~= t);`), a witness, a trigger term or a product is missing: assert it, or `assert` the part with the `exists` |
| note: function body check (or: while loop): not all errors may have been reported | Verus stopped listing failures for that function or loop, so more clauses may be unproved. By default it lists two per function or loop (`for` loops included). Fix the listed ones and rerun, or pass `--multiple-errors N` |
| `verification results:: 4 verified, 24 errors` / `aborting due to 34 previous errors` | the first line counts functions, the second counts messages. One function can give several messages |
| note: recommendation not met | a `recommends` (an index `s[i]` in spec code, `s.last()`, a `choose` with no known witness) is not known at that point. It is information, not an error, and it is printed only beside a real error in the same function |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast whose value may not fit, printed beside a failure that involves it. `#[verifier::truncate]` only silences it |
| warning: using ==> in `assert forall` does not currently assume the antecedent | inside that `assert forall … by { }`, the left side is not known. Write `implies` |

### Triggers

| Verus says | It means |
|---|---|
| note: automatically chose triggers … low confidence | information about a `forall`, not an error; only the `verification results::` line counts |
| Could not automatically infer triggers for this quantifier | a `forall`/`exists`/`choose` has no usable trigger term. This is an error, not the low-confidence note: Verus stops before verifying. Mark one with `#[trigger]` |
| trigger does not cover variable j | the marked trigger terms together do not mention every bound variable |
| trigger must be a function call, a field access, or arithmetic operator | `#[trigger]` marks a comparison (`s[k] == 0`). Mark `s[k]` |
| triggers cannot contain let/forall/exists/lambda/choose | a closure (`Map::new(s, \|k\| …)`) sits inside the `#[trigger]` term. Put it in a named spec fn and use a call of that fn |

### Rejected before verification: clauses and modes

| Verus says | It means |
|---|---|
| loop must have a decreases clause | a `while` or `loop` has no `decreases`. Verus stops before verifying: add `decreases e` |
| recursive function must have a decreases clause | a recursive spec, proof or exec fn has no `decreases`. Verus stops before verifying |
| trait method implementation cannot declare requires clauses | an impl fn has a `requires`. Delete it: the trait's `requires` is inherited |
| to dereference a mutable reference parameter in a postcondition, disambiguate by wrapping it in either `old` or `final` | a bare `&mut` parameter in `ensures`: write `final(v)` for the value at return, or `old(v)` for the value at the start |
| struct literals are not allowed here; try surrounding the struct literal with parentheses | a bare struct literal in `requires`, `ensures` or `invariant`: write `t == (S { a: 1, ..s })`. In an `assert(…)` or a spec fn body no parentheses are needed |
| matches with && (or ==>) is currently not allowed on the right-hand-side of most binary operators | put parentheses around the test and what depends on it: `b <==> (o matches Some(x) && x > 0)` |
| expected `,` | in a clause, a cast before `<` is parsed as a generic: write `((n - 1) as nat) < n` |
| cannot call function `…` with mode proof / with mode spec | exec code called a proof fn outside `proof { }`, or called a spec fn, which exec code never may |
| cannot call function `vstd::seq::Seq::len` with mode spec | exec code used a ghost length (`self.g@.len()`): compute with an exec value, such as `v.len()` |
| The Verus types 'nat' and 'int' can only be used in ghost code | exec code used an `int`/`nat` expression (`x as int` outside `proof { }`) |
| cannot access spec-mode place in executable context | exec code read or assigned a ghost value (a `Ghost` parameter, a `let ghost` variable). Move the code into `proof { }` |
| expression has mode spec, expected mode proof | a spec value was given where a tracked one is needed: bind it with `let tracked`, or use `s.f.borrow()` in place of `s.f@` |
| cannot take mutable borrow of ghost-mode place | `s.f@` of a `Tracked` field was changed. `@` is a spec copy: use `s.f.borrow_mut()`. Exec code that writes `s.f@ = p;` gets "cannot access proof-mode place in executable context": write `s.f = Tracked(p);` |
| cannot move out of `s.t` which is behind a mutable reference (E0507) | `let Tracked(p) = s.t;` on a borrowed struct: use `s.t.borrow()` or `s.t.borrow_mut()` |
| cannot mutate exec-mode place in ghost code / in proof-code | proof code changes something that could be an exec value: an exec `&mut` parameter, a variable bound with a plain `let`, or a tracked `&mut T` where `T` is an ordinary type such as `Option<Node>`. Bind the variable with `let tracked`. For a parameter, use a `tracked struct` for the content (then `o.tracked_take()` works on a `&mut Option<Node>`, but `*o = None` is still rejected), or pass `&mut Tracked<T>` |
| cannot index into a value of type `Seq` (E0608); `==` cannot be applied to type `Seq` (E0369); cannot perform operation with mode spec | exec code used a ghost value: an entry of a ghost `Seq`, a comparison of views (`a@ == b@`), or a `Ghost` field read with `@` |
| cannot use `vstd::prelude::spec_chained_cmp` in executable context | `lo <= c <= hi` is spec-only. Exec code writes `lo <= c && c <= hi` |
| `X` is not supported | the std function `X` has no Verus spec (`core::mem::replace`, `slice::swap`). Rewrite it with supported calls |
| cannot borrow `*(Verus spec l)` as immutable because it is also borrowed as mutable (E0502) | an assert mentions `*l` while a match arm, pattern or reference still borrows a part of `l` mutably. Say it about `*old(l)` or the borrowed part, or move the assert out of the arm |
| this function call takes a &mut ref of a field of a datatype with a user-defined type invariant … should be marked no_unwind | a call such as `self.v.push(x)` or `self.v.set(i, x)` on a struct with a type invariant. See [Type invariants](#type-invariants) for the ways around it |
| this type is not a datatype / type invariant function `…` is not visible to this program point | the first: `use_type_invariant(self)` with `self: &mut S`; write `use_type_invariant(&*self)`. The second: a call outside the module of a private `inv`; there, work from the `ensures` of the module's functions |

### Rejected before verification: types and names

| Verus says | It means |
|---|---|
| type annotations needed (E0282, E0283), `hint_please_add_suffix_on_literal…` | an untyped literal in spec code (`x + if c { 1 } else { 0 }`, `1 % m`, `1000 / 7`, `map![k => 0]`): add a suffix, `if c { 1int } else { 0int }`, `4096int / z`, `0xFFu32 << s`. In an `if`, one typed branch is enough. Also a spec closure without a parameter type (write `\|x: int\|`), or an exec closure with `requires` or `ensures` and no clause after it |
| expected `int`, found `usize` (or `u32`, `i32`, `nat`) (E0308) | a machine integer or a `nat` stands where an `int` is needed: a `Seq` index, a lemma or spec fn argument, one branch of a spec `if c { x } else { 3 - x }`. Write `x as int`, `s[n as int + 1]`, `f(i as int / 2)`, or `0int` for a literal. In a spec clause or inside `proof { }`, `i + 1` is already an `int`; a lemma call in exec code outside `proof { }` also gives this error |
| expected `u64`, found `int` / expected `int`, found `nat` (E0308) at a `/` or `%` | both operands of a spec `/` or `%` must have the same type. Write `x / 8`, `(x as int) / (k as int)`, `(a * b) % (n as int)`, `g % (C as int)`. `pow2(k)` is a `nat`, so write `x as nat / pow2(k)` |
| no method named `spec_bitand` / `spec_shr` found for struct `vstd::prelude::int` | a bit operator on a spec sum or difference: `(len + 4095) & !4095u64` has an `int` on the left. Store the sum in an exec variable first, cast it back, `((len + 4095) as u64)`, or use `add(a, b)` / `sub(a, b)` |
| no method named `spec_bitxor` found for struct `vstd::prelude::int` | `^` is bitwise XOR, not a power. With an `int` operand (`2int ^ 64`) it is this error. With untyped literals or machine integers (`x < 2 ^ 64`, `x: u64`) there is no error: it typechecks as XOR, which has no meaning outside `by (bit_vector)`, so the proof just fails. Write a power of two as a literal (`0x1_0000_0000`) |
| unsupported for bit-vector: expression conversion … `Field` / `Call` / `Ctor` | a `by (bit_vector)` assert contains a struct field, a `Seq` or `Vec` entry or a view, or a struct value. Copy the word into a `let` first. For a struct value, state its fields one by one. (`old(…)` gives "`old` is not supported in `bit_vector` assert", a variable of a struct or enum type gives "bit_vector prover cannot handle type", and an entry of an array makes Verus panic) |
| IntRange error: expected finite-width integer for bit-vector, got Int(Nat) | a `by (bit_vector)` assert contains a `nat` or `int` variable, even under a cast. Name it as a machine integer and relate the two in `requires` |
| integer literal out of range U(8), U(32), … | in exec code a literal meets an operand whose type cannot hold it (`x * 256` with `x: u8`). Widen the operand |
| cannot find function `hasnt` in this scope | `!has(…)`: `has` is a Verus keyword. Give the spec fn another name |

## Reading the ✔/✘ tree

### How to read it

| The tree shows | It means |
|---|---|
| a clause with neither ✔ nor ✘ | the failed goal has only one part, so there is nothing to mark. It is the part that failed |
| ✘ under a failed `r == spec_fn(…)` (or `<==>`) | not a pointer to the bug: the tree expands the spec fn's branches, and it can put ✘ on branches the code gets right and ✔ on the wrong one. Confirm each case with a probe `assert(spec_fn(c) == v);` |
| `r.0 =~= 5 ✘`, `r.1 =~= 5 ✔` under a pair; `r is Some ==> r.0 =~= …` under an `Option`; `r.a == …` under a struct | an `==` split into its components: first the variant, then one line per field. A `✘` on the variant line means that the return gives the wrong variant. Each line is checked assuming the lines above it, also the failed ones, so a ✔ below a ✘ does not show that the part is right |
| `!(a \|\| b) ==> c` for an `\|\|\|` list | only the last case is expanded, whichever case you meant. Assert the intended case on its own |
| `s =~= t` followed by `datatype is opaque here` | a failed `==` between sequences, sets or maps, compared element by element. The tree cannot split it further, and the note is not a separate error |
| `function is opaque` under a clause | the failed clause is an opaque spec fn that was not revealed at that point: `reveal` it |
| `trait function (note: expand-errors is currently limited …)` | the failed clause calls a trait's spec fn from generic code, which the tree does not open. Put an `assert` of the same predicate for the concrete type just before the line: its tree shows the parts. Or check its parts with probes |
| `reached fuel limit for recursion` | a recursive spec fn was unfolded one level and no further. This is not an error: look at the ✘ above it |
| `✘ [rlimit exceeded]` | that part was not decided within the solver's budget. It may still be true |
| a failed check, then later checks | after a failed assert or overflow check, Verus assumes the fact and goes on, so one missing fact gives one error, not a cascade (`v[v.len() - 1]` reports only the underflow). With several failures in one function, the tree may be printed for only one of them |
| a call whose precondition failed, then later checks | the callee's `ensures` are assumed all the same. If the assumed fact contradicts the context (`assert(x < 0)` under `x > 0`), all later errors in the function disappear: fix the first error, then rerun |

### Names the tree prints

| The tree shows | It means |
|---|---|
| `mut_ref_current(old(v))`, `mut_ref_future(old(v))` | `old(v)` and `final(v)` of a `&mut` parameter. `mut_ref_current(s)` is `s`'s current value, and `mut_ref_current(tmp%)` in a failed precondition is the value that a `&mut` argument has at the call. In a call with a `&mut` argument every argument is printed as `tmp%`: match them by position |
| `old(x)` for a by-value parameter | `x` as passed in. The tree writes `old` for every parameter, not only `&mut` ones |
| `clip(u64, e)`, `clip(nat, e)` | `e as u64`, `e as nat` |
| `tmp%`, `let tmp%% = lo in … tmp%% <= tmp%%` | a temporary holding an argument or operand that was already computed (`l(x * x)` shows `tmp% > 0`). A plain variable usually keeps its name (`l(x)` shows `x > 0`). Chained comparisons such as `0 <= k < v.len()` expand into such `let`s |
| `!(A) ==> B`; `0 - x` | how the tree prints `A \|\| B` and unary `-x` |
| `usize::BITS == 32 ==>`, `usize::BITS == 64 ==>` | one `usize` goal checked at both possible widths. The same part usually fails in both |
| `s.add(t)`, `s.index(i)`, `empty().push(x)`, `[a, b].view()` | `s + t`, `s[i]`, `seq![x]`, `seq![a, b]` |
| `s.subrange(0, k)`, `s.subrange(k, s.len())` | also `s.take(k)`, `s.skip(k)` |
| `K()`; `4095`; `s.len%returns_clause_autospec()` | a constant `K`; the literal `0xFFF`, because hex prints as decimal; `s.len()` of a slice, or as the bound of a `for` loop |
| `m.dom().to_iset().contains(k)`, `s.to_iset().contains(x)`, `m.index(k)`, often with `function is uninterpreted` | `m.contains_key(k)`, `s.contains(x)` on a `Set`, `m[k]`. The note is not a separate error |
| `o.0` for an `Option`; `o is Some && (o.0 is B && true) ==> let v = o.0.v; …` | the payload `o->0`; `o matches Some(B { v }) ==> …`. A `match` prints in the same way, as one implication per arm |
| `s.g.index(k)` where you wrote `s.g@[k]` | the `@` of a `Ghost` field is not printed |
| `ClosureReq(f, (x))`, `ClosureEns(f, (x), r)` | `f.requires((x,))`, `f.ensures((x,), r)` |
| `PPtr(p.addr(), PhantomData) == q`, `p.mem_contents() is Init`, `p.mem_contents().0` | for a permission `p: PointsTo<T>`: `p.pptr() == q`, `p.is_init()`, `p.value()` |

## Common moves

### Sequences

- **Unfold a recursive spec fn on a prefix** whose definition peels off the last element (`drop_last`):
  `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`. For `take`:
  `assert(s.take(k).drop_last() =~= s.take(k - 1));`.
- **Turn `v@.subrange(0, v.len() as int)` into `v@`:** `assert(v@.subrange(0, v.len() as int) =~= v@);`.
- **Unfold a spec fn at a suffix, after a `push`, an `update` or a `+`:** the asserts are under
  [Recursive spec functions over sequences](#recursive-spec-functions-over-sequences). After
  `insert(0, x)`, for a spec fn that peels off the first element:
  `assert(s.insert(0, x).drop_first() =~= s);`.
- **Induction past a push** for a spec fn that peels off the first element:
  `assert(s.push(b).drop_first() =~= s.drop_first().push(b));`, then the lemma at `s.drop_first()`.
  When `s` is empty, `[b]` unfolds twice: `reveal_with_fuel(f, 2);`.
- **Induction over a concatenation** for a spec fn that peels off the last element:
  `assert((s + t).drop_last() =~= s + t.drop_last());`, then the lemma at `t.drop_last()`.
- **Glue two chunks:** `assert(s.subrange(0, j) + s.subrange(j, k) =~= s.subrange(0, k));`.
- **A prefix does not see a push:** `assert(s.push(x).take(n) =~= s.take(n));` for `n <= s.len()`.
- **Use a lemma about `t.push(x)` on a prefix:**
  `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));`.
- **A write outside a slice of the sequence:** the slice is equal to the old one, but say so:
  `assert(v@.subrange(1, n) =~= old(v)@.subrange(1, n));` after `v.set(0, x)`.

### Loops and arithmetic

- **A running total cannot overflow:** keep a linear bound such as `acc <= i * K` in the invariant
  (a variable times a literal needs no `nonlinear_arith`).
- **A signed running total** needs both bounds, such as `-128 * i <= acc <= 127 * i` for a sum of `i8`
  values, plus a bound on the length. With only the upper bound the `+` can still underflow.
- **A bound without a pass counter:** in a loop where `m` goes down from `n`, keep
  `acc <= K * (n - m)`, with a literal `K`.
- **Say what is left.** When a spec fn peels off one element at a time, the invariant "done so far
  plus the rest equals the whole" needs no lemma: `acc + tri(m as nat) == tri(n as nat)` for a
  counter `m` that goes down, or `done + sum(v@.subrange(0, i as int)) == sum(v@)` for a scan from
  the back. The scan needs `assert(v@.subrange(0, i as int) =~= v@);` before the loop.
- **Rewrite a Vec in place:** use two invariants. `forall|q| 0 <= q < i ==> v@[q] == f(old(v)@[q])` for
  the finished part, and `forall|q| i <= q < n ==> v@[q] == old(v)@[q]` for the rest. Without the
  second, `v[i]` is not known to be the old entry.
- **Add a `u32` to a `u64`:** widen first, `acc + v[i] as u64`.
- **State a product in the shape the next goal uses.** The solver does not regroup products, so a
  `nonlinear_arith` fact about `256 * p * q` does not serve a goal about `p * (256 * q)`.
- **Relate bit operations to arithmetic once, then stay linear.** After
  `assert(x >> 3 == x / 8) by (bit_vector);` and `assert(x & 7 == x % 8) by (bit_vector);`, the
  ordinary solver proves the bounds and `x == 8 * (x / 8) + x % 8`.

### Organizing a proof

- **Facts that need induction** come from a `proof fn` that calls itself on a smaller argument.
- **Prove a case first:** write `return e;` above the real last line. The dead value
  below it is not checked against the `ensures`. Delete the line afterwards.
- **Split a function that hits the resource limit.** Move one branch, one loop body or one
  sub-computation into its own fn or lemma. The caller then sees only its `ensures`, and each query
  is smaller.
- **`#[verifier::spinoff_prover]` on a fn** checks it in a fresh solver. A failed or expensive fn
  earlier in the file can then no longer push it over the resource limit.

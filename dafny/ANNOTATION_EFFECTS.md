# Dafny annotations: what each one changes

Dafny has no proof-state window. The verifier works out, at every point of a method, what it may
assume (the **context**) and what it must prove (the **goals**), and reports only the goals it could
not prove. This page says how each annotation changes the context, a goal, or the goal list. Each
problem's `cheatsheet.md` repeats the entries that problem needs, with experiments in its `guide.dfy`.

## Contents

- [Seeing what the verifier knows](#seeing-what-the-verifier-knows)
- [Contracts](#contracts):
  [Preconditions and postconditions](#preconditions-and-postconditions),
  [Frames: `modifies`, `reads`, `old`, `fresh`](#frames-modifies-reads-old-fresh),
  [Objects, constructors and `Repr`](#objects-constructors-and-repr)
- [Statements that add facts](#statements-that-add-facts):
  [Assignments, branches and calls](#assignments-branches-and-calls),
  [Arrays and new objects](#arrays-and-new-objects),
  [Asserts, hints and lemma calls](#asserts-hints-and-lemma-calls),
  [Witnesses and existence](#witnesses-and-existence),
  [`match`](#match),
  [Ghost code](#ghost-code)
- [Loops](#loops):
  [Invariants](#invariants),
  [What a loop keeps and forgets](#what-a-loop-keeps-and-forgets),
  [Loop forms and exits](#loop-forms-and-exits),
  [Loop termination](#loop-termination)
- [Recursion, induction and termination](#recursion-induction-and-termination):
  [Automatic induction](#automatic-induction),
  [Recursive lemma calls](#recursive-lemma-calls),
  [Termination measures](#termination-measures),
  [Least and greatest predicates, codatatypes](#least-and-greatest-predicates-codatatypes)
- [Definitions](#definitions):
  [Unfolding a function](#unfolding-a-function),
  [Hiding and revealing: `opaque`, `reveal`, `hide`, `{:fuel}`](#hiding-and-revealing-opaque-reveal-hide-fuel),
  [Ghost definitions, constants and functions as values](#ghost-definitions-constants-and-functions-as-values),
  [Modules and exports](#modules-and-exports)
- [Expressions](#expressions):
  [Conditions, `var` in expressions, lambdas](#conditions-var-in-expressions-lambdas),
  [Sequences](#sequences),
  [Sequence equations inside a function](#sequence-equations-inside-a-function),
  [Sets](#sets),
  [Maps](#maps),
  [Multisets](#multisets),
  [Datatypes and tuples](#datatypes-and-tuples),
  [Arithmetic and conversions](#arithmetic-and-conversions)
- [Types](#types):
  [Subset types, newtypes, classes, type parameters](#subset-types-newtypes-classes-type-parameters),
  [Bit-vectors](#bit-vectors)
- [Quantifiers and triggers](#quantifiers-and-triggers):
  [Using a `forall` or `exists` fact](#using-a-forall-or-exists-fact),
  [Choosing the trigger](#choosing-the-trigger)
- [Splitting and budgeting a proof](#splitting-and-budgeting-a-proof)
- [Reading the verifier output](#reading-the-verifier-output):
  [Where an error points, and how many there are](#where-an-error-points-and-how-many-there-are),
  [Goals that were not proved](#goals-that-were-not-proved),
  [Unsafe operations: indexes, lookups, null, division](#unsafe-operations-indexes-lookups-null-division),
  [Termination errors](#termination-errors),
  [Subset types, conversions and initialization](#subset-types-conversions-and-initialization),
  [Frame errors: `reads` and `modifies`](#frame-errors-reads-and-modifies),
  [The budget ran out](#the-budget-ran-out),
  [Rejected before verification: ghost and compiled code](#rejected-before-verification-ghost-and-compiled-code),
  [Rejected before verification: syntax, types, modules](#rejected-before-verification-syntax-types-modules),
  [Warnings (they fail the checker)](#warnings-they-fail-the-checker)
- [Common moves](#common-moves)

## Seeing what the verifier knows

- **Probe with `assert F;`** at a point. It verifies: `F` is known there. It fails: it is not (yet).
  This is the main way to look inside a proof. Delete the probe afterwards, or keep it as a step.
- A passing `assert F;` adds `F` to the context for the lines after it. Probe one fact at a time,
  or one probe can pass only because an earlier one was assumed.
- `tools/guide_sync.py -v dafny ID` runs every experiment in a problem's guide and prints the result.
- "Could not be proved" means the verifier found no proof with what it knows. The statement may
  well be true: look for the missing fact.
- **A later line can help an earlier probe.** The terms of a whole body reach the verifier together.
  For sets `a` and `b`, `assert |a * b| <= |a|;` alone fails, but it passes when
  `assert a == (a * b) + (a - b);` stands after it. So comment out what follows before you trust a probe that passes. In the same way, to
  test whether a step is needed, comment it out.

## Contracts

### Preconditions and postconditions

| Annotation | Changes the | Effect |
|---|---|---|
| `requires P` | context | `P` is known at the start of the method; every caller must prove `P` |
| `requires P` on a function | context | `P` is known in the body and in the function's `ensures`; every application `F(t)`, in code or in specs, must prove `P` at `t` |
| several `requires` clauses | context | each clause is checked for well-formedness knowing only the clauses above it: `requires n <= \|s\|` must stand above `requires s[..n] == t`. In the other order the slice is reported |
| `ensures Q` | goal list | `Q` must hold at every `return` and at the end; callers then know `Q` |
| `ensures Q` on a function | goal list | the body is proved against `Q`, with `Q` already known at the function's own recursive calls (an induction Dafny does by itself). Every use `F(t)` then knows `Q` at `t`, which unfolding the body alone may not give |
| a function `ensures` that its own body does not prove | context | reported at the function, but still assumed at every use `F(t)`. If it contradicts the body, even `false` can be proved from `F(t)`, so lemmas that use `F` can pass for the wrong reason. Fix the function first |
| several `ensures` clauses | context | each clause is checked for well-formedness assuming the clauses above it, so an `ensures` that indexes `F(s)[i]` needs the length `ensures` first |
| `ensures c ==> Q` (guarded postcondition) | goal list | a real goal only on paths where `c` may hold; on the others it holds by itself. With `returns (r: T, ok: bool)`, `ensures ok ==> F` and `ensures !ok ==> G` give each `return` one of the two to prove |
| `ensures A <==> B` | goal list | two goals, `A ==> B` and `B ==> A`, on every path. With a `bool` result (`ensures ok <==> F`), `return true;` needs `F` known there and `return false;` needs `!F`. When `F` is an `exists`, the first needs a witness term and the second a `forall` of the negation, usually from an invariant |
| `ensures P ==> Q` on a lemma, instead of `requires P` | context | the call has no goal for `P`, so it can be made where `P` is unknown. The caller learns `P ==> Q`, and so `!P` where `!Q` is known |
| `method M(ghost g: T, k: int)` (ghost parameter) | context | callers may pass ghost data. Contracts, invariants, asserts and lemma calls may use `g`; compiled code may not read it or branch on it. The code learns about `g` only through a `requires` that ties it to a compiled parameter (`requires g == k`) |
| `returns (r: T, ghost g: U)` (ghost out-parameter) | goal list, context | the `ensures` may mention `g`, for example as a witness for a fact about `r`, and callers learn it. `g` must be assigned on every path; the assignment may read compiled locals. The caller must bind every out-parameter: `var r, g := M(x);` makes `g` a ghost variable, `var r, _ := M(x);` drops it |

### Frames: `modifies`, `reads`, `old`, `fresh`

A **frame** is the set of heap locations a method may write or a function may read.

| Annotation | Changes the | Effect |
|---|---|---|
| `modifies a` | goal list | the method may write `a`; every other existing object must stay unchanged |
| `modifies this` (method of a class) | goal list | the body may write every field of `this`. Callers learn that other objects are unchanged only when they know the objects differ (`c != d`), and they know nothing about the fields of `this` beyond the `ensures`: an unchanged field needs `ensures g == old(g)` |
| `modifies S` with `S: set<C>` or `seq<C>` of objects | goal list | the method may write every field of every object in `S`; callers know an object `o` is unchanged once `o !in S` is known |
| `` reads this`f `` / `` modifies this`f `` (a field frame) | goal list | the frame is one field: the function may read only `f`, the method may write only `f`. Writing another field, or calling a function with a bigger frame, is an error |
| `` modifies S`f `` / `` modifies o`f `` (a field frame on other objects) | goal list | the method may write only field `f` of those objects. Callers know every other field of them, and every other object, is unchanged with no `ensures` |
| a write `o.f := e;` or `b[i] := e;` where `o` or `b` is allocated in the method | goal list | needs no `modifies`: the frame covers only objects that existed when the method started. The same holds for an object a callee returned with `ensures fresh(o)`. Without that `ensures` the write is rejected ("assignment might update an object not in the enclosing context's modifies clause") |
| `reads a` (functions) | goal list | the function may depend only on the objects listed |
| `reads a` (what callers learn) | context | the function's value depends only on the objects listed, so after a write to an object known to be different (`a != b`, or `fresh`) `F(a)` keeps its value. Without `a != b` the two may alias and the value is forgotten |
| `` reads S`f `` (one field of the objects in a set or sequence) | context | a write to another field, even of an object in `S`, keeps the function's value. With `reads S`, a write to any field of an object in `S` forgets the value of a function whose body is hidden |
| `old(e)` | | the value of `e` when the method started (in `ensures` and in the body) |
| `old(e)` in a loop invariant; `old(a[k])` | goal list | still the value at the start of the method, not at the start of the loop. Writes made before the loop count: after `a[0] := a[0] + 1;`, `invariant a[0] == old(a[0]) + i` fails on entry. In `old(a[k])` a local or bound `k` has its current value; only the cell is read in the start state. `old(a[..])[k]` is the same as `old(a[k])` with no step |
| `fresh(b)` | | `b` was allocated during the method, so it differs from every older object |
| `older p` on a predicate parameter | goal list | needed before `exists p :: P(p, …)` over sequences of objects may stand in a predicate body (error without it: "a exists expression involved in a predicate definition is not allowed to depend on the set of allocated references"). It adds a goal to `P`: whenever `P` holds, the objects in `p` are no newer than those in the other arguments (for example because `P` says `p <= q`) |

### Objects, constructors and `Repr`

By convention `Repr` is a ghost field that holds the set of objects an object owns, itself included
(its **footprint**), and `Valid()` is a predicate that says the object is in a consistent state.

| Annotation | Changes the | Effect |
|---|---|---|
| `new C(args)` (constructor call) | context | the constructor's `ensures` hold of the new object and it is fresh; the caller never sees the constructor body, so a field the `ensures` does not mention is unknown |
| the constructor body before `new;` (the whole body if there is no `new;`) | goal list | `this` may only be used to assign its fields: reading a field, even one already assigned, `if v == 0 { … }` on a field, and method calls on `this` are resolution errors. Use the parameters instead, or put the code after `new;`, where the object exists and its fields can be read. Other objects can be read in both parts |
| a field the constructor does not assign | context | its value is unknown at the end of the constructor, not a default: `ensures h == null` fails for `h: C?`, and `ensures s == []` fails for a `seq` field. Assign it, even to `null`, `0` or `[]` |
| a `const` field (`const f: T`, `ghost const f: T`), or a function that reads only `const` fields | context | only a constructor may assign the field. The value stays known across every call and at every loop head, even with `modifies` on its object; no `ensures` or invariant is needed. `old(o.f)` is a warning |
| `ghost predicate Valid()` with `requires Valid()` / `ensures Valid()` (class invariant) | context, goal list | `requires` makes the body of `Valid` known at the start, and `ensures` makes it a goal for the new field values. Each method is checked from any state that satisfies `Valid`, reachable or not. So a clause that is true in every reachable state may still fail, until `Valid` also says why it stays true |
| a strengthening conjunct in an invariant predicate `Inv` (used as `requires Inv(s)` and `ensures Inv(t)` of a step lemma) | context, goal list | it is known of the old state and must be proved again of the new one. An error whose related location is one conjunct can come from an old state that `Inv` allows but no run reaches: add a conjunct about the old state that rules it out |
| `c in Repr && c.Repr <= Repr && this !in c.Repr && c.Valid()` (an owned part `c` in a predicate with `reads this, Repr`) | goal list, context | the order matters: `c.Valid()` first gives "insufficient reads clause to invoke function". `this !in c.Repr` has two uses: a method that writes only `this` keeps `c.Valid()`, and a recursive `Valid()` with `decreases Repr` terminates, because `c.Repr` is then a proper subset |
| `ensures fresh(Repr)` on a constructor (`Repr` is a ghost set of the objects the new object owns) | context | the caller may write every object in `c.Repr` with no `modifies` clause of its own. Without it only `fresh(c)` is known, and `c.f.v := 4` is an error |
| `ensures fresh(Repr - old(Repr))` on a method that modifies `Repr` (the footprint grows only by new objects) | context | every object that joined `Repr` is new. So a `Repr` disjoint from another object's stays disjoint, an old object outside `Repr` stays outside it, and a second call still fits the caller's `modifies`. Without it the second call gives "call might violate context's modifies clause". `Repr := Repr + {n};` keeps the clause only when `n` was allocated in this method. After a call `p.M()` on an owned part `p`, the owner no longer knows `p.Repr <= Repr`, even if nothing was allocated: restore it with `Repr := Repr + p.Repr;` |
| `requires a.Repr !! b.Repr` (`!!`: disjoint sets) | context | no object is in both footprints. After a write or a call that changes only objects of `a.Repr`, a predicate that reads only `b.Repr` (`b.Valid()`) keeps its value. `a != b` is not enough: the two may share an owned object |
| `class {:autocontracts} C { … ghost predicate Valid() { … } }` | goal list, context | Dafny declares `ghost var Repr: set<object?>` and writes the contracts. Constructor: `ensures Valid() && fresh(Repr)`. A method that writes fields: `requires Valid()`, `modifies Repr`, `ensures Valid() && fresh(Repr - old(Repr))`. A query method and every other function: `requires Valid()`. It adds array and object fields to `Repr`, but never updates your own ghost fields. A failed generated `ensures Valid()` is reported at the member's name |

## Statements that add facts

### Assignments, branches and calls

| Annotation | Changes the | Effect |
|---|---|---|
| `x := e;` | context | afterwards `x` equals the value of `e` computed before the assignment; facts about the old value no longer describe `x` |
| `x, y := e1, e2;` (simultaneous assignment) | context | every right-hand side is evaluated before any variable changes, so `x, y := y, x` swaps; `x := y; y := x;` does not |
| `x, y := y, x;` on array (or object) variables | context | the two names trade places and no cell is written: what was known of the array behind `y` now holds for `x`. In a loop see the invariant `{x, y} == {p, q}` under [Invariants](#invariants) |
| `if c { A } else { B }` | context | `c` is known in `A` and `!c` in `B`; each path is checked separately against every `ensures`; after the `if` only what holds on both paths is known |
| `return e;` | goal list | assigns the out-parameter and ends the path, so every `ensures` is a goal at that point. Inside a loop it also leaves the loop, and the invariant is not checked on that pass. Code after `if c { return e; }` knows `!c` |
| `return e1, e2;` (several out-parameters); `return;` in a lemma | goal list | ends the path, so every `ensures` is a goal there, and the code after `if c { …; return; }` knows `!c`. The values go to the out-parameters in declaration order; a path that leaves one unassigned is an error, even for an `int` or a `bool` |
| a method call `M(a, k);` / `r := M(x);` | context | `M`'s `requires` at the arguments become a goal and its `ensures` become known (with `old` meaning just before the call); `M`'s body is never seen. Every fact about an object in `M`'s `modifies` that the `ensures` does not restate is forgotten, other cells of the same array included |
| a call whose `requires` fails | goal, then context | reported at the call (not at the caller's `ensures`), then the `requires` is assumed: a later goal on the path that follows from it is not reported |
| two calls of one method, `var p := M(3); var q := M(3);` | context | each result is known only by its own `ensures`; `p == q` is not known. For a function, `F(3) == F(3)` always holds |
| `var x :- M(args);` (on a failure-compatible type) | goal list | adds an early-return path: if the result `IsFailure()`, the method returns its `PropagateFailure()` and every `ensures` is a goal there (reported at the `:-` line). On the other path `x` is the result's `Extract()` and `M`'s `ensures` are known. The type needs `IsFailure()` and `PropagateFailure()` (written generic `<U>` only when the success type may change), plus `Extract()` for the `var x :-` form; a valueless `:- M();` needs no `Extract()`. Without `IsFailure` the `:-` is a resolution error |
| `var p: C := e;` with `e: C?` | goal, then context | adds the goal `e != null`; afterwards reads through `p` need no null test |
| `ghost var g := e;` | context | `g == e` is known, as for any local, but `g` exists only for the verifier. A snapshot such as `ghost var s := a[..];` names the contents at that point, so later code can compare against it after writes. Compiled code may not read `g` |
| `var x := G(..);` or `var p := L(..);` in a method (`G` a ghost function, `L` a lemma) | context | accepted without the word `ghost`: the local becomes ghost by inference. The error comes later, where compiled code reads it, or where an `if x > 0` on it guards a compiled assignment |

### Arrays and new objects

| Annotation | Changes the | Effect |
|---|---|---|
| `a[k] := v;` (one array cell) | context | `a[..] == old(a[..])[k := v]` is known with no step (`old` when this is the first write). Every other cell keeps its value |
| `a[i], a[j] := a[j], a[i];` (swap of two cells) | context | both cells are read before either is written; every other cell keeps its value, and `multiset(a[..])` is known unchanged. If the two left-hand sides may be the same cell they must get the same value, which a swap does. A plain overwrite `a[i] := a[j]` does not keep the multiset |
| `new T[n]` with no initializer (also `new T[r, c]`) | context | only the length and `fresh` are known. The cells are unknown, not `0` or `false`, so an invariant about untouched cells fails on entry. Write `new T[n](_ => 0)` |
| `b := new T[m, n]`, `new T[m, n]((i, j) => e)`, `b[i, j] := v` (2-D arrays) | context | after `new`: `b.Length0 == m`, `b.Length1 == n` and `fresh(b)`; the cells are unknown unless an initializer gives `b[i, j] == e` at every index. The write adds the goals `0 <= i < b.Length0` and `0 <= j < b.Length1`; afterwards every other cell, in every row, is unchanged |
| `forall i \| R(i) { a[i] := e; }` (aggregate assignment) | context | all writes happen at once, every right-hand side read in the state before the statement; afterwards `a[i] == e` for every `i` in `R` and the other cells are unchanged. No loop or invariant. Two values of `i` that may write one cell with different values are an error |
| `forall i, j \| R(i, j) { m[i, j] := e; }`, `forall o \| o in S { o.f := e; }` (aggregate assignment, other forms) | context | writes exactly the cells `(i, j)` in `R` of a 2-D array, or field `f` of every object in the set `S`, all at once. Every other cell, field and object keeps its value. For the second form the frame `` modifies S`f `` is enough; on a loop that frame also keeps the other fields known |
| `var n := new C(..);` (what it differs from) | context | `n` differs from every object already held in a variable, a sequence or a set. In a loop that collects new objects in `s`, the fact that the elements of `s` are pairwise different still needs an invariant |

### Asserts, hints and lemma calls

| Annotation | Changes the | Effect |
|---|---|---|
| `assert F;` | goal, then context | prove `F` here; afterwards `F` is known |
| an `assert F;` or `ensures` that fails | context | it is reported, then assumed: a later goal on the same path that follows from `F` is not reported. Fix the first error first |
| `assert F by { … }` | goal | prove `F` using the block; the block's own facts stay inside it |
| `assert L: F;` / `requires L: P` (a label) | context | `F` is proved but then hidden: it is not known on the lines after it until `reveal L;`. Leave the label out for an ordinary step |
| `assert s == t;` on sequences | context | compares `s` and `t` element by element (extensionality); afterwards `s == t` is known, so functions of `s` can be rewritten as functions of `t` |
| a lemma call `L(x);` | context | `L`'s `requires` at `x` become a goal; its `ensures` at `x` become known |
| `var r := L(x);` with `lemma L(..) returns (r: T)` | context | `L`'s `requires` at `x` become a goal; its `ensures` about `x` and `r` become known, with `r` naming the value the lemma produced |
| `lemma L(..) returns (r: T) ensures P(r)` (inside the lemma) | goal list | the body must assign `r` on every path, and `P` is checked at the assigned value. This proves "some `r` works" by giving it; the verifier does not search for one |
| `forall x \| R(x) ensures Q(x) { … }` | context | prove `Q(x)` for an arbitrary `x` (the body may call a lemma at `x`), then `∀ x. R(x) ⟹ Q(x)` is known |
| `forall x \| R(x) { L(x); }` (no `ensures`) | context | when the body is a single lemma call, Dafny takes that lemma's `ensures` as the conclusion, so `forall x :: R(x) ==> (L's ensures at x)` becomes known. With more than one statement in the body nothing is concluded (a warning) |
| `forall x \| R(x) { L(x); }` (which terms use it) | context | the conclusion is one quantified fact with a trigger taken from `L`'s `ensures`. A goal without a matching term does not use it. Write `ensures Q(x)` with the term the goal has, or give `L` a named function of `x` as argument, not a `seq(..)` expression |
| `if c { assert P(t); }` or `if c { L(x); }` where the branch contradicts a known fact (proof by contradiction) | context | `false` is known at the end of the branch, so that path is closed and `!c` is known after the `if`. The `assert` puts in the term at which two facts clash. Let `Hi(s, k)` be the predicate `s[k] >= 5`. With `s[c] >= 5` and `forall k :: 0 <= k < a ==> !Hi(s, k)` known, `assert a <= c;` alone fails, and `if c < a { assert !Hi(s, c); }` gives it |
| `calc { e0; { hint } e1; … }` | goal | an equation becomes a chain of steps, each proved separately, with its own hint |
| `calc { e0; <= e1; < e2; }` (inequality steps) | goal | proves the chain `e0 < e2`: the conclusion uses the strongest relation in it. `<=`, `<` and `==` may be mixed, but not with `>=`, `>` ("this operator cannot continue this calculation") |
| a `calc` hint `{ L(x); }` | goal | `L`'s `ensures` is known for that one step only; after the `calc` only its conclusion `e0 op en` is known |
| `reveal f();` | context | the body of an `opaque` function `f` becomes known at this point |

### Witnesses and existence

A **witness** of `exists x :: P(x)` is a value `t` for which `P(t)` holds.

| Annotation | Changes the | Effect |
|---|---|---|
| `var x :\| P(x);` (assign such that) | goal, then context | first the goal `exists x :: P(x)`; afterwards `P(x)` is known and nothing else about `x`. It turns a known `exists` into a name you can use |
| `x :\| P(x);` on a variable declared earlier (no `var`) | goal, then context | as for `var x :\| P(x);`: first the goal `exists x :: P(x)`, then only `P(x)` is known about `x`. Facts about its old value are forgotten |
| `var x, y :\| P(x, y);` (several variables; order of conjuncts) | goal, then context | needs `exists x, y :: P(x, y)`; afterwards `P(x, y)` is known of the named pair and nothing else. `P` is checked from left to right, so write `k <= \|s\| && s[..k] == t`, not the reverse |
| `var x: nat :\| P(x);` (typed witness) | context | without the type, Dafny infers one from the uses, often `int`: then `x >= 0` is not known, although the `exists` was over `nat`, and each use as a `nat` is an error. Repeat the type that the `exists` declares |
| `var x :\| x in B - A;` from `A < B` | goal | fails: the term `B - A` is not known to be nonempty. `var x :\| x in B && x !in A;` succeeds |
| `assert P(t);` before an `exists x :: P(x)` goal (a witness) | context | the verifier never invents a witness: it tries only terms already in the proof. Asserting `P` at a concrete `t` puts the term in, and the `exists` follows. If `P` is a predicate, the assert must mention `P` itself: `assert Small(3);` proves `exists x :: Small(x)`; `assert 3 < 10;` (its body) and `var a := 3;` do not. `assert exists x :: P(x);` is the same goal again. For several variables the asserted terms must supply each one |
| `assert P(t1) \|\| P(t2);` before an `exists x :: P(x)` goal | context | supplies several candidate witnesses at once; in each case the verifier uses the disjunct that holds. `assert P(if c then t1 else t2);` works too |
| `assert n == d * k;` before a goal `exists k :: n == d * k` (a divisibility witness) | context | the factors must stand in the order of the body: with `n == k * d` known, `assert n == k * d;` does not help and `assert n == d * k;` does. From `n % d == 0` with `d > 0`, use the quotient: `assert n == d * (n / d);` |
| a goal `exists x :: P(x)` after a lemma call or an `if` | context | a lemma call whose `ensures` mentions `t` puts its terms into the proof, so `t` is tried as a witness with no `assert P(t);`. An `if s[i] > 20 { … }` before `exists k :: Hot(s, k)` does not help, even when `Hot`'s body is that test: the term `Hot(s, i)` is missing. Test with the call, or add `assert Hot(s, i);` |
| an `exists x :: P(x)` that is already known (from a `requires`, an invariant, an `if` guard) | context | used with no `:\|`: facts in `P` that do not mention `x` are known, and the unnamed value serves as the witness of another `exists`. Write `var x :\| P(x);` only when the proof must name the value, for example to call a lemma at it. To refute a known `exists`, prove `forall x \| P(x) ensures false { … }` |
| facts that prove a `:\|` or an `exists` with no witness step | context | a set known to be nonempty (`s != {}`, `\|s\| > 0`, `\|s\| == 2`) gives `var x :\| x in s;`; a map with `\|m\| == 2` gives `var k :\| k in m;`; `x in s` on a sequence gives `var p :\| 0 <= p < \|s\| && s[p] == x;`; a known `!(forall x :: R(x) ==> Q(x))` gives an `x` with `R(x) && !Q(x)`. A member of `s` does not make `s - {v}` nonempty |
| `if x :\| P(x) { A } else { B }` (binding guard; also `if i, j :\| Q(i, j)`) | context | in `A`, `x` is a fresh name with `P(x)` known (some witness, not the least one), so it can be passed to a lemma; in `B`, `forall x :: !P(x)` is known. Unlike `var x :\| P(x);` it adds no existence goal |
| `if exists x :: P(x) { var x :\| P(x); … } else { … }` | goal list | a case split on an `exists`. In the first branch the `exists` is known, so `:\|` can name a witness and lemmas can be called at it; in the `else` branch `forall x :: !P(x)` is known, and is used at `t` where the term `P(t)` occurs. This opens a disjunction such as `(exists i :: A(i)) \|\| (exists j :: B(j))`: a `:\|` before the split fails, because neither `exists` alone is known. In the same way the path where `if forall x :: P(x)` fails knows `exists x :: !P(x)` |
| `ok := forall x \| x in S :: P(x);`, `if exists i :: 0 <= i < n && P(i)` (quantifiers in compiled code) | context | allowed when the range bounds every variable (a collection, an integer range) and `P` is compiled. Afterwards `ok` equals the formula, so `!ok` gives a failing element |
| a goal `!(forall x :: P(x))`, e.g. `!NoDup(s)`, or `(forall x :: P(x)) ==> R` | goal | an `exists` in disguise: the verifier never searches for a counterexample, so a term where `P` fails must be in the proof. `assert !P(t);` supplies it; restating the goal does not. The other way needs no step: a known `!(forall x :: P(x))` gives `var x :\| !P(x);`, and a known `!(exists y :: Q(y))` gives `!Q(t)` at any `t` you mention |
| a goal `!P(s)` with `P(s)` a `forall i, j` over a sequence or a function | context | the assert must name a concrete pair, as elements of `s` itself: `assert [5, 4][0] > [5, 4][1];`. For `s == h + [x]`, the terms `h[0]` and `x` do not help; `assert (h + [x])[0] > (h + [x])[\|h\|];` does. For a predicate over a function value, name the lambda first: `var f := (y: int) => y + 1; assert f(0) != f(1);` |

### `match`

| Annotation | Changes the | Effect |
|---|---|---|
| `match t { case Leaf => … case Node(l, v, r) => … }` (in a lemma or method) | goal list | one goal per constructor. In each case `t == Node(l, v, r)` is known, so functions defined by `match` on `t` unfold one level, and a lemma call on `l` or `r` is a structural induction hypothesis (they count as smaller). Every constructor that the context does not rule out needs a case |
| `case _`, `case A(..) \| B(..)`, or a constructor left out | goal list | cases are tried from top to bottom, and each knows that no earlier case fit. `case _` is one goal for every constructor not listed, so a forgotten constructor there gives a wrong value and no "missing case" error. In `A \| B` it is known that `d.A? \|\| d.B?`. No field has a name in these cases: a step that needs a field goes in a case of its own. Without `case _`, a constructor may be left out only when the context rules it out (`requires t != Leaf`), else "missing case in match statement" |
| `match (a, b) { case (Leaf, _) => … case (_, Leaf) => … … }` (match on a pair) and nested patterns `case Node(Node(x, k, y), m, z)` | goal list | one goal per case. In a case every constructor in its pattern is known, so functions that match on `a`, `b` or an inner field unfold. A closing `case _` after `(Leaf, Leaf)` knows `!(a.Leaf? && b.Leaf?)`, but not `a.Node?`. A pair with no case is reported as `_#Make2(x, y)`, Dafny's name for `(x, y)` |
| `match F(x) { case C(v) => … }` (match on a call) | context | in the case `F(x) == C(v)` is known, so a function that matches on `F(x)` unfolds, and so is the condition under which `F` returns that constructor |
| `match` without braces, followed by more statements | goal list | the last case runs to the end of the enclosing block, so the statements after it run only in that case. There is no syntax error, only a later failing goal. Write `match e { … }` when anything follows |

### Ghost code

**Ghost** code exists only for the verifier; the compiler removes it.

| Annotation | Changes the | Effect |
|---|---|---|
| an `if` or loop whose guard is ghost (it reads a ghost value or `old(…)`, or calls a `ghost predicate`) | goal list | the whole body becomes ghost code: it may assign ghost variables, but not compiled variables or array cells, and it may not `return`. These are errors before verification. A local is also ghost when its initializer is (`var k := d.g;`, `var c := GhostF(x);`), so a test on it does the same. Use a compiled `predicate`, or drive the loop with a compiled counter |
| a `method` or `ghost method` used as a proof | goal list | proved like a lemma, but Dafny never applies automatic induction to it: the induction hypothesis comes only from a written recursive call. Methods may call it, lemmas may not ("in a lemma, calls are allowed only to lemmas") |

## Loops

### Invariants

| Annotation | Changes the | Effect |
|---|---|---|
| `invariant J` | goal list | three goals replace the loop: `J` before the first pass, `J` kept by one pass (assuming `J` and the guard), and the code after the loop from `J` and the negated guard. Facts about variables the loop changes are forgotten unless they are in `J` |
| a bound invariant `i <= a.Length` (well-formedness) | goal list | every index inside an invariant must be in range wherever the invariant is assumed, including after the last pass. An invariant reading `a[k]` for `k < i` needs the bound, or it fails on itself; a guarded form `i < \|s\| ==> P(s[i])` needs none |
| several `invariant` clauses (their order) | goal list | each is checked for well-formedness knowing only the invariants above it. Put `0 <= i <= \|s\|` before an invariant that contains `s[i..]` or `s[k]` for `k < i`, and `Ok(x)` before one that applies a function that requires `Ok(x)`. The other order fails even though the bound is written |
| `invariant c ==> J` (guarded invariant) | goal list | `J` must hold on entry and be kept only where `c` holds; after the loop `J` is known only where `c` is still known. `invariant k > 0 ==> cur == F(k - 1)` says nothing before the first pass, where `F(k - 1)` is not defined for `F(n: nat)`. Without the guard: "this loop invariant could not be proved on entry" and "value does not satisfy the subset constraints of 'nat'" |
| `invariant r + F(s[i..]) == F(s)` (remaining work) | goal list | the form that fits an `F` that peels off the first element: `F(s[i..])` unfolds to `s[i]` and `F(s[i + 1..])`, so one pass, entry and exit need no step, and at `i == \|s\|` it gives `r == F(s)`. For an accumulator function: `invariant Fo(acc, s[i..]) == Fo(init, s)`. The prefix form `r == F(s[..i])` is not kept without a lemma about `F(q + [x])` |
| `invariant b <==> exists k :: 0 <= k < i && P(s[k])`; `invariant r <==> forall k :: 0 <= k < i ==> P(k)`; `invariant g == set k \| 0 <= k < i && P(k) :: F(k)` (accumulators) | goal list | kept with no step by `b := b \|\| P(s[i])` or a branch that sets `b`, by `r := r && P(i)`, and by `g := g + {F(i)}` when `P(i)`. At `i == 0` the right sides are `false`, `true` and `{}` |
| `invariant t == F(s[..i])` with `F` a set comprehension over the elements or positions of its argument | goal list | kept by `t := t + {…}` with no step, and `F(s[..\|s\|]) == F(s)` is known after the loop. A recursive `F` needs asserts for both (see Common moves) |
| `invariant {x, y} == {p, q}` (references a loop swaps) | context | `x` and `y` are `p` and `q` in one order or the other. So a write through `x` stays inside `modifies p, q`, and `p != q` gives `x != y`. The form `(x == p \|\| x == q) && (y == p \|\| y == q)` does not give `x != y` |
| a loop that calls `o.M()` with `requires o.Valid()` | goal list | `o.Valid()` is forgotten at the loop head, so it must be an invariant even though `M` ensures it. If the footprint may grow, also `invariant fresh(o.Repr - old(o.Repr))` |
| `invariant forall k :: 0 <= k < \|s\| ==> fresh(s[k])` | goal list | `fresh` counts from the start of the method, not of the pass. For a sequence of objects that the loop builds, the fact is forgotten at the loop head unless it is an invariant |

### What a loop keeps and forgets

| Annotation | Changes the | Effect |
|---|---|---|
| facts Dafny infers about a loop (no annotation) | context | with no invariant Dafny still knows two kinds of fact at the loop head. Constant bounds on a variable changed only by adding constants: `i >= 0` for `i := 0` counted up, `i >= 5` for `i := 5` counted up, even when another counter drives the guard. And the loop's (guessed) measure is at most its value on entry: `p := 1; while p < n { p := 2 * p; }` gives `p >= 1`, and `i := n; while i > 0 { i := i - 1; }` gives `i <= n`. So such an invariant can be silently redundant. A `p` doubled in a loop driven by another counter gets no bound, and the bound from the guard (`i <= a.Length` after `while i < a.Length`) is never inferred |
| the order in a guard: `k > 0 && !P(k)` against `!P(k) && k > 0` | context | both terminate, but Dafny infers that `k` stays at most its start value only when the comparison comes first. In the other order write `invariant k <= n` |
| `decreases e` on a loop (a fact it gives) | context | at the loop head and after the loop `e` is known to be at most its value on entry, as with a guessed measure: `decreases \|s\| - next` gives `next >=` its value before the loop, with no invariant |
| a loop variable of type `nat` (or another subset type) | context | `c >= 0` is known at every point, loop heads included, with no invariant, so after `while c > 0` it gives `c == 0`. Every assignment to `c` adds the goal that the value is `>= 0`. With `var c: int := n;` the loop forgets the bound unless it is an invariant |
| two loops one after the other | context | facts about a variable that the second loop never assigns stay known inside and after it, with no invariant. One assignment in its body, even `x := x + 0`, forgets them at that loop's head |
| a nested loop | context | the inner loop forgets only what it changes: outer facts about variables it does not assign survive, but if it writes an array, every cell is forgotten unless the inner loop restates the outer invariant. The miss is reported on the outer invariant |
| `r := r.(f := e);` in a loop (`r` a datatype value) | context | the loop assigns the whole of `r`, so its other fields are forgotten too: add `invariant r.g == r0.g`, where `r0` is `r` before the loop |
| a loop inside a method with `modifies a` | | the loop may write `a`; arrays allocated in the method may be written too |
| a loop that writes an array | context | if the loop body writes the heap, at the loop head Dafny forgets every cell of every array the loop may modify. Without a loop `modifies` that is every array in the method's `modifies` and every array allocated in the method, including ones the loop never writes: a `b[0] := 7` before a loop that writes only `a` is forgotten even with `a != b`. So the cells the loop does not write need their own invariant (`forall k :: … ==> a[k] == old(a[k])`), or the loop needs a `modifies`. A loop that writes nothing and calls no method or lemma keeps everything |
| a write or an assignment followed by `break` or `return` | context | that path does not come back to the loop head, so nothing is forgotten because of it. With `if a[i] == x { a[i] := 0; return; }`, `a[..] == old(a[..])` is known in every pass with no invariant; with `if a[i] == x { j := i; break; }`, `j` keeps its value from before the loop. A write after which the loop goes on, even `a[i] := a[i];`, makes the loop forget every cell |
| a loop that writes fields of an object | context | as for arrays: the loop head forgets every non-`const` field of every object the loop may modify, also fields it never writes and objects allocated earlier in the method. Restate them as invariants, or narrow the loop's frame: `` modifies this`f `` keeps the other fields of `this`, `modifies d` keeps all fields of other objects. A loop that writes `k.d[i]`, with `k` allocated in the method, even loses the array field: add `invariant fresh(k.d) && k.d.Length == n` or `modifies k.d` |
| a lemma or method call in a loop body | context | Dafny then treats the loop as one that may write the heap, even if the callee writes nothing: cells of arrays allocated in the method, or listed in its `modifies`, are forgotten at the loop head. `modifies {}` on the loop keeps them; so does an invariant |
| `modifies x` on a loop | goal list | the loop may write only `x`; every other array, including arrays allocated earlier in the method, keeps its contents across the loop. Without it those arrays' contents are forgotten |

### Loop forms and exits

| Annotation | Changes the | Effect |
|---|---|---|
| `for i := lo to hi` | context | in the body `lo <= i < hi` is known; after the loop the invariants hold at `i = hi`; `i` exists only inside |
| `for i := lo to hi` (goals) | goal list | adds the goal `lo <= hi` before the loop; at the loop head `lo <= i <= hi` is known with no invariant |
| `for i := hi downto lo` | context | adds the goal `lo <= hi` before the loop. `i` runs from `hi - 1` down to `lo`: in the body `lo <= i < hi`, because `i` has already been decreased. The invariants are proved at `i = hi` on entry and hold at `i = lo` after the loop |
| `while true` | goal list | there is no guard to guess a measure from, so `decreases e` is needed. The loop is left only by `return` or `break`: with only `return`s the code after the loop is unreachable (`assert false;` passes there), and every `ensures` is proved at the `return`s. After a `break`, the state at the `break` is known |
| `while exists i :: 0 <= i < \|s\| && P(s[i])`, `if exists …` | context | the `exists` is known at the start of the body, so `var i :\| 0 <= i < \|s\| && P(s[i]);` succeeds there. After the loop, or in the `else`, its negation is known as a `forall`. Dafny guesses no measure for such a guard. In compiled code the range must bound the variable, and a ghost `P` turns the body into ghost code |
| `break` | context | the loop gets a second exit: after it, either the invariants and the negated guard hold, or the state at the `break`. The invariant is not checked at a `break`, so a wrong `break` shows up as a postcondition (or later assertion) error |
| a `for` or `while` loop in a lemma | goal list | allowed, with the same goals as in a method. The loop is ghost and only builds a proof: with an invariant `R(i)` it is an induction on `i`, and the body supplies the step from `R(i)` to `R(i + 1)`. `invariant forall j: nat :: j <= k ==> P(j)` proves a `forall` one point at a time; with `returns (i: nat)` the loop can search for a witness |

### Loop termination

The **measure** is the value that `decreases` names: it must go down on every pass.

| Annotation | Changes the | Effect |
|---|---|---|
| `decreases e` | goal list | every pass (or recursive call) must make `e` smaller and keep it bounded below. Dafny guesses it for most loops and recursions |
| no `decreases` on a loop (the guessed measure) | goal list | Dafny guesses a measure from a comparison guard (`i < n` gives `n - i`). For a guard such as `x > 0 \|\| y > 0` or `m % 2 == 0` it guesses none; write `decreases e` |
| no `decreases`, and a guard that is not `<`, `<=`, `>` or `>=` | goal list | from `i != n` on integers Dafny guesses the distance between them: `while i != n` with `i := i + 1` passes with `invariant i <= n` and fails without it. From `s[i] != x`, `x in m` or a predicate call `More(i, n)` it guesses none: write `decreases \|s\| - i`. While termination fails, other errors can stay hidden, such as a missing invariant that shows only at the postcondition |
| no `decreases`, and a guard `A && B` | goal list | the guess is a tuple with one component per comparison, in the order written, compared lexicographically: a pass must lower one component and leave those before it unchanged (or lower an earlier one). `while i < a.Length && a[i] < key` with `i := i + 1` passes. `while 0 <= i < a.Length` does not, because its first component `i - 0` goes up: move `0 <= i` to an invariant, or write `decreases a.Length - i`. A boolean conjunct (`!done && i < n`) does no harm |
| no `decreases`, and a guard `r != {}` (also `\|r\| > 0`, `r != []`, `r != multiset{}`) | goal list, context | Dafny guesses `r` itself (or its size), so a loop that removes an element each pass (`var x :\| x in r; r := r - {x};`, or `r := r[1..];`) needs no `decreases`. A set gets smaller when it becomes a proper subset, and the measure is at most its entry value: after `r := s`, `r <= s` is known in the loop with no invariant. With a written `decreases \|r\|` only `\|r\| <= \|s\|` is known |
| `decreases e1, e2` on a loop | goal list | each pass must lower the pair lexicographically: `e1` goes down (then `e2` may grow), or `e1` stays and `e2` goes down. Needed when some pass leaves the guard's variable unchanged: Dafny's guess from `x > 0` is `x` alone |
| `decreases e` with a ghost `e` | goal list | allowed on a compiled loop: the measure is never run. It may be a ghost parameter, a ghost local or a call of a ghost function |
| `decreases S` with `S` a set (loop or recursion) | goal list | the measure goes down when the new set is a proper subset (`S' < S`). At a loop head `S` is known to be a subset of its value on entry. `decreases \|S\|` is weaker: `\|S'\| < \|S\|` does not follow from `S' < S` with no step |
| `decreases if p == null then {} else p.Repr` (walk along pointers) | goal list | the footprint shrinks to `{}` at the end of the chain. Dafny guesses no measure for the guard `p != null`, and `decreases p` fails, because a move from one non-null reference to another does not go down |
| a work-list loop `while h < \|w\|` whose body advances `h` and may append to `w` | goal list | the guessed measure `\|w\| - h` does not go down when a pass does both. Write `decreases n - h` with `invariant \|w\| <= n`, where `n` bounds the total number of items; without that invariant the error is "decreases expression must be bounded below by 0 at end of loop iteration" |
| `decreases *` on a loop | goal list | removes the loop's termination goal. It is allowed only in a method that is itself declared `decreases *`, and every caller of that method must be `decreases *` too |

## Recursion, induction and termination

### Automatic induction

| Annotation | Changes the | Effect |
|---|---|---|
| automatic induction (a lemma with no attribute) | context | Dafny inducts on the lemma's parameters by itself, so a simple inductive lemma verifies with an empty body. A lemma with no parameters (`ensures forall n :: P(n)`) gets no induction, and its empty body fails |
| automatic induction and the measure | context | Dafny assumes the lemma's `ensures` at every argument that is smaller under the lemma's `decreases`, for all values of the other parameters. A lemma about a function that counts up, or whose first parameter changes in the recursion (`Run(st + log[0], log[1..])`), gets no useful hypothesis from the default measure: the empty body fails with "a postcondition could not be proved", not with a termination error. Write the function's own measure on the lemma (`decreases \|s\| - i`, `decreases \|log\|`), or put the shrinking parameter first |
| automatic induction on a fixed accumulator | context | the hypothesis covers every value of a parameter but only the given value of a constant. `ensures F(l, 0) == Len(l)` fails with an empty body; the general `ensures F(l, acc) == acc + Len(l)` verifies, and one call at `acc = 0` gives the first |
| what automatic induction does not find | context | an empty body can fail although one written recursive call proves the lemma. Measured cases: a step down an index (`L(s, k - 1)` for a fact about `s[k]` when only neighbours are related); a sequence built at its end (`Rep(c, n + 1) == [c] + Rep(c, n)`); a sequence that is a field of a parameter (`Sum(b.xs) >= 0`: state it for any sequence and call it at `b.xs`); the partner in a pair of mutually recursive lemmas |
| automatic induction without the sequence equations | context | it supplies the hypothesis, not the extensionality steps. `Sum(a + b) == Sum(a) + Sum(b)` fails with an empty body and verifies with only `assert a + b == b;` (case `a == []`) and `assert (a + b)[1..] == a[1..] + b;`, with no recursive call |
| `{:induction false}` (on a `lemma`, `least lemma` or `greatest lemma`) | context | turns off Dafny's automatic induction: the lemma's own `ensures` at smaller arguments is no longer assumed, so the induction hypothesis is known only where the body calls the lemma on a smaller argument (for a `greatest lemma`, the co-inductive hypothesis at a smaller depth, e.g. `L(s.tl)`). A spec lemma Dafny would prove by itself carries it, so the stub `{ }` fails. A guide lemma whose step is a recursive call carries it too: without it the call is redundant and guide_sync reports the step as not needed |
| `{:induction false}` (its reach) | context | it covers only the lemma it is on. A helper lemma with the same statement and no attribute is still proved by automatic induction, and the marked lemma can call it |
| a written recursive call without `{:induction false}` | context | Dafny's own induction hypothesis is added on top of the call. The call may then be redundant, and the extra facts can make a correct proof, even one that is no induction, end in "Verification out of resource". With `{:induction false}` a missing step is more often reported as an ordinary error |
| `{:induction x, y}` or `{:induction}` on a lemma | context | asks for automatic induction (on the listed parameters), as with no attribute: a simple inductive lemma verifies with an empty body |
| `assert forall t: T {:induction} :: Len(t) >= 0;` (on a quantifier; `Len` a recursive function) | goal | the `forall` is proved by automatic induction on its bound variable, even inside a lemma marked `{:induction false}`. Without the attribute the same `assert` fails, also in an unmarked lemma. The recursive function must stand in the `forall` itself: with `P(t)`, where `P` is a non-recursive predicate with the body `Len(t) >= 0`, the attribute does not help |

### Recursive lemma calls

| Annotation | Changes the | Effect |
|---|---|---|
| a recursive lemma call `L(n - 1);` / `L(s[1..]);` | context | the induction hypothesis: `L`'s `ensures` at the smaller argument becomes known. It also adds a termination goal: the argument must be smaller under `L`'s `decreases` |
| a recursive lemma call when the lemma has a `requires` | goal list | the `requires` at the smaller argument is a goal at the call. If it can fail there (`k <= n - 1` when `k == n`), put the call under a case split and treat the edge case alone |
| a recursive lemma call that changes another argument, `L(acc + s[0], s[1..]);` | context | the induction hypothesis holds only at the arguments passed, so pass the value the function passes on. `L(acc, s[1..])` is accepted but does not prove the step. A lemma stated only for the starting value (`acc == 0`) has no usable hypothesis: state it for every `acc` |
| a second `ensures` on a recursive lemma | goal list, context | one more goal, but also one more fact at every recursive call. A conclusion that is not inductive alone may pass next to it |
| `L(s[1..])` or `L(s[..\|s\| - 1])` for a predicate on neighbours (`s[i - 1] <= s[i]`) | context | drop the end that the claim names. For "the last is the largest", `forall k :: 0 <= k < \|s\| ==> s[k] <= s[\|s\| - 1]`, recurse on `s[..\|s\| - 1]`, whose last element is a neighbour of the dropped one; `s[1..]` fails. For "the first is the smallest" recurse on `s[1..]`; `s[..\|s\| - 1]` fails |

### Termination measures

| Annotation | Changes the | Effect |
|---|---|---|
| no `decreases` on a function or lemma (the default measure) | goal list | the measure is the parameters in order, compared lexicographically: `L(m, n - 1)` and `L(m - 1, n + 5)` pass, `L(m + 1, n - 1)` does not. A datatype parameter gets smaller only to a value structurally inside it (a field, or a field of a field); a sequence only to a slice of itself (`s[1..]` and `s[..\|s\| - 1]` count; `[7] + s[2..]` does not even though it is shorter, so write `decreases \|s\|`) |
| slices as the smaller argument (default measure) | goal list | any slice known to be strictly shorter counts: `s[k..]` with `k >= 1`, and `s[..m]`, `s[m + 1..]` with `m := \|s\| / 2`. If `k == 0` is possible, termination is an error |
| an argument that goes up, `L(n, 2 * k)`; a method on a linked object, `next.M(x)` | goal list | both fail under the default measure. For the first write `decreases n - k`, with `k < n` and `k > 0` known at the call. For the second the object is not in the measure: write `decreases Repr` |
| a changing parameter before the shrinking one, `F(st, s) = F(Step(st), s[1..])` | goal list | the default measure compares `st` first, so termination fails. Write `decreases s` or `decreases \|s\|`. Under `decreases s` a value built from slices (`s[1..]`, `s[..i] + s[i + 1..]`) counts as smaller; one with an element display (`[s[0]] + s[2..]`) does not and needs `decreases \|s\|` |
| parameters the default measure leaves out | goal list | a codatatype value, and a parameter whose type is a function type, a type parameter `T` or an abstract type of the parent module, are not compared: `F(s: Stream, k: nat)` is measured by `k`, and `L(q', n - 1)` passes for `q: S` (a type parameter) with any `q'`. An `int`, `nat` or set parameter counts. A codatatype value written in `decreases` never goes down |
| `L(S - {x});`, `F(m - {k})`, `F(t.kids[k])` (sets, maps, lookups) | goal list | `S - {x}` with `x in S` and `m - {k}` with `k in m` count as smaller, with no `decreases`. So does a datatype value stored in a map or sequence field of `t`, when `k in t.kids` is known |
| `datatype T = T(v: int, kids: seq<T>)` (nested through a sequence) | goal list | an element of `t.kids` counts as smaller than `t`, and `ts[0]` and `ts[1..]` as smaller than `ts`. So a pair `F(t)` calling `FAll(t.kids)`, and `FAll(ts)` calling `F(ts[0])` and `FAll(ts[1..])`, needs no `decreases` |
| `decreases Repr` on a recursive `Valid()` over objects | goal list | each call `next.Valid()` needs `next.Repr` to be a proper subset of `Repr`: `next.Repr <= Repr && this !in next.Repr` with `this in Repr`, written before the call. With `reads this, Repr` it can be left out, because the default measure starts with the `reads` frame |
| `decreases e1, e2` (functions and lemmas) | goal list | every recursive call must lower the tuple lexicographically: `e1` goes down, or `e1` stays and `e2` goes down. The `int` component that goes down must be `>= 0` in the caller; the value passed may be negative (`decreases x` with `if x < 0 then 0 else G(x - 1)` verifies). Components after it are unconstrained |
| a mutually recursive group (functions or lemmas that call each other) | goal list | every call inside the group compares the caller's measure with the callee's, so all members need matching measures. If one member has `decreases n - i` and its partner keeps the default (the parameters), the calls fail in both directions |
| `ensures Q` on a recursive function, at a nested call `F(F(x))` | goal list | the outer call's termination goal may use `Q` for the value of the inner call. Without a `Q` that bounds that value: "decreases clause might not decrease" |
| `L(x); e` in a function body (termination) | goal list | `L`'s `ensures` is also known in the termination checks of the recursive calls inside `e`. This is how to show that a measure shrinks when unfolding alone does not (an `opaque` size, a value rebuilt by another function) |

### Least and greatest predicates, codatatypes

A **codatatype** is like a datatype whose values may be infinite, such as an endless stream.

| Annotation | Changes the | Effect |
|---|---|---|
| `least predicate P(x) { rules }` | context | `P(x)` holds when finitely many uses of the rules reach `x`. The verifier unfolds it about two levels by itself, so a longer derivation needs a stepping-stone `assert P(mid);`. A negative fact `!P(a)` comes from unfolding only when the unfolded body is false outright (`!P(-1)` for `P(n) = n == 0 \|\| (n > 0 && P(n - 1))`). When unfolding only leads to more `P` terms (`!Ev(1)` for `Ev(n) = n == 0 \|\| Ev(n - 2)`), it needs a least lemma |
| `least lemma L(x) requires P(x) ensures Q(x)` | context | an induction on the derivation of `P(x)`: the body may call `L` on the premise of the rule that fired, even on an `int` argument with no `decreases`, and the call adds `Q` there. A plain `lemma` recursing on an `int` fails its termination goal instead |
| `codatatype` with a self-call directly inside a constructor (`Up(n) = Cons(n, Up(n + 1))`) | goal list, context | the call makes no termination goal, so the value may be infinite. A self-call anywhere else must terminate. Where `Up(n)` occurs it unfolds about two levels: `Up(n).tail.tail == Up(n + 2)` yes, three tails no |
| `greatest predicate P(s) { H(s) && P(next(s)) }` | context, goal | `P(s)` holds unless finitely many unfoldings reach something false. A known `P(s)` unfolds about two levels (it gives `P` two steps on, not three), and `!P(s)` follows by unfolding when the failure is that close. As a goal on a value that never ends it is never proved by unfolding: only `H(s)` is, and the `P(next(s))` part needs a `greatest lemma` that calls itself. A plain `lemma` that recurses on the tail (`L(s.tl)`) fails its termination goal |
| `greatest lemma L(x) requires I(x) ensures P(F(x)) { L(y); }` | goal list | proves `P` for every hidden depth at once. A call `L(y)` gives `P(F(y))` one level down, with no `decreases`, so `F(y)` must be the tail of `F(x)` (the next state). `I` is known in the body and `I(y)` is a goal at the call, so `I` must be an invariant and not only a start condition; if it fails there ("a precondition for this call could not be proved"), generalize `I`. A call at the same `x` helps only if the value repeats. Without `{:induction false}` an empty body may verify |
| `greatest lemma L(x) ensures s == t` (codatatype values) | goal list | the heads must be equal, and the tails equal one level down, which a call at the arguments of the two tails gives. When that is missing, the related location is the constructor in the `codatatype` declaration. The other way: an ordinary lemma by induction on `k` for `s ==#[k] t` (equality up to depth `k`), then `forall k: nat ensures s ==#[k] t { L(k); }` gives `s == t` |
| `s ==#[k] t` (prefix equality on codatatypes, `k: nat`) | goal | "equal down to depth `k`": `==#[0]` always holds, and for `k > 0` it means equal heads and `s.tl ==#[k - 1] t.tl`. The verifier unfolds about two levels by itself (`#[2]` yes, `#[5]` no). `s == t` gives it for every `k` |
| `P#[k](x)` (prefix predicate, `k: ORDINAL`) | context | for a `greatest predicate`, "the first `k` unfoldings hold"; for a `least predicate`, "derived in at most `k` steps". Inside a least or greatest lemma the hidden depth is named `_k`. For a greatest `P`, `P(x)` gives `P#[k as ORDINAL](x)` for every `k: nat`, but having it for every `nat` does not give `P(x)` back |

## Definitions

### Unfolding a function

| Annotation | Changes the | Effect |
|---|---|---|
| a function or predicate body (not `opaque`) | context | `F(t)` equals the body at `t` wherever it appears. On a symbolic argument a recursive function unfolds about two levels by itself: `Pow2(i + 2) == 4 * Pow2(i)` yes, `Pow2(i + 3)` no, so add a stepping-stone `assert`. On a literal argument it unfolds further, but not without limit: `Pow2(10) == 1024` verifies, while `Pow2(15) == 32768` and `Sum(15) == 120` do not |
| a recursive function on a literal sequence, or with a literal step count | context | when `F` peels off the first element, `F([3, 4, 5, 6])` is computed with no step; so is `Hop(s, u, 6)` with `decreases k`, for symbolic `s` and `u`. Known only as `s == [3, 4, 5]`, it unfolds about two levels: assert `F([3, 4, 5]) == 12` on the literal first. A number known as `k == 6` counts as the literal; one that needs arithmetic (`k == m + 3` with `m == 3`) does not. When `F` peels off the last element, even a literal needs each level: `assert [1, 2, 3][..2] == [1, 2]; assert [1, 2][..1] == [1];` |
| a recursive function on a written sequence of variables, `Sum([x, y])` | context | not computed by itself: `Sum([x]) == x` verifies, `Sum([x, y]) == x + y` does not. Build it from the last element back: `assert Sum([y]) == y;`, then `assert Sum([x, y]) == x + y;`. Asserting only the slice equation `[x, y][1..] == [y]` is not enough |
| a recursive function at the end it does not peel | context | `Sum(a, b)` defined from `Sum(a, b - 1)` unfolds only at `b`; `Sum(a, b) == f(a) + Sum(a + 1, b)` needs an induction lemma |
| a recursive call whose argument is an `if` | context | `F(if v < 2 then 0 else v - 2)` stops the full unfolding on literals after a few levels: small arguments may still compute, `F(10)` is unknown. Put the split in the branches, `if v <= 1 then … else F(v - 2)`, and `F(10)` computes |
| a recursive predicate on a nested value or on linked objects | context | from `P(t)` the verifier knows `P` about two levels down: `P(t.l.l)` from `P(t)`, `a.next.next.Valid()` from `a.Valid()` (non-null links). Three levels down is not known: `assert P(t.l.l);` opens the next level |
| the body of a `predicate` or `function` (well-formedness) | goal list | the body is checked once, for all arguments, without the `requires` of the lemmas that use it. Every index, map lookup and destructor must be safe from its own `requires` and from the conjuncts to its left: write `0 <= i < \|m\| && m[i] == 0`, and `next in Repr` before `next.Repr` under `reads this, Repr` |
| one conjunct per line with a leading `&&`; one `forall` per fact | | no change in meaning. The related location of a failing goal names the line of the conjunct, or the whole `forall`, so separate ones show which fact failed |

### Hiding and revealing: `opaque`, `reveal`, `hide`, `{:fuel}`

| Annotation | Changes the | Effect |
|---|---|---|
| `opaque function F` | context | `F`'s body is not known anywhere outside a `reveal F();`, not even on literals; only its signature and `ensures` |
| an `opaque` function at equal arguments | context | from `a == b`, `F(a) == F(b)` is known with no `reveal`; so is `F(k / 4 * 4 + k % 4) == F(k)`. Only the body is hidden. The same rules hold for an `opaque predicate`: without `reveal`, not even `P(4)` is known |
| `opaque function F() reads this` after a write to `this` | context | a function that is not opaque is recomputed from the fields, so writing a field that its body does not use keeps its value even if `reads` is too wide. For an opaque function only the `reads` clause counts: after `b := 5;` its value is forgotten, unless the frame is narrow (`` reads this`a ``) |
| `reveal F();` (its reach) | context | the body is known on every path after the `reveal`: it is a fact added along the control flow, not scoped to a block. After `if b { reveal F(); }` it is known only where `b` held, so not after the `if`, but a reveal in both branches, or in a bare `{ … }` block, is known afterwards. It does not escape an `assert … by { reveal F(); }` or a `calc` hint. A lemma that reveals passes only its `ensures` to callers |
| `hide *;` / `hide F;`, then `reveal F;` | context | from the `hide` on, the bodies of all functions (or of `F`) are unknown, also for functions that are not `opaque`; signatures, `ensures` and facts asserted earlier stay. `reveal F;` gives one back. Write it at the top level after the `hide`: unlike the `reveal` of an `opaque` function, one inside a `{ … }` block, or in both branches of an `if`, is not known after that block. Hide before the first use: after `assert F(3) == 4; hide F;` the body of `F` is still known, at every argument |
| `{:fuel F, k}` on a lemma, or `assert {:fuel F, k} …;` | context | inside that lemma (or for that `assert`) calls of the recursive function `F` on symbolic arguments unfold `k + 1` levels instead of 2: `F(n + 3)` against `F(n)` needs `k = 2`, `F(n + 4)` needs `k = 3`. A plan of several steps cut at a symbolic point may need one more, so measure the least `k`. The attribute goes between `lemma` and the name; for a fixed header, put it on a helper lemma. High values make every query larger |

### Ghost definitions, constants and functions as values

| Annotation | Changes the | Effect |
|---|---|---|
| `ghost predicate` / `ghost function` | | usable only in specifications (`requires`, `ensures`, `assert`, invariants, lemmas, ghost code); a call from compiled code is a resolution error. Needed when the body quantifies over an unbounded type |
| `datatype D = D(x: T, ghost g: U)` (ghost field) | | specs, lemmas and ghost code use `d.g` like any field. Compiled code may build `D(e, h)` and `d.(g := h)` with a ghost `h`, but may not read `d.g`. `D` loses `==` in compiled code, so `set<D>` and `multiset<D>` are rejected there too: make the variable or field that needs equality `ghost` |
| `const C: T := e` (module level) | context | `C == e` is known wherever `C` is used, so `C > 0` and `x % C` need no step. Without `:= e` nothing is known about `C` but its type |
| `f(x)` with `f` a function value (parameter, datatype field; type `A -> B`) | context | of an unknown `f` only its `requires` facts and `f(a) == f(b)` for `a == b` are known. At a call with a named function or a lambda, a `requires` about `f` becomes a goal, proved from its body, which unfolds at each application by itself. A lambda applied to a value is computed: `(x => x + n)(3)`, also when a function returns the lambda or a `const` datatype value holds it |
| equality of functions: a named function against a lambda with the same body | context | not known: `x => g(x)` is not known equal to `g`, `forall x :: f(x) == g(x)` does not give `f == g`, and `Count(InN, s) == Count(c => c > 3, s)` fails even when `InN(c) == (c > 3)` is known. Use the same named function everywhere. A witness for `exists g: A -> B :: …` must also be written out and applied once |

### Modules and exports

| Annotation | Changes the | Effect |
|---|---|---|
| `export provides F, L reveals G` (module export set) | context | in importing modules a provided function `F` has only its signature and `ensures` (its body is hidden), a provided lemma `L` gives its `ensures` when called, and a revealed `G`'s body is known |
| `export provides T` for a datatype `T` | context | importing modules can only name, pass and compare values of `T`; constructors, fields and `match` are resolution errors. `reveals T` makes them usable. A function that is only provided cannot be opened: `reveal M.F();` has no effect, and is an error ("cannot reveal 'F'") when `F` is `opaque` |
| `export provides C.M, C.V reveals C` (a class) | context | importing modules see the class, its constructor and the provided members with their contracts. Bodies stay hidden, even of a predicate `Valid()`, and fields cannot be named |
| `import X = M`, `` import X = M`E `` | context | with no export set in `M` everything is visible, bodies included. The backtick form picks export set `E`, and only what `E` provides or reveals is known. If `M` has only named sets, a plain `import X = M` gives "no default export set declared in module: M" |
| `abstract module A { function F(x: T): U ensures Q }` (no body) | context | in `A`, and through `import B : A`, only the `requires` and `ensures` of `F` are known. Lemmas proved there use the contracts alone, are proved once, and hold in every refining module |
| `module B refines A { … }` (also `replaces A`) | goal list | every body given in `B` is checked against the contract in `A`; the error is at the body in `B`, the related location is the `ensures` in `A`. In `B` the bodies are visible. `B` must keep the parameter names and may not add a `requires` ("a refining function is not allowed to add preconditions"). A function or lemma that gets no body in `B` stays unknown or assumed there, even when `B`'s bodies make it false: a warning, or nothing at all if it is marked `{:axiom}` |
| `abstract module A { const N: int … }`, `module B refines A { const N: int := 5 }` | context | lemmas in `A` know only the type of `N`, so a bound is a `requires`. In `B` the value is known. A function given its body in `B` may not have a new `decreases`: put the recursion in a helper function |
| `abstract module Client { import S : Spec … }` | context | `S` is some module that refines `Spec`: its functions are known only by the `requires` and `ensures` in `Spec`, its types only by what `Spec` declares. The proofs then hold for every implementation |
| `module App refines Client { import S = Impl }` | context | `S.F` now has `Impl`'s body. Dafny does not check that `Impl` refines `Spec`: a module with a wrong body is accepted, so write `refines` on `Impl` yourself |

## Expressions

### Conditions, `var` in expressions, lambdas

| Annotation | Changes the | Effect |
|---|---|---|
| `if c then e1 else e2`, `A && B`, `A ==> B` | context | `c` (or `A`) is known while `e1` (or `B`) is checked, and `!c` while `e2` is. So `0 <= i < \|s\| && s[i] > 0` is well-formed and `s[i] > 0 && 0 <= i < \|s\|` is not |
| `A ==> B <==> C`, `A ==> B && C` | | read as `(A ==> B) <==> C` and `A ==> (B && C)`. Write `A ==> (B <==> C)`; put parentheses around a right-hand side that spans several lines |
| `lo <= x <= hi` (chain) | | means `lo <= x && x <= hi`. An `if`-expression inside a chain needs parentheses, or its `else` takes the rest of the line |
| `assert F; e` (inside a function body) | goal, then context | prove `F` at that point of the expression, then `F` is known in `e`. The way to probe inside a function body |
| a lemma call in a function body `L(x); e` | context | `L`'s `requires` at `x` become a goal and its `ensures` are known while `e`, and the function's own `ensures`, are checked |
| `var x := e; body` (inside an expression or function body) | context | names a value; `x == e` is known in `body` and while the function's `ensures` is checked. `x` must be bound before its first use |
| `var x :\| P(x); e` (in a function body) | goal, then context | adds the goal `exists x :: P(x)`, normally met by a `requires`; `P(x)` is known in `e`. For `ghost function F(..): T { var k :\| P(k); k }`, `P(F(..))` is known at every use and equal arguments give the same choice; which value was picked is unknown unless only one satisfies `P`. In a compiled function the value must also be proved unique |
| a lambda body that indexes or reads: `i requires R(i) reads a => a[i]` | goal | the body is checked on its own, so one that reads an array needs its own `reads a`, even inside a function that has it, and an index needs the lambda's own `requires`. The enclosing `requires` is known in it: with `0 <= k && n + k <= \|s\|`, `i requires 0 <= i < n => s[i + k]` is well-formed |

### Sequences

| Annotation | Changes the | Effect |
|---|---|---|
| `s[lo..hi]`, `s[..k]`, `s[k..]` (slices, also `a[..k]` on arrays) | goal | adds the goal `0 <= lo <= hi <= \|s\|`. Known by themselves: `\|s[k..]\| == \|s\| - k`, `\|s + t\| == \|s\| + \|t\|`, and, as a goal, `s[..k] + s[k..] == s`. Inside a function argument see [the next section](#sequence-equations-inside-a-function) |
| `s + [v]`, `s[i := v]` | context | known with no step: `s + [v]` has length `\|s\| + 1`, `v` last and `s` as its prefix; `s[i := v]` has the same length, `v` at `i` and every other element unchanged |
| `s[k..][j]`, `s[..k][j]`, `(s + t)[k]`, `(s + t)[i := v]` (one element) | context | known with no step: `s[k + j]`; `s[j]`; `s[k]` for `k < \|s\|` and `t[k - \|s\|]` from there on; the update inside that part. So a `forall` over positions passes to a slice by itself, and one over neighbours to `s + t` once the pair at the join is known |
| `s[..j] + s[j + 1..]` (remove), `s[..i] + [x] + s[i..]` (insert), `s[..a] + r + s[b..]` (replace) | context | the length and every element, with positions shifted after the cut, are known with no step. The multiset after a removal is not: assert `s == s[..j] + [s[j]] + s[j + 1..]` first |
| `s[i := v]` (goal; one cell of a nested sequence) | goal, then context | adds the goal `0 <= i < \|s\|`. For one cell of a sequence of sequences write `t[i := t[i][k := v]]`: every other cell, every other row and all lengths are unchanged, with no step |
| `seq(n, i => e)`, `new T[n](i => e)` (initializer lambdas) | context | the length and every element `e` at `i` are known. The lambda body is checked on its own, so indexing inside it needs `i requires 0 <= i < \|s\| => s[i]`, and that `requires` must then hold for every index below `n` |
| `seq(n, i => e)` (length goal, tail, nested) | goal, then context | adds the goal `n >= 0`. Its tail is not known to be a shorter `seq` until asserted: `assert seq(n, f)[1..] == seq(n - 1, i => f(i + 1));` at each step of a function that peels off the first element. For the nested `t := seq(r, i => seq(c, j => e))`, `\|t\| == r`, `\|t[i]\| == c` and `t[i][j] == e` are known |
| `x in s` / `x !in s` (sequences, also `a[..]`) | context | interchangeable with index facts in both directions: `x !in s` follows from `forall j :: 0 <= j < \|s\| ==> s[j] != x` and gives it back; `x in s` follows from a known `s[m] == x` |
| `x in s + t`, `x in s[..k]`, `x in s[k..]` (membership in an append or slice) | context | known with no step: `x in s + t` exactly when `x in s \|\| x in t`; `x in s[..i + 1]` exactly when `x in s[..i] \|\| x == s[i]`; `x in s[b..e]` gives `x in s`; `x in s && x != s[0]` gives `x in s[1..]`; `s[p] == x` with `b <= p < e` gives `x in s[b..e]`. So `forall x :: x in s ==> P(x)` carries over to `s[1..]`, and to `s + [y]` once `P(y)` is known. `x in s` does not give `x in s[..k]` |
| `x in s` and facts about every member or every position | context | a known `x in s` makes index facts apply at `x`: with `forall j :: 0 <= j < \|s\| ==> P(s[j])`, `P(x)` is known with no step. A fact `forall x :: x in s ==> P(x)` with a named `P` is used for a goal `P(s[i])`, but can be missed when `s[i]` sits inside another predicate or an `exists`: from it, `Up(s + [v])` (`Up`: sorted) needs `assert forall i :: 0 <= i < \|s\| ==> s[i] in s;`, and `exists x :: P(x)` needs `assert v in s + [v];` |
| `x in s[k := v]` (membership after a sequence update) | context | known with no step: a member of `s[k := v]` is `v` or was in `s`. As a goal it needs an index: `assert s[k := v][k] == v;` for `v` itself, `assert s[k := v][j] == x;` for an old member `x == s[j]` with `j != k` |
| `forall i, j :: 0 <= i < j < \|s\| ==> R(s[i], s[j])` on slices | context | also known of `s[..m]`, `s[m + 1..]` and `s[..m] + s[m + 1..]` with no step. Not of `a + b[1..]` from `a + b`: assert which old position each element comes from, `(a + b[1..])[i] == (a + b)[if i < \|a\| then i else i + 1]` |
| `p <= s`, `p < s` on sequences and strings (prefix, proper prefix) | context | `p <= s` means `\|p\| <= \|s\|` and equal elements below `\|p\|`, and `p < s` is `p <= s && p != s`. Known both ways with no step; so are `s[..\|p\|] == p`, `s == p + s[\|p\|..]`, `p + [s[\|p\|]] <= s` when `p` is shorter, `p == s` when the lengths are equal, `p <= p + r`, `[] <= s` and transitivity. A goal `!(p <= s)` needs a differing position unless `p` is longer: `!("cat" <= "cart")` needs `assert "cat"[2] != "cart"[2];`. A goal `exists c :: s == p + c` needs its witness asserted |
| `p + t == p + u` | context | the common front is not cancelled by itself: `assert t == (p + t)[\|p\|..];` gives `t == u` |
| `s == t` with `s, t: seq<seq<T>>` | goal | not proved from `s[i][j] == t[i][j]`. First prove the rows equal: `forall i \| 0 <= i < \|s\| ensures s[i] == t[i] { }` |

### Sequence equations inside a function

The verifier proves an equation between sequences, sets or maps when it is itself the goal. It does
not use it to rewrite the argument of a function `F` until you assert it.

| Annotation | Changes the | Effect |
|---|---|---|
| `F(X)` when `X == Y` holds but is not stated | context | `F(X) == F(Y)` fails until `assert X == Y;`, for a recursive `F`, for `multiset` and for an unknown predicate. Assert the equation of the whole argument: for `F(a + b)` with `\|a\| == 0` write `assert a + b == b;`, not `assert a == [];`. The same holds for sets (`(A - {x}) + {x}`, `A + B` against `B + A`) and maps (two updates in another order, `(a + b) + c`) |
| sequence arguments that need the assert | context | `[] + s`, `s + []`, `s[..\|s\|]`, `s[lo..\|s\|]` against `s[lo..]`, `s[..k] + s[k..]`, `s[..j][..i]` against `s[..i]`, `s[i..][..n]` against `s[i..i + n]`, `(p + q)[1..]` against `p[1..] + q`, `(p + q)[..k]` against `p[..k]` for `k < \|p\|`, `(p + q)[..\|p\| + k]` against `p + q[..k]`, `x + (y + z)` against `x + y + z` (`+` groups to the left) |
| sequence arguments that need no assert | context | `s[0..]` is `s`, `s[\|s\|..]` is `[]`, `s[i..][k..]` is `s[i + k..]`, `s[..j][i..]` is `s[i..j]`, `(p + q)[..\|p\|]` is `p`, `(p + q)[\|p\|..]` is `q`, `s[i := v][1..]` is `s[1..][i - 1 := v]` for `i > 0`, and `s[i := v][..n]` is `s[..n][i := v]` for `i < n` |
| `[x] + s` against `s + [x]` | context | in front: `F([x] + s) == x + F(s)` unfolds by itself for an `F` that peels off the first element. At the back such an `F` needs `assert (s + [x])[1..] == s[1..] + [x];` and an induction |
| `C(u) == C(v)`, `(u, 1) == (v, 1)` (a constructor or tuple around sequences or sets) | goal | the parts are not compared element by element, not even on literals: `Some([7][1..]) == Some([])` and `Some([s[0]] + s[1..]) == Some(s)` fail until the bare equation is asserted, `assert [s[0]] + s[1..] == s;` |

### Sets

| Annotation | Changes the | Effect |
|---|---|---|
| set operators `A + B`, `A * B`, `A - B`, `A <= B`, `==`; `x in {a, b, c}` | context | membership in each is known element by element, and a set equation that is the goal is proved member by member with no step. `x in {a, b, c}` gives `x == a \|\| x == b \|\| x == c`. A function of a set, or a size, needs the equation asserted first. For sizes see the `\|A\|` rows below |
| `A - B == {}`, `A !! B` | context | `A !! B` (no common element) gives `x !in B` from `x in A` with no step. `A <= B` gives `A - B == {}`, but not the reverse: that needs `assert x !in A - B;` for each `x in A` |
| `assert x in S;` (naming a member) | context | the verifier does not invent members. A named one gives `S != {}` and `\|S\| > 0`, and `assert x in A * B;` gives `A * B != {}`. To use `S == {}` or `\|S\| == 0` write `assert forall k :: P(k) ==> k in S;`. `S` must have a name (a function or a variable): `2 in (set k \| R(k))` written out is replaced by `R(2)`, and no member of the set is mentioned |
| `set k \| R(k) :: F(k)` (set comprehension) | context | `y` is a member exactly when `y == F(k)` for some `k` with `R(k)`. Proving a value is a member needs the term `F(t)` for a witness `t` in the proof (`assert Sq(3) == 9;` before `9 in S`). The size is not known. The range must bound `k`, or the file does not resolve |
| `y in (set k \| R(k) :: F(k))` as a known fact (also with several variables) | context | gives a `k` with `R(k)` and `F(k) == y`, with no `:\|`. The term `F(k)` also triggers other `forall` facts, so a fact about every `F(k)` is known at `y`. Only the other direction, proving that a value is a member, needs a witness term |
| `set k \| R(k) :: C(k, F(k))` (term with a computed field) | context | `C(2, 4) in S` is not found until the term is there: `assert F(2) == 4;` |
| `set x \| x in s` (the members of a sequence) | context | known with no step for `s + [v]`, `[v] + s` and `s[..i + 1]`: one more member. The size is not known, not even `<= \|s\|`. The form by index, `set k \| 0 <= k < \|s\| :: F(s[k])`, gets the step for `s[..i + 1]`, but not for `s + [v]` or `[v] + s` |
| `\|A\|` on sets (sizes known with no step) | context | `\|A + B\| + \|A * B\| == \|A\| + \|B\|`; `\|A - B\| == \|A\| - \|A * B\|`; `\|A - B\| <= \|A\|`; `\|A + B\| <= \|A\| + \|B\|`; `\|s + {x}\| == \|s\| + 1` when `x !in s`; `\|s - {x}\| == \|s\| - 1` when `x in s`; `\|A\| == 0` gives `A == {}`; `\|A\| >= 1` gives `exists x :: x in A`; `\|{5, 6, 7}\| == 3`, and `\|{a, b}\| == 2` when `a != b` is known |
| `\|A\| <= \|B\|` from `A <= B`; `\|A * B\| <= \|A\|` (sizes that need a step) | goal | one assert that splits the bigger set: `assert B == A + (B - A);`, `assert A == A * B + (A - B);`. For `x in A`, `\|A + {x}\| == \|A\|` needs `assert A + {x} == A;`. The verifier does not count: `forall x :: x in A ==> 0 <= x < n` gives no bound on `\|A\|` without an induction |
| `\|S\|` of a set comprehension, or of a function that returns a set | context | only membership is known; `\|set k \| k in A :: F(k)\| == \|A\|` is unknown even when `F` is one-to-one. The size is reached through an asserted set equation: `assert F(t) == F(s) + {x};` with `x !in F(s)` gives `\|F(t)\| == \|F(s)\| + 1`, `assert A == B;` gives `\|A\| == \|B\|`, and `assert S == {0, 2, 4};` gives the size 3 (for `S == set k \| 0 <= k < 3 :: D(k)` that assert first needs the member terms `assert D(0) == 0 && D(1) == 2 && D(2) == 4;`). Knowing `forall x :: x in A <==> x in B` is not enough |
| a size that is not written in the proof | context | a size rule is used only for a set whose size is mentioned: from `x in A && \|A\| >= 2`, `A - {x} != {}` is unknown until `assert \|A - {x}\| >= 1;` |

### Maps

| Annotation | Changes the | Effect |
|---|---|---|
| `m[k]` (map lookup) | goal | adds the goal `k in m`; a guard (`if k in m then m[k] else d`, `k in m && …`) supplies it |
| `m[k := v]`, `a + b` (maps) | context | `m[k := v]`: `k` is a key with value `v`, every other key keeps its membership and value. `a + b`: the keys of both, and on a shared key the right map wins |
| `m - {k}`, `m - S` (map removal); `m.Keys` | context | the keys in `S` are gone; every other key keeps its membership and value. Known with no step: `m[k := v].Keys == m.Keys + {k}`, `(m - {k}).Keys == m.Keys - {k}`, `(a + b).Keys == a.Keys + b.Keys` |
| `\|m\|` on maps | context | known with no step: `\|m\| == \|m.Keys\|`; `\|m[k := v]\|` is `\|m\| + 1` for a new key and `\|m\|` for an old one; `\|m - {k}\|` is `\|m\| - 1` when `k in m`, else `\|m\|`; equal `Keys` give equal sizes. `\|p\| <= \|q\|` from `p.Keys <= q.Keys` needs one assert that splits the bigger key set: `assert q.Keys == p.Keys + (q.Keys - p.Keys);` |
| `map k \| R(k) :: e` (map comprehension) | context | the keys are exactly the `k` with `R(k)`, and the value at `k` is `e`; both with no step, also through nested comprehensions. `R` must bound `k` by something finite (`k in m && …`), and `m[k]` inside `e` needs `k in m` from `R`. The size is not known, not even `\|n\| <= \|m\|` for a filter `n` of `m` |
| `m1 == m2` on maps (goal) | goal | proved key by key with no step when the same keys and the same value at each key are known (updates, removals, unions, comprehensions), e.g. two updates at different keys in either order, `(a + b)[k := v] == a + b[k := v]`. Equal key sets alone are not enough: prove the values with `forall k \| k in m1 ensures m1[k] == m2[k] { … }`. `m1.Keys == m2.Keys` makes `m2[k]` safe under `k in m1` |
| `a + b` on maps | context | with `a.Keys !! b.Keys`, `a + b == b + a` is known with no step, and `(a + b) + c == a + (b + c)` always is. |
| `imap`, `iset` and their comprehensions | context | the map and set rows hold, but the range need not be finite (`imap x: int :: f(x)` has every `int` as a key) and there is no size. A compiled `map` or `set` cannot use such a range |

### Multisets

A **multiset** counts how often each element occurs; `m[x]` is the count of `x`.

| Annotation | Changes the | Effect |
|---|---|---|
| `multiset(s)` | context | `multiset(u + v) == multiset(u) + multiset(v)` is known, but only on a written `u + v`: split `s` first with `assert s == s[..k] + s[k..];`. |
| `multiset(s)[x]`, `multiset(s[i := v])`, `multiset(s[..i + 1])`, `multiset(S)` of a set | context | known with no step: the count is `0` when no element equals `x` and positive exactly when `x in s`; `multiset(s[i := v]) == multiset(s) - multiset{s[i]} + multiset{v}`; a set gives count 1 per member. On an array prefix `a[..i + 1]` the verifier splits off `a[i]` by itself; on a sequence write `assert s[..i + 1] == s[..i] + [s[i]];` first. A length fact such as `\|a\| + \|b\| == \|c\|` from `multiset(a) + multiset(b) == multiset(c)` needs the sizes mentioned: `assert \|multiset(a) + multiset(b)\| == \|multiset(c)\|;` |
| `multiset(s) == multiset(t)` | context | gives neither `x in t` from `x in s` nor `\|s\| == \|t\|` until the multiset term is mentioned: `assert x in multiset(t);`, for all members `assert forall x :: x in s <==> x in multiset(s);`, for the lengths `assert \|multiset(s)\| == \|multiset(t)\|;` |
| `A + multiset{x} == B + multiset{x}` | context | not cancelled by itself: `assert A == A + multiset{x} - multiset{x};` gives `A == B` |
| `m[x := n]` (multiset count update) | goal | adds the goal `n >= 0`. A count `m[x]` is a `nat`, and `x in m` exactly when `m[x] > 0` |
| `m[x]`, `m + multiset{x}`, `m - multiset{x}`, `m[x := n]` (multisets) | context | known with no step: counts add under `+`, removing a present `x` lowers its count and `\|m\|` by one, `m[x := n]` changes only the count of `x`, and `\|m[x := n]\| == \|m\| - m[x] + n`. After a removal `x` may still be in, because another copy can remain |
| `x in A + B`, `x in multiset{v}` (multiset membership) | context | known with no step: `x in A + B` exactly when `x in A \|\| x in B`; `x in multiset{v}` exactly when `x == v`; nothing is in `multiset{}`. Membership says only that the count is positive: "exactly once" is `m[x] == 1` |

### Datatypes and tuples

| Annotation | Changes the | Effect |
|---|---|---|
| `d.x` (datatype destructor) | goal | adds the goal `d.C?`, where `C` is the constructor with field `x`; guard it with `requires d.C?`, `if d.C?` or `d.C? && …` |
| `d.x` where several constructors have the field `x` | goal | the goal is `d.C1? \|\| d.C2?`, one part per constructor that has `x`. If every constructor has it, there is no goal |
| `d.C?` (discriminator), `C(e)` (constructor) | context | every value is built by exactly one constructor, so ruling out the others decides it (`!o.None?` gives `o.Some?`); after `r := Some(3)`, `r.val == 3` is known |
| `d == e` on datatype values; `d == C(e)` | context | the same constructor and equal fields, in both directions and with no step, also in `d in {C(1), C(2)}`. `d == C(e)` says `d.C?` with every field equal. Two `None`s are equal, so "both known and equal" is `a == b && a.Some?`. With `e.A?` known, `e == A(e.ts)` is known (`ts` the only field of `A`). A value rebuilt by a recursive function needs a lemma |
| `o: Option<D>` with `D` an enumeration (or `bool`) | context | ruling out constructors works one level at a time: that `o` is one of `None`, `Some(A)`, `Some(B)` is not known by itself, and `o != Some(A)` does not give `o == None \|\| o == Some(B)`. Mention the inner value: `assert o.Some? ==> o.val == A \|\| o.val == B;` |
| `d.(f := v)`, `d.(f := e1, g := e2)` (datatype update) | goal, context | the result's `f` is `v` and every field not named equals `d`'s. All right-hand sides read the old `d`. It adds the goal `d.C?` for the constructor `C` that has the fields |
| `(a, b)`, `p.0`, `p.1`, `var (x, y) := p;` (tuples) | context | the parts are known with no step, in order: `x == p.0`, `y == p.1`. The pattern needs one name (or `_`) per component and also works in expressions and contracts, `var (a, b) := F(x); P(a, b)`. Two tuples are equal exactly when all parts are; membership in a set of tuples is decided part by part. As a constructor argument write `Some((a, b))` |

### Arithmetic and conversions

| Annotation | Changes the | Effect |
|---|---|---|
| `x / d`, `x % d` | goal | adds the goal `d != 0` (also for `real` division) |
| `x % m` with `m > 0` | context | Euclidean: the result is in `0 .. m - 1` even for negative `x` (`-7 % 3 == 2`, `-7 / 3 == -3`), with no step even for a symbolic `m > 0`. Adding a literal multiple of a literal modulus keeps the result with no step (`(x + 10) % 5 == x % 5`). With a symbolic multiple and modulus (`(x + k * m) % m == x % m`) the verifier runs out of resource: prove that as a lemma |
| `x % d` with `d < 0`; `x / d` with `x < 0` | context | the remainder is still never negative: `0 <= x % d < -d`. Division by a positive `d` rounds down, so the C, Java and Rust identity `x / d == -((-x) / d)` for negative `x` is false |
| `x / c`, `x % c` with a literal or `const` `c > 0` | context | linear arithmetic, known with no step: `x / c * c + x % c == x`; `x % c == x` for `0 <= x < c`; `x <= y` gives `x / c <= y / c`; `c * p <= n` gives `p <= n / c`; `(x + c * k) / c == x / c + k`; `(i * c + j) / c == i` and `(i * c + j) % c == j` for `0 <= j < c`, so `i * c + j == i2 * c + j2` gives `i == i2 && j == j2`; `(x - x % c) % c == 0`; `n <= (n + c - 1) / c * c < n + c` (rounding up) |
| `x % c == y % c` with a literal `c` | context | gives `x == y` when `y <= x < y + c` is known, with no step. With a symbolic modulus it fails |
| `x / m / n`, `x / m % n` with literal `m`, `n` | context | `/` and `%` have the same precedence and group to the left. `x / m / n == x / (m * n)` and `x == x / (m * n) * (m * n) + x / m % n * m + x % m` (three fields) are known with no step |
| `x / d`, `x % d` with a symbolic `d > 0` | context | known with no step: `x == x / d * d + x % d`, `0 <= x % d < d`, `d * (x / d) <= x < d * (x / d) + d`, and `t < k * d` gives `t / d < k`. Not known: `x <= y` gives `x / d <= y / d`; `(i * d + j) / d == i` and `(i * d + j) % d == j`; `(x + d) / d == x / d + 1`; `(x % (p * q)) % p == x % p`. Prove each once as a lemma |
| `n == q * k + r` with `0 <= r < k` and a symbolic `k` | goal | `n / k == q` and `n % k == r` fail or run out of resource, even alone in a lemma. A proof: name `d := n / k - q` and assert `d * k == r - n % k`, `d * k >= k` when `d >= 1`, and `d * k <= -k` when `d <= -1` |
| `x * y` with two symbolic factors (nonlinear) | goal | next to other products or divisions a true fact can fail or run out of resource, and an `assert` of it is the same search. With a literal factor the facts are linear and need no step. As the whole statement of a small lemma over plain variables, simple facts verify with an empty body (`requires a <= b && c >= 0 ensures a * c <= b * c { }`); the call adds the fact, at chosen terms: `MulLe(f + 1, F, S);`. Two steps at once (`b < c && s > 0 ==> b * s + s <= c * s`) fail: assert the middle form `(b + 1) * s <= c * s`, or give each step its own lemma. A factored form helps too (`assert q * m == 4 * (q * (m / 4));` for `(q * m) % 4 == 0`). An extra nonlinear fact that is not needed can itself cause out of resource |
| `var d := a - b; assert d * d >= 0;` (naming a square) | context | puts a square into a nonlinear proof. The verifier multiplies out but may not guess which squares it needs (`a*a + b*b + c*c >= a*b + b*c + a*c` needs the three differences) |
| `e as T` (conversions) | goal | widening (`as int`, `bv8` to `bv16`) adds no goal. Narrowing adds the goal that the value fits: a newtype's constraint, a valid `char` code, a smaller `bvN`; `r as int` on a `real` needs `r` to be whole (use `r.Floor` to round) |
| `r.Floor`, `n as real` | context | `r.Floor as real <= r < r.Floor as real + 1.0` is known (it rounds down: `(-2.5).Floor == -3`); `n as real` agrees with `+` and comparisons |

## Types

### Subset types, newtypes, classes, type parameters

| Annotation | Changes the | Effect |
|---|---|---|
| `nat` and subset types `type T = x: int \| P(x)` | goal | every value of type `T` is known to satisfy `P`. Storing a value into `T` (assignment, argument, result, an operation on a `T` variable) adds the goal `P(value)`. Note `var i := n;` with `n: nat` can make `i` a `nat` (next row); write `var i: int := n;` to let it go negative |
| `var i := n;` with `n: nat` (inferred type) | context | the type comes from every use of `i`, not only from `n`. With only `i := i - 1` it is `nat`, and the subtraction must be `>= 0`. With `i := i - k`, or one comparison with an `int` such as `i < \|s\|`, it is `int`, and a loop then forgets `i >= 0`. Write `var i: nat := n;` when that fact matters. `var t := x - y;` with `x, y: nat` is an `int` |
| `Some(e)` for an `Option<nat>`; `var o := None;` | goal | `r := Some(e)` adds the goal `e >= 0`. With no written type, `o` takes its type argument from later assignments, which may make it `Option<int>`: then `o.v >= 0` is not known. Write `var o: Option<nat> := None;` |
| `witness w` (on a subset type) | goal | the declaration must show the type is inhabited; Dafny tries only `0` by default, and `witness w` replaces that goal with `P(w)` |
| `newtype T = x: int \| P(x)` | goal | every arithmetic result on `T` and every `e as T` must satisfy `P`; there is no wrap-around |
| `C?` vs `C` (class types) | goal | reading through `x: C?` adds the goal `x != null` (a guard `x != null && …` or `if x != null` supplies it). A `C` is non-null by its type, and comparing it with `null` is a warning, which fails the checker |
| `<T(==)>` (type parameter with equality) | | values of `T` may be compared with `==` / `!=` in compiled code. Without `(==)` such a comparison in compiled code is a resolution error, reported before verification. Ghost code (a `ghost predicate`, specs, lemmas) may compare values of any `T` |
| `T(!new)` (type parameter; also `type S(!new)`) | | values of `T` hold no references. Required when the body of a predicate (plain, `least` or `greatest`) quantifies over `T`; without it: "not allowed to depend on the set of allocated references" |

### Bit-vectors

| Annotation | Changes the | Effect |
|---|---|---|
| `bvN` (bit-vector types) | goal | arithmetic wraps modulo 2^N and goals are decided bit by bit, so a true fact needs no proof steps. A shift amount must be at most N |
| `x \| y`, `x & y`, `x ^ y` next to other operators | | they bind tighter than `*`, `+` and the shifts, and all of these bind tighter than comparisons: `x \| y << 8` is `(x \| y) << 8`, `x & y + 1` is `(x & y) + 1`, `x & y == 0` is `(x & y) == 0`. Put parentheses around every shift. Mixing `&`, `\|` and `^` (`b & c \| 1`) without parentheses is a parse error |
| `b & M`, `b \| M` on `bvN` (masks) | context | `&` keeps the bits set in `M` and clears the rest (`b & 0x80 == 0` says bit 7 is 0); `\|` sets them, and equals `b + M` when the two share no 1 bit |
| `x << k`, `x >> k` on `bvN` | context | `>>` fills with 0 bits; there is no arithmetic right shift. Bits shifted out on the left are lost: on `bv8`, `(b << 4) >> 4 == b & 0x0F`. Widen first to keep them: `((b as bv16) << 4) >> 4 == b as bv16` |
| `x as int` with `x: bvN` | context | the unsigned value, `0 .. 2^N - 1`, never negative. `a < b` on `bv8` gives `a as int < b as int` |
| `(n as bv8) as int`, `(a + b) as int` (facts that mix `int` and `bvN`) | goal | often out of resource. `(n as bv8) as int == n` for `0 <= n < 256` needs `assert n % 256 == n;` (`0x1_0000_0000` for `bv32`); the other direction, `(b as int) as bv8 == b`, needs no step. `(a + b) as int == a as int + b as int` on `bv8` needs the bound stated in a wider type: `assert a as bv16 + b as bv16 < 256;` |

## Quantifiers and triggers

A **trigger** is the term pattern that makes the verifier use a `forall` fact: the fact is applied at
`t` only when the pattern, with `t` in place of the bound variable, occurs in the proof.

### Using a `forall` or `exists` fact

| Annotation | Changes the | Effect |
|---|---|---|
| a `forall` fact in the context (`requires`, invariant, lemma `ensures`) | context | it is used only at terms already in the proof that match its trigger. A fact at a new index needs that term mentioned: from adjacent sortedness `s[k] <= s[k + 1]`, `s[i] <= s[i + 2]` needs `assert s[i + 1] <= s[i + 2];` first. The all-pairs form `forall p, q :: p < q ==> s[p] <= s[q]` gives any pair directly |
| a `forall` that relates neighbours, `R(s[i], s[i + 1])` | context | used only where both elements are mentioned. A goal about `s[k]` alone needs `assert R(s[k - 1], s[k]);` |
| mentioning a term (`var t := f(1);`) | context | puts the term into the proof, so a quantifier whose trigger needs it is instantiated from that line on. A reflexive `assert f(1) == f(1);` is simplified away and mentions nothing |
| `assert P(t);` where the code only has the body of `P` | context | a `forall` fact with trigger `P(j)` is not used at `t` when only the unfolded body (`s[t] > 5`) occurs. Write the term `P(t)` |
| `assert j == F(s, t);` (a fact by offset turned into a fact by index) | context | `forall e :: R(e) ==> P(F(s, e))` says nothing about `P(j)` until a term `F(s, t)` with value `j` is in the proof; the verifier never solves for `e`. Name the term, usually inside `forall j \| … ensures P(j) { … }` |
| `forall c :: c in s ==> c <= top` (a fact about members) | context | used only where a matching term occurs. Here that is `c in s`: `s[0] <= top` fails until `assert s[0] in s;`. With a named predicate, `forall c :: c in s ==> P(c)`, the goal `P(s[0])` has the term `P(s[0])` and needs no step |
| lemma calls at every value of a bounded `k` | context | `At(0); At(1); At(2); At(3);` gives the fact at a symbolic `k <= 3`: the verifier splits a bounded integer into its cases. Leaving out one value loses the goal |
| `forall i, j :: 0 <= i < j < \|s\| ==> s[i] != s[j]` (no repeats) | context | also known for `i != j` in either order, and backwards: `s[a] == s[b]` gives `a == b`. `assert s[0] !in s[1..];` is provable with no step, but is not used by itself: it is the step that gives "no repeats" of `[s[0]] + u` when every element of `u` is in `s[1..]` |
| `assert s[0] != s[1] && s[0] != s[2] && s[1] != s[2];` under a "no repeats" `forall` | context | puts the concrete elements into the proof; the verifier then does the case analysis on a small range by itself (three different values in `0 .. 1` are impossible). Without the assert it does not |
| a recursive function only inside a quantifier, `forall y :: y in Keys(t) ==> y > 0` | context | `Keys(t)` is not unfolded there, so `x in Keys(t.l)` does not give `x > 0`. Assert the whole first: `assert Keys(t) == Keys(t.l) + {t.k} + Keys(t.r);` |
| `forall x: T :: …` (type of the bound variable) | goal | in the body `x` satisfies the constraint of `T`, which can supply the bound for `s[x]`. With no type Dafny infers one from the uses, often `int`: then `s[x]`, `m[x]` or passing `x` as a `nat` is a goal of its own and can fail. Write `forall a: Addr :: a !in b ==> m[a] == 0` |
| an `exists k :: P(t[k])` after `t` grows to `t + [a]` | context | not carried over by itself, because the old witness is not a term about the new sequence. Name it and state it again: `var k :\| P(t[k]); assert (t + [a])[k] == t[k];`. The way back, from `t + [a]` to `t` or `a`, and `v in t` need no step |

### Choosing the trigger

| Annotation | Changes the | Effect |
|---|---|---|
| `forall x {:trigger T(x)} :: P(x)` | context | the fact is instantiated at `t` only when a term `T(t)` occurs, replacing the trigger Dafny would pick (even when `T` is not in the body) |
| arithmetic in the candidate trigger (`P(k + 1)`, `R(k, i - 1)`, `s[..i + 1]`, `code[pc + i]`) | context | Dafny never picks a term that contains `+` or `-`, even when the arithmetic does not involve the bound variable. If another term is left, the fact is used only at that one: `forall i :: … ==> code[pc + i] == c[i]` needs `c[j]` mentioned to give `code[pc + j]`. If none is left, the warning "Could not find a trigger" fails the checker. Pass the value as its own variable (`requires d == i - 1`, then `R(k, d)`; `ghost var t := s[..i + 1];`, then `P(t, k)`), or write `{:trigger R(k, i - 1)}`. Terms with `*`, `/` and `%` are accepted, but matched by shape: a fact about `s[2 * k]` is used at `s[2 * j]` and not at `s[4]` |
| `forall i :: R(i) ==> exists k :: Q(k, a[i])` (an `exists` inside a `forall`) | goal, context | not reused reliably: as a goal it can fail even when the same formula is known, because `a[i]` occurs only under the `exists`. Name the inner part (`ghost predicate Has(v) { exists k :: Q(k, v) }`) and quantify over `Has(a[i])`. The name also stops a matching loop, where each witness triggers the `forall` again and the proof runs out of resource. In `forall x \| R(x) ensures exists y :: Q(x, y) { … }` an unnamed `exists` can leave `x` without a trigger, which is a warning |
| `{:trigger t[i]}` on `forall i :: … ==> t[i] == F(i)` with `F` recursive | context | Dafny may also pick `F(i)`. Then every `F` term that unfolding makes fires the fact again, and the result can be "Verification out of resource" with no warning. The attribute limits the fact to `t[…]` terms |
| `{:trigger a[k]}` on `forall k :: … ==> a[k] <= a[k + 1]` | context | each instance creates the next term `a[k + 1]`, so the verifier follows the chain by itself (`a[1] <= a[9]` needs no step). This is a matching loop: writing the trigger silences Dafny's warning but keeps the loop, which can use up the resource limit |
| two `forall` facts that feed each other | context | an instance of the first creates a term that triggers the second, and the reverse. Dafny warns only about a loop within one quantifier, so the only sign is "Verification out of resource" at the method's name. Give one or both facts a `{:trigger}` on a term that only your own steps mention |

## Splitting and budgeting a proof

| Annotation | Changes the | Effect |
|---|---|---|
| one lemma per case, called in each branch | goal list | each lemma is verified alone, with its own resource limit and only its own `requires` as context; the caller only combines the `ensures`. A proof that runs out of resource with all cases inline can pass this way. A split whose branches only add asserts still shares one limit |
| `{:isolate_assertions}` on a lemma or method; `--isolate-assertions` on the command line for a whole file | goal list | every `assert`, call precondition, invariant and `ensures` (each conjunct of a predicate in it) becomes its own verifier run with its own resource limit, with the earlier asserts still assumed. What must be proved is unchanged. An out-of-resource error then points at the goal that ran out instead of at the declaration, and a proof too large as one run can pass. It does not always help: some proofs that pass whole run out when split |
| `{:resource_limit N}`, `{:rlimit N}`, `{:timeLimitMultiplier N}` on a declaration | | changes the verifier's budget for that declaration (the last one multiplies the resource limit too), not what is known. Problems where a bigger budget would replace the proof ban them |

## Reading the verifier output

### Where an error points, and how many there are

| Dafny says | It means |
|---|---|
| (where a postcondition error points) | at a `return`, that path; at a `case` line, that case; in a function, the branch expression; at the opening `{` of the body, the path that reaches the end, also when the branches only assign an out-parameter. When the body of a lemma (or of a method with no out-parameter) ends in an `if`, the word `if` marks the path that skips it and a branch's `{` the path through it. To move the error into a branch, put `assert <the ensures>;` at its end; a temporary `match e { case A => case B(_) => }` at the end of a lemma shows which constructor breaks it |
| (one error, although several paths or clauses fail) | an `ensures` that fails on several paths may be reported on only one of them, and on one path only one failing `ensures` may be reported. A clause that is not listed is not proved: fix one error and run again |
| (several errors for one `ensures`, `assert` or invariant) | the goal is split: a conjunction, a chained comparison `0 <= x < 10`, or a predicate whose body is one, gives one error for each part that fails, each with its own related location. For nested predicates read the innermost location. It names the part that broke, not the missing fact, and the number of errors is not the number of missing steps |
| (exactly five errors in one method or lemma) | Dafny stops at five errors per declaration, so more goals may fail. `dafny verify --error-limit 0 FILE` shows all; so does `{:isolate_assertions}` |
| Related location: this proposition could not be proved | points into the body of a predicate (or a `requires`) used by the failing goal, at the part that does not hold |

### Goals that were not proved

| Dafny says | It means |
|---|---|
| a postcondition could not be proved on this return path | at that return, the context does not imply the `ensures` named in "Related location" |
| this loop invariant could not be proved on entry | the invariant is false before the first pass |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again |
| assertion might not hold | the asserted fact is not known at that point |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` |
| function precondition could not be proved | a function is applied (in code, an invariant or a spec) where its `requires` is not known; the related location is the `requires` |
| the calculation step between the previous line and this line could not be proved | one `calc` step needs a hint |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` goal of a `:\|` is not known; supply it by a `requires` or an `assert` it follows from |
| missing case in match expression: C(_, _) | a `match` has no case for constructor `C` (in a statement: `missing case in match statement: C`). `_#Make2(A, B)` is Dafny's name for a pair: `match (a, b)` has no case for `(A, B)` |
| lower bound must not exceed upper bound | a `for i := lo to hi` (or `downto`) loop where `lo <= hi` is not known |

### Unsafe operations: indexes, lookups, null, division

| Dafny says | It means |
|---|---|
| index out of range | an index is not known to be in bounds |
| index 0 out of range / index 1 out of range | a 2-D array access `t[i, j]`: index 0 is not known `< t.Length0`, or index 1 not `< t.Length1` |
| upper bound below lower bound or above length of sequence (or: of array); lower bound out of range | a slice's bounds are not known to satisfy `0 <= lo <= hi <= \|s\|` |
| sequence size might be negative | `seq(n, …)` where `n >= 0` is not known |
| all array indices must be in the domain of the initialization function (or: all sequence indices) | the `requires` of an initializer lambda in `new T[n](…)` or `seq(n, …)` is not known for every index below `n` |
| when left-hand sides a[j] and a[i] refer to the same location, they must be assigned the same value | a simultaneous assignment may write one cell twice with different values |
| left-hand sides for different forall-statement bound variables might refer to the same location | an aggregate `forall` assignment may write one location for two bound values with different values; make the index injective |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known |
| new number of occurrences might be negative | a multiset update `m[x := n]` where `n >= 0` is not known |
| destructor 'x' can only be applied to datatype values constructed by 'C' | a field `d.x` is read where `d.C?` is not known |
| source of datatype update must be constructed by 'C' | `d.(f := v)` where `d.C?` is not known |
| target object might be null | a field read or call through a `C?` reference not known to be non-null |
| value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null | a `C?` is stored where a non-null `C` is expected; test `e != null` first |
| possible division by zero | a divisor in `/` or `%` is not known to be nonzero |

### Termination errors

| Dafny says | It means |
|---|---|
| decreases expression might not decrease | the termination measure is not shown to shrink |
| decreases clause might not decrease | the same for a function or lemma: a recursive call (or a call inside a mutually recursive group) does not shrink the written `decreases` |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order, or a datatype/sequence argument that is not a part of the caller's); write `decreases` on what shrinks |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure for the loop (the guard is not a comparison), or its guess fails; write `decreases e` |
| decreases expression must be bounded below by 0 (or: at index k) | the caller's value of an `int` measure (or of tuple component k, the component that goes down) is not known to be `>= 0` at the recursive call. The value passed to the call may be negative |
| decreases expression must be bounded below by 0 at end of loop iteration | the loop's measure is not known to be `>= 0` at the start of some pass. The check is reported at the end of the pass, and it also covers the first pass (the entry value). The value after the last pass may be negative (`while i >= 0 decreases i { i := i - 1; }` verifies). Add the bound as an invariant or change the measure |
| cannot prove termination … (note that the call is not sufficiently guarded to be used co-recursively) | a self-call of a function into a `codatatype` is not directly inside a constructor |
| method's (possibly automatically generated) decreases clause must be below or equal to that in the trait | a class method implementing a trait method has a different measure; repeat the trait's `decreases` |

### Subset types, conversions and initialization

| Dafny says | It means |
|---|---|
| value does not satisfy the subset constraints of 'nat' | an `int` value is stored or passed where a `nat` (or another subset type) is expected and is not known to be `>= 0` |
| result of operation might violate subset type constraint for 'nat' | an operation on a `nat` variable may go negative; the variable may be `nat` only by inference (`var i := n;`) |
| result of operation might violate newtype constraint for 'T' | an operation or conversion on newtype `T` may leave its range |
| value of expression (of type '`Option<int>`') is not known to be an instance of type '`Option<nat>`' (also `map<int, int>` / `map<nat, int>`) | an inferred type argument is wider than the one needed, or the value inside is not known to be `>= 0`. Write the type at the `var`, or prove the bound |
| cannot find witness that shows type is inhabited (only tried 0); the given witness expression might not satisfy constraint | a subset type whose constraint excludes 0 needs `witness w`; the second message says `w` itself fails the constraint |
| value to be converted might not fit in char (or: in bv8) | a narrowing `e as char` / `e as bvN` where the value is not known to fit |
| shift amount must not exceed the width of the result | a `<<` or `>>` amount is not known to be at most the bit width |
| the real-based number must be an integer | `r as int` where `r` is not known to be whole; use `r.Floor` |
| out-parameter 'y', which is subject to definite-assignment rules, might be uninitialized at this return point | some path reaches a return without assigning the out-parameter |
| variable 'r', which is subject to definite-assignment rules, might be uninitialized here | an invariant or expression reads an out-parameter before it is assigned; give it a value before the loop |
| field 'f', which is subject to definite-assignment rules, might be uninitialized at this point in the constructor body | the constructor must assign `f`, because its type has no default value (for example a non-null class type `C`). For a type that has one (`int`, `C?`, a `seq`) there is no error, `const` fields included, and the value is unknown |

### Frame errors: `reads` and `modifies`

| Dafny says | It means |
|---|---|
| insufficient reads clause to read array element (or: to read field) | a function body reads an array or field its `reads` does not list; add `reads a` / `reads this` |
| insufficient reads clause to invoke function | the called function reads more than the caller's `reads` allows |
| assignment might update an array element not in the enclosing context's modifies clause | the method writes an array that is not in its `modifies` and not allocated (or known `fresh`) in it |
| assignment might update an object not in the enclosing context's modifies clause | a field write to an object (or a field) the method's `modifies` does not list |
| call might violate context's modifies clause | the callee may modify an object that the caller itself may not modify |

### The budget ran out

| Dafny says | It means |
|---|---|
| Verification out of resource (Name) | the verifier spent its whole budget on that declaration. It is reported at the name, not at a clause, and it does not say whether the statement is true: a false `ensures` can end this way too. Usual causes: a missing fact (also the `requires` of a call), a nonlinear goal, automatic induction, or facts that keep triggering each other. Add `{:isolate_assertions}` on a scratch copy to see which goal ran out, then split that goal into smaller asserts or lemmas |
| Verification of 'Name' timed out after 30 seconds; Verification inconclusive (Name) | the same as out of resource, but stopped by the clock, or given up by the solver itself. The declaration is not proved. Which of the three messages appears can depend on the machine |

### Rejected before verification: ghost and compiled code

| Dafny says | It means |
|---|---|
| ghost variables such as g are allowed only in specification contexts (also: a ghost field; a call to a ghost function) | compiled code reads a ghost parameter, variable, field or function result. A variable may be ghost by inference, from a ghost initializer. Compute the value from compiled data |
| non-ghost variable cannot be assigned a value that depends on a ghost | a compiled `x :\| P(x)` (or an assignment) uses a ghost predicate or variable; make `x` ghost, or `P` compiled |
| assignment to non-ghost variable (or: to array element; or: return statement) is not allowed in this context, because the statement is in a ghost context (or: guarded by a specification-only expression) | the `if` or `while` around the statement tests a ghost value, which makes its whole body ghost. The error is at the statement, the cause is the test: test compiled values instead |
| old expressions are allowed only in specification and ghost contexts | compiled code reads `old(e)`; save the value in a local before the write |
| quantifiers (or: forall statements) in non-ghost contexts must be compilable, but Dafny's heuristics can't figure out how to produce or compile a bounded set of values for 'x' | a compiled `predicate`, an assignment or a `forall` statement quantifies over an `x` with no finite range; bound it (`0 <= x < n`, `x in s`), or make the code ghost. An `if` with such a quantifier becomes ghost instead (see the ghost context row above) |
| the result of a set (or: map) comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'k' | the range does not bound `k` on both sides; write `0 <= k < i`, `k in m && …` or `k: nat`. A range `(k in m && …) \|\| k in s` is also rejected: write `k in m.Keys + s && …` |
| to be compilable, the value of a let-such-that expression must be uniquely determined | a compiled function uses `var x :\| P(x); e` and more than one `x` may fit; make the function `ghost`, or search by recursion |
| multiset argument type must support equality; == can only be applied to expressions of types that support equality | the type has a ghost field (or is a type parameter without `(==)`); make the declaration ghost |
| in a lemma, calls are allowed only to lemmas | a lemma calls a method or a `ghost method`; call it in a method and pass its result to the lemma |
| expression is not allowed to invoke a method | a method call inside an expression (`Two(1) + 1`); make one call per statement and bind its result to a local |
| expression is not allowed to invoke a lemma | a lemma with an out-parameter is called inside an expression; write `var r := L(x);` as its own statement |

### Rejected before verification: syntax, types, modules

| Dafny says | It means |
|---|---|
| Ambiguous use of && and \|\|. Use parentheses to disambiguate. (also: of &, \|, ^) | a parse error: `A && B \|\| C` and `b & c \| 1` need parentheses |
| type of >> must be a bitvector type; first argument to & must be of a bitvector type (instead got int) | a bit operator on `int` or `nat`: use `/ 2` and `% 2` for `>> 1` and `& 1`. Or a missing parenthesis: `&`, `\|` and `^` bind tighter than shifts, so `w >> 8 & 0xF` is `w >> (8 & 0xF)`; write `(w >> 8) & 0xF` |
| RHS (of type bv8) not assignable to LHS (of type bv16); type of right argument to + (bv8) must agree with the result type (int); literal is too large for the bitvector type bv8 | widths are never converted implicitly: write `b as bv16`, `lo as int`; a constant must fit the width of the other operand |
| type of the receiver is not fully determined at this program point | `x.f` is used before Dafny knows the type of the bound variable or lambda parameter `x`; write `forall x: T :: …`, `(p: (int, int), c) => p.0` |
| wrong number of arguments (got 0, but datatype constructor 'C' expects 1: …) | a comparison such as `x == C` with a constructor that has fields; write `x.C?` |
| LHS of array assignment must denote an array element (found seq<…>) | a sequence cannot be written in place; write `s := s[i := v];` |
| sequence update requires the value to have the element type of the sequence (got `seq<int>`) | in `ss[i := ss[i][j := x]]` on `seq<seq<nat>>` the inner update is typed `seq<int>`; bind it first, `var l: seq<nat> := ss[i][j := x];` |
| in the first division of the constructor body (before 'new;'), 'this' can only be used to assign to its fields | a field is used too early; use the parameter, compute the value in a local first, or move the line after `new;` |
| there is a difference in name of in-parameter 0 ('y' versus 'x') of method L | a refining module repeats a lemma or method with a renamed parameter; use the name of the abstract module |
| This export set is not consistent: E (with unresolved identifier: H) | a revealed body uses a name the export set does not export; add `H` to `provides` or `reveals` |
| Encountered internal compilation exception: Object reference not set to an instance of an object | Dafny 4.11 crashes on `var x :\| P(x);` in a lemma of an abstract module that another module refines, when `P` is an abstract predicate. Use a ghost function `Pick()` with the body `var x :\| P(x); x` instead; with an abstract type `S` for `x`, declare `type S(!new)` |

### Warnings (they fail the checker)

| Dafny says | It means |
|---|---|
| Warning: this branch is redundant | earlier cases already cover this one, often because a constructor name was misspelled and became a variable pattern that matches everything. Together with "missing case in match expression: C" it is the sign of a `match` nested in a `case` without parentheses, which took the outer cases as its own: write `case A => (match b …)`. Warnings fail the checker |
| Warning: Could not find a trigger for this quantifier | the quantifier's body has no function or index term to trigger on: only arithmetic, or only terms that contain `+` or `-`, such as `P(s[..i + 1], k)`. Warnings fail the checker; name the body as a predicate and quantify over that, name the slice, or add `{:trigger}` |
| Warning: Triggers were added to this quantifier that may introduce matching loops | the chosen trigger can produce new matching terms from its own instances (e.g. `s[i]` and `s[(i - 1) / 2]` in one body). Warnings fail the checker; give an explicit `{:trigger}` |
| Warning: the quantifier has the form 'exists x :: A ==> B', which most often is a typo for 'exists x :: A && B' | `exists x :: A ==> B` is true for any `x` outside `A`, so it says almost nothing; write `&&`. Warnings fail the checker |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement without `ensures` whose body is not a single lemma call: nothing is concluded; add `ensures` |
| This ensures clause is part of a bodyless method (or: function) | a declaration with an `ensures` and no body is assumed, not proved. Also shown when a refining module forgets to give a body. Warnings fail the checker |
| Warning: unusual indentation in right-hand (or: left-hand) operand of ==> (or: in body of forall, in case expression); do you perhaps need parentheses? | an expression continues on a line indented less than its first one, so its extent may surprise a reader. Start the body on a new line after `::` or `=>`, or put parentheses around it. Warnings fail the checker |
| Warning: Argument to 'old' does not dereference the mutable heap | `old` on a parameter, a local or a `const` field does nothing; drop it. Warnings fail the checker |

## Common moves

- **Unfold a recursive function on a slice** whose definition peels off the last element:
  `assert s[..k + 1][..k] == s[..k];` lets `F(s[..k + 1])` unfold to `F(s[..k])` and `s[k]`.
- **Unfold a front-recursive function on an append:** `assert (s + t)[1..] == s[1..] + t;` lets
  `F(s + t)` unfold to `s[0]` and `F(s[1..] + t)`. On a suffix `s[i..]` no step is needed:
  `F(s[i..])` unfolds to `s[i]` and `F(s[i + 1..])` by itself.
- **Unfold a function that peels off the last element on an append:**
  `assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];`. For `s + [x]` no step is needed.
- **A sequence equation as a goal** is proved element by element with no step (equal lengths,
  equal elements), e.g. `a[..] == b[..]` from a pointwise fact. `s[..|s|] == s` and
  `(s + [x])[..|s|] == s` are known by themselves in this sense: each needs no step as a goal.
- **Use a whole slice or an empty part in a function:** `assert s[..|s|] == s;` turns `F(s[..|s|])` into
  `F(s)` at the end of a loop; `assert a + b == b;` handles the base case `|a| == 0` of an induction,
  and `assert a + b == a;` the case `|b| == 0`.
- **Turn `a[..a.Length]` into `a[..]`:** `assert a[..a.Length] == a[..];`.
- **Grow a prefix by one element:** `assert s[..i + 1] == s[..i] + [s[i]];` lets facts about
  `t + [x]` (a lemma, a count in `multiset`) apply to `s[..i + 1]`.
- **Split or regroup a sequence:** `assert s == s[..i] + s[i..j] + s[j..];` splits `multiset(s)` into
  three parts, and `assert a == a[..j] + [a[j]] + a[j + 1..];` shows what removing `a[j]` does to it.
  `a + b + c` means `(a + b) + c`; write `assert a + b + c == a + (b + c);` before a function or lemma
  that needs the other grouping.
- **Keep a fact about old elements after an append:**
  `assert forall k :: 0 <= k < |s| ==> (s + [y])[k] == s[k];` carries `exists k :: … s[k] == x` over
  to `s + [y]`.
- **Facts that need induction** come from a lemma that calls itself on a smaller argument.
- **Writing one array cannot change another** only when the verifier knows they differ: from
  `new` (`fresh`), or `requires a != b`.
- **Test an invariant before the proof:** `assert forall t: S, e: E :: Inv(t) ==> Inv(Step(t, e));`
  asks whether one step keeps `Inv` in every state, reachable or not.
- **Find the step that breaks an invariant:** when `Next` is a disjunction of steps, probe one at a
  time with `assert StepA(s, t) ==> Inv(t);`. The first one that fails is the one to look at.

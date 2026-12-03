# Dafny annotations: what each one changes

Dafny has no proof-state window. The verifier works out, at every point of a method, what it may
assume (the **context**) and what it must prove (the **goals**), and reports only the goals it could
not prove. This page says how each annotation changes the context, a goal, or the goal list. Each
problem's `cheatsheet.md` repeats the entries that problem needs, with experiments in its `guide.dfy`.

## Seeing what the verifier knows

- **Probe with `assert F;`** at a point. It verifies: `F` is known there. It fails: it is not (yet).
  This is the main way to look inside a proof. Delete the probe afterwards, or keep it as a step.
- A passing `assert F;` adds `F` to the context for the lines after it. Probe one fact at a time,
  or one probe can pass only because an earlier one was assumed.
- `tools/guide_sync.py -v dafny ID` runs every experiment in a problem's guide and prints the result.
- "Could not be proved" means the verifier found no proof with what it knows. The statement may
  well be true: look for the missing fact.

## Contracts

| Annotation | Changes the | Effect |
|---|---|---|
| `requires P` | context | `P` is known at the start of the method; every caller must prove `P` |
| `requires P` on a function | context | `P` is known in the body and in the function's `ensures`; every application `F(t)`, in code or in specs, must prove `P` at `t` |
| `ensures Q` | goal list | `Q` must hold at every `return` and at the end; callers then know `Q` |
| `ensures Q` on a function | goal list | the body is proved against `Q`, with `Q` already known at the function's own recursive calls (an induction Dafny does by itself). Every use `F(t)` then knows `Q` at `t`, which unfolding the body alone may not give |
| several `ensures` clauses | context | each clause is checked for well-formedness assuming the clauses above it, so an `ensures` that indexes `F(s)[i]` needs the length `ensures` first |
| `modifies a` | goal list | the method may write `a`; every other existing object must stay unchanged |
| `modifies this` (method of a class) | goal list | the body may write every field of `this`. Callers learn that other objects are unchanged only when they know the objects differ (`c != d`), and they know nothing about the fields of `this` beyond the `ensures`: an unchanged field needs `ensures g == old(g)` |
| `reads a` (functions) | goal list | the function may depend only on the objects listed |
| `reads a` (what callers learn) | context | the function's value depends only on the objects listed, so after a write to an object known to be different (`a != b`, or `fresh`) `F(a)` keeps its value. Without `a != b` the two may alias and the value is forgotten |
| `` reads this`f `` / `` modifies this`f `` (a field frame) | goal list | the frame is one field: the function may read only `f`, the method may write only `f`. Writing another field, or calling a function with a bigger frame, is an error |
| `new C(args)` (constructor call) | context | the constructor's `ensures` hold of the new object and it is fresh; the caller never sees the constructor body, so a field the `ensures` does not mention is unknown |
| `old(e)` | | the value of `e` when the method started (in `ensures` and in the body) |
| `fresh(b)` | | `b` was allocated during the method, so it differs from every older object |

## Statements that add facts

| Annotation | Changes the | Effect |
|---|---|---|
| `x := e;` | context | afterwards `x` equals the value of `e` computed before the assignment; facts about the old value no longer describe `x` |
| `x, y := e1, e2;` (simultaneous assignment) | context | every right-hand side is evaluated before any variable changes, so `x, y := y, x` swaps; `x := y; y := x;` does not |
| `a[i], a[j] := a[j], a[i];` (swap of two cells) | context | both cells are read before either is written; every other cell keeps its value, and `multiset(a[..])` is known unchanged. If the two left-hand sides may be the same cell they must get the same value, which a swap does. A plain overwrite `a[i] := a[j]` does not keep the multiset |
| `if c { A } else { B }` | context | `c` is known in `A` and `!c` in `B`; each path is checked separately against every `ensures`; after the `if` only what holds on both paths is known |
| `return e;` | goal list | assigns the out-parameter and ends the path, so every `ensures` is a goal at that point. Inside a loop it also leaves the loop, and the invariant is not checked on that pass. Code after `if c { return e; }` knows `!c` |
| a method call `M(a, k);` / `r := M(x);` | context | `M`'s `requires` at the arguments become a goal and its `ensures` become known (with `old` meaning just before the call); `M`'s body is never seen. Every fact about an object in `M`'s `modifies` that the `ensures` does not restate is forgotten, other cells of the same array included |
| `assert F;` | goal, then context | prove `F` here; afterwards `F` is known |
| an `assert F;` or `ensures` that fails | context | it is reported, then assumed: a later goal on the same path that follows from `F` is not reported. Fix the first error first |
| `assert F by { … }` | goal | prove `F` using the block; the block's own facts stay inside it |
| a lemma call `L(x);` | context | `L`'s `requires` at `x` become a goal; its `ensures` at `x` become known |
| `var r := L(x);` with `lemma L(..) returns (r: T)` | context | `L`'s `requires` at `x` become a goal; its `ensures` about `x` and `r` become known, with `r` naming the value the lemma produced |
| `var x :\| P(x);` (assign such that) | goal, then context | first the goal `exists x :: P(x)`; afterwards `P(x)` is known and nothing else about `x`. It turns a known `exists` into a name you can use |
| `assert P(t);` before an `exists x :: P(x)` goal (a witness) | context | the verifier never invents a witness: it tries only terms already in the proof. Asserting `P` at a concrete `t` puts the term in, and the `exists` follows |
| `ghost var g := e;` | context | `g == e` is known, as for any local, but `g` exists only for the verifier. A snapshot such as `ghost var s := a[..];` names the contents at that point, so later code can compare against it after writes. Compiled code may not read `g` |
| `forall x \| R(x) ensures Q(x) { … }` | context | prove `Q(x)` for an arbitrary `x` (the body may call a lemma at `x`), then `∀ x. R(x) ⟹ Q(x)` is known |
| `forall x \| R(x) { L(x); }` (no `ensures`) | context | when the body is a single lemma call, Dafny takes that lemma's `ensures` as the conclusion, so `forall x :: R(x) ==> (L's ensures at x)` becomes known. With more than one statement in the body nothing is concluded (a warning) |
| `forall i \| R(i) { a[i] := e; }` (aggregate assignment) | context | all writes happen at once, every right-hand side read in the state before the statement; afterwards `a[i] == e` for every `i` in `R` and the other cells are unchanged. No loop or invariant. Two values of `i` that may write one cell with different values are an error |
| `match t { case Leaf => … case Node(l, v, r) => … }` (in a lemma or method) | goal list | one goal per constructor. In each case `t == Node(l, v, r)` is known, so functions defined by `match` on `t` unfold one level, and a lemma call on `l` or `r` is a structural induction hypothesis (they count as smaller). Every constructor needs a case |
| `calc { e0; { hint } e1; … }` | goal | an equation becomes a chain of steps, each proved separately, with its own hint |
| a `calc` hint `{ L(x); }` | goal | `L`'s `ensures` is known for that one step only; after the `calc` only its conclusion `e0 op en` is known |
| `var x :- M(args);` (on a failure-compatible type) | goal list | adds an early-return path: if the result `IsFailure()`, the method returns its `PropagateFailure()` and every `ensures` is a goal there (reported at the `:-` line). On the other path `x` is the result's `Extract()` and `M`'s `ensures` are known. The type needs `IsFailure()` and `PropagateFailure()` (written generic `<U>` only when the success type may change), plus `Extract()` for the `var x :-` form; a valueless `:- M();` needs no `Extract()`. Without `IsFailure` the `:-` is a resolution error |
| `assert s == t;` on sequences | context | compares `s` and `t` element by element (extensionality); afterwards `s == t` is known, so functions of `s` can be rewritten as functions of `t` |
| `reveal f();` | context | the body of an `opaque` function `f` becomes known at this point |

## Loops

| Annotation | Changes the | Effect |
|---|---|---|
| `invariant J` | goal list | three goals replace the loop: `J` before the first pass, `J` kept by one pass (assuming `J` and the guard), and the code after the loop from `J` and the negated guard. Facts about variables the loop changes are forgotten unless they are in `J` |
| a bound invariant `i <= a.Length` (well-formedness) | goal list | every index inside an invariant must be in range wherever the invariant is assumed, including after the last pass. An invariant reading `a[k]` for `k < i` needs the bound, or it fails on itself; a guarded form `i < \|s\| ==> P(s[i])` needs none |
| facts Dafny infers about a loop (no annotation) | context | with no invariant Dafny still knows two kinds of fact at the loop head. Constant bounds on a variable changed only by adding constants: `i >= 0` for `i := 0` counted up, `i >= 5` for `i := 5` counted up, even when another counter drives the guard. And the loop's (guessed) measure is at most its value on entry: `p := 1; while p < n { p := 2 * p; }` gives `p >= 1`, and `i := n; while i > 0 { i := i - 1; }` gives `i <= n`. So such an invariant can be silently redundant. A `p` doubled in a loop driven by another counter gets no bound, and the bound from the guard (`i <= a.Length` after `while i < a.Length`) is never inferred |
| `break` | context | the loop gets a second exit: after it, either the invariants and the negated guard hold, or the state at the `break`. The invariant is not checked at a `break`, so a wrong `break` shows up as a postcondition (or later assertion) error |
| a nested loop | context | the inner loop forgets only what it changes: outer facts about variables it does not assign survive, but if it writes an array, every cell is forgotten unless the inner loop restates the outer invariant. The miss is reported on the outer invariant |
| `for i := lo to hi` | context | in the body `lo <= i < hi` is known; after the loop the invariants hold at `i = hi`; `i` exists only inside |
| `for i := lo to hi` (goals) | goal list | adds the goal `lo <= hi` before the loop; at the loop head `lo <= i <= hi` is known with no invariant |
| `for i := hi downto lo` | context | adds the goal `lo <= hi` before the loop. `i` runs from `hi - 1` down to `lo`: in the body `lo <= i < hi`, because `i` has already been decreased. The invariants are proved at `i = hi` on entry and hold at `i = lo` after the loop |
| `decreases e` | goal list | every pass (or recursive call) must make `e` smaller and keep it bounded below. Dafny guesses it for most loops and recursions |
| no `decreases` on a loop (the guessed measure) | goal list | Dafny guesses a measure from a comparison guard (`i < n` gives `n - i`). For a guard such as `x > 0 \|\| y > 0` or `m % 2 == 0` it guesses none; write `decreases e` |
| `decreases *` on a loop | goal list | removes the loop's termination goal. It is allowed only in a method that is itself declared `decreases *`, and every caller of that method must be `decreases *` too |
| a loop inside a method with `modifies a` | | the loop may write `a`; arrays allocated in the method may be written too |
| a loop that writes an array | context | if the loop body writes the heap, at the loop head Dafny forgets every cell of every array the loop may modify. Without a loop `modifies` that is every array in the method's `modifies` and every array allocated in the method, including ones the loop never writes: a `b[0] := 7` before a loop that writes only `a` is forgotten even with `a != b`. So the cells the loop does not write need their own invariant (`forall k :: … ==> a[k] == old(a[k])`), or the loop needs a `modifies`. A loop that writes nothing keeps everything |
| `modifies x` on a loop | goal list | the loop may write only `x`; every other array, including arrays allocated earlier in the method, keeps its contents across the loop. Without it those arrays' contents are forgotten |

## Recursion, induction and termination

| Annotation | Changes the | Effect |
|---|---|---|
| automatic induction (a lemma with no attribute) | context | Dafny inducts on the lemma's parameters by itself, so a simple inductive lemma verifies with an empty body. A lemma with no parameters (`ensures forall n :: P(n)`) gets no induction, and its empty body fails |
| `{:induction false}` (on a `lemma`, `least lemma` or `greatest lemma`) | context | turns off Dafny's automatic induction: the lemma's own `ensures` at smaller arguments is no longer assumed, so the induction hypothesis is known only where the body calls the lemma on a smaller argument (for a `greatest lemma`, the co-inductive hypothesis at a smaller depth, e.g. `L(s.tl)`). A spec lemma Dafny would prove by itself carries it, so the stub `{ }` fails. A guide lemma whose step is a recursive call carries it too: without it the call is redundant and guide_sync reports the step as not needed |
| a recursive lemma call `L(n - 1);` / `L(s[1..]);` | context | the induction hypothesis: `L`'s `ensures` at the smaller argument becomes known. It also adds a termination goal: the argument must be smaller under `L`'s `decreases` |
| no `decreases` on a function or lemma (the default measure) | goal list | the measure is the parameters in order, compared lexicographically: `L(m, n - 1)` and `L(m - 1, n + 5)` pass, `L(m + 1, n - 1)` does not. A datatype parameter gets smaller only to a value structurally inside it (a field, or a field of a field); a sequence only to a slice of itself (`s[1..]` and `s[..\|s\| - 1]` count; `[7] + s[2..]` does not even though it is shorter, so write `decreases \|s\|`) |
| `decreases e1, e2` (functions and lemmas) | goal list | every recursive call must lower the tuple lexicographically: `e1` goes down, or `e1` stays and `e2` goes down. The `int` component that goes down must be `>= 0` in the caller; the value passed may be negative (`decreases x` with `if x < 0 then 0 else G(x - 1)` verifies). Components after it are unconstrained |
| a mutually recursive group (functions or lemmas that call each other) | goal list | every call inside the group compares the caller's measure with the callee's, so all members need matching measures. If one member has `decreases n - i` and its partner keeps the default (the parameters), the calls fail in both directions |
| `least predicate P(x) { rules }` | context | `P(x)` holds when finitely many uses of the rules reach `x`. The verifier unfolds it about two levels by itself, so a longer derivation needs a stepping-stone `assert P(mid);`. A negative fact `!P(a)` comes from unfolding only when the unfolded body is false outright (`!P(-1)` for `P(n) = n == 0 \|\| (n > 0 && P(n - 1))`). When unfolding only leads to more `P` terms (`!Ev(1)` for `Ev(n) = n == 0 \|\| Ev(n - 2)`), it needs a least lemma |
| `least lemma L(x) requires P(x) ensures Q(x)` | context | an induction on the derivation of `P(x)`: the body may call `L` on the premise of the rule that fired, even on an `int` argument with no `decreases`, and the call adds `Q` there. A plain `lemma` recursing on an `int` fails its termination goal instead |

## Definitions

| Annotation | Changes the | Effect |
|---|---|---|
| a function or predicate body (not `opaque`) | context | `F(t)` equals the body at `t` wherever it appears. On a symbolic argument a recursive function unfolds about two levels by itself: `Pow2(i + 2) == 4 * Pow2(i)` yes, `Pow2(i + 3)` no, so add a stepping-stone `assert`. On a literal argument it unfolds further, but not without limit: `Pow2(10) == 1024` verifies, while `Pow2(15) == 32768` and `Sum(15) == 120` do not |
| `opaque function F` | context | `F`'s body is not known anywhere outside a `reveal F();`, not even on literals; only its signature and `ensures` |
| `reveal F();` (its reach) | context | the body is known on every path after the `reveal`: it is a fact added along the control flow, not scoped to a block. After `if b { reveal F(); }` it is known only where `b` held, so not after the `if`, but a reveal in both branches, or in a bare `{ … }` block, is known afterwards. It does not escape an `assert … by { reveal F(); }` or a `calc` hint. A lemma that reveals passes only its `ensures` to callers |
| `ghost predicate` / `ghost function` | | usable only in specifications (`requires`, `ensures`, `assert`, invariants, lemmas, ghost code); a call from compiled code is a resolution error. Needed when the body quantifies over an unbounded type |
| `export provides F, L reveals G` (module export set) | context | in importing modules a provided function `F` has only its signature and `ensures` (its body is hidden), a provided lemma `L` gives its `ensures` when called, and a revealed `G`'s body is known |

## Expressions

| Annotation | Changes the | Effect |
|---|---|---|
| `if c then e1 else e2`, `A && B`, `A ==> B` | context | `c` (or `A`) is known while `e1` (or `B`) is checked, and `!c` while `e2` is. So `0 <= i < \|s\| && s[i] > 0` is well-formed and `s[i] > 0 && 0 <= i < \|s\|` is not |
| `assert F; e` (inside a function body) | goal, then context | prove `F` at that point of the expression, then `F` is known in `e`. The way to probe inside a function body |
| a lemma call in a function body `L(x); e` | context | `L`'s `requires` at `x` become a goal and its `ensures` are known while `e`, and the function's own `ensures`, are checked |
| `s[lo..hi]`, `s[..k]`, `s[k..]` (slices, also `a[..k]` on arrays) | goal | adds the goal `0 <= lo <= hi <= \|s\|`. Known by themselves: `\|s[k..]\| == \|s\| - k`, `s[..k] + s[k..] == s`, `\|s + t\| == \|s\| + \|t\|` |
| `s + [v]`, `s[i := v]` | context | known with no step: `s + [v]` has length `\|s\| + 1`, `v` last and `s` as its prefix; `s[i := v]` has the same length, `v` at `i` and every other element unchanged |
| `x in s` / `x !in s` (sequences, also `a[..]`) | context | interchangeable with index facts in both directions: `x !in s` follows from `forall j :: 0 <= j < \|s\| ==> s[j] != x` and gives it back; `x in s` follows from a known `s[m] == x` |
| `m[k]` (map lookup) | goal | adds the goal `k in m`; a guard (`if k in m then m[k] else d`, `k in m && …`) supplies it |
| `m[k := v]`, `a + b` (maps) | context | `m[k := v]`: `k` is a key with value `v`, every other key keeps its membership and value. `a + b`: the keys of both, and on a shared key the right map wins |
| `d.x` (datatype destructor) | goal | adds the goal `d.C?`, where `C` is the constructor with field `x`; guard it with `requires d.C?`, `if d.C?` or `d.C? && …` |
| `d.C?` (discriminator), `C(e)` (constructor) | context | every value is built by exactly one constructor, so ruling out the others decides it (`!o.None?` gives `o.Some?`); after `r := Some(3)`, `r.val == 3` is known |
| `d.(f := v)` (datatype update) | context | the result's `f` is `v` and every other field equals `d`'s |
| `x / d`, `x % d` | goal | adds the goal `d != 0` (also for `real` division) |
| `x % m` with `m > 0` | context | Euclidean: the result is in `0 .. m - 1` even for negative `x` (`-7 % 3 == 2`, `-7 / 3 == -3`), with no step even for a symbolic `m > 0`. Adding a literal multiple of a literal modulus keeps the result with no step (`(x + 10) % 5 == x % 5`). With a symbolic multiple and modulus (`(x + k * m) % m == x % m`) the verifier runs out of resource: prove that as a lemma |
| `seq(n, i => e)`, `new T[n](i => e)` (initializer lambdas) | context | the length and every element `e` at `i` are known. The lambda body is checked on its own, so indexing inside it needs `i requires 0 <= i < \|s\| => s[i]`, and that `requires` must then hold for every index below `n` |
| `set k \| R(k) :: F(k)` (set comprehension) | context | `y` is a member exactly when `y == F(k)` for some `k` with `R(k)`. Proving a value is a member needs the term `F(t)` for a witness `t` in the proof (`assert Sq(3) == 9;` before `9 in S`). The size is not known. The range must bound `k`, or the file does not resolve |
| set operators `A + B`, `A * B`, `A - B`, `A <= B`, `==`; `x in {a, b, c}` | context | membership in each is known element by element, and set equality is proved member by member with no step. `x in {a, b, c}` gives `x == a \|\| x == b \|\| x == c`. Some size facts are known with no step (`\|s - {x}\| == \|s\| - 1` for `x in s`, `\|s + {x}\| == \|s\| + 1` for `x !in s`, `\|A + B\| <= \|A\| + \|B\|`). Others are not and need a lemma: `\|A * B\| <= \|A\|`, and `\|A\| <= \|B\|` from `A <= B` |
| `multiset(s)` | context | `multiset(u + v) == multiset(u) + multiset(v)` is known, but only on a written `u + v`: split `s` first with `assert s == s[..k] + s[k..];`. From `multiset(s) == multiset(t)` and `x in s`, `x in t` needs `assert x in multiset(t);` |
| `m[x := n]` (multiset count update) | goal | adds the goal `n >= 0`. A count `m[x]` is a `nat`, and `x in m` exactly when `m[x] > 0` |
| `e as T` (conversions) | goal | widening (`as int`, `bv8` to `bv16`) adds no goal. Narrowing adds the goal that the value fits: a newtype's constraint, a valid `char` code, a smaller `bvN`; `r as int` on a `real` needs `r` to be whole (use `r.Floor` to round) |
| `r.Floor`, `n as real` | context | `r.Floor as real <= r < r.Floor as real + 1.0` is known (it rounds down: `(-2.5).Floor == -3`); `n as real` agrees with `+` and comparisons |

## Types

| Annotation | Changes the | Effect |
|---|---|---|
| `nat` and subset types `type T = x: int \| P(x)` | goal | every value of type `T` is known to satisfy `P`. Storing a value into `T` (assignment, argument, result, an operation on a `T` variable) adds the goal `P(value)`. Note `var i := n;` with `n: nat` makes `i` a `nat`; write `var i: int := n;` to let it go negative |
| `witness w` (on a subset type) | goal | the declaration must show the type is inhabited; Dafny tries only `0` by default, and `witness w` replaces that goal with `P(w)` |
| `newtype T = x: int \| P(x)` | goal | every arithmetic result on `T` and every `e as T` must satisfy `P`; there is no wrap-around |
| `bvN` (bit-vector types) | goal | arithmetic wraps modulo 2^N and goals are decided bit by bit, so a true fact needs no proof steps. A shift amount must be at most N |
| `C?` vs `C` (class types) | goal | reading through `x: C?` adds the goal `x != null` (a guard `x != null && …` or `if x != null` supplies it). A `C` is non-null by its type, and comparing it with `null` is a warning, which fails the checker |
| `<T(==)>` (type parameter with equality) | | values of `T` may be compared with `==` / `!=` in compiled code. Without `(==)` such a comparison in compiled code is a resolution error, reported before verification. Ghost code (a `ghost predicate`, specs, lemmas) may compare values of any `T` |

## Quantifiers and triggers

| Annotation | Changes the | Effect |
|---|---|---|
| a `forall` fact in the context (`requires`, invariant, lemma `ensures`) | context | it is used only at terms already in the proof that match its trigger. A fact at a new index needs that term mentioned: from adjacent sortedness `s[k] <= s[k + 1]`, `s[i] <= s[i + 2]` needs `assert s[i + 1] <= s[i + 2];` first. The all-pairs form `forall p, q :: p < q ==> s[p] <= s[q]` gives any pair directly |
| mentioning a term (`var t := f(1);`) | context | puts the term into the proof, so a quantifier whose trigger needs it is instantiated from that line on. A reflexive `assert f(1) == f(1);` is simplified away and mentions nothing |
| `forall x {:trigger T(x)} :: P(x)` | context | the fact is instantiated at `t` only when a term `T(t)` occurs, replacing the trigger Dafny would pick (even when `T` is not in the body) |

## Reading the verifier output

| Dafny says | It means |
|---|---|
| a postcondition could not be proved on this return path | at that return, the context does not imply the `ensures` named in "Related location" |
| Related location: this proposition could not be proved | points into the body of a predicate (or a `requires`) used by the failing goal, at the part that does not hold |
| this loop invariant could not be proved on entry | the invariant is false before the first pass |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again |
| assertion might not hold | the asserted fact is not known at that point |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` |
| function precondition could not be proved | a function is applied (in code, an invariant or a spec) where its `requires` is not known; the related location is the `requires` |
| index out of range | an index is not known to be in bounds |
| index 0 out of range / index 1 out of range | a 2-D array access `t[i, j]`: index 0 is not known `< t.Length0`, or index 1 not `< t.Length1` |
| upper bound below lower bound or above length of sequence (or: of array); lower bound out of range | a slice's bounds are not known to satisfy `0 <= lo <= hi <= \|s\|` |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known |
| possible division by zero | a divisor in `/` or `%` is not known to be nonzero |
| destructor 'x' can only be applied to datatype values constructed by 'C' | a field `d.x` is read where `d.C?` is not known |
| target object might be null | a field read or call through a `C?` reference not known to be non-null |
| decreases expression might not decrease | the termination measure is not shown to shrink |
| decreases clause might not decrease | the same for a function or lemma: a recursive call (or a call inside a mutually recursive group) does not shrink the written `decreases` |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order, or a datatype/sequence argument that is not a part of the caller's); write `decreases` on what shrinks |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure for the loop (the guard is not a comparison), or its guess fails; write `decreases e` |
| decreases expression must be bounded below by 0 (or: at index k) | the caller's value of an `int` measure (or of tuple component k, the component that goes down) is not known to be `>= 0` at the recursive call. The value passed to the call may be negative |
| decreases expression must be bounded below by 0 at end of loop iteration | the loop's measure is not known to be `>= 0` at the start of some pass. The check is reported at the end of the pass, and it also covers the first pass (the entry value). The value after the last pass may be negative (`while i >= 0 decreases i { i := i - 1; }` verifies). Add the bound as an invariant or change the measure |
| the calculation step between the previous line and this line could not be proved | one `calc` step needs a hint |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` |
| lower bound must not exceed upper bound | a `for i := lo to hi` (or `downto`) loop where `lo <= hi` is not known |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` goal of a `:\|` is not known; supply it by a `requires` or an `assert` it follows from |
| out-parameter 'y', which is subject to definite-assignment rules, might be uninitialized at this return point | some path reaches a return without assigning the out-parameter |
| value does not satisfy the subset constraints of 'nat' | an `int` value is stored or passed where a `nat` (or another subset type) is expected and is not known to be `>= 0` |
| result of operation might violate subset type constraint for 'nat' | an operation on a `nat` variable may go negative; the variable may be `nat` only by inference (`var i := n;`) |
| result of operation might violate newtype constraint for 'T' | an operation or conversion on newtype `T` may leave its range |
| cannot find witness that shows type is inhabited (only tried 0); the given witness expression might not satisfy constraint | a subset type whose constraint excludes 0 needs `witness w`; the second message says `w` itself fails the constraint |
| value to be converted might not fit in char (or: in bv8) | a narrowing `e as char` / `e as bvN` where the value is not known to fit |
| shift amount must not exceed the width of the result | a `<<` or `>>` amount is not known to be at most the bit width |
| the real-based number must be an integer | `r as int` where `r` is not known to be whole; use `r.Floor` |
| new number of occurrences might be negative | a multiset update `m[x := n]` where `n >= 0` is not known |
| missing case in match expression: C(_, _) | a `match` has no case for constructor `C` (in a statement: `missing case in match statement: C`) |
| insufficient reads clause to read array element (or: to read field) | a function body reads an array or field its `reads` does not list; add `reads a` / `reads this` |
| insufficient reads clause to invoke function | the called function reads more than the caller's `reads` allows |
| assignment might update an array element not in the enclosing context's modifies clause | the method writes an array that is not in its `modifies` and not allocated (or known `fresh`) in it |
| assignment might update an object not in the enclosing context's modifies clause | a field write to an object (or a field) the method's `modifies` does not list |
| call might violate context's modifies clause | the callee may modify an object that the caller itself may not modify |
| when left-hand sides a[j] and a[i] refer to the same location, they must be assigned the same value | a simultaneous assignment may write one cell twice with different values |
| left-hand sides for different forall-statement bound variables might refer to the same location | an aggregate `forall` assignment may write one location for two bound values with different values; make the index injective |
| all array indices must be in the domain of the initialization function (or: all sequence indices) | the `requires` of an initializer lambda in `new T[n](…)` or `seq(n, …)` is not known for every index below `n` |
| Verification out of resource | the verifier gave up within the resource limit, often on a nonlinear goal or when a needed step is missing; split the goal into smaller asserts or lemmas |
| Warning: this branch is redundant | earlier cases already cover this one, often because a constructor name was misspelled and became a variable pattern that matches everything. Warnings fail the checker |
| Warning: Could not find a trigger for this quantifier | the quantifier's body has no function or index term to trigger on (e.g. only arithmetic). Warnings fail the checker; name the body as a predicate and quantify over that, or add `{:trigger}` |
| Warning: Triggers were added to this quantifier that may introduce matching loops | the chosen trigger can produce new matching terms from its own instances (e.g. `s[i]` and `s[(i - 1) / 2]` in one body). Warnings fail the checker; give an explicit `{:trigger}` |
| Warning: the quantifier has the form 'exists x :: A ==> B', which most often is a typo for 'exists x :: A && B' | `exists x :: A ==> B` is true for any `x` outside `A`, so it says almost nothing; write `&&`. Warnings fail the checker |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement without `ensures` whose body is not a single lemma call: nothing is concluded; add `ensures` |
| Ambiguous use of && and \|\|. Use parentheses to disambiguate. | a parse error: `A && B \|\| C` needs parentheses |
| expression is not allowed to invoke a method | a method call inside an expression (`Two(1) + 1`); make one call per statement and bind its result to a local |
| ghost variables such as g are allowed only in specification contexts | compiled code reads a ghost variable (it may be ghost by inference, from a ghost initializer) |

## Common moves

- **Unfold a recursive function on a slice** whose definition peels off the last element:
  `assert s[..k + 1][..k] == s[..k];` lets `F(s[..k + 1])` unfold to `F(s[..k])` and `s[k]`.
- **Unfold a front-recursive function on an append:** `assert (s + t)[1..] == s[1..] + t;` lets
  `F(s + t)` unfold to `s[0]` and `F(s[1..] + t)`. On a suffix `s[i..]` no step is needed:
  `F(s[i..])` unfolds to `s[i]` and `F(s[i + 1..])` by itself.
- **A sequence equation as a goal** is proved element by element with no step (equal lengths,
  equal elements), e.g. `a[..] == b[..]` from a pointwise fact. `s[..|s|] == s` and
  `(s + [x])[..|s|] == s` are known by themselves.
- **Turn `a[..a.Length]` into `a[..]`:** `assert a[..a.Length] == a[..];`.
- **Facts that need induction** come from a lemma that calls itself on a smaller argument.
- **Writing one array cannot change another** only when the verifier knows they differ: from
  `new` (`fresh`), or `requires a != b`.

# Dafny reference (4.11)

Cheat sheet for the whole Dafny track. The first part covers the language; then one section per topic folder, 01 to 23.
IDs name the problems that teach or use an entry; `./check dafny E007` checks one problem. In a row whose cells have
several parts split by `;` or `·`, the ID groups may be split the same way.

- **Code blocks** are complete: each one verifies on its own at Dafny 4.11. Text in table cells is a fragment, and `…` stands for omitted code.
- **Warnings are errors here**: a bodyless lemma, an `assume`, or a quantifier without a [trigger](#quantifiers-and-triggers) fails the check.
- What each annotation does to the context and to the goals: [ANNOTATION_EFFECTS.md](ANNOTATION_EFFECTS.md).

**Contents**

- [Language core](#language-core): [Methods, contracts, loops](#methods-contracts-loops) · [Functions, predicates, termination](#functions-predicates-termination) · [Lemmas and proof statements](#lemmas-and-proof-statements) · [Unfolding, opaque, reveal, hide](#unfolding-opaque-reveal-hide) · [Quantifiers and triggers](#quantifiers-and-triggers) · [Basic types](#basic-types) · [Collections](#collections) · [Recursive functions on sequences](#recursive-functions-on-sequences) · [Arrays](#arrays) · [Datatypes](#datatypes) · [Ghost and compiled code](#ghost-and-compiled-code) · [Classes and traits](#classes-and-traits) · [Modules](#modules) · [Inductive and coinductive definitions](#inductive-and-coinductive-definitions) · [Reading errors](#reading-errors)
- [01 Specs, lemmas, proof engineering](#01-specs-lemmas-proof-engineering)
- [02 Arrays: search, sort, partition](#02-arrays-search-sort-partition)
- [03 Functional data structures](#03-functional-data-structures)
- [04 Objects and dynamic frames](#04-objects-and-dynamic-frames)
- [05 Number theory and arithmetic](#05-number-theory-and-arithmetic)
- [06 Graphs and dynamic programming](#06-graphs-and-dynamic-programming)
- [07 Strings, parsing, encodings](#07-strings-parsing-encodings)
- [08 Languages, compilers, automata](#08-languages-compilers-automata)
- [09 Refinement, modules, coinduction](#09-refinement-modules-coinduction)
- [10 Computer architecture](#10-computer-architecture)
- [11 Distributed protocols](#11-distributed-protocols)
- [12 Network protocols](#12-network-protocols)
- [13 Storage engines and indexes](#13-storage-engines-and-indexes)
- [14 Transactions and recovery](#14-transactions-and-recovery)
- [15 Security and sandboxing](#15-security-and-sandboxing)
- [16 Trading systems and ledgers](#16-trading-systems-and-ledgers)
- [17 Memory hierarchy](#17-memory-hierarchy)
- [18 RDMA and collectives](#18-rdma-and-collectives)
- [19 GPU kernels](#19-gpu-kernels)
- [20 Processes and scheduling](#20-processes-and-scheduling)
- [21 File systems](#21-file-systems)
- [22 Robot planning and supervisory control](#22-robot-planning-and-supervisory-control)
- [23 Discrete-event and physics simulation](#23-discrete-event-and-physics-simulation)
- [Cheatsheet](#cheatsheet)

## Language core

The language as the easy tour (E001 to E074) and the first three warm-ups (E075 to E077) introduce it, with the rules that every topic uses.

### Methods, contracts, loops

```dafny
method Toward0(x: int) returns (y: int)          // y is the out-parameter, the result
  requires x != 0                                // the caller proves it, the body may use it
  ensures y == x - 1 || y == x + 1               // the body proves it; callers know only this
{ if x < 0 { y := x + 1; } else { y := x - 1; } }
method Triple(n: nat) returns (s: nat)
  ensures s == 3 * n
{
  s := 0;
  var i := 0;
  while i < n
    invariant i <= n && s == 3 * i               // true before the first pass, kept by every pass
    decreases n - i                              // shrinks and stays >= 0; Dafny guesses this one
  { i := i + 1; s := s + 3; }
}
```

| Construct | Write | Note | IDs |
|---|---|---|---|
| call | `var m := M(a, b);` | one call per statement, never inside an expression; callers see only the `ensures` | E002 |
| several results | `returns (q: nat, r: nat)`, `var q, r := DivMod(17, 5);` | | E022, M026 |
| simultaneous assignment | `x, y := y, x + y;` | all right sides are read first | E022, M054 |
| early return | `return false;` · `return true, lo, hi;` | every `ensures` is a goal there; the loop invariant is not | E008, M026 |
| `for` | `for i := lo to hi invariant P(i) { … }` | needs `lo <= hi`. In the body `lo <= i < hi`; after the loop the invariant holds at `hi` | E007, M030 |
| `downto` | `for i := hi downto lo invariant P(i) { … }` | the body sees `hi - 1` down to `lo`; the invariant ends at `lo` | E044 |
| `break` | `if c { break; }` | after the loop you know: invariants and negated guard, *or* the state at the `break`. The invariant is not checked at a `break` | E059, M188, M290, H109 |
| `while` whose guard is `m % 2 == 0`, `P(x)`, `x in m`, `A \|\| B` or an `exists` | write `decreases` yourself | Dafny guesses a measure from comparisons (`<`, `<=`, `>`, `>=`, `!=`), also in `i < n && a[i] != x`, and from `r != {}` or `r != []` | E045, M142, M146 |
| two counters; two kinds of pass | `decreases (m - i) + (n - j)`; `decreases e1, e2` | the pair is lexicographic: `e1` drops, or `e1` stays and `e2` drops | M028; H032 |
| expressions | `if c then a else b` · `var m := e; body` · `match e case … => …` | both arms of an `if` expression are required | E003, E043 |

**What a loop forgets.** At the head, Dafny forgets every variable the loop assigns, and for a record or datatype all its fields.
If the body writes the heap, it also forgets every cell of every array and the fields of every object the loop *may* write, new ones included.
Apart from small facts Dafny infers itself (`i >= 0` for a counter that starts at 0 and only goes up), only invariants bring facts back. A `modifies x` clause on the loop limits the damage. [E011, E085, M051, H042]

- **Nested loops:** the inner head forgets too. The error is reported on the *outer* invariant ("… maintained by the loop"): repeat the outer facts
  inside. A call that writes the array has the same effect: the facts must be in its `ensures`. [M022, M068, M153, M158, H009, H042, H044]
- **After the loop** you have the invariants, the negated guard and those inferred facts, nothing else. Check that they give the `ensures`. [E006]
- **Order of invariants:** a bound such as `i <= |s|` stands above the invariants that index with `i`, and an invariant that gives a function's `requires` stands
  above the one that applies the function. The bound is never inferred from the guard. [E079, M150, M184, M193, H093, H109]

### Functions, predicates, termination

```dafny
function Fact(n: nat): nat { if n == 0 then 1 else n * Fact(n - 1) }            // compiled unless marked ghost
predicate IsWorkday(d: int) { 0 <= d % 7 < 5 }                                  // a function to bool
function Up(i: int, n: int): int decreases n - i { if i >= n then 0 else 1 + Up(i + 1, n) }
function Ack(m: nat, n: nat): nat decreases m, n                                // lexicographic
{ if m == 0 then n + 1 else if n == 0 then Ack(m - 1, 1) else Ack(m - 1, Ack(m, n - 1)) }
function Len(s: seq<int>): nat ensures Len(s) == |s|                            // known at its own recursive calls
{ if |s| == 0 then 0 else 1 + Len(s[1..]) }
function Dbl(n: nat): nat { if n == 0 then 0 else 2 + Dbl(n - 1) }              // the definition used in proofs …
by method {                                                                     // … and the code that runs
  var r := 0;
  for i := 0 to n invariant r == Dbl(i) { r := r + 2; }
  return r;
}
```

| Need | Write | IDs |
|---|---|---|
| yes or no, in code and in specs | `predicate P(x: int) { … }` | E004 |
| read an array or object | `reads a` before the body; reading is a goal, "insufficient reads clause …" | E010, E086 |
| a fact about a recursive result | an `ensures` on the function: assumed at its recursive calls, known at every use | E023, E043, M036, H018, H019 |
| a lemma or assertion inside a function body | `L(x); e` · `assert F; e` · `assert F by { L(x); } e` | E076, M037, M107, H018 |
| fast code for a slow definition | `function F(n: nat): nat { … } by method { … return r; }` | M012 |
| functions that call each other | nothing extra if *every* call in the cycle lowers the measure. If `F(n)` calls `G(n)` and `G(n)` calls `F(n - 1)`: `decreases n, 1` on `F`, `decreases n, 0` on `G` | E062, M004 |
| recursion that counts up | `decreases n - i` | E005, H003 |
| a measure that resets one part | `decreases day, hour`: `hour` may jump up when `day` goes down | E052, M005 |
| what is the default measure? | the parameters in order (streams left out); a datatype or `seq` shrinks only to a part of itself | E005, E052, E072 |

| Symptom | Cause and fix | IDs |
|---|---|---|
| "cannot prove termination; try supplying a decreases clause" | the first parameter (a state, a start value, a disk) changes in the call: name what shrinks, `decreases \|s\|`, `decreases n` | E072, M092, M101, M138, M144, M145, M162, M249, M259, H056 |
| the same, on a rebuilt argument | a tree or list built anew is not a part of the old one: call on a part, or measure a size | M035, M040, H024 |
| "decreases expression must be bounded below by 0" | the measure `B - e` needs a proved bound `e <= B`: an invariant or a lemma call before the loop | E047, M002, H041 |
| a termination error at a loop, and few other errors | after it Dafny looks only at the case of zero passes: a broken invariant and most errors in the code after the loop stay hidden. Fix the measure first | M281 |

### Lemmas and proof statements

```dafny
function G(n: nat): nat { if n == 0 then 5 else G(n - 1) + 4 }
lemma {:induction false} Min5(n: nat) ensures G(n) >= 5        // induction is a call at a smaller argument
{ if n > 0 { Min5(n - 1); } }
lemma All() ensures forall n: nat :: G(n) >= 5
{ forall n: nat ensures G(n) >= 5 { Min5(n); } }               // a lemma at every n
lemma {:induction false} Add(m: nat, n: nat) ensures G(m + n) == G(m) + G(n) - 5
{
  if m > 0 {
    calc {
      G(m + n);
    == G(m - 1 + n) + 4;
    == { Add(m - 1, n); }                                      // a hint, known in this step only
       G(m - 1) + G(n) - 5 + 4;
    == G(m) + G(n) - 5;
    }
  }
}
lemma Fifth(n: int) returns (k: int) requires n % 5 == 0 ensures n == 5 * k { k := n / 5; }
lemma Mix(a: int, b: int) requires exists i :: a == 5 * i  requires b % 5 == 0
  ensures exists k :: 2 * a - b == 5 * k
{
  var i :| a == 5 * i;                                         // use an exists: name a witness, a value that makes it true
  var j := Fifth(b);                                           // a lemma that returns its witness
  assert 2 * a - b == 5 * (2 * i - j);                         // prove an exists: write the witness out
}
```

| Need | Write | Note | IDs |
|---|---|---|---|
| a hint | `assert F;` | proved here, then known. A failed `assert` is reported, then *assumed*: fix the first error first | E016 |
| no automatic induction | `lemma {:induction false} L(…)` | Dafny otherwise tries an induction of its own; specs switch it off when the induction is the exercise | E017, M031 |
| structural induction | `match t case Nil => case Cons(_, u) => L(u);` | one call per part; a call that has a `requires` needs its guard | E029, E030, M034 |
| a chain of equations | `calc { A; == { L(x); } B; == C; }` | each step is proved alone, with its own hint | E018, M057 |
| use a lemma in a method | `L(x);` | its `requires` is a goal, its `ensures` become known | E032 |
| one fact, kept local | `assert P by { L(x); reveal F(); }` | no `;` after the block; only `P` is known afterwards | E050, M002, H095 |
| a lemma for every value | `forall x \| R(x) ensures Q(x) { L(x); }` | one call is one instance. A pair needs `forall x, y \| …` | E024, M003, M061, M062, M223, M228, H034 |
| prove `exists x :: P(x)` | `assert P(t);` · `assert P(t1) \|\| P(t2);` | never invented: the term `t` must be written | E016, E042, E111, E143, M127, M130 |
| use `exists x :: P(x)` | `var x :\| P(x);` · in a branch `if x :\| P(x) { … }` | needs the `exists` as a known fact | E042, M061, M143 |
| a lemma that returns values | `lemma L(…) returns (k: int)`, `var k := L(…);` | the result is ghost; the call cannot be a bare statement | E048, H033, H035 |
| two states | `twostate lemma L(a: array<int>, i: int) requires a[i] == old(a[i]) + 1` | `old` is the caller's entry state | M043 |
| a fact about the new value | call the lemma at the right moment | arguments are read at the call: after `x := …` it speaks of the new `x` | M009, M056, M192, H036, H110 |

- **"cannot establish the existence of LHS values that satisfy the such-that predicate"**: the `exists` behind a `:|` is not known there. Move the `:|` under the `if` or
  case that gives it, or call the lemma that proves it first. [M092, M103, M127, H097]
- **"possible violation of postcondition of forall statement"**: the block does not prove the `ensures` at the arbitrary `x`. Mention the old fact at `x`, and at the element that changed. [M213, M219]

### Unfolding, opaque, reveal, hide

| Need | Write | Note | IDs |
|---|---|---|---|
| how far does `F(n + 4)` unfold? | two levels on a symbolic argument, never upwards. Further on a literal, but not without limit: for a doubling `Pow2`, `Pow2(10)` is computed, `Pow2(20)` is not | | E075 |
| more levels | `assert F(n + 2) == …;`, the value in terms of `F(n)` | a stepping stone within two levels of both ends | E075, M095, H051 |
| more levels in one lemma | `lemma {:fuel F, k} L(…)` | unfolds `k + 1` levels: 4 with `{:fuel F, 3}` | E075, M262 |
| a concrete run of three or more steps | name each state; assert the run at each suffix, last one first | | M183, M202, H117, H119, H162 |
| hide a body everywhere | `opaque function F(…)` | only the `ensures` are known; prove the rest in lemmas that `reveal F();` | E049, M009 |
| show it | `reveal F();` | from here to the end; inside `assert … by { … }` it stays local | E049, E050 |
| hide bodies in one proof | `hide *; reveal F, G;` · `hide F;` | reveal every function the goal mentions; `ensures` stay known | E077 |

### Quantifiers and triggers

A known `forall` is used only at terms already in the proof that match its *trigger*, a term of its body that Dafny picks or you name.

| Need | Write | IDs |
|---|---|---|
| all, some | `forall i :: 0 <= i < \|s\| ==> P(i)` (with `==>`) · `exists i :: 0 <= i < \|s\| && P(i)` (with `&&`) | E008, E009 |
| all pairs | `forall i, j :: 0 <= i < j < \|s\| ==> s[i] <= s[j]` | M015 |
| your own trigger | `forall i {:trigger T(i)} :: Good(i)`; `assert T(7) == …;` makes it fire at 7 | E051, M010 |
| fire a known `forall` at `t` | mention its term: `assert t in s;` for `forall x :: x in s ==> …`, `assert P(s, i);` for `forall i :: P(s, i)` | M097, M098, M130, M176, H073 |
| fire a multi-trigger | `forall x :: g(x) <= g(x + 5)` needs both terms, `g(t)` and `g(t + 5)`: `assert g(0) <= g(5);` | M010 |

| Symptom | Cause and fix | IDs |
|---|---|---|
| "Could not find a trigger for this quantifier" | the body has only arithmetic, or arithmetic inside its one term, as in `s[p + 1 - d]` or `P(n + 1)`. Quantify over the position, name the body as a ghost predicate, name the updated value, or pass `n + 1` as a parameter | M209, M211, M219, M265, H049, H053, H082, H085, H154, E133 |
| "Triggers were added to this quantifier that may introduce matching loops" | an instance makes the next term, as `s[i]` with `s[(i - 1) / 2]`: write `{:trigger s[i]}`, or name the step, `Move(p, t)` | M011, H017, H151 |
| out of resource with a table invariant | a `forall` fires on its own output: `{:trigger T[p, q]}` on the table's cell, and a named predicate around an inner `exists` | M074, H042, H046, H099 |
| "value does not satisfy the subset constraints of 'nat'" at a binder or `:\|`; "type of the receiver is not fully determined"; an index error on a typed index | the bound variable was inferred as `int`, often from another use such as `j < \|s\|`: give its type, `forall j: nat ::`, `var c: Core :\| …` | M127, M134, M197, M275, H071, H119, H120 |

### Basic types

| Type | Write | Note | IDs |
|---|---|---|---|
| `int`, `nat` | unbounded; `nat` is `int` with `>= 0` | a difference stored in a `nat` is a goal: move it into the branch where it is safe, or use `int` | E021, M187, M189, M190, H109 |
| `/`, `%` | Euclidean: `0 <= x % m < m` also for negative `x` | a goal `m != 0`: helpers need `requires m > 0`. See [topic 05](#05-number-theory-and-arithmetic) | E089, M060 |
| subset type | `type Big = x: int \| x > 9 witness 10` | without `witness`, only `0` is tried: "cannot find witness" | E020 |
| `newtype` | `newtype u8 = x: int \| 0 <= x < 256` | no wrap-around: test and compute in `int`, convert the result, `((a as int + b as int) % 256) as u8` | M058 |
| `bv8`, `bv16`, … | `0x0F`, `x & y`, `x \| y`, `x ^ y`, `!x`, `x << 1`, `x >> 1`, `x as int`, `x as bv16` | wraps; decided bit by bit, so a failing fact is false for some value. Widen before you shift | E070, E105, M059 |
| `real` | `1.5`, `n as real`, `r.Floor` | | E036 |
| `char`, `string` | `'a' <= c <= 'z'`, `c as int`, `n as char` | `string` is `seq<char>`; `'a'` is not `"a"` | E027, M079 |
| tuple | `(3, 2)`, `p.0`, `var (l, r) := e;` | names bind by position | E054, M083 |
| functions | `f: int -> int`, `x => x + 1`, `(s, c) => e`, `(p: (S, T), c: char) => p.0` | functions are not compared by their values: `x => x + 1` against `x => 1 + x`, or `g` against `x => g(x)`, is not known equal. Use one named function everywhere | E038, E047, M033, M102, H159 |
| type parameter | `function F<T(==)>(s: seq<T>, x: T): nat` | `(==)` allows `==` on `T` in compiled code | E023 |

- **Precedence**, tightest first: `as`, then `& | ^`, then `* / %`, then `+ -`, then `<< >>`. Write `(w >> 8) & 0xF`, `(g >> 1) ^ g`, `x & (y + z)`. Mixing `&`, `|`, `^` without parentheses is an error. [E070, M059, M116, M119]
- **"result of operation might violate subset type constraint for 'nat'"** (or another subset type): the operation is computed in that type, as `-A` with `const A: nat`, or `c + 1` for a local `c` of a small id type. Declare the variable `int`, or state it as `v' + 1 == v`.
  A result *stored* in a `nat` gives another text for the same problem: "value does not satisfy the subset constraints of 'nat'". [M213, M268, M271, H032, H037, H154]
- **A local's type is inferred from all its uses.** `var i := n;` with `n: nat` is a `nat` unless some later use needs an `int`; then `i >= 0` is lost, which shows up as "index out of range"
  or as `rem == 0` missing after `while rem > 0`. Write `var i: nat := n;`. [M191, M290, H041, H111, H150]
- The same for maps: `var buf: map<nat, int> := …` when "map<int, int>" is reported as not an instance of the declared type. [M147]

### Collections

All are values: an "update" gives a new one.

| | `seq<T>` | `set<T>` | `multiset<T>` | `map<K, V>` |
|---|---|---|---|---|
| literal | `[1, 2]`, `[]` | `{1, 2}`, `{}` | `multiset{1, 1, 2}` | `map[1 := 10]`, `map[]` |
| size, member | `\|s\|`, `x in s` | `\|s\|`, `x in s` | `m[x]` (a count), `x in m` | `k in m`, `m.Keys`, `m.Values` |
| read | `s[i]`, `s[..k]`, `s[k..]`, `s[i..j]` | | `m[x]` is 0 when absent | `m[k]` needs `k in m` |
| build | `s + t`, `s[i := v]` | `a + b`, `a * b`, `a - b` | `multiset(s)`, `+`, `-`, `m[x := n]` | `m[k := v]`, `m - {k}`, `a + b` |
| compare | `s <= t`: is a prefix of | `a <= b`: subset; `a !! b`: disjoint | `<=` | `==` |
| comprehension | `seq(n, i requires 0 <= i < n => s[i])` | `set x \| x in s && P(x) :: f(x)` | | `map k \| k in s :: e` |
| IDs | E012, E035, E095, E104, E131, M124, M227, H060 | E013, E041, E057, E058, E115, M018 | E014, E053 | E015, E058, M082 |

- `iset` and `imap` are the versions that may be infinite: `iset x: int | x % 3 == 0`, `imap x: int | x % 3 == 0 :: x / 3`. They have no size. [E102, M111]
- A set of pairs: `set i, j | 0 <= i < j < |s| && s[i] == s[j] :: (i, j)`. Every variable needs a bound in the range, and the bound stands left of the read. [E057, M103]
- Pick from a set: `var x :| x in s;`. Walk a set: `while rest != {} { var x :| x in rest; …; rest := rest - {x}; }`. [E026, M167, H092]

| Goal | Known with no step? | IDs |
|---|---|---|
| `x in A + B`, `A == B` on sets | yes, member by member | E013 |
| `\|S + {x}\|` for `x !in S`; `\|S - {x}\|` for `x in S`; `\|A + B\| + \|A * B\| == \|A\| + \|B\|` | yes | E109, M072, H040, H046 |
| the size of a comprehension after one change | no: `assert S' == S + {x};`, and the size follows | M252, H071, H116, H149 |
| `\|A\| <= \|B\|` from `A <= B`; `\|A\| < \|B\|` from `A < B` | no: `assert B == A + (B - A);` gives both, or a lemma that removes one `x :\| x in A` from both sets | H005, H121, H152 |
| `x in (set i, j \| R :: F)` | name the member: `assert t[a][b] == x;`. The other way: `var i, j :\| R && F == x;`, range and test copied | M041, M152, M163, H097 |
| use `A == B` | it fires at members you mention: `assert t in A;` | M163 |
| `multiset(s + t)` | yes, on a *written* `+`: first `assert s == s[..k] + s[k..];` | M025, M243, H001, H013 |
| `x in t` from `multiset(s) == multiset(t)` | no: `assert x in multiset(t);`. This is how a bound survives a sort | M176, M275, H001, H002, H012–H014 |
| `m[k := v]`, `m - {k}`: keys, values, sizes; `(a + b)[k]`: the right map wins | yes. `(a + b)[k := v] == a[k := v] + b` only if `k !in b` | E058, E118, E126, M037, M154, M168, M197, M198, H099, H118 |
| two maps or comprehensions are equal | same keys, then key by key: `forall k \| k in m ensures A[k] == B[k] { L(k); }` | M111, M160, M171, H090, H092, H101 |

- **"the result of a set comprehension must be finite"** (also `map`): bound every variable first, `x in S`, `0 <= i < |s|`, `k in m.Keys`. A `set t: nat | …` over all ids becomes a set over positions. [E136, M103, M110, M161, H059, H139]
- **"element might not be in domain"**: put `k in m &&` before `m[k]`, also in invariants and relations. [E137, M157, M197]

### Recursive functions on sequences

Dafny compares two sequences element by element (*extensionality*) when you **state** the equation. It does not try the equation by itself
when `F(s)` and `F(t)` are different terms. So most missing steps are one `assert` between sequences.

| The function or goal | Assert | IDs |
|---|---|---|
| `F` peels the first element, at `s + t` | `(s + t)[1..] == s[1..] + t` (`s` nonempty), `s + t == t` (empty) | E093, M001, M033, M074, M083, M287, H091, H095 |
| `F` peels the last element, at `a + b` | `(a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1]`, and induct on `b` | M160, M288, H047 |
| `F` peels the last element, at a prefix | `s[..i + 1][..i] == s[..i]`; after the loop `s[..\|s\|] == s` | E040, M020, M067, M082, M267, H047, H097, H098, H150 |
| a lemma or `multiset` at a prefix | `s[..i + 1] == s[..i] + [s[i]]`; after the loop `s[..\|s\|] == s`, on arrays `a[..a.Length] == a[..]` | M016, M020, M028, M068, M158 |
| a slice of a slice | `s[..j][..k] == s[..k]`, `s[a..b + 1][..b - a] == s[a..b]`, `s[..k][1..] == s[1..][..k - 1]` | M090, M259, M261, H053 |
| the first `k` elements of `p + q`, `k >= \|p\|` | `(p + q)[..k] == p + q[..k - \|p\|]` | M262 |
| a lemma about `p + t`, used on `s` | `s == s[..k] + s[k..]`; three parts: `s == s[..a] + s[a..b] + s[b..]` | M001, H001, H091, H095 |
| a fact about `x + (y + z)` | `x + y + z == x + (y + z)`; at the empty rest `s + "" == s`, `[] + s == s` | M088, M159, H048, H094 |
| `Some(u) == Some(v)`, `(u, r) == (v, r)` | `u == v` first: inside a constructor it is not tried | M085, M125, H049, H050 |
| two texts with a common front | `u <= u + v` (`<=` is "is a prefix of", and gives `s == p + s[\|p\|..]`); cancel `a` with `x == (a + x)[\|a\|..]` | E095, E097, M087 |

**Which end does the function peel?** It decides the loop invariant and which appends are free.

| `F` at | head-first, `s[0] + F(s[1..])` | last-first, `F(s[..\|s\| - 1]) + s[\|s\| - 1]` |
|---|---|---|
| `s + [x]` | a lemma by induction: `assert (s + [x])[1..] == s[1..] + [x];` and the call on `s[1..]` | known |
| `[x] + s` | known | the append lemma `TotApp` |
| a loop over `s` | on what is left: `invariant t + F(s[i..]) == F(s)`, no step | on what is done: `invariant t == F(s[..i])`, body `assert s[..i + 1][..i] == s[..i];`, after it `assert s[..\|s\|] == s;` |
| IDs | M056, M159, M187, M191, M192, M288, M290, H051, H110, H115 | M067, M188, M189, H037, H109, H150 |

```dafny
ghost function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) }        // head-first
method Left(s: seq<int>) returns (t: int) ensures t == Sum(s)
{ t := 0;
  for i := 0 to |s| invariant t + Sum(s[i..]) == Sum(s) { t := t + s[i]; } }     // "what is left": no lemma
lemma SumSnoc(s: seq<int>, x: int) ensures Sum(s + [x]) == Sum(s) + x
{ if |s| > 0 { assert (s + [x])[1..] == s[1..] + [x]; } }                        // Dafny adds the induction
method Done(s: seq<int>) returns (t: int) ensures t == Sum(s)
{ t := 0;
  for i := 0 to |s| invariant t == Sum(s[..i])                                   // "what is done": an append lemma
  { SumSnoc(s[..i], s[i]); assert s[..i + 1] == s[..i] + [s[i]]; t := t + s[i]; }
  assert s[..|s|] == s; }
```

- A fold with an accumulator: `invariant F(acc, s[i..]) == F(init, s)`. The prefix form `acc == F(init, s[..i])` is not maintained without an append lemma. [M172, M181, M248, H051, H105]
- An append lemma for a last-first function, and the split of a sum at `k`: `TotApp` and `TotSplit` in [topic 16](#16-trading-systems-and-ledgers).

### Arrays

```dafny
method Demo(a: array<int>, b: array<int>)
  requires a.Length > 1 && a != b                              // two parameters may be the same array
  modifies a
  ensures a[0] == old(a[1]) && a[1] == old(a[0]) && b[..] == old(b[..])
{
  a[0], a[1] := a[1], a[0];                                    // a swap; multiset(a[..]) is kept
  var c := new int[a.Length](i => 3 * i);                      // a fresh array: c != a
  forall i | 0 <= i < c.Length { c[i] := c[i] + 1; }           // all reads before all writes
  assert c[1] == 4;
  var t := new int[2, 3]((i, j) => 10 * i + j);                // rows first: t.Length0 == 2
  assert t.Length1 == 3 && t[1, 2] == 12;
}
```

| Need | Write | IDs |
|---|---|---|
| the old value, the old contents | `old(a[i])`, `old(a[..])`; always the state at the start of the method | E011, E014, E037 |
| a snapshot of this moment | `ghost var s := a[..];` | H013, H017 |
| known cells | `new nat[n](_ => 0)`, `new int[\|s\|](i requires 0 <= i < \|s\| => s[i])`; plain `new` leaves them unknown | E033, E056, E091, M022, H015 |
| all cells at once | `forall i \| 0 <= i < a.Length { a[i] := e; }`; also on `T[i, 0]` | E034, E094 |
| cells that do not change | `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | E011, H012 |
| arrays that differ | `requires src != dst`; `fresh(a)` in an `ensures` | E037, M020 |
| the caller's view | `modifies a`, plus an `ensures` for the cells that stay | E011, E014 |

### Datatypes

```dafny
datatype Trip = Walk(km: nat) | Bus(stops: nat, wait: nat)
function Minutes(t: Trip): nat { match t case Walk(k) => 12 * k case Bus(n, w) => w + 3 * n }
function Delay(t: Trip): Trip { if t.Bus? then t.(wait := t.wait + 1) else t }   // test, then use the field
datatype Rose = Node(val: int, kids: seq<Rose>)                                  // a tree with any number of children
function Size(t: Rose): nat { 1 + SizeAll(t.kids) }
function SizeAll(ts: seq<Rose>): nat { if |ts| == 0 then 0 else Size(ts[0]) + SizeAll(ts[1..]) }
datatype Result<T> = Ok(value: T) | Err(msg: string) {
  predicate IsFailure() { Err? }                                                 // these three members enable :-
  function PropagateFailure<U>(): Result<U> requires IsFailure() { Err(msg) }
  function Extract(): T requires !IsFailure() { value }
}
function Half(a: int): Result<int> { if a % 2 == 0 then Ok(a / 2) else Err("odd") }
function Quarter(a: int): Result<int> { var x :- Half(a); var y :- Half(x); Ok(y) }
datatype Rule<!S> = Rule(start: S, step: (S, char) -> S, good: S -> bool)       // !S: S stands left of an arrow
const Count: Rule<int> := Rule(0, (s, c) => s + 1, s => s > 3)
```

| Need | Write | Note | IDs |
|---|---|---|---|
| test, read, update | `t.Bus?`, `t.wait`, `t.(stops := 1, wait := 2)` | reading or updating a field is a goal `t.Bus?` | E019, E031, E098, E124, E135 |
| match two values | `match (a, b) case (Leaf, _) => … case _ => …` | the first fitting case wins; a case knows that none above it fits; patterns nest | E055, E082, E134, M091, M094, H021, H023 |
| `match` as a statement, followed by code | `match e { case … }` | without braces the last case runs to the end of the block | M174 |
| absent value | `datatype Option<T> = None \| Some(value: T)`; `case Some((v, r)) =>` | declare your own: no standard library here | E028, E096 |
| children in a `seq` or `map` | a function pair `F(t)` / `FAll(ts)`, and a lemma pair in the same shape | calls on `t.kids`, `ts[0]`, `ts[1..]` need no `decreases` | E062, M035, M041, H024 |
| pass failures on | `var x :- M();` | on failure returns at once: each `ensures` is a goal there | E060, M013 |
| function fields | `datatype D<!S> = D(f: (S, char) -> S)` | without `!`, a variance error | E063, E100, M102 |

- **"destructor 'value' can only be applied to datatype values constructed by 'Some'"**, "source of datatype update must be constructed by …": put `o.Some? &&` or `o.Some? ==>` to the left, or `match`. [M085, M089, M121, M236, H069]
- **"Warning: this branch is redundant"**: a general pattern stands above a specific one, or a misspelled constructor became a variable that matches everything. As the last case a misspelling gives no warning. [E055, M091, M187, M195, M240, H112]

### Ghost and compiled code

*Ghost* code exists only for the verifier. Specifications, lemmas and `ghost` declarations may read everything; compiled code may not read ghost values.

| Need | Write | Note | IDs |
|---|---|---|---|
| a predicate over all integers | `ghost predicate By5(n: int) { exists k :: n == 5 * k }` | in code, compute `n % 5 == 0` and tie the two with an `ensures` | E046 |
| ghost parameter, ghost result | `method M(x: int, ghost w: nat) returns (r: int, ghost g: nat)` | a bound or witness for the proof only; call with `var r, g := M(3, 7);` | E047, H041 |
| ghost field of a datatype | `datatype Acct = Acct(bal: int, ghost log: seq<nat>)` | code may write it, not read it; no compiled `==` on the type | E061, H083 |
| ghost variable | `ghost var s := a[..];` | `var c := G(n);` is ghost without a word if `G` is a ghost function | E046, H150 |

| Symptom | Cause and fix | IDs |
|---|---|---|
| "a call to a ghost function is allowed only in specification contexts" | code uses the spec function or the abstraction: compute from the real data | E046, M037, M038, M149, M155, M172, M175, M182 |
| "ghost variables such as n are allowed only in specification contexts"; "assignment to non-ghost variable is not allowed in this context" | the variable was initialized by a ghost function, or the `if` tests one: use a compiled function or method | M170, M172, H150 |
| "old expressions are allowed only in specification and ghost contexts"; "… because the statement is in a ghost context" | code reads or tests `old(…)`: keep a copy, or test the current cell | M075, M236, M237 |
| "quantifiers in non-ghost contexts must be compilable" | bound the variable, `exists a :: 0 <= a < m && …`, or make the code ghost | E046, H058, H152 |

### Classes and traits

```dafny
class Meter {
  var km: int
  var tag: int
  constructor (k: int) ensures km == k { km := k; }                              // a constructor assigns fields
  ghost predicate Valid() reads this { km >= 0 }                                 // the class invariant
  method Drive() requires Valid() modifies this`km ensures Valid() && km == old(km) + 3
  { km := km + 3; }
}
trait Gauge {
  function Level(): nat reads this
  method Fill(d: nat) modifies this ensures Level() == old(Level()) + 10 * d
}
class Tank extends Gauge {
  var cm: nat
  constructor (c: nat) ensures cm == c { cm := c; }
  function Level(): nat reads this { 5 * cm }
  method Fill(d: nat) modifies this ensures Level() == old(Level()) + 10 * d { cm := cm + 2 * d; }
}
method Client() {
  var c := new Meter(5);
  var d := new Meter(0);                                   // fresh, so d != c
  c.Drive();
  assert c.km == 8 && d.km == 0;
  var g: Gauge := new Tank(2);                             // through a trait only its contract is known
  g.Fill(1);
}
```

| Need | Write | Note | IDs |
|---|---|---|---|
| an object field after a call | an `ensures` for each field that matters | with `modifies this`, a field that no `ensures` mentions is unknown to the caller | E064, M042 |
| write one field only | `` modifies c`km ``, `` reads s`next `` | callers then know that every other field is unchanged | E067, E087, H031 |
| two objects | `requires from != to` | `==` on objects is identity; without this they may be one object | E064, M042 |
| a class invariant | `Valid()` in `requires` and `ensures` of every method | | E066 |
| a reference that may be null | type `Node?`; `if p != null { … p.val … }`, `var q: Node := p;` | a `Node` is never null, and comparing it with `null` is a warning | E065, M048, H029 |
| run code in a constructor after the fields are set | `new;`, then methods and field reads | before `new;` you may only assign fields | E064, M045 |
| implement a trait | `class C extends T`, restate the contract | calls through the trait know only the trait's contract | M052, M053 |

Objects that own other objects (`Repr`, `Valid()`, `fresh(Repr - old(Repr))`): [topic 04](#04-objects-and-dynamic-frames).

### Modules

```dafny
module Lib {
  export provides Cap, CapLe reveals Two                   // provides: contract only; reveals: the body too
  function Two(): int { 2 }
  function Cap(x: int): int { if x > 9 then 9 else x }
  lemma CapLe(x: int) ensures Cap(x) <= 9 {}
}
module Client {
  import L = Lib                                           // import opened Lib: names without the L.
  lemma Use(x: int) ensures L.Cap(x) + L.Two() <= 11 { L.CapLe(x); }
}
abstract module Spec { function Lower(a: int): int ensures Lower(a) < a }
module Impl refines Spec { function Lower(a: int): int { a - 1 } }
abstract module UsesSpec { import S : Spec  lemma L() ensures S.Lower(5) < 5 {} }
module UsesImpl refines UsesSpec { import S = Impl }       // Impl must say refines Spec: this line does not check it
```

IDs: export sets E068, M104, M105; refinement E069, E101. More in [topic 09](#09-refinement-modules-coinduction).

### Inductive and coinductive definitions

```dafny
least predicate Hop(n: int) { n == 1 || Hop(n - 3) }                     // derived in finitely many steps
least lemma {:induction false} HopSound(n: int) requires Hop(n) ensures n >= 1 && n % 3 == 1
{ if n != 1 { HopSound(n - 3); } }                                       // induction on the derivation
codatatype Stream = Cons(head: int, tail: Stream)                        // may be infinite
function Down(n: int): Stream { Cons(n, Down(n - 2)) }                   // a self-call inside the constructor needs no measure
function Nth(s: Stream, k: nat): int { if k == 0 then s.head else Nth(s.tail, k - 1) }
lemma {:induction false} NthDown(n: int, k: nat) ensures Nth(Down(n), k) == n - 2 * k decreases k
{ if k > 0 { NthDown(n - 2, k - 1); } }                                  // induction on the index
greatest predicate AllAtMost(s: Stream, m: int) { s.head <= m && AllAtMost(s.tail, m) }
greatest lemma {:induction false} DownAtMost(n: int, m: int) requires n <= m ensures AllAtMost(Down(n), m)
{ DownAtMost(n - 2, m); }                                                // the call at the tail; no decreases
```

| Need | Write | IDs |
|---|---|---|
| induction on *how* `P(n)` was derived | a `least lemma` with `requires P(n)`; call it on what the rule used | E071, M069 |
| refute `P(x)` | `if P(x) { L(x); }` with a least lemma whose `ensures` is false at `x` | E071 |
| an infinite value | `function Down(n: int): Stream { Cons(n, Down(n - 2)) }`: the self-call is an argument of the constructor | E072, E103 |
| the first `k` elements agree | `s ==#[k] t` with `k: nat`; prove it by induction on `k`, `decreases k` | E073, M113 |
| `s == t` on streams | `forall k: nat ensures s ==#[k] t { L(…, k); }`, or a `greatest lemma` | E073, M113 |
| a property of every element, forever | `greatest predicate` and `greatest lemma` | E074, M112 |

### Reading errors

"Could not be proved" means that no proof was found from what is known at that point; the statement may be true. `assert F;` as a probe tells you whether `F` is known.
The full list of messages is in [ANNOTATION_EFFECTS.md](ANNOTATION_EFFECTS.md#reading-the-verifier-output).

- "Related location" names the conjunct of a predicate, `requires` or `ensures` that failed.
- Dafny reports at most five errors per lemma or method, and each `ensures` on one failing path at a time. New errors after a fix are normal. [M147, M164, M169, H085, H100]

| Symptom | Cause and fix | IDs |
|---|---|---|
| "index out of range", "index 0 out of range" (row), "upper bound below lower bound …" | `&&`, `==>`, `if` and the list of invariants are read left to right, top to bottom: the bound stands before the read, `i < n && a[i] < key`, `\|r\| > 0 ==> … r[..\|r\| - 1]` | E009, E079, E080, M079, M085, M088, M172, M175, M263, M288 |
| "possible division by zero" | a helper with `%` or `/` needs its own `requires m > 0` | E076, M060 |
| "Warning: unusual indentation in left-hand operand of ==>" | layout only, but it fails the check: one line, parentheses, or `==>` at the start of its own line | H144, H145, H153 |
| "expression is not allowed to invoke a method" | bind the result first, `var m := M(x);` | E002 |

**"Verification out of resource" and "timed out".** Neither is a verdict: the statement may be true or false. Look for a missing step before you raise a limit.
To find the slow goal, run `dafny verify --isolate-assertions` on a copy, or put `{:isolate_assertions}` on your lemma. [H006, H037, H118, H121]

| Likely cause | Fix | IDs |
|---|---|---|
| a lemma call, slice equation or case is missing, or a definition is wrong | check that first | M189, M195, M277, M284, H006, H090, H109, H110, H159 |
| a product or quotient of unknowns | a lemma over plain variables, one nonlinear fact each: [topic 05](#05-number-theory-and-arithmetic) | M008, M060, M120, H006, H036 |
| `% n` with a variable `n` | wrap with `if k < n then k else k - n`, or make `n` a `const` with a literal value | M203, M238, M279, H025, H083, H157 |
| a quotient that must be guessed | pass it to a lemma, or `assert t / 1000 == t / 10 / 10 / 10;` | M086, H050 |
| slice reasoning, or a quantified fact, inside a big method | move it to a lemma on sequences, called with a ghost snapshot | H012, H013, H017, M063, M065 |
| one query with many cases | one lemma per constructor or per kind of step | M119, H067, H069, H074, H076, H078, H124 |
| a product under a quantifier over all pairs | prove the fact for one pair in a small lemma, then lift it with `forall` | M223, M224, M231 |
| a function body unfolds everywhere | `opaque`, revealed in few lemmas; lemma calls inside `assert F by { … }` | M009, H090, H095 |
| automatic induction | `{:induction false}` and your own call | M098 |
| `!(exists …) ==> same` in an `ensures` | write `changed ==> exists …` | H144, H145 |

## 01 Specs, lemmas, proof engineering

Problems E075–E077, M001–M013, H001–H007.

How to get a true statement accepted: pick the right induction, prove termination, supply the missing fact, and keep what the verifier knows small
(code below). The statements themselves are in the language core: [Lemmas and proof statements](#lemmas-and-proof-statements), [Unfolding, opaque, reveal, hide](#unfolding-opaque-reveal-hide), [Quantifiers and triggers](#quantifiers-and-triggers).

| Induction or measure | Write | IDs |
|---|---|---|
| induct on the side the function peels | front: `if \|s\| > 0 { L(s[1..]); }` · back: `L(s[..\|s\| - 1]);` · datatype: `match`, one call per part | M001, H001, H007 |
| base case `b`; induction that goes up to `b` | `requires n >= b`, `if n > b { L(n - 1); }` · call `L(n + 1)` with `decreases b - n` | M008; M006, H003 |
| follow a two-argument recursion | one lemma call per recursive call, `if` around the edges where `n - 1` or a `requires` fails; for mutual functions, one lemma each, calling each other | H003, H004; M004 |
| the hypothesis is about the wrong argument | prove the statement for *every* value of that argument, then call it at the one you need | E081, H004 |
| a nested call `F(F(x))` | a measure plus an `ensures` on `F` that bounds `F(x)` | M006 |
| a measure on data, or on a growing set `R <= K` | `decreases Fn(x)` with a function you write · `decreases \|K\| - \|R\|` | M007; H005 |

| Missing fact about a multiset | Step that supplies it | IDs |
|---|---|---|
| the rest of a bag | `assert s == [s[0]] + s[1..];` gives it as a difference, `multiset(s[1..]) == multiset(s) - multiset{s[0]}`; sums do not cancel by themselves. Test members in the bag, `x in multiset(t)` | H001, H002 |
| two multisets are equal | count by count: `forall y ensures A[y] == B[y] { … }` | H007 |

```dafny
opaque predicate Low(s: seq<int>) { forall i :: 0 <= i < |s| ==> s[i] < 9 }
lemma LowAt(s: seq<int>, i: int) requires Low(s) && 0 <= i < |s| ensures s[i] < 9
{ reveal Low(); }                              // the interface: callers get this fact, not the body
lemma LowAll(s: seq<int>) requires Low(s) ensures forall i :: 0 <= i < |s| ==> s[i] < 9
{ forall i | 0 <= i < |s| ensures s[i] < 9 { LowAt(s, i); } }
function Sq(x: int): int { x * x }   function Inc(x: int): int { x + 1 }
lemma OnlyInc(x: int) ensures Inc(Sq(x)) == Sq(x) + 1
{ hide *; reveal Inc; }                        // of all bodies, only Inc's is known from here on
```

- **Trap:** a product of unknowns next to a recursive function. "Verification out of resource": move the product into a lemma over plain variables with body `{}`, call it at the big terms. [M008, H006]

## 02 Arrays: search, sort, partition

Problems E078–E080, M014–M030, H008–H017.

Loops over `array<int>`: each invariant describes a *zone* (a range of indices) as done, untouched or unknown. `Sorted(s)` is always the all-pairs
form `forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]`. A sort promises sorted **and** `multiset(a[..]) == multiset(old(a[..]))`; either half alone
has a trivial wrong answer.

```dafny
method NegateRange(a: array<int>, lo: int, hi: int)
  requires 0 <= lo <= hi <= a.Length
  modifies a
  ensures forall k :: lo <= k < hi ==> a[k] == -old(a[k])                         // what changed
  ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])      // the frame: what stayed
{
  for i := lo to hi
    invariant forall k :: lo <= k < i ==> a[k] == -old(a[k])                       // done zone
    invariant forall k :: 0 <= k < lo || i <= k < a.Length ==> a[k] == old(a[k])    // untouched
  { a[i] := -a[i]; }
}
method Caller(a: array<int>, m: int)
  requires 0 <= m <= a.Length  modifies a  ensures a[m..] == old(a[m..])
{
  ghost var tail := a[m..];      // a snapshot of this moment; old(…) always means the method's start
  NegateRange(a, 0, m);
  assert a[m..] == tail;         // facts about cells become a fact about a slice
}
```

| Need | Write | IDs |
|---|---|---|
| a search window `[lo, hi)` | `lo, hi := 0, a.Length`; `invariant 0 <= lo <= hi <= a.Length`; an invariant on what the part *outside* the window cannot hold; every pass must shrink `hi - lo` | M023–M025, H013 |
| a sorted sequence | all pairs, as in `Sorted`; any pair then follows with no step | M015, M184, H109 |
| still a permutation | `invariant multiset(a[..]) == multiset(old(a[..]))` in *every* loop; a one-line swap keeps it with no step | E078, M029, H008 |
| a finished zone that stays finished | its own sortedness is not enough: add a two-index `forall` that relates it to the rest of the array | M030, H014 |
| append `x` and stay sorted | a bound invariant between the elements so far and the next one; guard it when it names `s[i]`: `i < \|s\| ==> …` | M027, M028, H010 |
| `Sorted(a + b)` | with `c := a + b`, in a `forall i, j`: `if i < \|a\| <= j { assert c[i] in a && c[j] in b; }` | H012, H016 |

| Trap | Error text, and the fix | IDs |
|---|---|---|
| `for i := 0 to a.Length - 1` on an empty array | "lower bound must not exceed upper bound" | M030 |
| neighbours in order instead of all pairs | the `Sorted` postcondition fails: getting from neighbours to far pairs needs an induction, with `decreases y - x` and the call at `y - 1` | M015, E080, H153 |

## 03 Functional data structures

Problems E081–E084, M031–M041, H018–H024.

Immutable datatypes. Each has an *abstraction* (a ghost function to a `seq`, `set`, `multiset` or `map` that says what the value means), an
*invariant* (a ghost predicate, `requires` and `ensures` of every operation), and often a *cached field* (a size, rank or height stored in the node).

```dafny
datatype Tree = Leaf | Node(size: nat, left: Tree, key: int, right: Tree)      // size is a cached field
function Size(t: Tree): nat { if t.Leaf? then 0 else t.size }                  // total: safe on any child
ghost function Inorder(t: Tree): seq<int>                                      // the abstraction
{ match t case Leaf => [] case Node(_, l, k, r) => Inorder(l) + [k] + Inorder(r) }
ghost predicate Cached(t: Tree)                                                // the invariant
{ t.Node? ==> Cached(t.left) && Cached(t.right) && t.size == Size(t.left) + 1 + Size(t.right) }
function Make(l: Tree, k: int, r: Tree): Tree                                  // the smart constructor
  requires Cached(l) && Cached(r)
  ensures Cached(Make(l, k, r)) && Inorder(Make(l, k, r)) == Inorder(l) + [k] + Inorder(r)
{ Node(Size(l) + 1 + Size(r), l, k, r) }
lemma {:induction false} SizeOk(t: Tree)                                       // a bridge lemma
  requires Cached(t)  ensures Size(t) == |Inorder(t)|
{ match t case Leaf => case Node(_, l, _, r) => SizeOk(l); SizeOk(r); }
function RootIndex(t: Tree): nat
  requires t.Node? && Cached(t)
  ensures RootIndex(t) < |Inorder(t)| && Inorder(t)[RootIndex(t)] == t.key
{ SizeOk(t.left); Size(t.left) }                                               // lemma call; value
```

| Need | Write | IDs |
|---|---|---|
| two abstractions of one value | a bridge lemma, called on the **parts**; for sets state `forall x :: x in A <==> x in B`, or one direction per `ensures` | M036, M037, H020 |
| an invariant two levels down | `assert P(Node(a, x, b));` on the middle node: a predicate unfolds one level at a time | H022, H023 |
| `F(x + y)` for a traversal `F` | a helper by induction on `x`, called at the terms of the unfolded goal in that order (`+` groups to the left) | M034, M035 |
| an operation too weak to induct on | relax the invariant at the root, or strengthen the lemma by a term that depends on the root; repair at the top | H023 |

| Trap | Error text, and the fix | IDs |
|---|---|---|
| a cached field read on a possible leaf | "destructor 'size' can only be applied to datatype values constructed by 'Node'": read it through a total function | E084, H022 |
| an induction call without its `requires` | "a precondition for this call could not be proved": guard it, `if t.left.Node? { L(t.left); }`; a plain `else` is not enough | E083, H021 |
| an error on the invariant of a rebuilt node | read "Related location: this proposition could not be proved"; it names the conjunct, so the missing bound or bridge call | M036, H022 |

## 04 Objects and dynamic frames

Problems E085–E087, M042–M053, H025–H031.

Classes that own other objects. The *footprint* `Repr` is a ghost set of the object and all it owns, the *abstract state* (`Contents`, `Total`) is
what clients reason about, and `Valid()` ties both to the fields. A *frame* (`reads`, `modifies`) bounds what a function depends on or a method
writes. Basics: [Classes and traits](#classes-and-traits).

```dafny
class Cell {
  var v: int   ghost var Repr: set<object>
  ghost predicate Valid() reads this, Repr ensures Valid() ==> this in Repr { this in Repr }
  constructor () ensures Valid() && fresh(Repr) && v == 0 { v := 0; Repr := {this}; }
  method Bump() requires Valid() modifies Repr
    ensures Valid() && fresh(Repr - old(Repr)) && v == old(v) + 1 { v := v + 1; }
}
class Owner {
  var c: Cell   ghost var Total: int   ghost var Repr: set<object>
  ghost predicate Valid() reads this, Repr ensures Valid() ==> this in Repr
  { this in Repr && c in Repr && c.Repr <= Repr && this !in c.Repr   // guards first …
    && c.Valid() && Total == c.v }                                   // … then the call and the reads
  constructor () ensures Valid() && fresh(Repr) && Total == 0
  { c := new Cell(); Total := 0; new; Repr := {this} + c.Repr; }     // after new; fields may be read
  method Bump() requires Valid() modifies Repr
    ensures Valid() && fresh(Repr - old(Repr)) && Total == old(Total) + 1
  { c.Bump();
    Repr := Repr + c.Repr;       // c.Repr may have grown: take its new objects in
    Total := Total + 1; }        // ghost fields never update themselves
}
```

| Need | Write | IDs |
|---|---|---|
| two owned objects that cannot touch each other | `a.Repr !! b.Repr` (disjoint) in `Valid()` | M053 |
| replace an owned array | `data := nd; Repr := Repr + {nd};` with `nd` from `new`; copy with `forall i \| 0 <= i < n { nd[i] := data[i]; }` | M044, M047, H030 |
| a recursive `Valid()` or method down the links | `decreases Repr`, with `next.Repr <= Repr && this !in next.Repr` before `next.Valid()` | M048, M053 |
| a chain as one ghost sequence of nodes | `forall i :: 0 <= i < \|N\| ==> N[i] in Repr` first, then values, then links `N[i].next == N[i + 1]` | H026–H028 |
| a loop that writes objects | `x.Valid()` as an invariant for the object `x` it changes, and a `modifies` on the loop that lists only what it writes, to keep the rest. After a call only the callee's `ensures` are known | M049, M051, H030, H109, H113 |
| a predicate that a write to another field cannot break | a field frame `` reads s`next `` and an `opaque` predicate | E087, H031 |
| a loop over links | `decreases if p == null then {} else p.Repr`, or a ghost counter `decreases \|N\| - k` | H029; H028 |

| Trap | Error text, and the fix | IDs |
|---|---|---|
| a ghost field or `Repr` not updated | "a postcondition could not be proved on this return path"; the related location is the `Valid()` conjunct to repair | M044 |
| `Valid()` reads a field before the footprint conjunct | "insufficient reads clause to read field" (or "… to invoke function"): put `c in Repr && c.Repr <= Repr` first | M053, H026 |
| a mutator without `fresh(Repr - old(Repr))` | the *client's* next call fails: "call might violate context's modifies clause" | M045, M053 |

## 05 Number theory and arithmetic

Problems E088–E090, M054–M067, H032–H038.

Divisibility, remainders, primes, the Chinese remainder theorem and digit sequences, over `int` and `nat` only. The verifier is complete for linear
facts only; products of unknowns are *nonlinear* and need a step. `/` and `%` are *Euclidean*: for `m > 0`, `0 <= x % m < m` even for negative `x`
(`-7 / 3 == -3`, `-7 % 3 == 2`; C gives `-2`, `-1`).

```dafny
ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }     // an exists, not n % d == 0
lemma DividesMul(d: int, a: int, c: int) requires Divides(d, a) ensures Divides(d, a * c)
{ var k :| a == d * k;              // unpack: name the witness
  assert a * c == d * (k * c); }    // repack: write the new witness out, factors in the predicate's order
lemma MulLe(a: int, b: int, c: int) requires a <= b && c >= 0 ensures a * c <= b * c {}
lemma FactorBound(a: int, b: int, n: int) requires n > 0 && b >= n && a * b < n * n ensures a < n
{ if a >= n { MulLe(n, a, b); MulLe(n, b, n); } }     // where the bound fails, two products contradict
```

| Known with no step (`m > 0`) | Not known: call a lemma |
|---|---|
| `x == (x / m) * m + x % m`, `0 <= x % m < m` | `x == q * m + r`, `0 <= r < m` ⟹ `x / m == q`, `x % m == r`: `DivModUnique(x, m, q, r);` (for a variable tile width: M230) |
| `t / k < c` once `t < k * c` is known (`k > 0`) | the product bound itself: `MulLe` at terms you choose |
| a multiple of `n` strictly between `-n` and `n` is 0, if `n` is one factor | `(a + k * m) % m == a % m`: `ModAddMul(a, k, m);` |
| for `-m <= t < 0`: `t % m == t + m`, `t / m == -1` | `(a * b) % m == ((a % m) * (b % m)) % m`: `ModMul(a, b, m);` |
| `IsPrime(97)`: a bounded `forall` that holds is checked | `!IsPrime(n)`: name a term `n % d` that is 0 [E090]; `Divides(d, n)` ⟹ `n % d == 0`: name `k`, then `DivModUnique(n, d, k, 0);` |

These *toolkit* lemmas (all but `MulLe`) are proved in M060; `DividesLinear(d, a, b, x, y)`, "`d` divides `a * x + b * y`", in E088. Later problems
that use them have them below a `// GIVEN` line.

| Need | Write | IDs |
|---|---|---|
| check a multiple or witness you chose | `var k := …; assert e == t + k * m;` a wrong `k` then fails on that line | M060, M063, M064 |
| a nonlinear step in a loop | a *step lemma*: old values and the update as `requires`, new values as `ensures`, body `{}`; call it before the assignment | M067, H032, H037 |
| scale an inequality by `c >= 0`; cancel `c > 0` | `MulLe(a, b, c);` above; to cancel, `if a > b { MulLe(b + 1, a, c); }` | M231, M285, H110; M293 |
| two running values, each computed from the other | one invariant for each | M054 |

**Nonlinear facts.** The verifier does not find squares or products by itself. Name the number under the square (`var d := a - b; assert d * d >=
0;`), give each product fact its own lemma over plain variables, and pass the big terms at the call. An `assert` in the big proof keeps every variable
in view and is fragile. [M284, M285, M293]

| Trap | Error text, and the fix | IDs |
|---|---|---|
| a nonlinear goal or a wrong lemma argument | "Verification out of resource (Name)", the usual first error here. One nonlinear fact per lemma, a case split, or a regrouping `assert` | M060 |
| the right step inside a busy method | also out of resource: move it to a lemma that gets only the facts it needs | M063, M065, H036 |

## 06 Graphs and dynamic programming

Problems E091–E094, M068–M078, H039–H046.

Graph algorithms with certificates, induction over walks, counting, and DP tables. A graph is an adjacency list `g: seq<seq<nat>>`: `g[u]` lists the
targets of `u`'s edges (repeats and self-loops allowed). A *walk* `p` is a nonempty vertex sequence with `p[i + 1] in g[p[i]]`; it has `|p| - 1`
edges. Weights sit in a square matrix `W`. An optimality spec has two halves: a *witness* that attains the value, and a *bound* over every candidate.

| Need | Write | Note | IDs |
|---|---|---|---|
| append to one row | `b := b[k := b[k] + [x]];` | a seq is a value; `b[k] := …` is rejected | M068 |
| cut or extend a walk | `p[..k]`, `p[i..j + 1]`, `q + [v]`, `p[..a] + p[b..]` with `p[a] == p[b]` | a property defined by a `forall` over neighbours carries over with no step | E092, M070–M072 |
| a value and its witness | `best, w := e, k;` | one invariant "`w` attains `best`", one "`best` bounds all seen" | M074, H039 |
| witnesses for a whole table | a ghost `seq` that grows by one witness per table entry | compiled code may not read it | M074, H045 |
| worklist loop | `while head < \|q\| … decreases n - head` | needs the invariant `\|q\| <= n` | H040 |
| memo table | `if k in m { return m[k], m; }`, store with `m[k := v]` | carry `forall k :: k in m ==> Ok(k) && m[k] == F(k)` | M076 |
| table filled in place | one invariant for the rewritten cells, one for the rest | copy a cell you will overwrite: `var la := a[j];` | M075, M077 |
| table filled by interval length | `for len := 1 to n { for i := 0 to n - len { … T[i, i + len] … } }` | in quantifiers bind the end: `forall p, q :: … q == p + len ==> …` | H043 |

```dafny
ghost predicate Slow(p: seq<int>) { forall i :: 0 <= i < |p| - 1 ==> p[i + 1] <= p[i] + 1 }
lemma {:induction false} Bound(p: seq<int>)                     // induction along a sequence: drop the last element
  requires |p| >= 1 && Slow(p)  ensures p[|p| - 1] <= p[0] + |p| - 1  decreases |p|
{ if |p| > 1 { Bound(p[..|p| - 1]); } }
lemma {:induction false} Climb(k: int) returns (p: seq<int>)    // a lemma that builds its witness
  requires k <= 100  ensures |p| == 101 - k && p[0] == k && p[|p| - 1] == 100  decreases 100 - k
{ if k == 100 { p := [100]; } else { var q := Climb(k + 1); p := [k] + q; } }
lemma {:induction false} Size(S: set<nat>, lo: nat, hi: nat)    // members in lo .. hi - 1: at most hi - lo of them
  requires lo <= hi && forall x :: x in S ==> lo <= x < hi  ensures |S| <= hi - lo  decreases hi - lo
{ if lo < hi { Size(S - {lo}, lo + 1, hi); } }
```

- `exists` by contradiction: `if forall z :: … ==> !P(z) { calls that clash }`, and nothing after it. [M072]
- `Size` above is the lemma for a set size from a range of members. [M072, H040, H046]
- A bound for every candidate: a lemma about one `p`, then `forall p | R(p) { L(p); }`. [M074, H040, H044]

- **Symptom:** "a postcondition could not be proved" after you put `{:trigger P[x]}` on the table invariant. The fact fires only at `P[t]`: end with `forall v | … ensures Q(v) { assert …P[v]…; }`. [M074, H045]

## 07 Strings, parsing, encodings

Problems E095–E097, M079–M090, M287, M288, H047–H053.

Printers, parsers and codecs over `string` (= `seq<char>`) and byte sequences, and string algorithms. A *prefix parser* returns `Option<(T, string)>`:
the value and the unread rest. A *round trip* has two theorems. *Completeness*: `Parse(Print(x) + rest) == Some((x, rest))` for every `rest`.
*Soundness*: if `Parse(s) == Some((x, rest))` then `s == Print(x) + rest`. An encoding is *canonical* if each value has one accepted text; soundness
is what checks it.

Most missing steps are one equation between sequences: see the table in [Recursive functions on sequences](#recursive-functions-on-sequences).

| Need | Write | IDs |
|---|---|---|
| pair in an option | `Some((v, r))`, `case Some((v, r)) =>` (double parentheses) | E096, M088 |
| codes and bytes | `c as int`, `n as char`, `(16 * h + l) as byte`: compute in `int`, convert once where the range is known | M085, M287 |
| recursion on what a call returned | `decreases \|s\|`, plus an `ensures` that bounds the returned rest | M089 |
| loop that cuts `s` into pieces | `invariant F(closed) + open == s[..i]`, and close the last piece after the loop | M081, M083 |
| quotients | `(y * 10 + d) / 10 == y` for `0 <= d < 10` is known, for a literal divisor. In a larger goal, call a lemma with that literal per digit | M086, H050 |
| follow a decoder | under its own tests call `L(s[k..], …)` on the suffix it recursed on; `k >= 1` is enough to terminate | M085, H051 |

```dafny
datatype Option<T> = None | Some(value: T)
function Tally(n: nat): string { if n == 0 then "" else "|" + Tally(n - 1) }      // printer: n bars
function Read(t: string): Option<(nat, string)> {                                 // bars, then a '.'
  if |t| == 0 then None else if t[0] == '.' then Some((0, t[1..])) else if t[0] != '|' then None
  else match Read(t[1..]) case None => None case Some((k, r)) => Some((k + 1, r)) }
lemma {:induction false} Complete(n: nat, rest: string) ensures Read(Tally(n) + "." + rest) == Some((n, rest))
{ if n > 0 { Complete(n - 1, rest); assert Tally(n) + "." + rest == "|" + (Tally(n - 1) + "." + rest); } }
lemma {:induction false} Sound(t: string) requires Read(t).Some?       // induction on the input, one call per recursion
  ensures t == Tally(Read(t).value.0) + "." + Read(t).value.1
{ if t[0] == '|' { Sound(t[1..]); } }
```

| Symptom | Cause and fix | IDs |
|---|---|---|
| the recursive call does not help | the statement must be general: any `rest`, any start `i`, any accumulator ([Languages, compilers, automata](#08-languages-compilers-automata)) | H048, H049, H052 |
| soundness verifies on a decoder that is still a stub | `None` makes its `requires` false: only both theorems pin the decoder | M085, M287 |

## 08 Languages, compilers, automata

Problems E098–E100, M091–M103, H054–H060.

Object languages and machines written as datatypes: evaluators, type checkers, analyses, optimizers, compilers, lexers, automata. An evaluator
`Eval(e, env)` recurses on the syntax. A program that may fail returns an `Option`. A program that may loop gets `fuel: nat`, and `None` means out of
fuel. A pass is *correct* if it keeps the value; when programs can fail it *refines*: a run that gave a result keeps it (M095). A DFA (deterministic finite automaton) is `DFA(delta,
start, acc)`, and `Run(d, q, w)` reads `w[0]` first.

| Need | Write | Note | IDs |
|---|---|---|---|
| both known and equal | `x.Some? && x == y` | `None == None` is true | M093 |
| middle state of a run | `var m := Run(p, x, f).value;` | allowed when the whole run is known to be `Some`: then this part is too | M095, M096 |
| measure for fuel | `decreases fuel, c` | a loop pass lowers the fuel, a part lowers the command. With one part only: "decreases clause might not decrease" | M096, H057, H065, H108 |
| lambda on a pair | `(pq: (S, T), c: char) => (…, …)` | the type is required to use `pq.0` | M102 |
| maps under a binder | `m[x := A][x := B] == m[x := B]`; for `x != y`, `m[x := A][y := B] == m[y := B][x := A]` | assert it before using `F` of one for `F` of the other | H056 |
| both directions of `<==>` | `if A { … }  if B { … }` | use `:\|` on the known `exists`, assert the witness for the goal | M103, H047 |

```dafny
function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) }
function SumAcc(s: seq<int>, acc: int): int { if |s| == 0 then acc else SumAcc(s[1..], acc + s[0]) }
lemma {:induction false} Gen(s: seq<int>, acc: int) ensures SumAcc(s, acc) == acc + Sum(s)   // for every accumulator
{ if |s| > 0 { Gen(s[1..], acc + s[0]); } }                                                  // call at the new one
lemma AtZero(s: seq<int>) ensures SumAcc(s, 0) == Sum(s) { Gen(s, 0); }                      // the claim is one call
```

- The main move is this *generalization*. A run from one start state (stack, context, pair of states) continues from another state, so prove
  the lemma for every state and call it at the next one: the state after `w[0]`, or the updated map. The same holds for a fold with an accumulator. [M098, M102, H054, H056, H092]
- A lemma follows its function: the same `match` or `if` chain, one call where the function calls itself. [E099, M096, M099]
- A claim too weak to induct on ("accepted or not") follows from a stronger equation ("which state"). [M101]
- Hypothesis about `code`, goal about `code[1..]` at `i`: mention the instance at `i + 1`. [H058]

## 09 Refinement, modules, coinduction

Problems E101–E103, M104–M116, H061–H066.

Software in layers (interfaces, implementations, functors) and proofs about infinite objects. An *interface* is an `abstract module`: a type, a ghost
abstraction function to a mathematical value, a ghost invariant `Inv`, and operations known only by contracts. `module X refines Spec` gives the
bodies. A `codatatype` value may be infinite. A `greatest predicate` is the largest solution of its equation: to prove `P(s)` you
may use `P` at the next state. Basics: [Modules](#modules), [Inductive and coinductive definitions](#inductive-and-coinductive-definitions).

| Need | Write | Note | IDs |
|---|---|---|---|
| module parameter (*functor*) | `import B : Spec` in an abstract module; `import B = Impl` in the instance | bodies are proved once, from `B`'s contracts; your `Inv` must contain `B.Inv` | M110 |
| one swap per program | `replaceable module Clock { … }`, `module Impl replaces Clock { … }` | clients write `import Clock` and see only contracts | M106 |
| obligation, generic theorem | a lemma without a body; a lemma with a body that calls it | each refinement proves the first and inherits the second | M111, H063, H066 |
| total abstraction function | `if !Inv(q) then [] else …` | a refinement may not add `requires`; it may fix a constant, `const Cap: nat := 4` | M109 |
| recursion in a refined function | a helper over the concrete type, tied to the abstraction by its `ensures` | a refining function takes no `decreases` | M108 |
| bit-vector | `x: bv3`: decided bit by bit; `x as int` | a set of bit positions needs a one-bit lemma and a `forall` statement | M106, M116, H061 |

```dafny
abstract module ParitySpec {
  type P
  ghost predicate Inv(p: P)
  function Even(p: P): bool requires Inv(p)
  function Tick(p: P): P requires Inv(p) ensures Inv(Tick(p)) && Even(Tick(p)) == !Even(p)
  lemma Twice(p: P) requires Inv(p) ensures Inv(Tick(p)) && Even(Tick(Tick(p))) == Even(p) {}   // inherited
}
module NatParity refines ParitySpec {                  // same parameter names, no new requires
  type P = nat  ghost predicate Inv(p: P) { true }
  function Even(p: P): bool { p % 2 == 0 }
  function Tick(p: P): P { p + 1 }
}
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)
function Up(n: int): Stream<int> { Cons(n, Up(n + 4)) }                          // state -> output, next state
greatest predicate Floor(x: int, s: Stream<int>) { x <= s.head && Floor(x, s.tail) }
greatest lemma {:induction false} FloorFrom(x: int, n: int) requires x <= n ensures Floor(x, Up(n))
{ FloorFrom(x, n + 4); }                               // call where the tail starts; no decreases
lemma AtStart(n: int) ensures Floor(n, Up(n)) { FloorFrom(n, n); }
```

- "Forever" from one step: an invariant that holds at the start, is kept by a step and implies the property goes into the `requires`. For two
  machines it relates both states. If a step breaks it, add the conjunct that excludes the state before. [M115, M116, H066]
- Every next state of a relation: `forall t | Next(s, t) ensures P(t) { L(t); }` inside the greatest lemma. [H063, H064]
- Finite data, a position `n`, or a negated greatest predicate: ordinary induction, plain `lemma`. [M113, M114, H065]

| Symptom | Cause and fix | IDs |
|---|---|---|
| "a refining function is not allowed to add preconditions"; "there is a difference in name of parameter 0" | repeat the parent's signature; guard inside the body | M106, M108–M110 |
| "part of a bodyless function" (a warning, so the check fails) | a redeclaration or its body is missing | E101, M106 |
| crash: `NullReferenceException`, "Object reference not set to an instance of an object" | `var x :\| P(x);` in a lemma of an abstract module that is refined: use `ghost function W(…): (x: T) requires … ensures P(x) { var x :\| P(x); x }` | H063, H064 |
| other tests verify while one function fails its `ensures` | that `ensures` is still assumed at every use: fix the first error first | M106, M110 |
| postcondition of a greatest lemma, at the `…tail` conjunct | the call is at the same state, or the statement does not fit the tail: generalize as in `FloorFrom` | M112, M116 |
| "a precondition for this call could not be proved" at that call | the invariant does not hold again at the next state | M115, M116, H066 |

## 10 Computer architecture

Problems E104–E106, M117–M126, M289, H067–H072.

Hardware is a pure function or a step predicate on a datatype state; one step is one clock cycle or one bus transaction. The theorem: a fast machine
(pipeline, cache, adder network) computes the same as a simple reference: the instruction set (the ISA, one instruction per step), a flat memory, or
`+`.

| Term | Meaning here |
|---|---|
| latch, bubble | the register between two pipeline stages, an `Option`; a bubble is an empty latch (`None`) |
| abstraction function | a ghost function from the real state to the reference state: `View` or `Abs` for a cache, `Flush` for a pipeline (the ISA state once every instruction in flight that will commit has finished) |
| commuting diagram | `Abs(Step(s)) == Spec(Abs(s))`; a step with `Abs(Step(s)) == Abs(s)` is a **stutter** |
| inductive invariant | a predicate `Inv` that holds at the start, is kept by every step, and implies the property you want |
| litmus test; SC, TSO | a tiny program plus one outcome to allow or forbid. SC: every load and store acts on memory at once. TSO: the stores of a thread wait in its own FIFO buffer |

| Need | Write | IDs |
|---|---|---|
| the 4-bit field at bits k+3..k; pack fields | `(w >> k) & 0xF`; `(a << 8) \| (b << 4) \| c`, each field in range | E106, M119 |
| sign bit; unsigned order; wrap-around | `x >> 7 == 1`; `<` on a `bv8`; `x - y` is mod 256, never an error | E105, M117 |
| a word as an `int` | `v % M` inside an `opaque` function; prove its facts in one lemma that reveals it, then call that at each exact term | M120, H068 |
| split an address; update a line in place | `n / 4`, `n % 4`; `s.(lines := s.lines[i := l])` | E125, M289 |
| read a latch | `if o.Some? then o.v else e`, or a nested pattern `case Some(Copy(d, s)) =>` | M121, H069 |

```dafny
datatype Impl = Impl(acc: int, latch: int)                    // latch: one addition still in flight, 0 for a bubble
ghost function Flush(p: Impl): int { p.acc + p.latch }
ghost function Tick(p: Impl, x: int): Impl { Impl(p.acc + p.latch, x) }            // commit the latch, take in x
ghost function Run(p: Impl, xs: seq<int>): Impl decreases |xs| { if |xs| == 0 then p else Run(Tick(p, xs[0]), xs[1..]) }
ghost function Spec(a: int, xs: seq<int>): int decreases |xs| { if |xs| == 0 then a else Spec(a + xs[0], xs[1..]) }
lemma Commute(p: Impl, x: int) ensures Flush(Tick(p, x)) == Flush(p) + x {}        // one step, then induction on the run
lemma {:induction false} RunRefines(p: Impl, xs: seq<int>) ensures Flush(Run(p, xs)) == Spec(Flush(p), xs) decreases |xs|
{ if |xs| > 0 { Commute(p, xs[0]); RunRefines(Tick(p, xs[0]), xs[1..]); } }        // recurse on the end that Run peels off
```

- With stutters the run lemma ends in `exists k: nat :: …`: recursive call, name its `k` with `:|`, assert the goal at `k` or `k + 1`. [H069]
- **Frozen lemmas (inside the spec region) with empty bodies test your definitions.** The failing lemma names the step, the last related location the
  conjunct. To find the bad case, copy the lemma and add a `requires`. [M121–M124]

## 11 Distributed protocols

Problems E107–E109, M127–M137, H073–H081.

A protocol is a ghost state machine: `Init(s)`, one predicate per kind of step with its parameters, and `Next(s, s')`, the `||` of the steps under
`exists`. A **behavior** is a `seq<State>` that starts in `Init` and moves by `Next`. Only safety is proved ("nothing bad is ever reached"), never
progress.

| Channel | Type | Send / receive | Allows |
|---|---|---|---|
| set network (the default) | `set<Msg>` | `net + {m}` / `m in net`, never removed | loss, duplicates, reordering |
| exactly once | `multiset<Msg>` | `net + multiset{m}` / `net - multiset{m}` | reordering [M128] |
| FIFO | `seq<Msg>` per link | `c + [m]` / take `c[0]`, leave `c[1..]` | delay only [H080] |

```dafny
datatype State = State(next: nat, net: set<nat>, got: nat)
ghost predicate Init(s: State) { s == State(0, {}, 0) }
ghost predicate Send(s: State, s': State) { s' == s.(next := s.next + 1, net := s.net + {s.next}) }
ghost predicate Recv(s: State, s': State, m: nat) { m in s.net && s' == s.(got := m) }
ghost predicate Next(s: State, s': State) { Send(s, s') || exists m: nat :: Recv(s, s', m) }
ghost predicate IsBehavior(b: seq<State>) { |b| >= 1 && Init(b[0]) && forall k :: 0 <= k < |b| - 1 ==> Next(b[k], b[k + 1]) }
ghost predicate Safety(s: State) { s.got <= s.next }                                    // always true, but not inductive
ghost predicate Inv(s: State) { && Safety(s) && (forall m :: m in s.net ==> m < s.next) }     // … until messages promise more
lemma RecvOk(s: State, s': State, m: nat) requires Inv(s) && Recv(s, s', m) ensures Inv(s') {}
lemma InvStep(s: State, s': State) requires Inv(s) && Next(s, s') ensures Inv(s')
{ if exists m: nat :: Recv(s, s', m) { var m: nat :| Recv(s, s', m); RecvOk(s, s', m); } }    // a branch per step that needs help
lemma {:induction false} InvAt(b: seq<State>, k: nat) requires IsBehavior(b) && k < |b| ensures Inv(b[k])
{ if k > 0 { InvAt(b, k - 1); InvStep(b[k - 1], b[k]); } }                              // then a forall statement over k
```

**Finding `Inv`.** Start from `Safety`, with the sequence lengths as first conjunct (else "index out of range" inside `Inv`), and run the step lemmas
with empty bodies. The related location names the conjunct that broke. Find the old state behind it, usually one no run reaches, and add a fact that
rules it out: what every message in flight promises, a bound by a counter, a link to a ghost history. [E107, E108, H074–H081]

| Need | Write | IDs |
|---|---|---|
| carry `forall x in S :: exists k :: P(s, k, x)` to `s'` | `forall x \| x in S ensures exists k :: P(s', k, x) { var k :\| P(s, k, x); assert P(s', k, x); }` | M131, M136 |
| split an `Option` into its possible values | `assert o.Some? ==> o.val == A \|\| o.val == B;` | H075 |
| two majorities meet | a subset-size lemma on the **union** `q1 + q2`; `\|a + b\| + \|a * b\| == \|a\| + \|b\|` is known | E109, M135 |
| refinement of a spec machine through `Abs` | `Inv(s')` first, then per branch `assert SpecStep(Abs(s), Abs(s'), t);` or a stutter; if `Abs` chooses with `:\|`, a lemma that pins its value | M129, H077, H079 |

## 12 Network protocols

Problems E110, E111, M138–M148, H082–H088.

Reliable delivery, TCP, routing, flow control and address tables, as state machines over a named channel model. The machine, `Inv` and the induction
along a run (here a **trace**, `IsTrace(t)`) are those of [Distributed protocols](#11-distributed-protocols). New: a **lossy FIFO** channel, which can drop any element, and
packet numbers sent only as `k % N`.

| Need | Write | IDs |
|---|---|---|
| send, receive, lose element `j` on a FIFO queue | `c + [m]`; `c[0]` and `c[1..]`; `c' == c[..j] + c[j + 1..]` | H082, H083 |
| a fact about every queued message | by index, `forall i :: 0 <= i < \|c\| ==> P(c[i])`: kept by all three with no step | H083 |
| the order in a queue | a fact about every pair, `forall a, b :: 0 <= a < b < \|c\| ==> R(c[a], c[b])` | H082, H083 |
| "delivered so far is correct" | the prefix test `out <= input`; `out + [input[\|out\|]] <= input` is known, and full length gives `==` | H086 |
| refute `a <= b`, or a `forall` | assert the bad index: `assert a[k] != b[k];` | M140 |
| fresh numbers | `forall x :: x in used ==> x < next`, and the step raises `next` | H085, H088 |
| name a step's parameter if there is one | `if m: Msg :\| Recv(s, s', m) { L(m); }` | M143, H084 |
| a run that shows something can happen | one `assert Step(t[k], t[k + 1], m);` per step; a long run: a loop whose invariants say that the run so far is a trace and ends in the current state | E110, M140, M146 |

```dafny
const K := 10                                                 // a literal modulus: no step needed inside a window
lemma SameReading(a: int, b: int) requires a % K == b % K && a - K < b < a + K ensures a == b {}
lemma Decode(lo: int, k: int) requires lo <= k < lo + K ensures lo + (k % K - lo) % K == k {}
ghost function Step(g: int, e: int): int { if e > 0 then g + 2 else g - 2 }
ghost function Run(g: int, es: seq<int>): int decreases |es| { if |es| == 0 then g else Run(Step(g, es[0]), es[1..]) }
ghost predicate Even(g: int) { g % 2 == 0 }
lemma {:induction false} RunEven(g: int, es: seq<int>)        // for every start with the invariant, not only the first state
  requires Even(g) ensures Even(Run(g, es)) decreases |es|
{ if |es| > 0 { RunEven(Step(g, es[0]), es[1..]); } }
```

**A true claim may be too weak for its own induction** (see the generalization in [Languages, compilers, automata](#08-languages-compilers-automata)). Prove more: for every start
state; with a bound that depends on the current state in place of a constant; or `<=` at every start, used one step ahead where it turns strict. To
rule out a loop, find a **potential**, a number that falls at every hop. [M139, M144, M145, H087]

**First-hit search:** `invariant forall k :: 0 <= k < i ==> !Ok(k)`; it also proves the "none found" answer. [E117, M142, M147, M148]

- **Symptom:** a fact such as `forall x :: x in c ==> x > 0` may be lost for `c[1..]`. State it by index, or `assert forall x :: x in c[1..] ==> x in c;`. [M245, H082, H083]

## 13 Storage engines and indexes

Problems E112–E114, M149–M160, H089–H095.

Each structure is code that must agree with a simple ghost model: a key-value store with a `map<int, int>`, an index with a map from keys to sets of
**RowIds** (positions in the table), a join with an exact output sequence. A **tombstone** `Del` is an entry that says "deleted". A **run** is an
immutable sorted map on disk; an **LSM tree** is a stack of runs, and the newest entry for a key wins. A **dirty** page was changed in memory only. A
**crash** loses memory and keeps the disk.

```dafny
datatype Entry = Put(v: int) | Del
ghost function Apply(m: map<int, int>, run: map<int, Entry>): map<int, int>        // one run laid over a map
{ map k | k in m.Keys + run.Keys && !(k in run && run[k].Del?) :: if k in run then run[k].v else m[k] }
ghost function Logical(runs: seq<map<int, Entry>>): map<int, int>                  // the model; the newest run is runs[0]
{ if |runs| == 0 then map[] else Apply(Logical(runs[1..]), runs[0]) }
lemma TopWins(runs: seq<map<int, Entry>>, k: int) requires |runs| > 0 && k in runs[0]
  ensures runs[0][k].Del? ==> k !in Logical(runs)                                  // deleted, whatever is below
  ensures runs[0][k].Put? ==> k in Logical(runs) && Logical(runs)[k] == runs[0][k].v {}
lemma TopMisses(runs: seq<map<int, Entry>>, k: int) requires |runs| > 0 && k !in runs[0]
  ensures k in Logical(runs) <==> k in Logical(runs[1..]) {}                       // one unfolding is known with no step
```

| Need | Write | IDs |
|---|---|---|
| overwrite cells `a..b-1` | `d[..a] + r + d[b..]` with `a + \|r\| == b`; the other cells are known unchanged | M149, M150 |
| search the runs, newest first | an invariant that every run read so far misses `k`, and before each `return` a lemma by induction: such runs do not matter | M155 |
| `k` is not in a skipped child of a search tree | a range lemma, `ensures forall k :: k in M(t) ==> lo <= k < hi`, called at that child | M154, H089 |
| move an update into one part of a union | right part: always; left part: a lemma with `requires k !in b` | H089 |
| a sum over the first `n` slots | `F(s, n)` with `requires n <= \|s\|`: `F(s, i + 1)` unfolds with no slice | M150 |
| merge two sorted runs | "`out`, then the rest", over `newer[i..]` and `older[j..]`; the rest moves forward with no step | M156 |
| the best candidate so far, or none | `b == -1 ==> forall k :: 0 <= k < i ==> !Ok(k)`, and `a[b] <= a[k]` for the others | H093 |
| visit every key of a set once | `invariant rest !! done && rest + done == S`, `invariant \|out\| == \|done\|`, with `done` ghost | H092 |
| a change readers must not see | `invariant View(p') == View(p)`; do not describe the changed field | H093 |

## 14 Transactions and recovery

Problems E115–E118, M161–M171, H096–H102.

Histories of database transactions, concurrency control, and recovery from a write-ahead log. A *history* is `h: seq<Op>`; the index is the time. Two
operations *conflict* if they belong to different transactions, use the same key, and one writes. The *precedence graph* has an edge from the earlier
to the later transaction of each such pair. A history is *serializable* if some serial order does the same. After a crash only the durable log prefix
and the disk remain. A page with *pageLSN* `n` shows its own records in `L[..n]`. Most definitions are *replays*: a recursive function applies a
sequence to a state. Slice equations: [Recursive functions on sequences](#recursive-functions-on-sequences).

| Need | Write | Note | IDs |
|---|---|---|---|
| replay from the front | `Run(Step(m, s[0]), s[1..])` with `decreases \|s\|` | the default measure starts with the state, which changes | M162, M171, H102 |
| two orders give one state | `assert m[j := u][k := w] == m[k := w][j := u];` | maps are compared key by key once you ask, never before | M162, H096 |
| a set over positions, built in a loop | `invariant g == Spec(s[..i])`, body `g := g + {x};` | no assert, unlike a recursive sum | M161, M170 |
| a function that returns a witness | `if exists c: nat :: P(c) then var c: nat :\| P(c); c else d` | without the `if`: "cannot establish the existence of LHS values …" | H097 |

```dafny
ghost function Drops(s: seq<int>): set<(int, int)> { set i, j | 0 <= i < j < |s| && s[i] > s[j] :: (s[i], s[j]) }
lemma Use(s: seq<int>, e: (int, int)) requires e in Drops(s) ensures e.0 > e.1 && e.0 in s
{ var i, j :| 0 <= i < j < |s| && s[i] > s[j] && e == (s[i], s[j]); }     // names the positions: copy range and test
lemma FirstNeg(s: seq<int>, g: nat) returns (f: nat)                       // a lemma that returns a position
  requires g < |s| && s[g] < 0  ensures f <= g && s[f] < 0 && forall i :: 0 <= i < f ==> s[i] >= 0
{ f := g; if j :| 0 <= j < g && s[j] < 0 { f := FirstNeg(s, j); } }        // else branch: no such j exists
method AllPos(s: set<int>) returns (ok: bool) ensures ok <==> forall x :: x in s ==> x > 0
{ var rem := s;                                                            // walk a set; Dafny guesses the measure rem
  while rem != {} invariant forall x :: x in s && x !in rem ==> x > 0
  { var x :| x in rem; if x <= 0 { return false; } rem := rem - {x}; }
  return true; }
```

- "Same effect from every start": `forall db ensures … { L1(db); L2(db); }`. An equality of two histories is too strong: only what they do agrees. [M162, H096]
- A claim about a whole pass: state it for an arbitrary middle point or start, then call it at the end point. [M171, H101, H102]
- A crash is one more step of the machine, `Crash(s)`. Recovery may read only what that state still has. [M169, M170]

- **Symptom:** an `exists` postcondition fails at `return true` although the test passed. The test is written out: `assert P(c, i);`, with the predicate of the `ensures`, puts the witness into the proof. [M167]

## 15 Security and sandboxing

Problems E119–E121, M172–M183, H103–H108.

Checks that a sandbox relies on, against every attacker input. A path is a `seq<string>`; `root <= p` ("is a prefix of") means that `p` is at or below
`root`. Rights are sets, and a *layer* only limits the rights it handles. An attacker is a universally quantified input: any path, any program, any
schedule. *Information flow* is a property of two runs (*2-safety*): if the starts look the same to an observer, so do the ends. A *monitor* must be
exact, `ok <==> safe`, so that refusing everything is no solution.

| Need | Write | Note | IDs |
|---|---|---|---|
| prefix test, in code or spec | `if p <= q { … }` | the shorter one on the left | E120, M175 |
| every prefix is good | `invariant forall k :: 0 <= k <= i ==> P(s[..k])` | test after the update: pass `i` adds the prefix `s[..i + 1]` | M174 |
| a verdict the spec states as `A <= B` | `ok := A <= B;` | `A - B == {}` is the same value but gives no proof | M175 |
| check against a part of a ghost state | `ghost S: set<T>, near: set<T>` with `requires near == Near(S, x)` | code reads only `near`: `ok := forall y \| y in near :: P(y);` | M181 |
| what an observer sees | a ghost trace, `invariant m.Trace() == old(m.Trace()) + T(i)` | the trace before the call need not be empty | M182 |
| work list that may grow, paid by a budget | `while \|w\| > 0 decreases fuel, \|w\|` | the same pair on the spec function and on each lemma; `\|w\|` alone gives "decreases expression might not decrease" | H104, H143 |
| tree whose children sit in a map | `if k in t.sub then t.sub[k] else Empty`, `T(t.v, t.sub[k := c])` | a new child is not smaller: `decreases \|keys\|` | H105 |

```dafny
datatype S = S(pub: int, sec: int)
function Do(s: S, x: int): S { S(s.pub + x, s.sec * x) }
function Run(s: S, xs: seq<int>): S decreases |xs| { if |xs| == 0 then s else Run(Do(s, xs[0]), xs[1..]) }
ghost predicate Low(a: S, b: S) { a.pub == b.pub }                         // what an observer sees is equal
lemma {:induction false} TwoRuns(a: S, b: S, xs: seq<int>)                 // from any two related states
  requires Low(a, b)  ensures Low(Run(a, xs), Run(b, xs))  decreases |xs|
{ if |xs| > 0 { TwoRuns(Do(a, xs[0]), Do(b, xs[0]), xs[1..]); } }
```

- Two runs from one start are not related by "equal" after a secret input. Prove the lemma for related starts, then call it at `(s, s)`. [M179, H108]
- Runs that take the same branch go in lockstep: first show that the guard is equal in both. Runs that may diverge need a lemma about one run, called once per run. [H108]
- A safety property is often not kept by one step. Put into the `requires` of the run lemma what the next step reads, memory included. [M180, M183, H107]
- "The attack works" is an `exists`: name each state of the run, then assert the run from the last event back. [M183]
- A recursive predicate over a list, used on several lists: one lemma `ensures P(s) <==> forall x :: x in s ==> Q(x)`, stated with `in`, not with indices. [M176]

| Symptom | Cause and fix | IDs |
|---|---|---|
| "a precondition for this call could not be proved", at the recursive call | the invariant or relation is not kept by one step; the related location names the line that broke, not the missing one | M179, M180, M183 |
| a milestone (a given lemma on the way to the goal) about `Inv` passes while `Inv` is `true` | every lemma about `true` does: write `Inv` first | H107, H115, H122 |

## 16 Trading systems and ledgers

Problems E122–E124, M184–M196, M290, H109–H115.

Order books, matching, market rules, feed handlers, ledgers. Prices are integer ticks, quantities are `nat` lots. A book side is a `seq<Order>` in
*price-time priority*: better price first, then the older order. Buyers want a high price in front, sellers a low one, so mirror every comparison
between the sides. Two facts recur: the side stays sorted, and *conservation*: no lot, unit or cent is lost, stated with recursive sums and multisets.
A forbidden event leaves the state unchanged; it is not a precondition.

Which end a sum peels decides which steps you write: [Recursive functions on sequences](#recursive-functions-on-sequences). For a last-first sum:

```dafny
ghost function Tot(s: seq<nat>): nat { if |s| == 0 then 0 else Tot(s[..|s| - 1]) + s[|s| - 1] }  // last-first
lemma {:induction false} TotApp(s: seq<nat>, t: seq<nat>) ensures Tot(s + t) == Tot(s) + Tot(t)
{ if |t| == 0 { assert s + t == s; }
  else { TotApp(s, t[..|t| - 1]); assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1]; } }
lemma TotSplit(s: seq<nat>, k: nat) requires k <= |s| ensures Tot(s) == Tot(s[..k]) + Tot(s[k..])
{ TotApp(s[..k], s[k..]); assert s == s[..k] + s[k..]; }                   // the call speaks of the written s[..k] + s[k..]
```

| Need | Write | IDs |
|---|---|---|
| insert, remove at `i`; their multiset | `s[..i] + [x] + s[i..]`, `s[..i] + s[i + 1..]`; `assert s == s[..i] + s[i..];` splits `multiset(s)` | M184, M186, H123 |
| one entry of a balance table changes | `SumUpdate(bal, i, v);` before `bal := bal[i := v];`. A call speaks of the value at the call; a second update reads the new `bal` | M192, H110, H114 |
| value moves between two places | `invariant moved + F(left) == F(start)` | M191, M290 |
| a fact for one mode or phase | `invariant mode == M ==> P`, `invariant rem > 0 ==> forall t :: …` | M188, H111 |
| code tied to a spec fold over a log | `invariant st == Replay(log[..c])`; code reads the message's own copy, never the ghost `log` | M193, M194, H113 |

## 17 Memory hierarchy

Problems E125–E127, M197–M208, M291, H116–H123, H162.

Caches, address translation and DRAM timing as state machines. Memory is a total map over a small address type; a cache is a partial map to `Line(v,
dirty)`, where *dirty* means newer than memory. The *view* is what the processor reads: dirty lines over memory. An eviction must not change the view
(a *stutter* step). Time is a cycle counter `nat`. A *timing rule* is a minimum distance between two commands; the spec looks at a ghost trace of all
commands, the code only at a few registers. Simulation relations: also [Computer architecture](#10-computer-architecture).

| Need | Write | Note | IDs |
|---|---|---|---|
| relation between two caches | `&& p.Keys == q.Keys` first, then the values | makes the lookups below it safe | M197 |
| index on a circle | `i := (i + 1) % N;` with an invariant that gives `i` from the start and the number of passes; back: the distance `(j - start) % N` | `N` a literal | M200 |
| distance on a ring of size `R` | `if n >= h then n - h else n - h + R` | with `%` the proof ran out of resource | M203 |
| ghost result of a loop | drive the loop with a compiled counter `k`; `d := k;` after it | a guard that reads `d` is rejected: "… because the statement is in a ghost context" | M200, M201 |
| the last `k` entries of a history | `w == h[\|h\| - \|w\|..]`, the length line above it | `w[1..] + [x]` drops the oldest | M206, H121 |
| no duplicates after a filter | `assert s[0] !in s[1..];` after the recursive call | for a filter that peels the front | M201, H116, H162 |

```dafny
datatype Gate = Gate(last: nat, ghost log: seq<nat>)                       // log: every opening time; code may not read it
ghost predicate Valid(g: Gate) {
  && (forall i :: 0 <= i < |g.log| ==> g.log[i] <= g.last)                 // bound line: last covers every entry
  && (g.log != [] ==> exists i :: 0 <= i < |g.log| && g.log[i] == g.last) }// witness line: last really is an entry
method Open(g: Gate, now: nat) returns (g': Gate, t: nat)
  requires Valid(g)  ensures Valid(g') && t >= now && g'.log == g.log + [t]
  ensures forall i :: 0 <= i < |g.log| ==> t >= g.log[i] + 4
{ t := now; if t < g.last + 4 { t := g.last + 4; }                         // one raise per rule: the earliest legal time
  g' := g.(last := t, log := g.log + [t]);
  assert g'.log[|g.log|] == t; }                                           // names the witness
```

- The error names the line of `Inv` or `Rel` that a step breaks, often a right one; the missing line is another. Ask what that step reads: one machine alone, a message in flight. [M197, M202, H119, H120, H162]
- "Waits at most `B` cycles" is an invariant over the counter, `now - arrival <= …`, never "eventually". [H122, H123]
- "X is not Y" (a tree approximation of LRU, "least recently used", is not LRU; a cache without leases, the one-time permissions to fill a key, returns stale data) is an `exists`: choose values that differ for every start, such as `db[0] + 1`. [M199, M202, H117, H162]

- **Symptom:** a rule of a large predicate fails. `assert` its one-level unfolding and read the related location. [M205]

## 18 RDMA and collectives

Problems E128–E130, M209–M222, H124–H129.

Remote memory access and collective communication (reduce, exchange) as protocols. A *queue pair* sends numbered packets (the number is the PSN) over a channel. The
channel model is part of the spec: a `multiset` that may lose, copy and reorder, or a FIFO `seq`. A protocol is a `State`, a datatype `Step` of
labels, `NextStep(s, s', st)`, and `Next(s, s')`, which hides the label in an `exists`. An acknowledged write is *placed*, not yet *durable*: a crash
keeps any subset of the pending writes. Routes cannot deadlock if a number, the *rank* of a channel, rises along each of them. Invariants along a run:
[Distributed protocols](#11-distributed-protocols). Numbers modulo a constant: [Network protocols](#12-network-protocols).

```dafny
datatype State = State(level: int, net: multiset<int>)
datatype Step = Send(x: int) | Recv(x: int) | Drop(x: int)
ghost predicate NextStep(s: State, s': State, st: Step) {
  match st case Send(x) => s' == s.(net := s.net + multiset{x})
           case Recv(x) => x in s.net && s' == State(s.level + x, s.net - multiset{x})
           case Drop(x) => x in s.net && s' == s.(net := s.net - multiset{x}) }
ghost predicate Next(s: State, s': State) { exists st :: NextStep(s, s', st) }
lemma StepBack(s: State, s': State) requires Next(s, s') && s.level != s'.level ensures s'.level - s.level in s.net
{ var st :| NextStep(s, s', st);                                           // name the step, then split on it
  match st case Recv(x) => assert s'.level - s.level == x; case _ => }
function Fwd(i: nat, k: nat, N: nat): nat requires i < N && k < N { if i + k < N then i + k else i + k - N }
function Back(i: nat, k: nat, N: nat): nat requires i < N && k < N { if i >= k then i - k else i + N - k }
lemma Ring(i: nat, j: nat, k: nat, N: nat) requires i < N && j < N && k < N
  ensures Back(Fwd(i, k, N), k, N) == i && Fwd(i, Back(j, i, N), N) == j {}               // Back(j, i, N): distance from i to j
```

| Need | Write | Note | IDs |
|---|---|---|---|
| prove `Next(s0, s1)` | `assert NextStep(s0, s1, Send(5));` | one per link of a hand-written run | M211, M215, M216, H128 |
| a fact about every packet | `forall p :: p in s.net ==> P(p)` | kept when a copy leaves; a new one must satisfy `P` | M211, H124 |
| help one kind of step | `if st.Recv? && … { L(…); }` | test the label, not the state | M211, M215 |
| rank arithmetic with symbolic `N` | `Fwd`, `Back` as above | linear: known with no step. Never `% N` | M217–M222, H128, H129 |
| state of a step-indexed model | `if k == 0 then c else seq(n, i requires 0 <= i < n => …)` | unfolds one step: prove every `k` and, if a step reads a neighbour, every `i`. Call it at the last `k` | M217, M219, M222 |
| how many clients are in a state | `Count(xs, P)` with `p: T -> bool` | two lemmas: one element changes; the count is 0 iff nobody qualifies | H125 |
| rank with levels | one `if … then … else 0` term per level, each worth more than all lower levels together | not a product of variables | M221, H129 |
| closed form for a schedule | a lemma with an empty body that compares it with the definition | if a bound is not inductive, prove the exact value first | M220, H127 |

- "No deadlock" as a safety property: some step is enabled in every reachable state. A weak invariant can pass its step lemma and fail only where it is used. [H128]
- A crash with pending writes: the mask that says which ones survive has their length. Prove the claim for every mask and every prefix of the program. [M214, H126]

## 19 GPU kernels

Problems E131–E133, M223–M235, H130–H135.

Threads are numbers `t`, and a kernel is a sequence of **phases** (the code between two barriers). You prove that a phase has no race, that the frozen
kernel function computes the sequential result, or that a pipeline is safe.
- **Race**: two accesses by different threads at one address, at least one a write. **Race free**: the phase's set has no such pair.
- **Synchronous phase**: every thread reads the memory from before the phase; all writes land together. Race freedom justifies this reading.
- **Interleaving**: atomics run in any order, given as a list `order` that holds each of `0 .. n - 1` exactly once.

```dafny
datatype Access = Access(tid: int, addr: int, write: bool)
predicate Conflict(a: Access, b: Access) { a.tid != b.tid && a.addr == b.addr && (a.write || b.write) }
ghost predicate RaceFree(ph: set<Access>) { forall a, b :: a in ph && b in ph ==> !Conflict(a, b) }
function Wr(t: int): int { 3 * t }                                         // the address thread t writes …
function Rd(t: int): int { 3 * t + 1 }                                     // … and the one it reads
ghost function Phase(n: int, read: int -> int): set<Access>                // one part per kind of access
{ (set t | 0 <= t < n :: Access(t, Wr(t), true)) + (set t | 0 <= t < n :: Access(t, read(t), false)) }
lemma Free(n: int) ensures RaceFree(Phase(n, Rd)) {}                       // a constant stride (3): no step needed
```

| Need | Write | IDs |
|---|---|---|
| one phase as a function | `seq(n, t requires 0 <= t < n => if c then e else a[t])`: length and elements are known | E131, M227 |
| a stride that is a variable, `s * t` | the addresses are products: hide the address functions with `opaque`, prove one small lemma per kind of pair (write/write, write/read) that reveals them, and lift each with `forall t, u ensures …` | M223 |
| show a race | two asserts, `assert Access(t, Wr(t), true) in ph;` and `assert Access(u, Rd(u), false) in ph;`, at your two threads and with the addresses written with the comprehension's own functions | E132, H133 |
| hit the cell `k` of a grid with a constant width `D` | the pair `(k / D, k % D)`; its bounds, `k == k / D * D + k % D` and `k / D < (n + D - 1) / D` for `k < n` are known | E133, M231 |
| a bound that may pass the end | clamp it inside the statement, `F(a, Min(n, \|a\|))`; else "function precondition could not be proved". No case split for the ragged tail | M232, H133 |
| induct over strides | down: `requires s in {1, 2, 4, 8}`, `decreases s`, call at `s / 2`; up: `decreases N - s`, call at `2 * s` | M226, M235; M227 |
| `int` to `bv8` and back | one small lemma per direction that `reveal`s the conversions; call them, do not reveal elsewhere | M224 |
| **barrier divergence**: do all threads reach the same barriers? `Same(t => F(t))` | prove: `forall t, u ensures F(t) == F(u) { … }`; refute: `var f := t => F(t); assert f(0) != f(9);` | M225 |

**The theorem is about one start, the induction needs all of them.** A kernel theorem fixes the first stride, all-zero counters or the full tile
count, so it has no smaller instance. State a lemma for every stride (or count) and every buffer that meets a hypothesis, then call it once. [M226,
M227, H131, H132]

- **Symptom:** "assertion might not hold" on `assert Access(5, 13, false) in ph;`. Right value, wrong form: write `Rd(5)`. [E132, E133, H133]

## 20 Processes and scheduling

Problems E134–E136, M236–M247, M292, H136–H142.

Either a verified method on a **process table** (`array<Slot>`, the index is the PID), or a state machine with `Init`, `Next`, `IsTrace`, `Safety` and
your `Inv`, as in [Distributed protocols](#11-distributed-protocols). "Waits at most k ticks" is safety; "runs eventually" is not claimed.

```dafny
datatype Slot = Free | Used(parent: int, live: bool)
predicate Hit(s: Slot, p: int) { s.Used? && s.parent == p }                // compiled, tests the constructor first
ghost function CountHits(s: seq<Slot>, p: int, n: int): nat requires 0 <= n <= |s|
{ if n == 0 then 0 else CountHits(s, p, n - 1) + (if Hit(s[n - 1], p) then 1 else 0) }
method FreeAll(a: array<Slot>, p: int) returns (c: nat) modifies a
  ensures forall k :: 0 <= k < a.Length ==> a[k] == if Hit(old(a[k]), p) then Free else old(a[k])
  ensures c == CountHits(old(a[..]), p, a.Length)                          // count in the OLD table
{ c := 0; for i := 0 to a.Length
    invariant forall k :: 0 <= k < i ==> a[k] == if Hit(old(a[k]), p) then Free else old(a[k])
    invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])
    invariant c == CountHits(old(a[..]), p, i)
  { if Hit(a[i], p) { a[i] := Free; c := c + 1; } } }
ghost function Up(par: map<int, int>, x: int, n: nat): int decreases n     // n links up; the fuel n makes it total
{ if n == 0 || x !in par then x else Up(par, par[x], n - 1) }
lemma {:induction false} UpPast(par: map<int, int>, x: int, n: nat, m: nat)
  requires Up(par, x, n) !in par && n <= m ensures Up(par, x, m) == Up(par, x, n) decreases n
{ if n > 0 && x in par { UpPast(par, par[x], n - 1, m - 1); } }            // more fuel changes nothing
```

| Need | Write | IDs |
|---|---|---|
| a table of legal moves | `const T: set<(S, E, S)> := {(s1, e1, t1), …}`; `(s, e, t) in T` and `forall t :: (s, e, t) !in T` need no step | E134 |
| a result with several outcomes | a datatype, one `ensures r.C? ==> …` per outcome, and flags with `invariant b <==> exists k :: 0 <= k < i && P(k)`: one direction leaves an outcome unproved | M237 |
| `v in s[k := v]`; `x in s[k := v]` from `x in s` and `s[k] != x` | `assert s[k := v][k] == v;`; `var j :\| 0 <= j < \|s\| && s[j] == x; assert s[k := v][j] == x;` | H140 |
| "all different" on a short queue | name the entries: one `q[i] != q[j]` per pair, with literal `i` and `j` | H137 |
| recursion along parent links | `decreases n` (fuel), else "decreases expression at index 1 must be bounded below by 0"; or a rank that is larger at the child | M247, H136, H139 |

**Which conjunct is missing?** The related location shows the conjunct some step *broke*. Build the old state from which that step breaks it, and add
the fact that rules the state out. If "the current thread" can change, a fact about it alone will not last: say it for every thread. [M244, M245,
H138, H140]

## 21 File systems

Problems E137–E139, M248–M262, H143–H149.

An **inode table** `map<Ino, Inode>` in which a directory maps names to inode numbers, a **bitmap** of blocks in use, and a disk written one block at
a time. The claims: a path resolves right, an operation keeps the tree (or the counts, or the bitmap) consistent, or the disk after a crash at
**every** point `k` recovers to a good state.

```dafny
type Disk = seq<int>
datatype Write = Write(addr: nat, val: int)
ghost predicate InBounds(d: Disk, ws: seq<Write>) { forall i: nat :: i < |ws| ==> ws[i].addr < |d| }
function Apply(d: Disk, ws: seq<Write>): Disk requires InBounds(d, ws) ensures |Apply(d, ws)| == |d| decreases ws
{ if |ws| == 0 then d else Apply(d[ws[0].addr := ws[0].val], ws[1..]) }
function Crash(d: Disk, ws: seq<Write>, k: nat): Disk requires InBounds(d, ws) && k <= |ws| { Apply(d, ws[..k]) }

ghost function Play(v: int, es: seq<int>): int decreases es { if |es| == 0 then v else Play(2 * v + es[0], es[1..]) }
lemma {:induction false} PlaySnoc(v: int, es: seq<int>, e: int)
  ensures Play(v, es + [e]) == 2 * Play(v, es) + e decreases es            // v changes in the call, so name the measure
{ if |es| == 0 { assert es + [e] == [e]; }
  else { assert (es + [e])[1..] == es[1..] + [e]; PlaySnoc(2 * v + es[0], es[1..], e); } }
lemma AtPrefix(v: int, es: seq<int>, k: nat) requires k < |es|
  ensures Play(v, es[..k + 1]) == 2 * Play(v, es[..k]) + es[k]             // point k + 1 from point k
{ assert es[..k + 1] == es[..k] + [es[k]]; PlaySnoc(v, es[..k], es[k]); }
```

| Need | Write | IDs |
|---|---|---|
| "the directories form a tree" | a rank: `exists depth: map<Ino, nat> :: Ranked(fs, depth)`. Name the old map with `:\|`, assert `Ranked(fs', depth')` at the new one | M251, H144 |
| follow `next` links in code | a ghost list of the nodes and a ghost index `k` that moves with the pointer; the measure is the number of nodes still ahead; the invariant that ties them must also cover the end value | M253 |
| count pairs; the size after an update | `\|set a: T, b: U \| P(a, b) :: (a, b)\|`; after an update `assert S' == S + {x};`, and the size follows | M252, H149 |
| "at most one owner" fires only on its terms | name the relation, `Owner(s, i, b)`, and mention it for both owners | M255 |
| the disk at each point of a fixed plan | one lemma call per literal `k`, or a helper with `{:fuel Apply, 5}`: by itself a function unfolds about two levels | M261, H149; M262 |
| one cell of a `seq<seq<nat>>` | `var row: seq<nat> := t[i][k := v]; t := t[i := row];`. In one line it may be rejected: "sequence update requires the value to have the element type of the sequence (got `seq<int>`)" | H146, H147 |

**Crash proofs.** Give the crash lemma the prefix `ws[..k]`, never the whole plan. Cut the plan where the crash happened, and treat what is before and
after the **commit point**, the single write that makes the change count. To show an order of writes is wrong, name one `k` and assert the state
there. [E139, M260–M262, H148]

## 22 Robot planning and supervisory control

Problems E140, E141, M263–M274, H150–H154.

Planners on integer grids, checkers of a finished plan, and **supervisors**: small monitors that overrule a policy when its action is unsafe. Time is
a tick counter, and a run is a fold of a step function over the inputs. Claims are "the output is safe" and "nothing was missed".

```dafny
const Cap := 10
function Allow(level: int, want: int): int                                 // the supervisor: what may be poured in
{ if want < 0 then 0 else if level + want > Cap then Cap - level else want }
function Run(level: int, wants: seq<int>): int decreases |wants|           // a run: a fold over the inputs
{ if |wants| == 0 then level else Run(level + Allow(level, wants[0]), wants[1..]) }
lemma {:induction false} RunSafe(level: int, wants: seq<int>)              // for every safe start, not only the first
  requires 0 <= level <= Cap  ensures level <= Run(level, wants) <= Cap  decreases |wants|
{ if |wants| > 0 { RunSafe(level + Allow(level, wants[0]), wants[1..]); } }
method FirstBad(plan: seq<int>) returns (i: nat)                           // a checker of a finished plan
  ensures i <= |plan| && (forall k :: 0 <= k < i ==> plan[k] <= Cap) && (i < |plan| ==> plan[i] > Cap)
{ i := 0;
  while i < |plan| && plan[i] <= Cap invariant i <= |plan| && forall k :: 0 <= k < i ==> plan[k] <= Cap { i := i + 1; } }
```

A **greatest fixpoint** is computed by starting from everything allowed and removing what must go, pass by pass, until nothing changes; `decreases s` works for the
set `s`, because a proper subset is smaller. [H152] A checker is the first-hit search of [Network protocols](#12-network-protocols): its invariant is the `ensures`
with the bound replaced by `i`, by index, not on slices. [M263, M266]

| Need | Write | IDs |
|---|---|---|
| a finite set of candidates, filtered | `set y \| y in {a, b, c} && P(y)` | E140 |
| a supervisor's contract | safe: `ensures Safe(F(a))`; minimal: `ensures Safe(a) ==> F(a) == a` | E141, H152 |
| `return false` for a `forall` | name the bad element first: `assert !P(x);` | M264 |
| nested loops over an `array2` | outer: rows before `i`; inner: row `i` up to `j`. If the inner loop writes the array, repeat the outer invariant inside | M264 |
| code for a ghost `exists` | a record: `invariant forall x :: x in seen <==> P(x)`, test `x in seen`; or a method with `ensures ok <==> P(x)` | M273, H145; M264 |
| a bound that is true but not inductive | test it: `assert forall t, u :: P(t) ==> P(Step(t, u));`. If that fails, prove a stronger `P` and derive the bound | M268 |
| "safe at every future tick" | `forall n: nat ensures Q(n) { L(n); }`; find the tick from which nothing changes, or where it is worst | M266, M269 |
| sums of products `c * v` with `v` in an interval | one lemma for one product, one call per product, `Scale` left opaque | M270, M271 |
| pick an index in a compiled function | search: `F(k) requires exists i :: k <= i < n && P(i) decreases n - k`. With `:\|`: "to be compilable, the value of a let-such-that expression must be uniquely determined" | H152 |

## 23 Discrete-event and physics simulation

Problems E142–E144, M275–M286, M293, H155–H161.

Simulators in integer time: event queues, replay, cellular automata, integer mechanics, collision search. A **handler** is a function parameter
limited by a ghost predicate. A **conserved quantity** is the same after every step. A **potential** drops at every step and stays `>= 0`, so it
bounds the number of steps.

```dafny
ghost function Sum(h: seq<int>): int { if |h| == 0 then 0 else Sum(h[..|h| - 1]) + h[|h| - 1] }
lemma {:induction false} SumUpd(h: seq<int>, i: nat, v: int) requires i < |h| ensures Sum(h[i := v]) == Sum(h) - h[i] + v
{ var n := |h| - 1; if i < n { assert h[i := v][..n] == h[..n][i := v]; SumUpd(h[..n], i, v); } else { assert h[i := v][..n] == h[..n]; } }
lemma SumNonNeg(h: seq<int>) requires forall i :: 0 <= i < |h| ==> h[i] >= 0 ensures Sum(h) >= 0 {}
method Drain(h0: seq<int>) returns (h: seq<int>, steps: nat)
  requires forall i :: 0 <= i < |h0| ==> h0[i] >= 0 ensures !exists i :: 0 <= i < |h| && h[i] > 0 ensures steps <= Sum(h0)
{ h, steps := h0, 0; while exists i :: 0 <= i < |h| && h[i] > 0            // "while something can still happen"
    invariant forall i :: 0 <= i < |h| ==> h[i] >= 0
    invariant steps + Sum(h) == Sum(h0)                                    // cost so far + potential left
    decreases Sum(h)
  { var i :| 0 <= i < |h| && h[i] > 0;                                     // pick one
    SumUpd(h, i, h[i] - 1); SumNonNeg(h[i := h[i] - 1]);                   // it drops; it stays >= 0
    h, steps := h[i := h[i] - 1], steps + 1; } SumNonNeg(h); }
```

| Need | Write | IDs |
|---|---|---|
| run a step function `fuel` times | a lemma on every start state, `decreases fuel`, call at `(Step(s), fuel - 1)`; to peel the run at its other end, a lemma of its own | M275, M284; M277, M283 |
| two arrays that swap roles | `x, y := y, x;` with `invariant {x, y} == {a, b}`; anything weaker gives "call might violate context's modifies clause" or fails at `x != y` | M278, H158 |
| code for one cell of a ghost grid rule | a function with `reads t` and `ensures F(t, i, j) == G(Snapshot(t), i, j)` | M278 |
| two grids are equal | `forall i \| … ensures g[i] == h[i] { forall j \| … ensures g[i][j] == h[i][j] { … } }` | M279 |
| wrap an index; a ring buffer | a named function, `Wrap(i, n)` with `if`, `Slot(n)` for `n % RING`; use only the name in quantifiers | M279, H157 |
| the part of `x` below a multiple of `d` | `x / d * d + x % d == x` and `0 <= x % d < d` are known for a constant `d`; `/` rounds down, also below zero | E122, E142, M277, M285 |
| a scan from index `k` | state it for every `k`, `decreases \|s\| - k`, not on `s[1..]`: the indices would shift | M286 |

| Symptom | Cause and fix | IDs |
|---|---|---|
| an order fact about `log` is not used, or not refuted | it speaks of `log[i]`: do not state facts for members `t in log`, and refute it by naming two positions, `assert log[i] > log[j];` | M275 |
| "cannot establish the existence of LHS values …", or "Internal error occurred during verification", when you name a step | `assert Next(b[k - 1], b[k]);` first; and one variable of a datatype `Step`, `var st: Step :\| NextStep(s, s', st);`, not one per parameter | H156, H157 |
| `old(Snapshot(a))` in a helper is the wrong grid | it is the state at the helper's call: pass the start grid as a `ghost` parameter | H158 |

## Cheatsheet

**Declarations**

| Need | Write |
|---|---|
| method, loop | `method M(x: int) returns (r: int) requires P modifies a ensures Q { … }` · `while g invariant I decreases D { … }` · `for i := lo to hi invariant I { … }` |
| function, predicate | `function F(n: nat): nat decreases n { … }` · `ghost predicate P(…) { … }` · `opaque function` · `function F(…): T { spec } by method { code }` |
| lemma | `lemma {:induction false} L(n: nat) requires P ensures Q { if n > 0 { L(n - 1); } }` · `lemma W(…) returns (k: int)` · `twostate lemma` · `least` / `greatest` `predicate` and `lemma` |
| types | `type Big = x: int \| x > 9 witness 10` · `newtype u8 = x: int \| 0 <= x < 256` · `bv8` (wraps) · `datatype D = A(x: int) \| B` · `codatatype S = Cons(head: int, tail: S)` |
| datatype use | `d.A?` `d.x` `d.(x := 1)` · `match d case A(x) => … case B => …` · `var x :- M();` with `IsFailure`, `PropagateFailure`, `Extract` |
| seq, array | `s[i]` `s[lo..hi]` `s + t` `s[i := v]` `x in s` `s <= t` (prefix) `seq(n, i => e)` · `new int[n](i => e)` `a[..]` `old(a[i])` `fresh(a)` `t[i, j]` `t.Length0` |
| set, multiset, map | `a + b` `a * b` `a - b` `a <= b` `a !! b` `set x \| x in s && P(x) :: f(x)` · `multiset(s)[x]` · `k in m` `m[k]` `m[k := v]` `m - {k}` `a + b` (right wins) `map k \| k in s :: e` |
| class | `class C { var f: int constructor () ensures … { … } }` · `ghost predicate Valid() reads this, Repr` · `modifies Repr ensures Valid() && fresh(Repr - old(Repr))` · `` modifies c`f `` · `C?` may be null |
| module | `module M { export provides F reveals G … }` · `import opened M` · `abstract module A` · `module B refines A` · `import S : A`, then `import S = B` |

**Proof moves**

| Goal or missing fact | Step |
|---|---|
| probe; prove once and keep local | `assert F;` · `assert F by { L(x); reveal G(); }` |
| $\forall x.\ R(x) \Rightarrow Q(x)$ | `forall x \| R(x) ensures Q(x) { L(x); }` |
| $\exists x.\ P(x)$: prove, use | `assert P(t);` · `var x :\| P(x);` |
| use a known `forall` at $t$ | write a term that matches its trigger: `assert t in s;`, `assert P(s, t);` |
| induction | one lemma call per recursive call of the function; generalize the start state or accumulator first; `decreases \|s\|` when another parameter changes |
| $F(s \mathbin{+} t)$, $F$ peels the front / the back | `assert (s + t)[1..] == s[1..] + t;` / `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` |
| $F$ on a growing prefix | `assert s[..i + 1][..i] == s[..i];` or `assert s[..i + 1] == s[..i] + [s[i]];`, after the loop `assert s[..\|s\|] == s;` |
| loop over a front-peeling $F$ | `invariant acc + F(s[i..]) == F(s)`: no step at all |
| $x \in t$ from equal multisets | `assert x in multiset(t);` |
| two maps are equal; a set size | same keys, then `forall k`; `assert S' == S + {x};` |
| $F(n + 4)$ from $F(n)$ | two levels unfold: `assert` the value at $n + 2$, or `{:fuel F, 3}` |
| $ac \le bc$, $x / m = q$, $(a + km) \bmod m$ | one lemma per nonlinear fact over plain variables: `MulLe`, `DivModUnique`, `ModAddMul` |
| $\lvert A \rvert \le \lvert B \rvert$ from $A \subseteq B$ | `assert B == A + (B - A);` |

**What is forgotten, what is known**

- Loop head: every assigned variable, and every array the loop may write. After the loop: invariants and negated guard. At `break` and `return` the invariant is not checked.
- Method or lemma call: only the `ensures`; everything in `modifies` that they do not mention is lost. `opaque`, `provides` and trait calls: only the contract.
- `/`, `%` are Euclidean: $0 \le x \bmod m < m$ for $m > 0$, also for $x < 0$. Linear facts need no step; products of unknowns do.
- Ghost values never reach compiled code. The default measure is the parameters in order.
- Invariant of a state machine: `Inv` holds at `Init`, is kept by every step, implies `Safety`. One lemma per step; add the fact that rules out the bad old state.
- Refinement: `Abs(Step(s)) == Spec(Abs(s))`, or a stutter `Abs(Step(s)) == Abs(s)`. Two runs: relate the starts, step both. Crash: a lemma about the prefix `ws[..k]` for every `k`.

**Message to fix**

| Dafny says | Try |
|---|---|
| invariant not maintained (outer loop) | repeat the outer facts in the inner loop |
| postcondition fails after a loop | the invariant plus the negated guard must give it |
| index out of range; not in domain; destructor … | bound or test on the left of the read; `var i: nat := n;` |
| cannot prove termination | `decreases` on what shrinks; `decreases e1, e2` if one part resets |
| such-that predicate … LHS values | the `exists` is not known here: move the `:\|`, or call the lemma first |
| could not find a trigger; matching loops | name the body as a predicate; `{:trigger t}` |
| set comprehension must be finite | start with the range: `x in S`, `0 <= i < n` |
| ghost function … specification contexts | compute from the real data |
| insufficient reads; modifies clause | `reads a`, `this in Repr && c in Repr` first; `modifies`, `fresh` |
| out of resource, timed out | not a verdict: missing step, product, `%` by a variable, or too much at once. Split into lemmas; `{:isolate_assertions}` |
| branch is redundant | misspelled constructor, or a general case above a specific one |

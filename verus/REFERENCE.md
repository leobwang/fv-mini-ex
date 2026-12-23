# Verus reference (Verus 0.2026.09.27.3cf1832)

A cheat sheet for the whole Verus track: the language core first, then one section per topic folder, then a one-page [Cheatsheet](#cheatsheet).

- IDs such as E007 or H022 name problems that use an entry; [`INDEX.md`](INDEX.md) links to them. `./check verus E007` checks one problem, `./check -v verus E007` also prints the output of Verus.
- In a table row, ` · ` separates parallel cases: the first form goes with the first effect and the first IDs. `..` or `…` stands for code left out. Codes with four digits, such as E0308, are errors of the Rust compiler: they stop the run before anything is verified.
- Each rule stands in one place, and other sections link to it. The code blocks verify at this version; wrap one in `use vstd::prelude::*; verus! { .. }` (the first one is a whole file) and run `./check --scratch FILE`.

## Contents

- [Language core](#language-core): [Files and modes](#files-and-modes) · [Integers and casts](#integers-and-casts) · [Control flow and loops](#control-flow-and-loops) · [Quantifiers and triggers](#quantifiers-and-triggers) · [Proof steps](#proof-steps) · [Sequences, sets, maps, multisets](#sequences-sets-maps-multisets) · [Vec, slices, arrays, HashMap, Option, Result](#vec-slices-arrays-hashmap-option-result) · [Mutable references, structs, enums](#mutable-references-structs-enums) · [Traits and closures](#traits-and-closures) · [Ghost and tracked code](#ghost-and-tracked-code) · [Heap cells, threads, atomics](#heap-cells-threads-atomics) · [Reading the output](#reading-the-output)
- [01 Specs and proof engineering](#01-specs-and-proof-engineering)
- [02 Machine arithmetic and overflow](#02-machine-arithmetic-and-overflow)
- [03 Vec and slice algorithms](#03-vec-and-slice-algorithms)
- [04 Structs, View and type invariants](#04-structs-view-and-type-invariants)
- [05 Traits, generics, closures, iterators](#05-traits-generics-closures-iterators)
- [06 Heap data structures](#06-heap-data-structures)
- [07 Ghost and tracked resources](#07-ghost-and-tracked-resources)
- [08 Concurrency](#08-concurrency)
- [09 Graphs and dynamic programming](#09-graphs-and-dynamic-programming)
- [10 Bits, bytes, encodings](#10-bits-bytes-encodings)
- [11 Hardware arithmetic and ISA models](#11-hardware-arithmetic-and-isa-models)
- [12 Kernel memory management](#12-kernel-memory-management)
- [13 Storage engines](#13-storage-engines)
- [14 Packet processing and networking](#14-packet-processing-and-networking)
- [15 Security, sandboxing, crypto arithmetic](#15-security-sandboxing-crypto-arithmetic)
- [16 ML/LLM systems](#16-mlllm-systems)
- [17 Memory hierarchy](#17-memory-hierarchy)
- [18 RDMA and interconnects](#18-rdma-and-interconnects)
- [19 GPU kernels](#19-gpu-kernels)
- [20 Trading systems](#20-trading-systems)
- [21 Kernel services](#21-kernel-services)
- [22 Robot control software](#22-robot-control-software)
- [23 Simulation engine kernels](#23-simulation-engine-kernels)
- [Cheatsheet](#cheatsheet)

## Language core

The constructs of the easy tour, E001 to E076, and the medium and hard problems that lean on them. The topic sections after this one build on it.

### Files and modes

```rust
use vstd::prelude::*;                       // more `use` lines go here, before verus!
verus! {
spec fn f(x: int) -> int { x + 1 }                                    // mathematics only, never runs
proof fn f_pos(x: int) requires x > 0, ensures f(x) > 1, { }          // a lemma, erased
fn next(x: u64) -> (r: u64)                                           // exec: compiled and verified
    requires 0 < x < 10,
    ensures r == f(x as int), r > 1,
{ proof { f_pos(x as int); } x + 1 }
} // verus!
```

| Mode | Can call | Arithmetic | Use | IDs |
|---|---|---|---|---|
| `fn` (exec) | exec fns; proof fns only inside `proof { }` | machine integers, every operation checked for overflow | the code | E001 |
| `spec fn` | spec fns | `int`, `nat`: unbounded | definitions that contracts mention | E003, E008 |
| `proof fn` | proof fns, spec fns | `int`, `nat` | lemmas | E007, E010 |

- `requires`, `ensures`, `invariant` take clauses separated by commas; all must hold. A long conjunction: `&&& P &&& Q`. [H022]
- Name the result to speak about it: `-> (r: u64)`, or `-> (r: (u64, u64))` with `r.0`, `r.1`. A caller knows only what the `ensures` say. [E030, E045]
- `pub open spec fn` shows its body to other modules, `pub closed spec fn` only its name; clients then use exported lemmas. Within one module a plain `spec fn` is enough. [E003, M002]

### Integers and casts

| Item | Meaning | IDs |
|---|---|---|
| `x as int`, `n as nat` | a machine integer as a mathematical one | E003, E004 |
| `a + b` in spec code | an `int`, cannot overflow | E004, E005 |
| `a + b` in exec code | adds the goal "it fits". `u64::MAX`, `i64::MIN` are available | E001, E005 |
| `(n - 1) as nat` | `nat` minus `nat` is an `int`: cast back | E008 |
| `x / 2`, `x % 2` | spec, for a positive divisor `d`: rounds down, `%` is in `0 .. d - 1`; exec on signed types: rounds toward 0 | E037 |
| `x as u64`, `x as u128`, `x as i128` from a narrower type | exact, when the type holds every value of the old one (not `i32` to `u64`: a negative value becomes unknown). Widen the operands, not the result | E016, E046 |
| `x as u8` from a wider type | equals `x` when `x` is known to fit, else its value is unknown. Reduce first: `(x % 256) as u8` | E044 |
| `#[verifier::truncate] (x as u8)` | says that dropping bits is meant. Its value comes from a `by (bit_vector)` assert with the cast in its `requires` | E050 |
| `x.wrapping_add(y)`, `wrapping_sub`, `wrapping_mul` | the result modulo 2^bits, no overflow goal | E043, E083 |
| `x.checked_add(y)`, `checked_sub`, `checked_mul` | `Some(result)` exactly when it fits, else `None` | E047, E081, M018 |
| `x.trailing_zeros()`, `x.leading_zeros()` | position of the lowest 1 bit (the width, such as 64, for 0); number of 0 bits above the highest 1 bit | E049 |
| `b'a'` | a byte (`u8`), in exec and spec code | E042 |

To avoid an overflow: move one operand across the comparison, `x <= cap - y` in place of `x + y <= cap`, once `y <= cap` is known [E005, E020, E087]; divide first, then add [E004]; `lo + (hi - lo) / 2` for a midpoint [M042]. More: [Machine arithmetic](#02-machine-arithmetic-and-overflow).

### Control flow and loops

```rust
fn twice(n: u64) -> (s: u64) requires n <= 1000, ensures s == 2 * n,
{
    let mut i: u64 = 0;  let mut s: u64 = 0;
    while i < n invariant i <= n <= 1000, s == 2 * i, decreases n - i,       // [E011]
    { i = i + 1; s = s + 2; }
    s
}
fn all_even(v: &Vec<u64>) -> (r: bool) ensures r <==> forall|j: int| 0 <= j < v.len() ==> v[j] % 2 == 0,
{
    for i in 0..v.len() invariant forall|j: int| 0 <= j < i ==> v[j] % 2 == 0,  // 0 <= i < v.len() is known [E013]
    { if v[i] % 2 != 0 { return false; } }
    true
}
fn skip_zeros(v: &Vec<u64>) -> (i: usize) ensures i <= v.len(), i < v.len() ==> v[i as int] != 0,
{
    let mut i: usize = 0;
    loop
        invariant i <= v.len(),
        ensures i < v.len() ==> v[i as int] != 0,                            // known after a break [M009]
        decreases v.len() - i,
    { if i == v.len() || v[i] != 0 { break; } i = i + 1; }
    i
}
```

| Rule | IDs |
|---|---|
| a loop body sees only its invariants, not the `requires` nor facts proved before the loop: restate them. After the loop: the invariants and the negated guard | E011 |
| `#[verifier::loop_isolation(false)]` above the `fn` lifts this for everything that the loop does not modify | M010, M111, M120, H063 |
| a variable that the loop writes keeps only what the invariant says, for a `Vec` or slice even its length: `s.len() == old(s).len()` | E025, E055 |
| `invariant_except_break P`: `P` holds at the top of every pass, but need not hold at a `break` | M009 |
| `decreases e`: `e`, the *measure*, must get smaller in every pass that reaches the end of the body and stay `>= 0`, the last one included | E026 |
| "decreases not satisfied at end of loop": the measure may be negative (bound it by an invariant), a step of 2 ends at `n + 1` (use `n + 1 - i`), or a length read from data may be 0 (reject it first) | H060, H062, M167, M170 |
| recursion needs `decreases` too, in exec, spec and proof fns. By data: `decreases self`. *Lexicographic*, first part first: `decreases m, n` | E038, H035, H036, M007 |
| `if c { a } else { b }` is an expression; each branch knows `c` or its negation. In `a && b` the right side is checked knowing `a` | E001, E002, M048 |
| `match x { 0 => a, y if y > 0 => b, _ => c }`: an arm knows its pattern, its guard, and that no earlier arm matched | E006 |
| `let v = e?;` on an `Option` or `Result`: a return point where the `ensures` must hold; after it `e` is `Some(v)` or `Ok(v)` | E048, E062 |
| `unreached()`: an impossible branch. It requires `false` | H036 |
| `lo <= c <= hi` is for spec code: exec code writes `lo <= c && c <= hi`. A `for` loop has no `continue` | M266 · M265 |

### Quantifiers and triggers

A quantified fact is used only at terms that match its *trigger*, a term of its body that mentions the bound variables.

| Need | Write | IDs |
|---|---|---|
| "all", "some" | `forall\|i: int\| 0 <= i < n ==> P(i)`, with `==>` · `exists\|i: int\| 0 <= i < n && P(i)`, with `&&` | E013 · E014 |
| sorted | `forall\|i: int, j: int\| 0 <= i <= j < s.len() ==> s[i] <= s[j]` | E045 |
| choose the trigger | `#[trigger] f(s[i])` inside the body. `verus --triggers file.rs` prints the choices of Verus | E027 |
| use a `forall` at `k` | mention its trigger there: `assert(f(s[k]));` | E027 |
| prove an `exists` | make the body known at a *witness* (a value for which it holds), trigger term included: `assert(P(w));` | E014, E018 |
| use an `exists` | `let i = choose\|i: int\| 0 <= i < s.len() && s[i] == 0;`, the same body as the `exists` | E028 |
| prove a `forall` with a lemma | `assert forall\|i: int\| 0 <= i < n implies P(i) by { lemma(i); }`, with `implies`, not `==>` | M003 |
| `s.contains(x)`, which is an `exists` | prove it: `assert(s[k] == x);`. Use it: `let j = choose\|j: int\| 0 <= j < s.len() && s[j] == x;`. For every `x`: `assert forall`, with the index named inside the block | E045, M160, M192, M242, H086, H108, H143 |
| a predicate as a parameter | `p: spec_fn(int) -> bool`, applied as `p(x)`; pass `\|x: int\| x > k`, always with the type | E067, H003 |

| Message or symptom | Cause and fix | IDs |
|---|---|---|
| "Could not automatically infer triggers for this quantifier" | the body reads one sequence at two indices, `s[j] == s[0]`, `s[k - 1] <= s[k]`: mark `#[trigger] s[j]`, or use the all-pairs form of "sorted" | E032, M032, M034 |
| · same | a chained range `lo <= v[i] <= hi`: split it, `lo <= v[i] && v[i] <= hi` | M230 |
| · same | arithmetic or a cast in an index or argument: mark `#[trigger] f(s, t + 1)`; shift the range so that the index is a variable, `a <= j < a + k ==> #[trigger] v[j] == ..`; or name the entry with a spec fn | H100, M207, M198 |
| · same | only arithmetic in the body, `k / n < m`: put it in a spec fn, or prove a lemma per element | H127 |
| · same | the body starts with `let`: `forall\|b: usize\| #![trigger v[b as int]] ..` | H118 |
| "trigger does not cover variable j" | the marked terms together must mention every bound variable: `#[trigger] s[i] + #[trigger] s[j]` | E068, H014, H085 |
| "trigger must be a function call, a field access, or arithmetic operator" | `#[trigger] g % n` marks only `g`: write `#[trigger] (g % n)` | H159 |
| the fact is there but never used | the trigger is a term that the goal does not mention: mark one that it does | E107, H065 |

### Proof steps

| Step | Write | IDs |
|---|---|---|
| state a fact | `assert(F);`: a goal here, known below | E009 |
| prove it in a block | `assert(F) by { lemma(x); }`: what the block adds stays inside | E018 |
| call a lemma | `lemma(x);` in a proof fn, `proof { lemma(x); }` in exec code | E007, E017 |
| induction | a recursive call on a smaller argument, and `decreases n` | E010, M004, M005 |
| a chain | `use vstd::calc_macro::calc;`, `calc! { (==) a; { lemma(..); } b; {} c; }`. A `(<)` chain may have steps `(<=) { }` | E052, E079 |
| products of variables | `assert(F) by (nonlinear_arith) requires A;`: sees only `A` and the integer types | E016, M014 |
| bit operations | `assert(x & 1 == x % 2) by (bit_vector);`, on machine words; sees only its own `requires` | E029, H064 |
| evaluate a closed term | `assert(fact(10) == 3628800) by (compute);`, for a recursive `spec fn fact`. `compute_only`: no solver afterwards. The `pow2` of vstd is not evaluated: see [Machine arithmetic](#02-machine-arithmetic-and-overflow). Two recursive calls per level: `#[verifier::memoize]` on the spec fn | E035, E070 |
| unfold a recursive spec fn | one level per call that is mentioned (*fuel* 1): a chain of asserts from the base up, or `reveal_with_fuel(f, 4);` | E009, E077 |
| hide a body | `#[verifier::opaque]` on the spec fn, `reveal(f);` where it is needed. `hide(f);` as the first line of a function hides the body of an ordinary spec fn in that function | M001, H068 |
| termination by its own proof | `decreases n via l` on the spec fn, `#[via_fn] proof fn l(..) { if <the branch> { .. } }`: same parameters, no contract | E069 |
| library facts for the whole block | `broadcast use vstd::seq_lib::group_to_multiset_ensures;`. Your own: `broadcast proof fn`, see [Specs and proof engineering](#01-specs-and-proof-engineering) | E031, E068, E078 |

- **Scope.** `reveal`, `reveal_with_fuel` and `broadcast use` act from their line on. They do not leave a `by { }` block. After an `if` they hold only when every arm had them. They do not enter the body of a later loop, except under `#[verifier::loop_isolation(false)]`: repeat them there, or write `broadcast use` at file level, outside every fn. [M001, M038, M045, H137]
- **Equality of sequences, sets, maps.** `==` is compared entry by entry only when it is written directly in an `assert`, `ensures` or invariant. Inside a spec fn, a function argument, a `let` or a `<==>` it is not: first `assert(s =~= t);`, and inside a spec fn write `=~=`. [E034, E118, H023, H049, H054, H085]
- **Known without help:** linear arithmetic, `/` and `%` by a literal, `n % n == 0` for `n > 0`, `p * q == q * p` (not always when a factor is a quotient or the product stands inside `%`, see [Machine arithmetic](#02-machine-arithmetic-and-overflow)). **Not known:** `a * (i + 1) == a * i + a`, `x > 0 ==> x * x > 0`, `x == d * (x / d) + x % d` for a variable `d`. [E007, E011, E030]

### Sequences, sets, maps, multisets

| Type | Build | Read and change | IDs |
|---|---|---|---|
| `Seq<T>` | `seq![1, 2]`, `Seq::empty()`, `Seq::new(n, \|i: int\| f(i))`, `v@` | `s.len()`, `s[i]`, `s.push(x)`, `s + t`, `s.update(i, x)`, `s.insert(i, x)`, `s.remove(i)`, `s.contains(x)`, `s.map_values(\|x: u32\| ..)`, `s.reverse()` | E019, E039 |
| · its parts | `s.subrange(lo, hi)`, `s.take(n)`, `s.skip(n)` | `s.first()`, `s.last()`, `s.drop_first()`, `s.drop_last()` | E019, E034 |
| `Set<T>`, finite | `set![a, b]`, `Set::empty()`, `s.to_set()`, `set_int_range(lo, hi)` | `contains`, `insert`, `remove`, `len`, `union`, `filter(f)`, `subset_of` | E021, E059 |
| `Map<K, V>`, finite | `map![k => v]`, `Map::empty()`, `Map::new(keys, \|k\| f(k))` with a `Set` of keys | `m.contains_key(k)` (or `m.dom().contains(k)`), `m[k]`, `insert`, `remove`, `union_prefer_right` | E022, H036 |
| `Multiset<T>` (`vstd::multiset`) | `Multiset::empty()`, `Multiset::singleton(x)`, `s.to_multiset()` | `insert(x)`, `add(m)`, `count(x)`, `contains(x)`, `len()` | E031, E053 |

- "`t` is a permutation of `s`" is `t.to_multiset() == s.to_multiset()`. Push, update, insert and remove: `broadcast use vstd::seq_lib::group_to_multiset_ensures;`. For `a + b`: `vstd::seq_lib::lemma_multiset_commutative(a, b);`. [E031, E086, M045, H018]
- Facts about `contains`, `take` and `skip` of a changed sequence: `broadcast use vstd::seq_lib::group_seq_properties;`. [M046, M281]
- Sizes of sets are never compared by themselves. `lemma_len_subset(a, b)` (both from `vstd::set_lib`) gives `a.len() <= b.len()` for `a.subset_of(b)`; `set_int_range(lo, hi)` has `hi - lo` elements. `s.unique_seq_to_set()` gives `s.to_set().len() == s.len()` for `s.no_duplicates()`. [E059, E060, M055, H026]
- `Seq::filter` is opaque: `reveal(Seq::filter);`, or the lemma `s.lemma_filter_push(x, p);`. [M012, M038]
- `Set::new(p)` returns an `Option<Set<T>>`, since `p` may hold for infinitely many values. Possibly infinite sets and maps are `ISet` and `IMap`. [M059, M147]

### Vec, slices, arrays, HashMap, Option, Result

`v@` is the *view* of `v`, the mathematical value it stands for: a `Seq` for a `Vec`, slice or array, a `Map` for a `HashMap`.

| Exec code | What is known in specs | IDs |
|---|---|---|
| `v.len()`, `v[i]` | `v@.len()`, `v@[i as int]`. The read needs `i < v.len()`. In specs `v[j]` with an `int` index also works | E012 |
| `Vec::new()`, `vec![0u64; n]` | empty · length `n`, every entry 0 | E015, H022 |
| `v.push(x)`, `v.pop()` | `old(v)@.push(x)` · returns `Some(last)`, leaves `drop_last()` | E015, E041 |
| `v.set(i, x)`, `v[i] = x` | `old(v)@.update(i as int, x)`; also `s[i] = x` on a `&mut [T]` or an array | E025, E055 |
| `v.insert(i, x)` | `old(v)@.insert(i as int, x)` | E041, M048 |
| `v.clone()`, `v.extend_from_slice(s)`, `v.append(&mut w)` | the same view, for integer entries · `+ s@` · `+ w@`, and `w` is empty | E056 |
| `v.truncate(n)`, `v.split_off(k)` | keeps `[0, n)` · keeps `[0, k)`, returns the rest | E056 |
| `&s[a..b]`, `v.as_slice()`, `slice_to_vec(s)` | `s@.subrange(a, b)`, needs `a <= b <= s.len()` · `v@` · a copy (`vstd::slice`) | E054 |
| `s.split_at(m)`, `s.split_at_mut(m)` | the two halves | E085, H019 |
| `[u8; 4]`, `[0u8; 4]`, `[1u8, 2, 3]` | the length is part of the type: `a@.len() == 4` is always known | E058 |
| `std::mem::swap(a, b)` | each holds the old value of the other | E057 |
| `m: HashMap<u64, u32>`: `m.insert(k, v)`, `m.get(&k)`, `m.contains_key(&k)`, `m.remove(&k)` | `m@` is a `Map`; `get` gives `Some(p)` with `*p == m@[k]` exactly for a key. Not `m[&k]`: its precondition is not provable | E061 |
| `Some(x)`, `None`, `o.unwrap()`, `o.take()` | `r is Some`, `r->0`; `unwrap` needs `o is Some`; `take` leaves `None` | E020, E041, H035 |
| `Ok(v)`, `Err(e)` | `r is Ok ==> r->Ok_0 == ..`, `r is Err ==> r->Err_0 == ..`, `r matches Ok(v) ==> P(v)` | E062 |

"... is not supported" means that a std function has no spec here. Known cases: `Vec::swap` and slice `swap`, `std::mem::replace`, `s.to_vec()`, `copied()`, `std::cmp::max(a, b)` (write `a.max(b)`), `abs`, `unsigned_abs`, `wrapping_neg`, `checked_neg`, `div_euclid`, `rem_euclid`, `div_ceil`, `isqrt`.

### Mutable references, structs, enums

```rust
struct Cell { n: u64, tag: bool }
#[derive(Clone, Copy, PartialEq, Eq, Structural)] enum Cmd { Add(u8), Reset }
impl Cell {
    spec fn after(self, c: Cmd) -> int { match c { Cmd::Add(k) => self.n + k, Cmd::Reset => 0 } }
    fn run(&mut self, c: Cmd)
        requires old(self).n <= 1000,
        ensures final(self).n == old(self).after(c), final(self).tag == old(self).tag,
    { match c { Cmd::Add(k) => { self.n = self.n + k as u64; }, Cmd::Reset => { self.n = 0; } } }
}
```

| Item | Rule | IDs |
|---|---|---|
| `old(v)`, `final(v)` | the value at the start and at the return. An `ensures` must use one of them; a bare `v` in the body is the current value | E024, E025 |
| a call `f(&mut v)` | afterwards only the `ensures` of `f` are known about `v`: say also what did not change | E024 |
| `t is Node`, `t->key`, `t matches Tree::Node { key, .. } ==> P(key)` | spec only. Exec code: `match`, `matches!(t, Tree::Leaf)` | E023, E063, M220, H036 |
| exec `==` on an enum or struct | `#[derive(PartialEq, Eq, Structural)]`; without `Structural` the result is unknown. Every field must be `Structural` (no `Vec`) | E063, E117, H088 |
| methods: `impl S { spec fn ok(&self) -> bool { .. } fn m(&self) -> (r: S) ensures r.ok() { .. } }` | specs may call spec methods, `r.ok()` | E036 |
| `impl View for S { type V = Seq<u64>; closed spec fn view(&self) -> Seq<u64> { self.v@ } }` | gives `self@`, `old(self)@`, `final(self)@` | M049, H022 |
| a struct invariant | `spec fn well_formed(&self) -> bool`, required and ensured by every method; or `#[verifier::type_invariant]` with `proof { use_type_invariant(self); }`: see [Structs](#04-structs-view-and-type-invariants) | E064, E088, M050 |

### Traits and closures

| Item | Write | IDs |
|---|---|---|
| a generic fn | `fn swap_elems<T: Copy>(v: &mut Vec<T>, i: usize, j: usize)` | E033 |
| a trait | members `spec fn value(&self) -> nat;`, `fn inc(&mut self) ensures ..;`, and laws `proof fn law(a: int) ensures ..;`. An impl repeats no contract | E065, M061 |
| a client | `fn f<C: Counter>(c: &mut C)`; it knows the trait's contracts only, and a law only after the call `C::law(x);` | E065, M061 |
| a closure parameter | `f: F` with `F: Fn(u64) -> bool`; `f.requires((x,))` before a call, `f.ensures((x,), b)` after it | E090, M067 |
| a closure literal | `\|x: u64\| -> (r: bool) ensures r == (x % 2 == 0) { x % 2 == 0 }` | E090, M067 |
| a loop over an iterator | `for x in it: v.iter() invariant forall\|j: int\| 0 <= j < it.index@ ==> P(v@[j]), { .. }`: `*x == v@[it.index@ as int]` is known | E066, E092 |

More: [Traits, generics, closures, iterators](#05-traits-generics-closures-iterators).

### Ghost and tracked code

A *ghost* value exists only in proofs and may be copied. A *tracked* value also exists only in proofs, but has one owner: it can be moved or lent, not copied.

| Item | Write | IDs |
|---|---|---|
| ghost local | `let ghost mut k: nat = 0;`, then `proof { k = k + 1; }` | E026 |
| a value to remember | `let ghost s0 = v@;` before the change | H021 |
| ghost parameter | `fn f(x: u64, Ghost(k): Ghost<nat>)`, called as `f(7, Ghost(3))` | E040 |
| ghost field | `seen: Ghost<Seq<u64>>`, read as `self.seen@`, set by `self.seen = Ghost(self.seen@.push(x));` | M050 |
| tracked parameter | `proof fn f(tracked t: T)` · in exec code `Tracked(t): Tracked<T>`, `Tracked<&T>`, `Tracked<&mut T>` | E071, M086 · E072 |
| tracked local | `let tracked t = ..;`. A plain `let` makes a ghost copy: "expression has mode spec, expected mode proof" | E071 |
| tracked map | `let tracked mut m = Map::tracked_empty();`, `m.tracked_insert(k, t);`, `let tracked t = m.tracked_remove(k);`, `m.tracked_borrow(k)` | E071, E096 |

### Heap cells, threads, atomics

| Item | Write | IDs |
|---|---|---|
| a heap cell and its permission | `let (p, Tracked(perm)) = PPtr::new(v);` gives `perm.pptr() == p`, `perm.is_init()`, `perm.value() == v`. Then `p.read(Tracked(&perm))`, `p.write(Tracked(&mut perm), x)`, `p.into_inner(Tracked(perm))` | E072, E094 |
| a by-value permission that changes | `let tracked mut perm = perm;` first | E072 |
| a ghost variable in two halves | `let tracked (a, f) = GhostVarAuth::<int>::new(0);`, same `id()`. `a.agree(f);` gives `a@ == f@`; `a.update(f, x);` sets both | E073, E102 |
| a thread | `let h = spawn(move \|\| -> (r: u64) ensures P(r) { .. });`, `match h.join() { Ok(v) => .., Err(_) => .. }`; nothing is known in the `Err` arm | E074, E099 |
| a shared invariant | `open_atomic_invariant!(inv => perm => { r = a.load(Tracked(&perm)); });`, with `let r;` before it and at most one atomic operation inside | E075 |
| an atomic with ghost state | `atomic_with_ghost!(&x.a => load(); ghost g => { g.agree(view); })`, on a struct from `struct_with_invariants!`. The plain `x.a.load()` promises nothing | E076, E100 |

More: [Heap data structures](#06-heap-data-structures), [Ghost and tracked resources](#07-ghost-and-tracked-resources), [Concurrency](#08-concurrency).

### Reading the output

- To see whether a fact is known at a point, write `assert(F);` there. "Not satisfied" means "no proof found", not "false".
- `./check -v verus E007` prints the output of Verus for one problem. Under `diagnostics via expansion` the failed clause is split: `✘` marks the part that is not proved. There `mut_ref_current(old(v))` is `old(v)`, `mut_ref_future(old(v))` is `final(v)`, `clip(u64, e)` is `e as u64`.

| Message | Look first at |
|---|---|
| "postcondition not satisfied" | the return it points to, and the clause marked "failed this postcondition" |
| "precondition not satisfied" | the `requires` of the callee; for `v[i]`: `i < v.len()` |
| "invariant not satisfied before loop" · "at end of loop body" | the start values · a fact that one pass needs and the invariant does not state |
| "possible arithmetic underflow/overflow" | the bound on the operands just above the line; in a loop, the invariant |
| "could not prove termination" | the branch around the recursive call, then the measure |
| "The Verus types 'nat' and 'int' can only be used in ghost code", "cannot call function .. with mode proof" | proof code outside `proof { }` |
| "note: recommendation not met" | nothing by itself; a hint beside a real error |
| "invalid character ' ' in crate name" | the file name: it contains a space, so Verus stops before it checks anything. Rename the file |

[`ANNOTATION_EFFECTS.md`](ANNOTATION_EFFECTS.md) lists the effect of every annotation, and all messages.

## 01 Specs and proof engineering

*Problems: E077–E079, M001–M013, M285, H001–H007.*

How to get a true statement accepted: choose the induction, prove termination, name the terms the solver needs, and keep what it sees small. Basics: [Proof steps](#proof-steps), [Quantifiers and triggers](#quantifiers-and-triggers).

| Induction shape | Write | IDs |
|---|---|---|
| on a sequence whose spec fn peels the last element | `decreases s.len(),` and `if s.len() > 0 { l(s.drop_last()); }`. With two sequences, recurse on the one the fn peels | M004, M012 |
| on a set · on a `Box` datatype | `let x = s.choose(); l(s.remove(x));` with `decreases s.len()` · `match`, then a call on each part (`*l`, `*rest`) | M285 · H002 |
| two functions that call each other | one lemma that ensures both facts, or one lemma per type, calling each other | M006 · H002 |
| on a pair, for a nested call `f(m, f(..))` | `decreases m, n`; a lemma may be called at a spec value: `l((m - 1) as nat, f(m, (n - 1) as nat))` | M007, H001 |
| the hypothesis is too weak | generalize: make the fixed argument a free parameter of a helper lemma | M005, H004 |
| the decrease itself needs a proof | spec fn: a `#[via_fn]` proof, see [Proof steps](#proof-steps); `decreases n when C via f` if it is meant only for `C`. A lemma: `assert(m < n) by (nonlinear_arith) ..` before its call | M008, H006 |
| finitely many cases | a `bool` checker on a range, `by (compute_only)` on the closed call, a lemma "checker true implies the fact" | H007 |

| Missing fact | Step that supplies it | IDs |
|---|---|---|
| `f(t) == f(s)` when `t` and `s` are written differently | `assert(t =~= s);`, e.g. `s.drop_last().push(s.last()) =~= s` to make push lemmas fit `s` | M005, M012 |
| a `forall`, also a revealed one, at index `i` | write its trigger term: `assert(t[i] == v);` | M001, M011 |
| `exists`, over an index · over a function | `assert(P(w));` · `assert(P(\|i: int\| e));`, and `let f = choose\|f: spec_fn(int) -> int\| P(f);` to use one | M011 · H003 |
| `forall i. exists j. ..` | put the `exists` in a named `spec fn`; then fire the hypothesis, `choose`, assert the new witness, in that order | M011 |
| `t` contains `x`, from equal multisets · facts about `filter` | `assert(t.to_multiset().count(x) > 0);` · `t.lemma_filter_push(e, p);`, the closure exactly as in the goal | H004 · M012 |

```rust
mod tally {
    use vstd::prelude::*;
    pub closed spec fn total(s: Seq<int>) -> int decreases s.len()
    { if s.len() == 0 { 0 } else { s[0] + total(s.drop_first()) } }
    pub broadcast proof fn total_cons(x: int, s: Seq<int>)
        ensures #[trigger] total(seq![x] + s) == x + total(s)     // the trigger mentions every parameter
    { assert((seq![x] + s).drop_first() =~= s); }                // proved once, here
    pub broadcast group group_total { total_cons }
}
use tally::{group_total, total};
proof fn client(s: Seq<int>) ensures total(seq![1] + (seq![2] + s)) == total(s) + 3
{ broadcast use group_total; }                                    // from this line to the end of the block
```

| Trap or message | Cause and fix | IDs |
|---|---|---|
| hidden body | the expansion ends in `function is opaque` (reveal it), `function is uninterpreted` (closed: call a lemma) or `reached fuel limit for recursion` (one more `assert`, or induction) | M001, M002, M006 |
| recursive lemma | no measure: "recursive function must have a decreases clause", and nothing is verified. Call not guarded by `if n > 0`: "could not prove termination" | E008, E010 |
| `choose` without a known `exists` | only a note, "cannot prove that there exists values that satisfy the condition of the choose expression"; the error comes later | M011 |
| `assert forall\|i\| A ==> B by` | a warning, and `A` is not known in the block. Write `implies` | M003 |
| a broadcast lemma that does nothing | no error: its trigger never appears, or its `requires` is not provable there | E078, H005 |
| `by (compute_only)` on a `forall` | "failed to simplify down to true", or no answer at all. Evaluate closed terms only | H007 |

**"Resource limit (rlimit) exceeded"** means that the solver used up its budget, not that the statement is false. Causes seen in the track:

| Cause | Fix | IDs |
|---|---|---|
| the goal is false: a missing error case, a wrong carry | assert the target in the spec's form, and compare the code with the algorithm | M182, H075, H101 |
| a fact is missing: what a write left unchanged, how a computed index equals the one in the spec, a lemma call | supply it. Facts for a lemma go in its `requires`: a small context is cheap | M147, M150, H081 |
| one `nonlinear_arith` step for a whole identity, or for a fact about `%` | one multiplication per assert; `%` facts come from lemmas | M013, M273, H150 |
| a *matching loop*: each use of a fact creates its own trigger again, as in a `forall` triggered by `t[q].state` that reads `t[t[q].parent].state` | another trigger, here `t[q].parent` | H005, H142 |
| one function does everything; near the budget an edit elsewhere can break it | one helper per row, slot or step: the caller sees only its `ensures` | H085, H102, H155 |
| a heavy definition is unfolded everywhere | `#[verifier::opaque]` or `hide(f);`, and lemmas about `f` | H068 |

## 02 Machine arithmetic and overflow

*Problems: E080–E083, M014–M028, H008–H013.*

Exec code computes in fixed-width words, the contract speaks about `int`. Each proof links the two: show that every operation fits, then say what the word's value is. Verus never multiplies two bounds by itself: use `by (nonlinear_arith)`. Write 2^32 as `0x1_0000_0000`: `^` is XOR. Casts, checked and wrapping operations: [Integers and casts](#integers-and-casts). The lemmas below serve all topics; those without a path are in `vstd::arithmetic::div_mod`, `vstd::arithmetic::mul` and `vstd::arithmetic::power2`.

| Fact (`K` a literal, `d` and `m` variables) | How to get it | IDs |
|---|---|---|
| `x == x / K * K + x % K`, `0 <= x % K < K` · exec unsigned `x % d < d`, `x / d <= x` | known by itself | M024, H011 · M021 |
| `x == d * (x / d) + x % d` | `lemma_fundamental_div_mod(x as int, d as int);` | M021, M027 |
| `n / d == q` and `n % d == r`, from `n == q * d + r`, `0 <= r < d` | `lemma_fundamental_div_mod_converse(n, d, q, r);` | M026, M138, H010, H074 |
| `x % m == x` for `x < m` | `lemma_small_mod(x as nat, m as nat);` | M028, M036, H126 |
| `(m * k + r) % m == r % m` · `(x % m) % m == x % m` | `lemma_mod_multiples_vanish(k, r, m);` · `lemma_mod_twice(x, m);` | M013, H013 |
| `((x % m) + (y % m)) % m == (x + y) % m` · `(v % (t * c)) % t == v % t` | `lemma_add_mod_noop(x, y, m);` · `lemma_mod_mod(v, t, c);` | H010 · H012 |
| `(x + y % m) % m == (x + y) % m` · `(x * (y % m)) % m == (x * y) % m` | `lemma_add_mod_noop_right(x, y, m);` · `lemma_mul_mod_noop_right(x, y, m);`, also `lemma_mul_mod_noop_left` | M036 · M028, M236 |
| `(m + b) % m == b % m` · `(b - m) % m == b % m` | `lemma_mod_add_multiples_vanish(b, m);` · `lemma_mod_sub_multiples_vanish(b, m);` | H126 · M036, M280 |
| `(k * m) % m == 0` · `(d * x) / d == x` | `lemma_mod_multiples_basic(k, m);` · `lemma_div_multiples_vanish(x, d);` | M027, M243, M280 · M246, M279 |
| `x % (y * z) == y * ((x / y) % z) + x % y`, for `x >= 0` | `lemma_breakdown(x, y, z);` or `lemma_mod_breakdown(x, y, z);` | M137, M204, H113 |
| `x / d < m` from `x < d * m` · `x / d <= y / d` · `1 + x / d == (d + x) / d` | `lemma_multiply_divide_lt(x, d, m);` · `lemma_div_is_ordered(x, y, d);` · `lemma_div_plus_one(x, d);` | H127, M269 · M229, M246 · M229 |
| `x * z <= y * z` · `x < y` from `x * z < y * z`, for `z >= 0` | `lemma_mul_inequality(x, y, z);` · `lemma_mul_strict_inequality_converse(x, y, z);` | M229 · M231 |
| `r * (a + b) == r * a + r * b`, `w * (i + 1) == w * i + w` | not known by itself: `assert(..) by (nonlinear_arith);`, one multiplication at a time | M247, M270, H139, H151 |
| values of vstd's `pow2`, which never unfolds · `pow2(a + b)` · one step · `> 0` | `lemma2_to64();`: `pow2(0)` to `pow2(32)`, and `pow2(64)` · `lemma_pow2_adds(a, b);` · `lemma_pow2_unfold(n);` · `lemma_pow2_pos(n);` | E051, M026, M138, M139 |
| `x >> k == x / pow2(k)` · `1u64 << k` as `pow2(k)` · a low mask as `%` | in `vstd::bits`, here for `u64` (the names for `u32` have `_u32_`): `lemma_u64_shr_is_div(x, k);` · `lemma_u64_pow2_no_overflow(k as nat); lemma_u64_shl_is_mul(1u64, k);` · `lemma_u64_low_bits_mask_is_mod(x, k as nat);` | E051, M026, M139 · M154, M204 |

| Instead of | Write | IDs |
|---|---|---|
| `x + y >= m`, when `y <= m` | `x >= m - y`: compare with a difference | E087, H010 |
| `off + n <= hi`, for any `n` | `off <= hi && n <= hi - off`; to refuse: `n > hi \|\| off > hi - n` | E121, E142, M151, M170, M250, H094 |
| `if x + y > u64::MAX`, or a carry | `x > u64::MAX - y` before adding; or `let s = x.wrapping_add(y);`, which wrapped exactly when `s < x` | M018, M025 |
| `-x`, for a negative `i64` that may be `i64::MIN` | the magnitude as a `u64`: negate `x + 1`, which always fits, cast, and add the missing 1 in `u64` | E080 |
| `(a * b) as u128` | bound `a * b` first, then `(a as u128) * (b as u128)`. Keep the bound tight if you still add to it | E082, H008 |
| `t as u64`, `t >> 64` for the words of a `u128` | `(t % 0x1_0000_0000_0000_0000) as u64`, `(t / 0x1_0000_0000_0000_0000) as u64` | E082, H013 |
| a total that "obviously" fits | a linear invariant `s <= i * K`, next to the exact one | M014, M037 |

```rust
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
fn scale(x: u64, num: u64, den: u64) -> (q: u64)
    requires num <= den, 0 < den,  ensures q == (x * num) / (den as int),
{
    assert(x * num <= u64::MAX * u64::MAX) by (nonlinear_arith);              // 1. the product fits in u128
    let p = (x as u128) * (num as u128);
    let q = p / (den as u128);
    proof { lemma_fundamental_div_mod(p as int, den as int); }                // 2. p == den * q + remainder
    assert(q <= x) by (nonlinear_arith)                                       // 3. the narrowing cast is exact
        requires p == x * num, p >= den * q, num <= den, den > 0;
    q as u64
}
```

| Trap or message | Cause and fix | IDs |
|---|---|---|
| an unbounded product or sum | "possible arithmetic underflow/overflow", ✘ on the half that fails (`0 <= a - b` is an underflow). State the bound just above the line | E016, E082 |
| a `nonlinear_arith` step | it sees only its own `requires`. "requires not satisfied": a listed fact is not known yet. "assertion failed": a fact, often a sign such as `s >= 0`, is not listed | H009 |
| a product in another shape than the goal or the lemma has it | `(2 * p) * h` and `2 * (p * h)`, `-k * x` and `k * x` are different terms, a lemma's `d * (x / d)` is not always matched to `q * d`, nor its `(d * k + x) % d` to `(k * d + x) % d`: write the same grouping and order, or call `lemma_mul_is_commutative` | M021, M136, M231, H013, H072, H127, H150 |
| a cast that may not fit | only a note, "value may be out of range of the target type". The value is then unknown, not wrapped | E083, H013 |
| `k as usize`, or a product of `usize` values | a `usize` may have 32 bits (✘ `clip(usize, a) * clip(usize, c) < 4294967296`), and a bound on `mem@.len()` does not count: `assert(k < mem.len());` before the first use, or end the chain of bounds in a literal or a `Vec` length | M145, M191, M200, H080, H112 |
| exec `/`, `%` on signed types | they truncate; spec `/` floors for a positive divisor. "precondition not satisfied" with `x.div_req(d)`: exclude `d == 0` and `MIN / -1` | M022 |
| `%` by a `u64` after an `int` · a literal above 64 bits | E0308 "mismatched types": `% (m as int)` · "type annotations needed": `0x1_0000_0000_0000_0000int / n` | H010 · H011 |
| `old(v)` in a `nonlinear_arith` step | "`old` is not supported in `nonlinear_arith` assert", the same for `bit_vector`: name the values first with `let ghost` | H008 |

## 03 Vec and slice algorithms

*Problems: E084–E086, M029–M048, H014–H021, H161.*

Loops over `Vec` and slices. Each invariant describes a **zone** (a range of indices): done, untouched, or ruled out. `sorted` is the all-pairs form `i < j ==> s[i] <= s[j]`. A sort promises sorted **and** the same multiset. A **frame** clause says what did not change. Vec operations: [Vec, slices](#vec-slices-arrays-hashmap-option-result). Multiset lemmas: [Sequences, sets](#sequences-sets-maps-multisets).

| Need | Write | IDs |
|---|---|---|
| "`r` is `F` of the scanned part" (`s` is `v@`) | `invariant r == F(s.subrange(0, i as int))` | M033, M037 |
| · its step, for an `F` that peels the last element | `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i as int));` | M018, M039 |
| · its step, for facts about `push` | `assert(s.subrange(0, i + 1) =~= s.subrange(0, i as int).push(s[i as int]));` | M045, H018 |
| · after the loop | `assert(s.subrange(0, s.len() as int) =~= s);` | M033, M038 |
| a search result | `ensures match r { Some(i) => P(i), None => Q }`, checked at each `return` for its own arm | M029, M030 |
| a window `[lo, hi)` | `invariant lo <= hi <= v.len()`, one `forall` per ruled-out side, `decreases hi - lo`; `hi = mid` or `lo = mid + 1` (`lo = mid`: "decreases not satisfied at end of loop") | M042, M043 |
| two cursors | `decreases a.len() + b.len() - i - j`; guard facts about a head: `i < a.len() ==> ..` | M044, M045 |
| an `exists` in the `ensures` | keep its witness: `let ghost mut w: int = 0;`, `invariant 0 <= w < v.len(), P(w)`, and `proof { w = i as int; }` when it moves | M031, M041 |
| swap (`swap` itself "is not supported") | `let x = s[i]; let y = s[j]; s[i] = y; s[j] = x;` (`v.set(i, y)` on a `&mut Vec`): the view is `.update(i, y).update(j, x)` | E084, M035 |
| still a permutation | `invariant v@.to_multiset() == old(v)@.to_multiset()`, with the multiset group in scope in that loop | M047, H017 |
| a finished zone that stays finished | besides its own order, an invariant that relates it to the rest of the array | H029, H161 |
| split and glue | `let (l, r) = s.split_at_mut(m);`; `assert(t == a + b);` and `lemma_multiset_commutative(a, b);`, one call per `+` | E086, H019 |
| "every entry is `<= b`" after a rearrangement | per index: `assert(t.to_multiset().count(t[k]) > 0);`. Equal multisets give no positions by themselves | H019, H029 |
| the state before a write or call | `let ghost s0 = v@;`. `old(v)` always means the start of the function; call a lemma about `v@` before the write, or on `s0` | H008, H017, H087 |

```rust
fn cap_range(s: &mut [u64], lo: usize, hi: usize, b: u64)
    requires lo <= hi <= s.len(),
    ensures
        final(s).len() == old(s).len(),
        forall|k: int| lo <= k < hi ==> final(s)[k] <= b,                                    // what changed
        forall|k: int| 0 <= k < lo || hi <= k < old(s).len() ==> final(s)[k] == old(s)[k],   // the frame
{
    for i in lo..hi
        invariant
            hi <= s.len(), s.len() == old(s).len(),                                 // a writing loop forgets the length
            forall|k: int| lo <= k < i ==> s[k] <= b,                                  // done zone
            forall|k: int| 0 <= k < lo || i <= k < s.len() ==> s[k] == old(s)[k],      // untouched zone
    { if s[i] > b { s[i] = b; } }
}
```

| Trap or message | Cause and fix | IDs |
|---|---|---|
| index not known in range, in a loop | slice: "precondition not met: index in bounds for this access"; Vec: "precondition not satisfied" in `std_specs/vec.rs`. Restate `n == v.len()`, and for a written `v` its length | E055, M040, H008 |
| nested loops | the inner loop does not see the outer invariants. Outer facts about things it does not change return after it | M040, M110, M114, M118 |
| `for i in 1..n` when `n` may be 0 | "invariant not satisfied before loop": return early for the empty case, or start at 0 | M032, H017 |
| `v.len() - 1`, `n - 1 - i` | an underflow on an empty Vec: test first. `&&` checks from left to right, so the length test comes first | M048 |
| `datatype is opaque here` in the tree | the tree cannot split a `Seq` or multiset equality further. It does not ask for a `reveal` | M038 |

## 04 Structs, View and type invariants

*Problems: E087–E089, M049–M060, H022–H027.*

A struct gets a **view** (its abstract value, `self@`) and an **invariant** (what its fields always satisfy). Public contracts mention only the view and closed accessors. First forms: [Mutable references, structs, enums](#mutable-references-structs-enums).

| | `well_formed` as a plain `spec fn` | `#[verifier::type_invariant] spec fn inv(self) -> bool` |
|---|---|---|
| who states it | every method: `requires old(self).well_formed()`, `ensures final(self).well_formed()` | nobody: it holds for every value; all fields must be private |
| known in a method | from the `requires`; after a call on `self`, from its `ensures` | only after `proof { use_type_invariant(self); }`. For a `&mut self` write `&*self`, or: "this type is not a datatype" |
| checked | at the return | at every struct literal and right after every field assignment, so the order of assignments matters |
| `self.v.push(x)`, `self.v.set(i, x)` | allowed | rejected, "this function should be marked no_unwind": swap the Vec out, change the local, assign it back |
| `self.v[i] = x` | allowed | checked before `x` is stored, so fine only if `inv` does not constrain cell `i` |
| see | M050, M053, H022, H023 | M051, M052, H025, H026 |

```rust
mod shelf {
    use vstd::prelude::*;
    pub struct Shelf { jars: Vec<u64> }
    impl View for Shelf { type V = Seq<u64>; closed spec fn view(&self) -> Seq<u64> { self.jars@ } }
    impl Shelf {
        #[verifier::type_invariant] spec fn inv(self) -> bool { forall|k: int| 0 <= k < self.jars.len() ==> self.jars[k] != 0 }
        pub fn get(&self, i: usize) -> (r: u64)
            requires i < self@.len(),  ensures r == self@[i as int], r != 0,      // callers see only this
        { proof { use_type_invariant(self); } self.jars[i] }
        pub fn add(&mut self, x: u64)
            requires x != 0,  ensures final(self)@ == old(self)@.push(x),
        {
            proof { use_type_invariant(&*self); }                    // ask before the first change
            let mut v: Vec<u64> = Vec::new();  std::mem::swap(&mut self.jars, &mut v);
            v.push(x);  self.jars = v;                               // inv is checked at the assignment
        }
    }
}
```

| View or proof step | Write | IDs |
|---|---|---|
| a computed `Seq` | `Seq::new(n, \|i: int\| ..)`; nothing is known outside `0 .. n - 1` | M054, H022 |
| `==` between two `Seq<Seq<..>>` | entries first (`assert forall`), then one `=~=` per row, or `assert(s =~~= t);`, which compares all levels | M056, M057 |
| a `Map` from two Vecs | `Map::new(keys.to_set(), \|k\| ..)`. A key's membership needs its witness `s[j] == k`, also after an insert has shifted it | M055, H024 |
| an infinite set, `ISet::new(\|x: int\| P(x))` | name the inner predicate and assert it at the witness. For equality: `assert forall\|x: int\| A.contains(x) == B.contains(x) by { .. }` | M059, H027 |

| Trap or message | Cause and fix | IDs |
|---|---|---|
| which way is `inv` wrong | too weak fails in a method, too strong fails in a constructor: read the location. The stub `false` hides every method's errors, so write `inv` first | E089 |
| invariant not asked for, or a bad new value | "value may fail to meet its declared type invariant after assignment"; in a literal "constructed value may fail to meet its declared type invariant" | E089, M051, H025 |
| `self@` or a ghost field in exec code | "The Verus types 'nat' and 'int' can only be used in ghost code", or "cannot call function .. with mode spec". Compute from the exec fields; update a ghost field with `self.g = Ghost(..);` | M050 |

## 05 Traits, generics, closures, iterators

*Problems: E090–E092, M061–M074, H028–H034.*

Code that is generic over behaviour. A generic function knows only the contracts of its trait or closure, never a body. First forms: [Traits and closures](#traits-and-closures).

- **Law**: a `proof fn` member of a trait. Each impl must prove it; generic code calls it as a lemma, `T::law(x);`. A generic lemma needs `l::<T>(x)` when no argument has type `T`.
- **`f.requires((x,))`**: `f` may be called on `x`. **`f.ensures((x,), r)`**: `r` is a possible result. This is a relation, so two calls on the same `x` need not agree.
- **Tie**: a clause that links a closure to a ghost function: `forall|a: T, b: bool| #[trigger] f.ensures((a,), b) ==> b == p(a)`, with the parameter `Ghost(p): Ghost<spec_fn(T) -> bool>`.
- **`it.remaining()`**: the items an iterator will still return. It is **prophetic** (about the future), so no `decreases` may use it.

```rust
trait Flip: Sized {
    spec fn flip(self) -> Self;
    proof fn flip_twice(a: Self) ensures a.flip().flip() == a;       // a law
    fn flip_exec(&self) -> (r: Self) ensures r == self.flip();
}
struct Lamp { on: bool }
impl Flip for Lamp {                                                 // no contract is repeated here
    spec fn flip(self) -> Lamp { Lamp { on: !self.on } }
    proof fn flip_twice(a: Lamp) { }
    fn flip_exec(&self) -> (r: Lamp) { Lamp { on: !self.on } }
}
fn thrice<T: Flip>(x: T) -> (r: T) ensures r == x.flip()
{ let y = x.flip_exec().flip_exec(); proof { T::flip_twice(x); } y.flip_exec() }
fn twice<F: Fn(u32) -> u32>(f: F, x: u32) -> (r: u32)
    requires forall|y: u32| #[trigger] f.requires((y,)),
    ensures exists|y: u32| #[trigger] f.ensures((x,), y) && f.ensures((y,), r),
{ let y = f(x); f(y) }
fn quarter() { let r = twice(|a: u32| -> (b: u32) ensures b == a / 2 { a / 2 }, 100); assert(r == 25); }
```

| Need | Write | IDs |
|---|---|---|
| a value from `b: &Box<dyn Tr>` | call its exec method: only the trait's `ensures` is known | M066 |
| a law at every index | `assert forall\|j: int\| P(j) implies Q(j) by { T::law(v[j]); }` | M063, H028 |
| a closure in a loop | restate `f.requires` on the elements and the tie in the invariant | M067, M070 |
| a closure in a field, or returned | `(self.f)(x)`, since `self.f(x)` is E0599 · `-> (h: impl Fn(u64) -> u64)`, literal with `move`; callers know only the fn's `ensures` about `h` | M071 · M069 |
| exec `==`, `cmp` on a generic `T` | `requires T::obeys_eq_spec()`, `obeys_cmp_spec()`; then `a == b` returns `a.eq_spec(&b)` (not `b.eq_spec(&a)`) and `a.cmp(&b)` returns `a.cmp_spec(&b)`. Import `PartialEqSpec`, `OrdSpec` from `vstd::std_specs::cmp` | M065 · E091 |
| loop over pairs | `xs.iter().zip(ys.iter())` in place of `v.iter()` in the iterator loop of the core | M072 |
| drive `next()` by hand | import `vstd::std_specs::iter::IteratorSpec`; `invariant it.obeys_prophetic_iter_laws(), it.decrease() is Some`, `decreases it.decrease()->Some_0` | M073 |
| your own iterator | `impl IteratorSpecImpl for S` (public fields, `open spec fn`s) and `impl Iterator for S`, whose `next` can have no `requires` | M074 |

| Trap or message | Cause and fix | IDs |
|---|---|---|
| a `requires` on an impl's fn | "trait method implementation cannot declare requires clauses". Delete it; a failed contract is reported at the trait's line | M061, M063 |
| `f.requires` lost in a loop | "Call to non-static function fails to satisfy `callee.requires(args)`" | M067 |
| a closure literal without contract | no `ensures`: the caller learns nothing. No `requires`: its body must be safe for every input. A keyword left without a clause: "type annotations needed" | E090 |
| `==` on an `Ordering`, `<=` on a generic `T` | compiles, but the result is unknown: use `match a.cmp(&b)` | E091 |
| `decreases it.remaining().len()` | "prophetic value not allowed for 'decreases' clause" | M073 |
| `it.index@` in exec code · `final(it).remaining()` | "cannot perform operation with mode spec" · "The result of `final` must be dereferenced": `(*final(it)).remaining()` | E092 · M073 |

## 06 Heap data structures

*Problems: E093–E095, M075–M085, H035–H041, H162.*

Boxed lists and trees, binary heaps in a `Vec`, *arenas* (all nodes in one `Vec`, linked by index), pointer-linked lists, hash tables. Every structure has a *view* (the `Seq`, `Map` or multiset it stands for) and a predicate such as `well_formed` that each method requires and ensures. A `PPtr<T>` is only an address. The right to use its cell is a separate tracked *permission* `pp: PointsTo<T>`, read in specs as `pp.pptr()`, `pp.is_init()`, `pp.value()`.

| Need | Write | Note | IDs |
|---|---|---|---|
| walk a list by reference | `let mut cur = self; loop … { match cur { … => { …; cur = tail; } } }` | invariant "done + left == whole"; measure: the length of what is left | M075, H035 |
| change nodes in place | `match l { Some(k) => { k.n = v; f(&mut k.rest); }, None => {} }` | for `l: &mut Option<Box<Cell>>`: `decreases *l` | M076 |
| move a list out of a `&mut` field | `let h = self.head.take();` | the field becomes `None`. For `b: Box<Node>`: `let n = *b;`, then `n.val`, `n.next` | H035 |
| variants in spec code | `t is Node`, `t->key`, `(*t->left) is Node` | as a lemma argument a subtree is `*left`, or `**left` when matching on `&self` (else E0308) | M077, M078, H037 |
| cell operations | `PPtr::new(x)`, `p.borrow(Tracked(&pp))`, `p.write(Tracked(&mut pp), v)`, `p.take(…)`, `p.put(…, v)` | each needs `pp.pptr() == p`; `write` needs `T: Copy`. Free with `p.into_inner(Tracked(pp))` | E094, M081 |
| many permissions | `owns: Tracked<Map<nat, PointsTo<T>>>`; `tracked_insert(k, pp)`, `tracked_remove(k)`, `tracked_borrow_mut(k)` on `self.owns.borrow_mut()` | proof code; the last two need `k` in the map | M082, H040 |
| update a `HashMap` entry | `let r = m.entry(k).or_insert(0); *r = *r + 1;` | specs use `m@`; none may mention `m` while `r` is live (E0502) | E095, M083 |
| index into a hash table | `(k % (cap as u64)) as usize`; `(h + d) % cap` | `k as usize` first may cut bits off; the sum needs a bound on `cap` | M085, H041 |

```rust
use vstd::simple_pptr::{PPtr, PointsTo};
struct Shelf { jars: Ghost<Seq<PPtr<u32>>>, owns: Tracked<Map<nat, PointsTo<u32>>> }
impl Shelf {
    spec fn jar_ok(&self, i: nat) -> bool                                  // the facts about one position, by name
    { self.owns@.dom().contains(i) && self.owns@[i].pptr() == self.jars@[i as int] && self.owns@[i].is_init() }
    spec fn ok(&self) -> bool { forall|i: nat| i < self.jars@.len() ==> #[trigger] self.jar_ok(i) }
    fn fill(&mut self, p: PPtr<u32>, Ghost(k): Ghost<nat>, x: u32)
        requires old(self).ok(), k < old(self).jars@.len(), p == old(self).jars@[k as int],
        ensures final(self).ok(), final(self).jars@ == old(self).jars@,
    {   assert(self.jar_ok(k));                                            // fire the forall at k
        p.write(Tracked(self.owns.borrow_mut().tracked_borrow_mut(k)), x);
        assert forall|i: nat| i < self.jars@.len() implies #[trigger] self.jar_ok(i) by { assert(old(self).jar_ok(i)); }
    }                                                                      // re-proved for the new self
}
```

- After an insertion or a removal, position `i` was another old position: fire the old fact there, and guard positions that did not exist. [M082, H039, H040]
- A recursive view unfolds one level. For the tail state the shift, `assert(nums(k.rest) =~= nums(*old(l)).drop_first());`; for the head, `assert(nums(*old(l))[0] == k.n);`. [M076, M078]
- A cursor that follows links needs a ghost position: `let ghost mut pos: int = 0;` and `proof { pos = pos + 1; }` in the body. It also gives the measure. [M080]
- A loop that repairs a structure keeps "fine except at `k`": `forall|i: int| 0 <= i < n && i != k ==> P(i)`. Exchange entries in a helper whose `ensures` states the multiset. [M079, H038]
- "Some position holds `x`" after a write: name the new entry, and state for the old ones that they did not change. [M084, H041]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "precondition not satisfied" at `tracked_remove(k)`, `into_inner`, or an arena read | the fact sits in a `forall` that has not fired at `k`: `assert(self.jar_ok(k));` first | M082, H039 |
| "unsupported type for decreases &mut …" (internal error) | write `decreases *l`, not `decreases l` | M076 |
| "cannot borrow `*(Verus spec l)` as immutable because it is also borrowed as mutable" | inside the `Some` arm write `*old(l)` | M076 |
| "the trait bound `Node: std::marker::Copy` is not satisfied" (E0277) | `write` on a node: `take` it, change the local, `put` it back | M081, H040 |
| "ill-formed unwrap_parameter header" | `Tracked(mut pp)` as a parameter: take `Tracked(pp)`, then `let tracked mut pp = pp;` | M081, M089 |
| no error at all | a permission was dropped and its cell never freed: Verus does not check leaks | M082, H040 |

## 07 Ghost and tracked resources

*Problems: E096–E098, M086–M098, H042–H048.*

Proof-only values that have an owner, in single-threaded code. A `tracked` value is moved or lent, never copied, but dropping it is no error. A *token* is a tracked value that proves a fact; private fields inside a `mod` make it unforgeable (M086, M087). An *authority* knows a whole ghost map, set or variable; a *points-to* or *singleton* owns one entry of it. They belong together when their `id()`s are equal. A *resource algebra* says how two pieces combine (`op`) and which can exist (`valid`); a *PCM* is one that also has an empty piece, `unit()`. A `Resource<P>` is one piece, `value()`, at a location `loc()`.

| Field `f: Tracked<T>` behind `&mut self` | Write | IDs |
|---|---|---|
| change it, look at it, lend it to a cell call | `proof { self.f.borrow_mut().op(…); }`, `self.f.borrow()`, `c.put(Tracked(self.f.borrow_mut()), v)` | M087, M088, M092 |
| take the value out, put one back | `let tracked p = self.f.borrow_mut().tracked_take();` (an `Option`) or `.extract()` (a `Resource`); `self.f = Tracked(Some(p));`, `self.f = Tracked(r);` | M089, M097, H045, H047 |
| any `T`: exchange it with a blank | `proof { vstd::modes::tracked_swap(self.f.borrow_mut(), &mut blank); }` | H043 |
| use it in a lemma | `proof fn l(tracked &self, tracked t: &T)`, called as `proof { self.l(t); }` | H045, H048 |

| Library (`vstd::…`) | Make | Change | Learn | IDs |
|---|---|---|---|---|
| `cell::pcell::{PCell, PointsTo}` | `PCell::new(v)` | `c.write(Tracked(&mut p), v)` | `c.read(Tracked(&p))`, `*p.value()`; needs `p.id() == c.id()` | E097, M089 |
| `cell::pcell_maybe_uninit` | also `PCell::empty()` | `put` if empty, `take` if full | `p.is_init()`; `p.value()` without `*` | M088, M090 |
| `raw_ptr::PointsToRaw` | `PointsToRaw::empty(prov)` | `p.split(Set::range(lo, hi))`: (range, rest); `a.join(b)` | `p.is_range(base, len)`, `p.provenance()` | M091, H043 |
| `resource::map::{GhostMapAuth, GhostPointsTo, GhostSubmap}` | `GhostMapAuth::new(m)` | `a.insert(k, v)`, `t.update(a, v)`, `a.delete_points_to(t)`, `s.split_points_to(k)` | `t.agree(a)`: `k` is a key, with this value | E098, M093, H046 |
| `resource::set::{GhostSetAuth, GhostSingleton}` | `GhostSetAuth::new(s)` | `a.insert(v)`, `a.delete_singleton(t)` | `t.agree(a)`; `t.disjoint(u)`: different values | M095, H051 |
| `resource::ghost_var`, `resource::frac` | `GhostVarAuth::new(v)`, `FracGhost::new(v)` | `a.update(t, v)`; `g.split_to(1real / 4real)`, `g.combine(s)`, `g.update(v)` if whole | `a.agree(t)`; `g.bounded()` | M092, M096 |
| `resource::pcm::Resource` | `Resource::alloc(v)`: new location | `r.split(x, y)`, `a.join(b)`, `r.update(new)` | `r.validate()`, `a.validate_2(b)` (`a` is a `&mut`) | M097, M098 |

```rust
use vstd::resource::{algebra::ResourceAlgebra, pcm::{PCM, Resource}};
enum Baton { Nobody, Held(nat), Clash }                                    // at most one holder
impl ResourceAlgebra for Baton {
    closed spec fn valid(self) -> bool { !(self is Clash) }
    closed spec fn op(a: Self, b: Self) -> Self                            // unit cases first
    { match (a, b) { (Baton::Nobody, x) => x, (x, Baton::Nobody) => x, _ => Baton::Clash } }
    proof fn associative(a: Self, b: Self, c: Self) {}  proof fn commutative(a: Self, b: Self) {}  proof fn valid_op(a: Self, b: Self) {}
}
impl PCM for Baton { closed spec fn unit() -> Self { Baton::Nobody }  proof fn op_unit(self) {}  proof fn unit_valid() {} }
proof fn one_holder(tracked a: &mut Resource<Baton>, tracked b: &Resource<Baton>)
    requires old(a).loc() == b.loc(), old(a).value() is Held, b.value() is Held  ensures false { a.validate_2(b); }
```

- A `wf()` for cells and permissions says, for each key, that it is in range and that its permission is for this cell. Exec code cannot test a permission: mirror it in a `bool`. [M088, M090, H042]
- To prove a new key or index fresh, keep a bound on every old one in the invariant. [M095, H045]
- A token says nothing before `agree`; call it while you still hold the token, then delete it. [M095, H045]
- `r.update(new)` needs a *frame-preserving* change: whatever fits beside the old value fits beside `new`. To give a piece away, update to the combination, then `split`. [M098, M104, H047]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "cannot take mutable borrow of ghost-mode place"; "expression has mode spec, expected mode proof" | `self.f@.op(…)`: `@` is a spec copy. Use `.borrow_mut()`, `.borrow()` | M087, M092 |
| E0507 "cannot move out of `self.f` which is behind a mutable reference" | `let Tracked(x) = self.f;`. Adding `&`, as rustc suggests, is E0507 again: see the first table | M087, M089 |
| "cannot call function `…` with mode proof"; "The Verus types 'nat' and 'int' can only be used in ghost code" | a proof fn in a plain exec statement: `proof { … }` or `let tracked x = …;` | M090, M092 |
| "disallowed: constructor for an opaque datatype" | a token built outside its module: get one from the module's functions | M086, M087 |
| E0532 "expected tuple struct or tuple variant, found struct `Tracked`" | a `Tracked(…)` pattern in a match arm: `Some((a, t)) => { let Tracked(c) = t; … }` | M095, H043 |
| an error in vstd's `algebra.rs` or `pcm.rs`, "at the end of the function body" | your `op` or `valid` breaks that law: read the ✔/✘ tree | M098, H047 |
| only a map, count or `wf` clause of `ensures` fails | a tracked value was dropped instead of put back | M089, M090, M093 |

## 08 Concurrency

*Problems: E099–E102, M099–M108, M286–M288, H049–H056, H163.*

Threads, locks and atomics, and protocols as transition systems; sequentially consistent, *safety only* (no claim of progress). A lock or an atomic has an *invariant*, a rule for its content. You may assume it when you get access and must prove it when you give access back; in between accesses, others may change the content. A model has a `State`, `init(s)` and a relation `step(s, t, …)`, one atomic action per step; a *run* is a `Seq<State>` linked by steps. `inv` is *inductive* if `init` implies it and every step keeps it.

| Need | Write | Note | IDs |
|---|---|---|---|
| start a thread | `spawn(move \|\| -> (r: T) ensures P(r), { … })` | callers know `forall\|v: T\| #[trigger] h.predicate(v) ==> P(v)`; `h.join()` may be `Err`, which tells nothing | E099, M100 |
| give a thread an object, a permission | `let d = c.clone();` on an `Arc` before the `spawn`; `let tracked mut mine = perm;` inside | hand it back as `Tracked(mine)` | E099, M102 |
| a lock with a rule | `impl RwLockPredicate<V> for P { open spec fn inv(self, v: V) -> bool { … } }`, `RwLock::new(v, Ghost(p))` | the rule must hold for `v` | E101, M099 |
| critical section | `let (mut v, h) = l.acquire_write(); … h.release_write(v);` | read: `let h = l.acquire_read(); let v = *h.borrow(); h.release_read();` | E101, M099 |
| one atomic step with ghost code | `atomic_with_ghost!(&m.level => fetch_add(1); update prev -> next; returning ret; ghost g => { … })` | the block is proof code; if it moves `g` away, assign `g` again (E0382). Create with `AtomicU64::new(Ghost(k), v, Tracked(g))` | E100, M102, M103, H053 |
| one rule over several parts | `open_atomic_invariant!(x.inv.borrow() => st => { … });` | at most one atomic operation; ghost steps in `proof { }` | M101, H052 |
| get a tracked value out of the block | `let tracked s;` before, `s = e;` inside; or `tracked_swap(&mut g, &mut out)` with `let tracked mut out = None;` | then `Tracked(s)`, `out.tracked_unwrap()` | M103, H051, H053 |
| tie shared data to what one thread knows | the `GhostVarAuth` half in the invariant, the `GhostVar` half with the thread | `agree` and `update` in the block. "In one step" needs a history (M099) | E102, M102 |

```rust
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
struct_with_invariants!{
    pub struct Tank { pub level: AtomicU64<_, (), _>, pub cap: Ghost<int> }
    pub open spec fn ok(&self) -> bool {
        predicate { self.cap@ <= 1000 }                                    // plain facts about the fields
        invariant on level with (cap) is (v: u64, g: ()) { v <= cap@ }     // the rule at every moment
    }
}
fn drain(t: &Tank, x: u64) -> (r: u64) requires t.ok(), ensures r <= t.cap@,
{ atomic_with_ghost!(&t.level => fetch_min(x); update prev -> next; returning ret; ghost g => { assert(next <= prev); }) }
pub struct Lamp { pub on: bool, pub presses: nat }                         // a model
pub open spec fn step(s: Lamp, t: Lamp) -> bool { t == (Lamp { on: !s.on, presses: s.presses + 1 }) }
pub open spec fn run(tr: Seq<Lamp>) -> bool
{ tr.len() > 0 && tr[0] == (Lamp { on: false, presses: 0 }) && forall|k: int| 0 <= k < tr.len() - 1 ==> #[trigger] step(tr[k], tr[k + 1]) }
proof fn every_state(tr: Seq<Lamp>, k: int)                                // induction along a run
    requires run(tr), 0 <= k < tr.len(),  ensures tr[k].on == (tr[k].presses % 2 == 1),  decreases k,
{ if k > 0 { every_state(tr, k - 1); assert(step(tr[k - 1], tr[k - 1 + 1])); } }   // the trigger's exact form
```

- True in every run is not enough: a step from *any* state that `inv` allows must keep it. The ✘ line names the fact that breaks: rule the bad old state out with one more fact, or weaken a false one. To find the action, copy the step lemma and `match` on it, with `assert(inv(t));` in every arm. [M105, M288, H049, H055, H163]
- Put the lengths of the sequences into `inv`, and trigger facts about threads on `s.pc[i]` (pairs: `s.pc[i]` and `s.pc[j]`). [M105, H056]
- A count over all threads is a recursive spec fn: prove by induction what one `update` or one map entry does to it. [M106, M107, H050]
- A bad run proves an `exists`: write each state as `State { changed, ..s0 }`, one `assert` per action, then the run as `seq![…]` literals. [M108, M288]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "precondition not satisfied" at `RwLock::new` or `release_write`, pointing into `rwlock.rs` | the rule is not known. `assert(l.pred().inv(v));` just above shows the part | M099, H052 |
| "Cannot show invariant holds at end of block" | value and ghost state do not match: change both in the same block | M101, M103 |
| "open_atomic_invariant cannot contain more than one atomic operation" | a load and then a store lose updates: use one read-modify-write operation | M101 |
| "precondition not satisfied" on a macro with `fetch_add` | the add may overflow: the invariant must bound the value | M102, H050 |
| no error at all | a missing `release_write`; a second acquire while you hold the lock; the work done before the `spawn` | M099, M100, H052 |

## 09 Graphs and dynamic programming

*Problems: E103–E105, M109–M120, H057–H063.*

Graph algorithms with certificates, and tables proved equal to a recurrence (a recursive spec fn). A graph is `g: &Vec<Vec<usize>>`; specs use `g.deep_view()`, a `Seq<Seq<usize>>`. `wf(g)`: every entry is below `g.len()`. `edge(g, u, v)`: row `u` contains `v`. A *walk* `p` is a nonempty `Seq<int>` with `edge(g, p[i], p[i + 1])` for each `i`; `reachable(g, s, t)`: some walk leads from `s` to `t`. A *sentinel* is a value that means "none", such as `u64::MAX`.

| Need | Write | Note | IDs |
|---|---|---|---|
| use a `deep_view` fact at an exec read | `let v = g[u][k]; assert(g.deep_view()[u as int][k as int] == v);` | the *bridge*; also the witness for `edge` | E103, M110, M112 |
| the same for a whole table | an invariant with the trigger `#[trigger] g[x][k]` | needs no bridge | M109 |
| row lengths for the reads `t[x][k]` | `forall\|x: int\| 0 <= x < n ==> #[trigger] t[x]@.len() == m` | with the trigger `t[x].len()` it does not fire | M120, H059 |
| change a row or an entry; borrow a row | `g[u].push(v);`, `t[i].set(j, x);`, `let prev = &t[i];` | the other rows are known unchanged | M109, M118 |
| loop from the top down | `let mut c = n; while c > lo invariant … decreases c { c = c - 1; … }` | fills high cells first; in place, it reads low cells before they change | M114, H058 |
| add to a cell that may be the sentinel | `if d != u64::MAX { … d + w … }`, or `a.saturating_add(b)` | a bound on `d` keeps `d + w` off the sentinel | M116, M120 |
| add to a recursively defined value | `proof { bound_lemma(…); }` before the `+` | knowing the exact value is not a bound | H057, H058 |
| `contains` after a push | `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` at file level | for `no_duplicates`: `assert(!w@.contains(a));` before the push | M112, H063 |
| witness from a known `exists` | `let (p, ks) = choose\|p: Seq<int>, ks: Seq<int>\| P(p, ks);` | same body and trigger as the `exists` | H060, H062 |

```rust
use vstd::set_lib::{lemma_len_subset, set_int_range};
spec fn evens(s: Seq<u32>) -> nat decreases s.len(),
{ if s.len() == 0 { 0 } else { evens(s.drop_last()) + (if s.last() % 2 == 0 { 1nat } else { 0nat }) } }
fn count(v: &Vec<u32>) -> (c: usize) ensures c == evens(v@),
{   let mut c: usize = 0;
    for i in 0..v.len() invariant c == evens(v@.subrange(0, i as int)), c <= i,
    {   assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));      // unfold on the longer prefix
        if v[i] % 2 == 0 { c = c + 1; }
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);                                   // the full prefix is the Vec
    c }
proof fn grow(seen: Set<int>, x: int, n: int)                                        // measure n - seen.len()
    requires 0 <= x < n, !seen.contains(x), forall|y: int| #[trigger] seen.contains(y) ==> 0 <= y < n,
    ensures 0 <= n - seen.insert(x).len() < n - seen.len(),  { lemma_len_subset(seen.insert(x), set_int_range(0, n)); }
```

- A recurrence on an index, `f(s, k + 1)`, unfolds by itself. One that peels a sequence needs the `=~=` steps above; from the front: `s.subrange(k, len).drop_first() =~= s.subrange(k + 1, len)`. [M110, M116, H059, H063]
- Induct along a walk with a named index: `let i: int = p.len() - 2; assert(edge(g, p[i], p[i + 1]));`, then call the lemma on `p.drop_last()`. [E105, H060, H062]
- For `reachable` or any `exists`, assert the *trigger term* at the witness, `walk_from_to(g, p.push(v), s, v)`; its unfolded body does not count. For `return false` under `r <==> forall …`, assert it at the counterexample. [E104, H060, M111]
- An in-place pass has two invariants: the done part is new, the rest is `old(t)`. [M113, H058]
- A bound for every candidate: a lemma about one, then `assert forall|p| R(p) implies Q(p) by { lemma(p); }`. [H059, H062]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "precondition not satisfied" at `d[v]` after `let v = g[u][k];` | the bridge is missing. `assert(g[u as int][k as int] == v)` verifies but fires nothing | M110, M112, M114 |
| "could not prove termination" in a recursive exec fn | often the bridge is missing, not the measure | M115 |
| "loop invariant not satisfied … at this loop exit" in a `for` loop | the trigger mentions the loop variable: use `while` with `decreases` | M117 |
| E0308 "mismatched types" at `f(i - 1, j)`, `subrange(0, i)` or `p[0 + 1]` | `(i - 1) as nat` for a `nat`, `i as int` for a `usize`, a named `let i: int = …;` for literals | H057, M109, H062 |

## 10 Bits, bytes, encodings

*Problems: E106–E108, M121–M131, H064–H070.*

Bit fields, bitmaps, byte codecs (little-endian, LEB128, UTF-8, Base64, run lengths) and checksums (CRC-32, Adler-32), against specs written with `/`, `%` and `+`. The *ordinary* solver knows `+`, comparisons, and `/`, `%` by a literal. It knows nothing about `&`, `|`, `^`, `!`, `<<`, `>>`, not even on constants. The *bit-vector* solver (`by (bit_vector)`) knows all of them on machine words, but sees only the assert and the assert's own `requires`. A decoder is *sound* if `Some(v)` means that the input holds the encoding of `v`, and *complete* if it accepts every encoding.

| Need | Write | IDs |
|---|---|---|
| set, clear, toggle bit `k` (`k < 32`) | `x \| (1u32 << k)`, `x & !(1u32 << k)`, `x ^ (1u32 << k)` | M122, M153 |
| what that did | one assert about the new word `y`: bit `k`, `&&` `forall\|j: u32\| j < 32 && j != k ==> on(y, j) == on(x, j)`, with `y`'s definition and `k < 32` as `requires` | M122, H083 |
| test a bit with no proof | the spec's own text, `(x >> k) & 1 == 1`. The mask test `x & (1u32 << k) != 0` needs a bit-vector assert | M122, M153 |
| bit `i` of a `Vec<u64>` | word `i / 64`, shift amount `(i % 64) as u64`, known below 64 | M122, M163 |
| lowest 0 bit of `w` | `let x = !w;`, prove `x != 0` by `bit_vector`, then `x.trailing_zeros()`; carry its fact back to `w` with a second assert | E107, M153 |
| a mask or shift as arithmetic | `assert(y & 0xF == y % 16 && y >> 4 == y / 16) by (bit_vector);` | M127, H064 |
| "or is add" | `assert(a \| (d << k) == a + d * (1u32 << k)) by (bit_vector) requires a < 1u32 << k, d < 16, k <= 28;` | M128, H066 |
| join and split bytes | `((b1 as u16) << 8) \| (b0 as u16)`: widen first. `(y % 256) as u8`: a cast that may not fit has no known value | M125, M126 |
| a masked value as an index | `assert(idx < 16) by (bit_vector) requires idx == x & 0xF;` | H069 |
| stop at the first bad byte | `let v = f(c)?;`. The `ensures` of `f` must say exactly when it is `None` | M128 |

```rust
spec fn on(x: u32, i: u32) -> bool { (x >> i) & 1 == 1 }              // bit 0 is the least significant
fn low_bits(x: u32, w: u32) -> (r: u32)
    requires w < 32,  ensures forall|j: u32| j < 32 ==> on(r, j) == (j < w && on(x, j)),
{
    assert(1u32 << w >= 1) by (bit_vector) requires w < 32;           // without it the `- 1` may underflow
    let r = x & ((1u32 << w) - 1);
    assert(forall|j: u32| j < 32 ==> on(r, j) == (j < w && on(x, j))) by (bit_vector)
        requires r == x & sub(1u32 << w, 1), w < 32;                  // restate the `let` and the bound
    r
}
```

- Let the spec's recursion choose the invariant. It peels the last element: `acc == f(prefix)`. It peels the first step: "what is left", `f(c, (n - k) as nat) == f(x, n)`, or a lemma about one `push` at the end, called *before* the push. [M125, M131, H066]
- Code that copies the spec's `/`, `%` and `as u8` needs no bridge. With shifts and masks: one bit-vector assert per branch, with that branch's bounds in its `requires`. [E108, M126, M127]
- A recursive spec fn that is only a factor is not evaluated: `assert(pow256(0) == 1);` before a loop whose invariant has `pow256(i) * y`. [M125]
- Completeness at a `return None`: `assert forall|v| #[trigger] enc(v) == t@ implies false by { lemma(v); }`. At a `Some(w)`, show that no other `v` has the same encoding. [H067, H068]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "bitvector assertion not satisfied" | a `let`, a branch condition or a bound is missing in the assert's `requires`, or the fact is false. The `requires` of the function is not visible either: write `case ==> F`, or list it. A shift by the width or more counts as 0 there | E106, M121, M179, M181, M236 |
| "requires not satisfied" on a line of that `requires` | the line is not known where the assert stands: prove it first, or restate it in the loop invariant. An equation must be as the code computes it: `x.wrapping_add(y)`, not `add(x, y)` | M128, M148, M225 |
| "possible bit shift underflow/overflow" | an exec shift needs its amount below the width. `b << 8` on a `u8` never verifies | M121, M126 |
| "mismatched types … expected `u64`, found `int`"; "no method named `spec_shl` found for struct `vstd::prelude::int`" | spec `+`, `-` give an `int`: write `sub(1u64 << w, 1)`, `(j - off) as u64` | M121 |
| "unsupported for bit-vector: expression conversion …", "`old` is not supported in `bit_vector` assert", or a panic of the interpreter | a field, an enum, a view, a `Seq` read, `old(..)`, or a comparison of whole structs in the assert: name the word with `let` first, compare structs field by field (`mk(x).w == ..` is allowed for a spec fn `mk`), or use a `proof fn` on plain words | M148, M163, M179, M190, M205, M212, M241, H065 |
| "assert_by_compute exceeded maximum recursion depth", or no answer at all | a recursive spec fn at a variable argument in the assert (others are unfolded for you). Name the term with `let`, or use induction. If nothing is printed, stop the run | M189, H064, H069, H117 |
| "type annotations needed" | a `requires` keyword with no clause after it, or a literal such as `0xFF << s` with no type: write `0xFFu16` | M122, M144 |
| a true fact in another form: `x & b != 0` for `x & b == b`, `m & x` for `x & m`, `c & 1` for `(c >> 0) & 1` | the ordinary solver sees `&`, `\|`, `>>` as unknown functions: copy the text of the spec, or bridge with `by (bit_vector)` | M173, M212, M252, M259, M260, H098 |

## 11 Hardware arithmetic and ISA models

*Problems: E109–E111, M132–M144, H071–H077.*

Adders, multipliers, dividers, and the semantics of RISC-V instructions (RV32I, RV32M). A bit vector of any width is a `Seq<bool>`, least significant bit first; `val(s)` is its number. `wrap(x) = (x % 0x1_0000_0000) as u32` keeps the low 32 bits of an `int`. `signed(x)` is `x`, or `x - 2^32` when bit 31 is set. A *datapath* is a state struct with a function `cycle(s)`, one clock tick; `run(s, k)` is `k` ticks. An *ISA* (instruction set) is the same with one instruction per step. A *trap* is an instruction that fails and leaves the state unchanged.

| Need | Write | IDs |
|---|---|---|
| exec `+`, `-`, unary `-` mod 2^32 | `x.wrapping_add(y)`, `x.wrapping_sub(y)`, `0u32.wrapping_sub(x)`: known to be `wrap(x + y)`, `wrap(x - y)`, `wrap(-x)` | M140, M142 |
| a word as a signed number | `assert((x as i32) as int == signed(x)) by (bit_vector);`, one per word. The bit-vector solver unfolds `signed` and `wrap` | E111, M143 |
| a shift that may drop a bit | `assert(wrap(x + (y << 1u32)) == wrap(x + 2 * y)) by (bit_vector);`. With `as u32` in place of `wrap` it verifies, but does not help outside | M135, H076 |
| other facts `by (bit_vector)` | sign bit: `(x >> 31u32 == 1u32) == (x >= 0x8000_0000u32)`; masked shift amount: `b & 31u32 < 32u32`; complement: `x + !x == 0xFFFF_FFFFu32` | M139, M140, M143 |
| division of negative numbers | spec `/` is Euclidean: `-7int / 2 == -4`, `-7int / -2 == 4`. RISC-V DIV truncates; they agree when both operands are non-negative | M139, M142 |

```rust
struct Walk { m: u32, t: nat }
spec fn tick(s: Walk) -> Walk { Walk { m: s.m << 1u32, t: s.t + 1 } }                         // one clock cycle
spec fn run(s: Walk, k: nat) -> Walk decreases k { if k == 0 { s } else { tick(run(s, (k - 1) as nat)) } }
spec fn start() -> Walk { Walk { m: 1, t: 0 } }
proof fn after(k: nat)
    requires k <= 31,  ensures run(start(), k).t == k, run(start(), k).m == 1u32 << (k as u32),  decreases k,
{
    if k == 0 { assert(1u32 << 0u32 == 1) by (bit_vector); }                                 // the base is a bit fact
    else {
        after((k - 1) as nat);
        let (m, a, b) = (run(start(), (k - 1) as nat).m, (k - 1) as u32, k as u32);           // no field, no nat inside
        assert(m << 1u32 == 1u32 << b) by (bit_vector) requires m == 1u32 << a, b == a + 1, b < 32;
    }
}
```

- Proof of a datapath: a one-cycle lemma `inv(s) ==> inv(cycle(s))`, induction over `run`, then read the result off at the last cycle. `inv` needs a clause for every register that `cycle` reads, the cycle count included. [M136–M138, H072–H074]
- A theorem over `Seq<bool>` is an induction on the length. The call takes the *new* carry, and `assert((seq![x] + s).drop_first() =~= s);` unfolds `val`. [M132, M133, H071]
- An exec loop follows the spec machine: one invariant clause per register, `r == run(s0, k as nat).r`. Bounds for exec `+` and casts come from the run lemma in a `proof { }` block. [H072, H073]
- A big `match` over instructions: one helper per format, whose `requires` leaves one arm of the spec. Check every trap before the first write. [M144, H075]
- Trace a program with one assert per step count, from `run(s, 0) == s` on. Moving a step from the end of a run to its front, `run(cycle(s), n) == run(s, n + 1)`, needs its own induction. [H076, H077]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| `acc + p * z` stays unknown when `z == 0` only follows from other facts, such as `z < 2 && z % 2 == 0` for a `nat` | `assert(p * z == 0) by (nonlinear_arith) requires z == 0;`. For a factor in a base case: assert its value | H074, M137 |
| "NOTE: Verus failed to prove an assertion even though all of its sub-assertions succeeded" | a hidden product or an unmentioned witness: assert that fact by itself | M138, H072 |
| "IntRange error: expected finite-width integer for bit-vector, got Int(Nat)" | a cycle count in a bit fact: `let a = k as u32;` | M138, M147 |
| "precondition not satisfied" with the tree `x.div_req(y)` | exec `/` on an `i32`: divide unsigned magnitudes | M142 |

## 12 Kernel memory management

*Problems: E112–E114, M145–M156, H078–H084.*

Page tables on a subset of x86-64, and allocators for physical memory. Memory is a flat `Seq<u64>` of words. *Frame* `f` is the block of 512 words from `f * 512` on; `ent(mem, f, i)` is entry `i` of the table in frame `f`. A *page-table entry* packs a frame number and flag bits. `walk(mem, cr3, va)` follows up to four tables from the root `cr3` to the translation of `va`, or `None`. `wf(mem, cr3, lvl)`: the tables lie in memory, and the ghost map `lvl` gives each one its level. `view` is the abstract state, an `IMap` from page numbers to translations.

| Need | Write | IDs |
|---|---|---|
| an index by shift and mask | one bridge per level, on `u64`: `assert((a >> 8u64) & 0xfu64 == (a / 0x100u64) % 16u64) by (bit_vector);` | E112, M145 |
| a bound on a masked field | `assert(((e & 0xff_ff00u64) >> 8u64) < 0x1_0000u64) by (bit_vector);` before `f * 256` | M145 |
| the fields of a new entry | one assert, `requires e == pa \| 1u64 \| …` plus the range and alignment of `pa`; list every field that the invariant reads. For the word 0: `assert(0u64 & 1u64 == 0u64) by (bit_vector);` | E113, M146, M147, H079 |
| an `IMap` equation | `assert forall\|v: nat\| v < N implies #[trigger] walk(m2, r, v * 4096) == … by { lemma(…); }`; the `==` then follows | M147, H080 |
| a failure that changes nothing | `None => <why nothing was free> && *final(self) == *old(self)`: then an allocator that always fails does not verify | E114, M153 |
| a scan that returns from inside a loop | `invariant *self == *old(self), self.wf(), <every earlier item failed the test>` | M153, H083 |
| what `pop` did to a list | `let x = v.pop().unwrap(); assert(old(v)@ =~= v@.push(x));` | M155, H082 |

```rust
spec fn slot(mem: Seq<u64>, f: nat, i: nat) -> u64 { mem[(f * 16 + i) as int] }           // entry i of toy table f
fn clear(mem: &mut Vec<u64>, f: u64, a: u64)
    requires (f + 1) * 16 <= old(mem)@.len() <= 0x100_0000_0000,
    ensures final(mem)@.len() == old(mem)@.len(), slot(final(mem)@, f as nat, (a as nat / 256) % 16) == 0,
        forall|g: nat, j: nat| j < 16 && !(g == f && j == (a as nat / 256) % 16)
            ==> #[trigger] slot(final(mem)@, g, j) == slot(old(mem)@, g, j),
{
    let i = (a >> 8) & 0xf;
    assert((a >> 8u64) & 0xfu64 == (a / 0x100u64) % 16u64) by (bit_vector);                // 1. index bridge
    let k = f * 16 + i;
    assert(k < mem.len());                                                                 // 2. the cast is exact
    mem.set(k as usize, 0);
    assert forall|g: nat, j: nat| j < 16 && !(g == f && j == i)                            // 3. frame step
        implies #[trigger] slot(mem@, g, j) == slot(old(mem)@, g, j) by {}
}
```

- Quantified facts about the old memory fire only on old terms. After a write, state the frame step (what did not change) on the accessor `slot` or `ent`; after a read, name the word: `assert(e == slot(mem@, f as nat, i as nat));`. [M146, M150, H079]
- A fact about every page is a lemma about one address, called inside an `assert forall`. Put frame facts in the lemma's `requires`: a small context keeps it below the rlimit. [M147, H080, H081]
- A set invariant "`x` is in `objs` iff some slot holds it" is not re-proved by itself. For a new `x`, assert the witness slot; for an old one, `choose` its slot, then name that slot in the new state. [M155, H083]
- `wf()` about every frame needs the counting lemma at every frame, not only at the one you changed. [M156, H084]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "possible arithmetic underflow/overflow" on `f * 512 + i` | the index has no bridge, or the read that gave `f` was not exact | M145, H081 |
| "postcondition not satisfied" on `wf(final(mem)@, …)` | no frame step, or a flag that `wf` reads is missing in the bit fact | M146, H079 |
| "loop invariant not satisfied … at this loop exit" | what a `break` knows goes in the loop's `ensures`: prove it just before the `break` | H082 |

## 13 Storage engines

*Problems: E115–E118, M157–M166, H085–H092.*

Byte pages, B+-trees, log-structured runs, a buffer pool, and recovery after a crash. A *slotted page* is a byte array with a directory of (offset, length) pairs at the front and records at the back; `le16(p, off)` is the little-endian `u16` at `off`. A *run* is a `Vec` of (key, value) pairs with increasing keys. A *tombstone* is an entry that says "deleted"; the newest entry for a key decides. A crash keeps the *durable* state (the disk, the flushed log) and loses the rest. A *torn* write lands only in some sectors. *Redo* replays log records; a page stores the sequence number (LSN) of the last record applied to it.

| Need | Write | IDs |
|---|---|---|
| read and write a `u16` field | `p[s] as usize + 256 * (p[s + 1] as usize)`; `(x % 256) as u8` at `s`, `(x / 256) as u8` at `s + 1` | E115, M157, M158 |
| use a page invariant at slot `i` | mention its trigger in an `assert`, such as `slot_off(p@, i as int)`. The decoded bytes do not fire it | M157, H085 |
| a content rule for every pair | `assert forall\|k, r\| #[trigger] t.contains((k, r)) <==> R(k, r) by { … }`, one `if` per direction, each asserting the old `contains` term | M160 |
| "not found", for the caller | `ensures r is None ==> forall\|j: int\| 0 <= j < s.len() ==> s[j].0 != k` | M161, M162 |
| two maps, the right one wins; a filtered map | `a.union_prefer_right(b)`; `m.restrict(m.dom().filter(\|k: u64\| P(m[k])))` | H087, H088 |
| prefixes of a log | `s.push(x).take(n) =~= s.take(n)` for `n <= s.len()`; `s.take(a).take(b) =~= s.take(b)` for `b <= a`; `s =~= s.take(i) + s.skip(i)` | H090, H091 |
| a tree with children in a `Vec<Box<Node>>` | exec: `decreases self,` and an index known in range. Lemmas: `decreases n,` or `decreases nkids(n) - i,` | H086 |

```rust
struct Store { disk: Seq<u64>, cache: Seq<u64> }                       // disk is durable, cache is volatile
enum Step { Append { x: u64 }, Sync, Crash }
spec fn next(s: Store, t: Store, a: Step) -> bool { match a {
    Step::Append { x } => t == (Store { cache: s.cache.push(x), ..s }),
    Step::Sync => t == (Store { disk: s.cache, ..s }),
    Step::Crash => t == (Store { cache: s.disk, ..s }),                // a crash keeps only the durable part
} }
#[verifier::opaque]
spec fn inv(s: Store) -> bool { s.disk.len() <= s.cache.len() && s.cache.take(s.disk.len() as int) =~= s.disk }
proof fn step_inv(s: Store, t: Store, a: Step) requires inv(s), next(s, t, a), ensures inv(t),
{ reveal(inv); match a {                                               // each arm knows t exactly
    Step::Append { x } => { assert(t.cache.take(s.disk.len() as int) =~= s.cache.take(s.disk.len() as int)); },
    Step::Sync => {}, Step::Crash => {},
} }
```

- Crash proofs: "safe in every run" is not inductive. `inv` must also describe the durable part, because that is all a crash leaves. For the induction along a run see [Concurrency](#08-concurrency). [H090, H092]
- A view built by recursion over a `Seq` (the `Map` of a run, a replayed log) needs three facts: how it unfolds on a `push`, the same for a prefix, and an induction for anything about all entries. [M165, H087, H088, H090]
- Refinement: keep the abstract value in a `Ghost<Map<..>>` field, tie it to the real state in `wf`, and update it with `self.g = Ghost(self.g@.insert(k, v));`. A plain `self.g@ = …` works only inside `proof { }`. [M163, H089]
- After `v.set(k, x)` facts fire on the new entries. To carry an `exists` over from an old one: `assert(forall|j: int| 0 <= j < v.len() && j != k ==> #[trigger] old(v)[j] == v[j]);`. [H089]
- A long loop body or method: make the body a function from the invariant at `i` to the invariant at `i + 1`, or move `wf` of the new state into a lemma. [H085, H087]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| ✘ on `inv(…)` with "function is opaque" | `reveal(inv);` in the lemmas that prove `inv`; elsewhere call those lemmas | H092 |
| the ✘ is on a conjunct you did not touch | the tree names the conjunct that broke, not the one that is missing: find the old state that should be impossible | H089, H092 |

## 14 Packet processing and networking

*Problems: E119–E121, M167–M178, H093–H100.*

Checksums, parsers, sequence numbers, rule chains, switches and schedulers. A parser is specified by a pure spec fn on the bytes `b@`, usually with an `Option` result: `None` means malformed. Any length or offset read from the input may have any value. *One's-complement addition* of two 16-bit words adds the carry back in: `a + b`, minus `0xFFFF` when the sum is above `0xFFFF`. A *suffix* of `s` is `s` without its first `k` entries, `s.skip(k)`.

| Need | Write | Note | IDs |
|---|---|---|---|
| a big-endian field; the complement `!a` | `(hi as u16) * 256 + lo as u16`; `assert(!a == 0xFFFFu16 - a) by (bit_vector);` | widen first. The second is true for `a: u16`, false on a `u32` | E121, M167, M169 |
| a contract for both outcomes | `r is Some <==> P, r matches Some((x, y)) ==> Q(x, y)` | every `return None` must prove `!P`: a test that is too strict fails too | M169, M171 |
| order on a wrapping counter | `let d = s.wrapping_sub(base);`, then compare `d` | `d` is `(s - base) % 0x1_0000_0000`, the distance forward; `s < base` says nothing across the wrap | E120, M172, H096 |
| stop at the first match | invariant `forall\|j: int\| 0 <= j < i ==> !P(v[j])`; `assert(P(v[i as int]));` before the `return` | the exec test must be the spec's expression | M173, H098 |
| a cursor that may jump backward | `decreases bound, n - pos` | *lexicographic*: the part that a jump makes smaller comes first | H099 |
| copy a range; join pieces | `out.extend_from_slice(&p[a..e]);`; `xs.lemma_flatten_push(x);` | adds `p@.subrange(a, e)`; `flatten` peels off the front, so a push needs the lemma | H097 |

```rust
spec fn items(s: Seq<u8>) -> Option<nat> decreases s.len()              // records: a length byte n, then n bytes
{   if s.len() == 0 { Some(0) } else if 1 + s[0] > s.len() { None }
    else { match items(s.skip(1 + s[0])) { Some(t) => Some(t + 1), None => None } } }
fn count(b: &[u8]) -> (r: Option<usize>)
    ensures match r { Some(k) => items(b@) == Some(k as nat), None => items(b@) is None },
{   let n = b.len();  let mut i: usize = 0;  let mut c: usize = 0;
    assert(b@.skip(0) =~= b@);                                          // at the start the unread part is everything
    while i < n
        invariant n == b.len(), c <= i <= n,                            // whole answer == done so far + unread part
            items(b@) == match items(b@.skip(i as int)) { Some(t) => Some((c + t) as nat), None => None },
        decreases n - i,
    {   let l = b[i] as usize;
        if l > n - i - 1 { return None; }                               // subtract: i + 1 + l could overflow
        assert(b@.skip(i as int).skip(1 + l) =~= b@.skip(i + 1 + l));   // a suffix of a suffix
        i = i + 1 + l;  c = c + 1; }
    Some(c) }
```

- **Fold after `s.update(i, x)`**, for a fold that peels off the last entry: induct on `s.drop_last()`, as `total_update` in [Trading systems](#20-trading-systems) does. The value of a fold does not bound it: a range is a separate invariant. [M167, M168, M176, H110, H117]
- **Round trip** (decode after encode): induct on the list. Two steps make the decoder unfold: `assert((seq![c] + t).drop_first() =~= t);` and `assert((a + b).skip(a.len() as int) =~= b);`. [H094, H097]
- **Trace of events:** prove a stronger fact for every trace, not the claim itself. A `forall` moves from `t.drop_last()` to `t` by `assert(forall|j: int| 0 <= j < t.len() - 1 ==> #[trigger] t[j] == t.drop_last()[j]);`. [M178]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "postcondition not satisfied", tree `… is None ✘` or `… is Some ✘` | the first: your code rejects an input that the spec accepts. The second: a missing or weak test | M169 |

## 15 Security, sandboxing, crypto arithmetic

*Problems: E122–E124, M179–M190, H101–H106.*

Constant-time code, field arithmetic on limbs, strict decoders, path resolution, rights and small verified checkers. *Constant time*: neither the branches nor the addresses depend on a secret. The secret type has a private field and a *closed* view, so exec code can only pass it to the functions of its module. A *mask* is a word that is all zeros or all ones. A set of rights is a word with one bit per right; `x & !y == 0` says "`x` is a subset of `y`".

| Need | Write | Note | IDs |
|---|---|---|---|
| a bit fact about secrets, fields or entries | a `proof fn` on plain words, called as `proof { l(x@, a[0]); }` | call it before the write that changes `a[0]` | M179, M183, M190 |
| cut a word at bit 12 | `x & 0xFFF < 0x1000` and `x == (x & 0xFFF) + (x >> 12) * 0x1000`, each `by (bit_vector)` | one lemma call for every word you mask or shift | E124, M182, H102 |
| multiply out a sum | `assert(x * (a + b * k) == x * a + (x * b) * k) by (nonlinear_arith);` | one row at a time; a whole product of limbs did not finish | H101 |
| a byte string is a literal | after the exec tests: `assert(c@ =~= seq![b'/', b'x']);` | the length and the bytes alone do not make `c@` equal to the literal | M186, M187, H103 |
| push onto a `Vec<Vec<u8>>` | `assert(x.deep_view() =~= w); v.push(x); assert(v.deep_view() =~= before.push(w));` | after `let ghost before = v.deep_view();`. `x@ =~= w` is not enough. Reads: see [Graphs and dynamic programming](#09-graphs-and-dynamic-programming) | M186, M187, H111 |
| "no value fits", for `None` | `assert forall\|n: nat\| n < N implies !F(n) by { … }` | in the block name one entry, `assert(s[a] == enc(n)[0]);`: two sequences differ only at an index you mention | M185, H105 |
| a decision equal to a spec `match` | the same `match` in exec code, arm by arm | `return false` needs a named failing item | H104, H106 |

```rust
mod ct {                                                                // the trusted module of a problem
    use vstd::prelude::*;
    pub struct Secret { v: u64 }
    impl View for Secret { type V = u64; closed spec fn view(&self) -> u64 { self.v } }
    pub fn and_not(x: &Secret, m: &Secret) -> (r: Secret) ensures r@ == x@ & !m@, { Secret { v: x.v & !m.v } }
}
use ct::*;
proof fn blank_word(x: u64, m: u64)                                     // plain words; each case is inside the formula
    ensures m == 0 ==> x & !m == x, m == 0xFFFF_FFFF_FFFF_FFFF ==> x & !m == 0,
{   assert(m == 0 ==> x & !m == x) by (bit_vector);
    assert(m == 0xFFFF_FFFF_FFFF_FFFF ==> x & !m == 0) by (bit_vector); }
fn blank(x: &Secret, m: &Secret) -> (r: Secret)                         // erase x when m is all ones
    ensures m@ == 0 ==> r@ == x@, m@ == 0xFFFF_FFFF_FFFF_FFFF ==> r@ == 0,
{ proof { blank_word(x@, m@); } and_not(x, m) }                         // the lemma, at the views
```

- An invariant may speak about `s@` although the code cannot test it. [M181]
- **Interpreter:** follow the spec: `match step(…) { Next(…) => lemma(…, (fuel - 1) as nat), _ => {} }`. The `requires` must say that the fuel is enough, and hold again at the call. [H104]
- **Two runs of one program:** a lemma about one run, called once per run; the hypothesis for the second half of a program is taken at the state the first half leaves. [H106]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "cannot call function `vstd::view::View::view` with mode spec"; E0616 "field `v` … is private" | the code reads a secret. There is no way around it: compute with masks | M179, M180 |

## 16 ML/LLM systems

*Problems: E125–E127, M191–M203, H107–H112.*

Bookkeeping of an inference server: block tables, caches, schedulers, samplers, tokenizers, quantization. A *block* is a fixed group of 16 token slots, so `len` tokens need `(len + 15) / 16` blocks. A *flat* table stores cell `(a, r)` at `a * w + r`. *Logits* are one score per token id. An *abstract* model is a spec function with no body: the proof must work for every model.

| Need | Write | Note | IDs |
|---|---|---|---|
| best entry so far, maybe none | invariants `o matches Some(b) ==> P(b)` and `o is None ==> Q` | or an index with `b == n` for "none"; then prove that "none" cannot happen at the end | M174, M198, M200 |
| a value or a marker, per entry | `forall\|k: int\| 0 <= k < i ==> if P(k) { w[k] == f(k) } else { w[k] == u32::MAX }` | one push per branch keeps it | M202 |
| a total under a limit | `invariant t <= cap`, with `t: u64`, `cap: u32` | the same fact stops the overflow of the next `+` | M195 |
| compare `x / y >= a / b` | `b * x >= a * y` | no floats; bound each exec product first | M199 |
| an unknown model | parameter `next: Ghost<spec_fn(Seq<u32>) -> u32>`, used as `(next@)(s)`; or a trait | same answer on two sequences only when they are known equal: `=~=` | M201, H112 |
| unique entries through a reshuffle | `s.lemma_multiset_has_no_duplicates(); t.lemma_multiset_has_no_duplicates_conv();` | with equal multisets, `t.no_duplicates()` follows | H110 |
| relate state before and after | `let ghost pre = *self;` … `proof { Self::keeps(pre, *self); }` | a *two-state lemma*: `requires` says what changed, `ensures` gives the new invariant | H107, H124 |
| a set is not empty; a rebuilt map | `assert(s.contains(x));`; `Map::new(d, f)[k]` | the entry is known only for `k` in `d` | H108 |

```rust
proof fn cells(a: int, r: int, b: int, q: int, n: int, w: int)          // the cell of row a, column r
    requires 0 <= a < n <= 256, 0 <= r < w <= 4096, 0 <= b < n, 0 <= q < w,
    ensures a * w + r < n * w <= 0x10_0000, a != b ==> a * w + r != b * w + q, (a * w + r) / w == a,
{   assert(a * w + r < n * w <= 0x10_0000) by (nonlinear_arith) requires 0 <= a < n <= 256, 0 <= r < w <= 4096;
    if a != b { assert(a * w + r != b * w + q) by (nonlinear_arith) requires a != b, 0 <= r < w, 0 <= q < w; }
    assert((a * w + r) / w == a) by (nonlinear_arith) requires 0 <= r < w; }
```

- With a literal width none of this is needed: `/` and `%` by 16 are linear. `len + 15` can overflow in exec code: widen, or split on `len % 16 == 0`. [E125, M191, M195]
- **Bridge between two states:** the old `forall` fires on terms of `pre`, the goal has terms of `post`: `assert forall|k: int| 0 <= k < post.v.len() && k != i implies post.v[k] == pre.v[k] by {}`. [H107, H124]
- **Your own invariant:** when a step fails, ask which old state would break it. If no run reaches that state, add the fact that rules it out; every method must then keep it. [H107, H108]
- A fold over `map_values` or `flatten` from the front: `assert((seq![x] + t).map_values(f).drop_first() =~= t.map_values(f));`. [M196, H111]
- What a `HashMap` returns is only a hint: test the bound, then the content, before you use it. [H109]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| a `forall` over `A(i) && B(i)` is lost by one step | the trigger is a term of one half only: write two `forall`s, or remove your `#[trigger]` | H110, M226 |
| "invariant not satisfied at end of loop body" on `self.ok()`, no tree | one `assert` per conjunct at the end of the body shows which one | H110 |
| "expected identifier or integer" | `o->0.0` does not parse: write `(o->0).0` | M200 |
| a second fault appears only after you fix the first | a failed check is assumed afterwards and can hide later errors | M192, H112 |

## 17 Memory hierarchy

*Problems: E128–E131, M204–M216, H113–H119.*

Address splitting, caches, coherence, error correction and DRAM timing. An address is cut into *tag*, *index* (the set) and *offset* (the byte in the line). A cache *refines* memory when every operation changes `view()`, the memory the CPU sees, as a plain memory would. *Write-back*: a changed line is *dirty* until it is copied to memory. *MSI*: a copy is Modified, Shared or Invalid. A *syndrome* is the number formed by the parity checks that fail.

| Need | Write | Note | IDs |
|---|---|---|---|
| split at a variable width | `lemma_breakdown(x, y, z);` with the `pow2` lemmas | all in [Machine arithmetic and overflow](#02-machine-arithmetic-and-overflow). `vstd::bits` takes shifts as `u64`: `(j + k) as u64` | M204, H113 |
| an index from an address | `((a / 8) % 16) as usize` | reduce, then cast: `a as usize` alone may lose bits | M207, M208 |
| a struct in a bit fact | `let (r, g) = (c.r, c.g);`, and build the struct inside the formula | compare field by field; no `==` on structs, no enums | M205, M212 |
| flip bit `i`; test a spec by example | `c ^ (1u8 << i)`; `assert(f(1) == 0x0F) by (bit_vector);` | `i < 8` goes into the `requires` of the assert | M212 |
| use `forall\|k\| .. r[(h + k) % 4] ..` | write the index in that shape, `(h + (n - 1)) % 4` | matching is by shape: `(h + n - 1) % 4` does not fire. A named `spec fn at(h, k)` is easier | M214, M215 |
| `ok == legal(s.push(x))` when `ok` is false | assert the broken instance on entries of `s.push(x)` | the solver does not search for it | M214 |
| know a value picked by `choose` | `assert(P(w));`, with uniqueness when it must be `w` | after `s.remove(p)` old entry `j` is at `j` or `j - 1` | M209, H115 |

```rust
spec fn latest(log: Seq<(bool, u64)>) -> Option<u64> decreases log.len()      // time of the latest `true` event
{ if log.len() == 0 { None } else if log.last().0 { Some(log.last().1) } else { latest(log.drop_last()) } }
struct Bell { last: Option<u64>, log: Ghost<Seq<(bool, u64)>> }
impl Bell {
    spec fn ok(&self) -> bool { self.last == latest(self.log@) }              // exec code reads `last`, never the log
    fn event(&mut self, rang: bool, now: u64)
        requires old(self).ok(),  ensures final(self).ok(), final(self).log@ == old(self).log@.push((rang, now)),
    {   assert(self.log@.push((rang, now)).drop_last() =~= self.log@);        // before the log changes
        if rang { self.last = Some(now); }
        self.log = Ghost(self.log@.push((rang, now))); }
}
```

- **Refinement:** state each operation as `final(self).view() == spec(old(self).view())`. A loop that must not change the view keeps that as an invariant. Inside a struct a `Seq` field needs its own `=~=` first. [M207, M216, H116]
- **A run from the empty state** is not inductive: prove the lemma for any two related start states, then use it at the empty one. [H114]
- A `forall` on the left of `==>` is refuted by naming one entry that breaks it. [M211, M224]
- A `push` at the back and a fold that peels off the front meet only in a lemma proved by induction. `assert(s.push(x).drop_first() =~= s.drop_first().push(x));` lines up its two sides. [M210]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| the step lemma fails and the tree is long | copy it, with one kind of step in the `requires`; run `./check -v` | H119 |

## 18 RDMA and interconnects

*Problems: E132–E134, M217–M228, H120–H126, H164.*

A network card that reads and writes remote memory, its queues and counters, and the fabric under it. A *PSN* (packet sequence number) and a queue index are short registers that wrap. The proof keeps the true count in a ghost field, its *mirror*, with `x == g % M` in the invariant. A *behavior* is a sequence of states linked by steps, as in [Concurrency](#08-concurrency).

| Need | Write | Note | IDs |
|---|---|---|---|
| equal registers mean equal counts | both counts in one window shorter than `M` | then nothing to write for a literal `M`; without the window it is false | M222, H121, H125 |
| pack or unpack a register | `assert(F) by (bit_vector) requires r == (a << 8) \| b, ..;` | on locals. The range test on addresses is in [Machine arithmetic and overflow](#02-machine-arithmetic-and-overflow) | M218 |
| a table of allowed moves | `match (a, b) { … }` with the spec's arms in the spec's order | decide first, then assign: a refused call changes nothing | M220, M224 |
| every message in a queue satisfies `P` | `forall\|i: int\| 0 <= i < q.len() ==> P(#[trigger] q[i])` | survives `push` of a good message, `remove(i)` and `drop_first()` without help; order needs a fact on pairs `i < j` | H121, H123 |
| a delivered prefix | `assert(s.take(n + 1) =~= s.take(n).push(s[n]));`, `assert(s.push(x).take(n) =~= s.take(n));` | needed inside `inv`, with `n <= s.len()` | H121 |
| `%` by a variable `m` | the lemmas of [Machine arithmetic and overflow](#02-machine-arithmetic-and-overflow) · an index wrapped with one `if` instead of `%` | the second needs no lemma | H126 · H164 |
| several fields in one word | one `by (bit_vector)` assert per field | a plain `x.wrapping_add(y)` carries from one field into the next. `forall\|k: u64\| k < 4 ==> P(k)` follows from four asserts | M225 |

```rust
struct Dial { d: u32, g: Ghost<nat> }                                          // d shows the true count g mod 0x1000
impl Dial {
    spec fn ok(&self) -> bool { self.d == self.g@ % 0x1000 }
    fn tick(&mut self) requires old(self).ok(),  ensures final(self).ok(), final(self).g@ == old(self).g@ + 1,
    {   let t = self.d.wrapping_add(1);  let m = t & 0xFFF;
        assert(m == t % 0x1000) by (bit_vector) requires m == t & 0xFFF;       // locals only, never self.d
        self.d = m;  self.g = Ghost(self.g@ + 1); }
    fn ahead(&self, lo: &Dial) -> (r: u32)
        requires self.ok(), lo.ok(), lo.g@ <= self.g@ < lo.g@ + 0x1000,        // less than one lap apart
        ensures r == self.g@ - lo.g@,
    {   let t = self.d.wrapping_sub(lo.d);  let m = t & 0xFFF;
        assert(m == t % 0x1000) by (bit_vector) requires m == t & 0xFFF;
        m }
}
```

- **"This can go wrong":** a proof of `exists` over behaviors is one bad run. Write the states and the steps as `seq![…]` literals, then assert the whole body at once. Find a wrong step with one `assert(next_step(bh[2], bh[3], steps[2]));` at a time. [M227]
- **Not inductive?** Prove a helper with more facts, for every prefix `k`, by induction on `k`. A witness that exists only sometimes: `assert(c ==> s.contains(w));`. [M221, M226]
- **Pieces laid end to end:** a fact about neighbours is kept only with a link from the last piece to the cursor. A fact that starts only after the first pass is guarded, `invariant i > 0 ==> J`. A mark that depends on the final count cannot be a loop invariant. [M223, M228, H120]
- **Rounds of a collective step:** one clause for the entries done, one for those untouched; induct with `(k - 1) as nat`. [H164]
- **No deadlock:** give every resource a rank that each dependency increases; a cycle would need a rank below itself. [M228, H126]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| "unexpected ghost block attribute None" | `Ghost(seq![..])` inside an exec expression: `let ghost t = seq![..];`, then `Ghost(t)` | H124 |
| "type invariant function … is not visible to this program point" | export the fact from the module: `pub proof fn l(tracked x: &T)`, with `use_type_invariant(x);` in its body | M219 |
| E0308 "expected `nat`, found `int`" at `Ghost(self.g@ + k)` | a `nat` plus a machine integer `k` is an `int`: `Ghost((self.g@ + k) as nat)`. `self.g@ + 1` stays a `nat` | M224 |

## 19 GPU kernels

*Problems: E135–E138, M229–M239, H127–H133.*

Kernels modeled as ordinary loops and spec functions: who computes which element, whether each element is written exactly once, and what warp-wide exchanges compute. There are no real threads. A *launch* runs `g` blocks of `bd` threads; thread `t` of block `b` has global index `gid(b, t, bd) = b * bd + t`, and `cdiv(n, bd)` (`n / bd` rounded up) blocks cover `n` elements. A *warp* is 32 threads, its *lanes*, in lockstep: all read before any writes. A *mask* is a test that switches a load or store off. A literal divisor needs no lemma: layouts such as `(x / 4, x % 4)` read back by themselves. A *variable* `d` or `w` does: the table in [Machine arithmetic and overflow](#02-machine-arithmetic-and-overflow).

```rust
spec fn done(k: int, i: int) -> bool { k % 2 == 0 && k / 2 < i }        // which entries passes 0 .. i - 1 wrote
fn evens(v: &mut Vec<u32>, h: usize) -> (hits: Ghost<Seq<nat>>)         // hits[k]: how often entry k was written
    requires h <= 1000, old(v).len() == 2 * h,
    ensures hits@.len() == 2 * h, forall|k: int| 0 <= k < 2 * h ==> #[trigger] hits@[k] == if k % 2 == 0 { 1nat } else { 0nat },
{
    let ghost mut hits: Seq<nat> = Seq::new((2 * h) as nat, |k: int| 0nat);
    for i in 0..h
        invariant h <= 1000, v.len() == 2 * h, hits.len() == 2 * h,
            forall|k: int| 0 <= k < 2 * h ==> #[trigger] hits[k] == if done(k, i as int) { 1nat } else { 0nat },
    { v.set(2 * i, 7); proof { hits = hits.update(2 * i, hits[2 * i] + 1); } }
    Ghost(hits)
}
```

- **Exactly once**: a ghost write counter (in M230 a private field of the buffer) and one formula with a spec fn for the written set. A split "below `i`, from `i` on" works only if that set is a prefix. [M230, M238, H127]
- **A flat index `r * w + c` is in bounds**: `assert(r * w + c < h * w) by (nonlinear_arith) requires 0 <= r < h, 0 <= c < w;`, inside the mask test. [M232, H129]
- **Every element has an owner**: an `exists`, so assert `gid(..)` at the owner. *Only one owner*: read the index back with the converse division lemma. [M229, H128]
- **`forall` over lanes**: `assert forall|l: int| 0 <= l < N implies .. by { lemma(l); }`. `Seq::new(n, f)` gives its length and entries for free. [H130, H131]
- **Rounds**: a claim about a recursion from a fixed start needs a lemma for *any* lane vector, with `requires` that say what holds at this round. Offset doubles: `decreases 2 * K - d`. Offset halves: `if o > 1 { lemma(.., o / 2); }`. [M239, H130, H131]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| `^` on an `int` | E0599. An `int` goes into a `by (bit_vector)` assert as `let u = x as u32;`, with its range known | M236, M237, H131 |
| the trigger is a predicate of the loop position | the invariant does not fire at the next position. Trigger on the entry, `#[trigger] hits[k]` | M238, H127 |
| `if c { 1 } else { 0 }` in a spec | E0283 "type annotations needed": `1nat`, `1int` | M238, H136 |

## 20 Trading systems

*Problems: E139–E141, M240–M249, H134–H139.*

Exec code for feeds, risk checks, fees and books, in integers only. Prices are in *ticks* (the smallest price step), sizes in shares, fees in *basis points* (1/10_000). Contracts pin the exact result, so "always reject" fails and each boundary (`<` or `<=`) counts.

| Need | Write | IDs |
|---|---|---|
| a `bool` that is exactly a condition | `ensures ok <==> P`; return `P` itself, computed in a wider type: `(x as i128) + (a as i128) <= lim as i128` | E139, M245 |
| rounding that never loses anything | carry the remainder: from `q * 1000 + c == x` and `0 <= c < 1000`, `q == x / 1000` is known | M247 |
| a number from bytes · its `be`-style recursive spec | `(b0 as u32) * 256 + b1 as u32`: widen first · `reveal_with_fuel(be, n + 1);` for `n` bytes, at the top level of the body | M240, H134 |
| a ghost set or map field | `self.f = Ghost(self.f@.insert(x as int));`, ranges with `.union(vstd::set_lib::set_int_range(lo, hi))` | M242, H135 |

```rust
spec fn total(s: Seq<u32>) -> nat decreases s.len()                             // nat: >= 0 is known for free
{ if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() as nat } }
proof fn total_update(s: Seq<u32>, i: int, x: u32)                              // what one write does to the sum
    requires 0 <= i < s.len(),  ensures total(s.update(i, x)) == total(s) - s[i] + x,  decreases s.len(),
{   if i == s.len() - 1 { assert(s.update(i, x).drop_last() =~= s.drop_last()); }
    else { assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x)); total_update(s.drop_last(), i, x); } }
struct Till { coins: Vec<u32>, sum: u64 }                                       // sum is a cached total
impl Till {
    spec fn wf(&self) -> bool { self.sum == total(self.coins@) }
    fn put(&mut self, i: usize, x: u32)
        requires old(self).wf(), i < old(self).coins.len(), old(self).sum <= 0xFFFF_FFFF_FFFF,
        ensures final(self).wf(), final(self).coins@ == old(self).coins@.update(i as int, x),
    {   proof { total_update(self.coins@, i as int, x); }                       // before the write: coins@ is still the old one
        let y = self.coins[i];  self.coins.set(i, x);  self.sum = self.sum + x as u64 - y as u64; }
}
```

- After `v.push(x)` a last-entry sum needs `assert(v@.push(x).drop_last() =~= v@);` before the push, or a small lemma `total(s.push(x)) == total(s) + x`. [M248, H138]
- A loop that finishes a recursive job: `let ghost s0 = v@;` and `invariant f(v@, left) == f(s0, k)`, "the rest applied to what is left gives the same end". [H139]
- A history or parser state for the proof: `let ghost mut acc: Seq<T> = seq![];`, `proof { acc = acc.push(x); }`. [H134]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| an unassigned `&mut` or ghost field | it keeps its old value: "postcondition not satisfied" at that return | M242, M245 |
| every tree line is `✔`, with a note that the proof is "flaky" | it is a failure: a `Seq`, `Set` or `Map` equality is missing. `assert(a =~= b);` before the return | H135, H136 |
| one `forall` that relates `v@[k]` to `acc[k]` | Verus may trigger on `acc[k]` alone, and the facts about `v@[k]` are lost: split it, or `#![trigger v@[k]]` | H134 |

## 21 Kernel services

*Problems: E142–E144, M250–M261, H140–H146.*

System calls, descriptor tables, interrupts, virtio rings, DMA and loaders. Every value from a user, guest or device is arbitrary: no `requires` speaks about it, so the code must test it. A *copy from user* may *fault* at any byte. Errors come in a frozen order, written as a spec fn that returns the first one.

| Untrusted input | Test, or step | IDs |
|---|---|---|
| a range `[a, a + n)` below `LIMIT` | `if n > LIMIT \|\| a > LIMIT - n { return ..; }`. With units of `K`: `n > LIMIT / K \|\| a > LIMIT - n * K` | E142, M250, M261 |
| a running total of lengths | `if x > CAP - t { return ..; } t = t + x;` with `invariant t <= CAP` | H140 |
| an index | `i >= N \|\| !v[i as usize]`: the right side is checked knowing the left is false. For an `i32`, test the sign before `as usize` | E143, H143 |
| pages of a range, `n > 0` | first `a / PAGE`, last `(a + n - 1) / PAGE`. Loop per page; the invariant is still a `forall` over bytes | M259 |
| a free-running `u16` index | `b.wrapping_sub(a)` is `(b - a) % 65536`; step with `wrapping_add(1)`. Tie it to a `Ghost(l): Ghost<nat>`: `cur == (l + i) % 65536`; `(x % 65536) % 8 == x % 8` is known | M257, H143 |

```rust
#[derive(Clone, Copy)] enum Fault { NoBox, Taken }
spec fn rent_err(t: Seq<Option<u32>>, i: int) -> Option<Fault>                  // the first error, in the frozen order
{ if i >= t.len() { Some(Fault::NoBox) } else if t[i] is Some { Some(Fault::Taken) } else { None } }
fn rent(t: &mut Vec<Option<u32>>, i: usize, who: u32) -> (r: Result<(), Fault>)
    ensures match r {
        Ok(()) => rent_err(old(t)@, i as int) is None && final(t)@ == old(t)@.update(i as int, Some(who)),
        Err(e) => rent_err(old(t)@, i as int) == Some(e) && final(t)@ == old(t)@,   // an error changes nothing
    },
{
    if i >= t.len() { return Err(Fault::NoBox); }                               // same tests, same order
    match t[i] { Some(_) => { return Err(Fault::Taken); }, None => {} }         // `is` is spec only: use match
    t.set(i, Some(who));  Ok(())
}
```

| Need | Write | IDs |
|---|---|---|
| a late error that an earlier one may overrule | a flag: `invariant bad <==> exists\|j: int\| 0 <= j < i && P(j)`; when you set it, `assert(P(i));` | H140, H142 |
| a round-up by a mask, as arithmetic (`n: u32`, multiples of 16) | `let up = n + 15; let r = up & !15u32;`, then `assert(r == up / 16 * 16) by (bit_vector) requires r == up & !15u32;` | M252 |
| every bit of a changed word at once | `assert(forall\|j: u32\| j < 32 ==> (bit(r, j) <==> j != k && bit(w, j))) by (bit_vector) requires r == w & !(1u32 << k), k < 32;` | E144, M256 |
| facts about one field of a bit-packed word after `+` | one `by (bit_vector)` assert: `requires` says what the word is and bounds the field, so nothing carries out of it | M254 |
| one entry of a table of tables | `t[p].set(i, x);`: the other rows are known unchanged. Reading `t[p][i]` is two bounds goals | M256, H141, H145 |
| carry an `exists` over a step | `let w = choose\|w\| P(w);` in the old state, then assert its term in the new one | H145, H146 |

| Trap or message | Cause and fix | IDs |
|---|---|---|
| the loop may `set` the table, even just before a `return` | the table is loop-modified: restate its length and `t@ == old(t)@` | M253, H141 |
| a trigger `m.contains_key((d, r))` and a key `g` in a variable | it does not fire unless both `g.0` and `g.1` already appear: write `(g.0, g.1)` | H146 |

## 22 Robot control software

*Problems: E145–E147, M262–M274, H147–H152.*

Encoders, controllers, geofences, maps and planners in integer arithmetic. The environment is one spec predicate over the inputs (a *model*), with a `forall` triggered on a reading; outputs equal small spec fns. *Exact* tests compare products, never quotients.

| Geometry and arithmetic | Write | IDs |
|---|---|---|
| a product of signed values | `assert(-K <= x * y <= K) by (nonlinear_arith) requires -A <= x <= A, -B <= y <= B;` with `K` a literal, then `x as i64 * y as i64` | E147, M264, M272 |
| `x < n / d` exactly | `if d > 0 { x * d < n } else { x * d > n }`: the sign of `d` flips it | M272 |
| cancel a positive factor | `assert(a <= b) by (nonlinear_arith) requires k > 0, k * a <= k * b;` | H149, H150 |
| floor of a negative number | exec `/` rounds toward zero: correct `q`, show `0 <= x - q * d < d`, then `lemma_fundamental_div_mod_converse(x, d, q, x - q * d);` | M269 |
| signed step of a wrapping `u16` counter | `let u = b.wrapping_sub(a);`, minus `0x1_0000` (in `i32`) when `u >= 0x8000`; right while the true step is inside `±0x8000` | E146, M262 |
| next place on a ring | `(i + 1) % n` in code and spec, the same term · with an `if`: add, then subtract `n` once | M272 · M268 |
| difference on a circle of `m` | `(y + m - x) % m`, in a type that holds `2 * m` | M267 |

| Loops and state | Write | IDs |
|---|---|---|
| use the model at step `i` | read the element that triggers it, `let x = c[i];`, *before* the arithmetic | M262, M265 |
| an output trace | `invariant out.len() == j, forall\|k: int\| 0 <= k < j ==> #[trigger] out[k] == ..`; with the start pushed first, `len == i + 1` | M263, M271 |
| neighbours in a `Vec` | a `forall` over pairs, plus "the last entry is the current value": a push adds one pair | M270, H149 |
| walk along stored indices | `invariant cur < up.len(), f(i) == f(cur) + collected`, `decreases cur`, from "the parent is smaller" | H147, H149 |
| a recursive value computed by a loop | `invariant acc + f(m) == f(n)`: done plus rest is the whole | M266 |
| safe for every input sequence | an invariant of one step, then a lemma on `s.drop_last()` | M266 |

```rust
spec fn wet(s: Seq<i32>, k: int) -> bool { 0 <= k < s.len() && s[k] > 90 }      // the body of the exists, under a name
fn any_wet(v: &Vec<i32>) -> (r: bool) ensures r == exists|k: int| wet(v@, k),
{
    for i in 0..v.len() invariant forall|k: int| 0 <= k < i ==> !wet(v@, k),
    { if v[i] > 90 { assert(wet(v@, i as int)); return true; } }                // name the witness
    false
}
```

| Trap or message | Cause and fix | IDs |
|---|---|---|
| `(a * b) as i64` · narrowing before the limits | the product is still computed in the small type: cast the factors · the value is unknown: clamp first, cast last | M279 · M264 |
| `let q = self.plans[j];` | E0507: borrow, `&self.plans[j]` | M274, H147 |
| an `exists` written out in two places | two different quantifiers: put it in one spec fn | H151 |
| the `✘` marks under a failed `<==>` | not reliable: `assert(A ==> B); assert(B ==> A);` shows the direction | M263 |

## 23 Simulation engine kernels

*Problems: E148–E151, M275–M284, H153–H160, H165.*

Fixed-point particles, grids, random draws, event queues and rollback. A step is a spec fn on the state, a run is that fn repeated over the inputs, and exec code equals it exactly. Then conservation, reversibility or determinism are lemmas about the spec.

```rust
spec fn next(l: int, a: int) -> int { if l + a < 0 { 0 } else if l + a > 1000 { 1000 } else { l + a } }     // one step
spec fn run(l: int, s: Seq<i32>) -> int decreases s.len()                                                   // all steps
{ if s.len() == 0 { l } else { next(run(l, s.drop_last()), s.last() as int) } }
fn simulate(l: i32, xs: &Vec<i32>) -> (r: i32)
    requires 0 <= l <= 1000, forall|k: int| 0 <= k < xs.len() ==> -100 <= #[trigger] xs[k] <= 100,
    ensures r == run(l as int, xs@),
{   let mut c = l;
    for i in 0..xs.len()
        invariant 0 <= c <= 1000, c == run(l as int, xs@.take(i as int)),       // the state after i inputs
            forall|k: int| 0 <= k < xs.len() ==> -100 <= #[trigger] xs[k] <= 100,
    {
        assert(xs@.take(i + 1).drop_last() =~= xs@.take(i as int));             // s.take(k) is the first k entries
        let x = c + xs[i];  c = if x < 0 { 0 } else if x > 1000 { 1000 } else { x };
    }
    assert(xs@.take(xs.len() as int) =~= xs@);  c
}
```

| Need | Write | IDs |
|---|---|---|
| signed division that rounds down, as in the spec | `assert((q >> 3) == q / 8) by (bit_vector);` for a variable `q`, then use `q >> 3` | M275, M276, M283 |
| exec code equal to a spec with `^`, `<<`, `>>` | the same operators in the same order need no proof; a value: `assert(f(4) == 6) by (bit_vector);` | E148, M280 |
| a statement for every force law | a parameter `f: spec_fn(u32) -> u32`; pass a named one as `\|x: u32\| f0(x)` | M278 |
| a run that peels its *first* step | a lemma for one more step at the end, by induction with the start moved on | M278, H160 |
| a sum of differences | state it for every `k`: `sum(k) == h[k] - h[0]`. "The sum is 0" alone is not inductive | M283, H157 |
| "holds exactly the elements with `P`" | `forall\|p: (u8, u8)\| #[trigger] w@.contains(p) <==> P(p)`; next to the push `broadcast use vstd::seq_lib::group_seq_properties;` | M281, H153, H155 |
| remove in O(1) | `v.swap_remove(i)`: the last entry moves to `i`; test `i < v.len()` before you touch it. In a loop: `decreases v.len() - i` | H156 |
| "there is one, and here it is" | `proof fn find(..) -> (d: int) ensures P(d)`, then `let d = find(..);` | H154, H155 |
| a ring that keeps the last `N` items | speak about item numbers: `forall\|g: int\| 0 <= g < n && n - N <= g ==> a[#[trigger] (g % N)] == ..` | H159, H133 |
| termination by a potential | `decreases phi(..)`, a spec fn, with one lemma for "smaller" and one for `>= 0` | H158 |

- A step that must be undone exactly uses `wrapping_add` and `wrapping_sub`: no overflow goal, and arithmetic modulo 2^32. [M278]
- Name the slot, cell or block a write hits, and prove in a lemma that every other one is elsewhere. [M282, H154]

| Trap or message | Cause and fix | IDs |
|---|---|---|
| `ISet` and `Set` · `len()` of an `ISet` | different types: E0308 as an argument, E0277 at `==` · means nothing before `finite()` is proved | H153 |

## Cheatsheet

**Contracts and code**

| Need | Write |
|---|---|
| file | `use vstd::prelude::*; verus! { .. } // verus!` |
| contract | `fn f(x: u64) -> (r: u64) requires P, ensures Q, { .. }` |
| math | `spec fn f(n: nat) -> nat decreases n, { .. }`; `x as int`, `(n - 1) as nat` |
| lemma | `proof fn l(n: nat) requires P, ensures Q, decreases n, { if n > 0 { l((n - 1) as nat); } }`; in exec code `proof { l(k); }` |
| loops | `while c invariant I, decreases e, { .. }`; `for i in 0..n invariant I, { .. }`; `loop invariant I, ensures E, decreases e, { .. break; }` |
| `&mut` | `ensures final(v)@ == old(v)@.update(i as int, x)`; frame: `forall\|k: int\| 0 <= k < old(v).len() && k != i ==> final(v)[k] == old(v)[k]` |
| `Option`, `Result` | `r is Some ==> P(r->0)`, `r matches Ok(v) ==> P(v)`; exec `let v = e?;` |
| `Vec`, slices | `v@`, `v[i] = x`, `v.push(x)`, `v.pop()`, `vec![0; n]`, `&s[a..b]`, `s.split_at_mut(m)`, `v.extend_from_slice(s)` |
| `Seq` | `seq![..]`, `s + t`, `s.push(x)`, `s.update(i, x)`, `s.take(n)`, `s.skip(n)`, `s.subrange(a, b)`, `s.drop_last()`, `s.last()` |
| `Set`, `Map` | `set![..]`, `map![k => v]`, `contains`, `contains_key`, `insert`, `remove`, `len` |
| permutation | `a.to_multiset() == b.to_multiset()`; `broadcast use vstd::seq_lib::group_to_multiset_ensures;`; `lemma_multiset_commutative(a, b);` for `a + b` |
| struct | `impl View`, `self@`; `well_formed()` in every contract, or `#[verifier::type_invariant]` and `use_type_invariant(self);` (`&*self` for a `&mut self`) |
| exec `==` on own types | `#[derive(PartialEq, Eq, Structural)]` |
| trait law, closure | `proof fn law(..) ensures ..;`, called `T::law(x);`; `f.requires((x,))`, `f.ensures((x,), r)` |

**Proof steps**

| Need | Write |
|---|---|
| `forall` | use at `k`: mention the trigger, `assert(P(k));`. Prove: `assert forall\|i: int\| R(i) implies P(i) by { l(i); }` |
| `exists` | prove: `assert(P(w));`. Use: `let w = choose\|w: int\| P(w);` |
| trigger | `#[trigger] f(s[i])`; a set of them: `#![trigger a(i), b(j)]` |
| equal sequences | `assert(s =~= t);`; one step longer: `assert(s.take(i + 1).drop_last() =~= s.take(i));`; all: `assert(s.take(s.len() as int) =~= s);` |
| products | `assert(F) by (nonlinear_arith) requires A;` |
| bits | `assert(F) by (bit_vector) requires A;` on local words, never fields |
| evaluation, unfolding | `by (compute_only)` on closed terms; `reveal_with_fuel(f, k);`, `reveal(f);`, `hide(f);` |
| division, $d > 0$ | $x = d \lfloor x/d \rfloor + x \bmod d$: `lemma_fundamental_div_mod(x, d);`. $x = qd + r,\ 0 \le r < d$ gives `q`, `r`: `lemma_fundamental_div_mod_converse(x, d, q, r);` |
| modulo $m$ | $x < m \Rightarrow x \bmod m = x$: `lemma_small_mod(x as nat, m as nat);`. $(mk + r) \bmod m = r \bmod m$: `lemma_mod_multiples_vanish(k, r, m);` |
| powers, shifts | `lemma2_to64();` $2^{a+b} = 2^a 2^b$: `lemma_pow2_adds(a, b);`. $x \gg k = \lfloor x / 2^k \rfloor$: `lemma_u64_shr_is_div(x, k);` |
| no overflow | `x <= cap - y` for `x + y <= cap`; `lo + (hi - lo) / 2`; widen first, `(a as u128) * (b as u128)`; or `checked_*`, `wrapping_*` |

**Ghost state and concurrency**

| Need | Write |
|---|---|
| ghost | `let ghost s0 = v@;`, `let ghost mut k: nat = 0; proof { k = k + 1; }`, field `Ghost<T>`: `self.g = Ghost(e);`, `self.g@` |
| tracked | `let tracked t = ..;`, `Tracked(t): Tracked<&mut T>`, behind a field `self.f.borrow_mut()` |
| heap cell | `PPtr::new(x)`, `p.read(Tracked(&perm))`, `p.write(Tracked(&mut perm), x)`, `p.into_inner(Tracked(perm))`; needs `perm.pptr() == p` |
| ghost map, variable | `t.agree(a)`, `t.update(a, v)`; `a.agree(f)`, `a.update(f, v)`; same `id()` |
| lock | `let (v, h) = l.acquire_write(); .. h.release_write(v);` with the rule `inv` true at the release |
| atomic | `atomic_with_ghost!(&x.a => fetch_add(1); update prev -> next; ghost g => { .. })` |
| protocol | `init(s) ==> inv(s)`; `inv(s) && step(s, t) ==> inv(t)`; `inv(s) ==> safe(s)`; induction on the run |

**When it fails**

- Probe with `assert(F);` just above the error. The `✘` line in the tree names the part that is not proved.
- A loop knows only its invariants: restate `requires` facts, `v.len() == n`, and what the loop has not touched yet.
- A lemma, a `by (nonlinear_arith)` and a `by (bit_vector)` step see only what is in their own `requires`.
- A true `forall` that does not help was not triggered; a true `==` that does not help needs `=~=`.
- A narrowing cast that may not fit gives an unknown value, not an error. To the ordinary solver `&` and `>>` are unknown functions: bridge with a `by (bit_vector)` assert.
- "rlimit exceeded": suspect a false goal or a missing fact first, then split the function.
- `#[verifier::loop_isolation(false)]`, `broadcast use` at file level, and `reveal` inside the loop body fix most scope errors.
- An invariant that is true in every run may still fail a step: add the fact that excludes the bad old state.

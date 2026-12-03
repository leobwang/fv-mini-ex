# Verus reference (Verus 0.2026.09.27.3cf1832)

A cumulative cheat sheet for the Verus track, grouped by topic. `→ E007` lists the problems that use
an entry. Everything here compiles at the pinned version. Run `./check verus E007` to check one problem,
or `./check -v verus E007` to see Verus's output.

## 1. File skeleton and modes

```rust
use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;      // extra imports go before verus!

verus! {
fn exec_fn(x: u64) -> (r: u64) requires x < 10, ensures r == x + 1, { x + 1 }   // compiled + verified
spec fn f(x: int) -> int { x + 1 }                                             // math only, never runs
proof fn lemma(x: int) requires x > 0, ensures f(x) > 1, { }                   // ghost, erased
} // verus!
```

| Mode | Can call | Arithmetic | Typical use | IDs |
|---|---|---|---|---|
| `fn` (exec) | exec fns; proof fns only inside `proof { }` | machine ints, overflow-checked | the code | E001 |
| `spec fn` | spec fns | `int`/`nat`, never overflows | definitions in contracts | E003, E008 |
| `proof fn` | proof + spec fns | `int`/`nat` | lemmas | E007, E010 |

- `pub open spec fn` exports the body to other modules; inside one file plain `spec fn` is enough → E003.
- `pub closed spec fn` in a `mod` hides the body outside the module; reason through exported lemmas
  (`reveal` on a closed fn is a compile error) → M002.
- `#[verifier::opaque] spec fn f` hides the body everywhere until `reveal(f);` → M001.
- Name the result to use it in `ensures`: `-> (r: u64)`; tuples `-> (r: (u64, u64))`, `r.0` → E030, E045.
- `requires` / `ensures` / `invariant` take comma-separated clauses (all must hold). Multi-line
  conjunctions: `&&& P &&& Q` → H022.

## 2. Integers, overflow, casts

| Item | Meaning | IDs |
|---|---|---|
| `x as int`, `n as nat` | cast to math integers; needed when passing machine ints to `int` params | E003, E004 |
| `a + b` in a spec on `u64`s | an `int`: cannot overflow | E004, E005 |
| `a + b` in exec code | Verus proves it fits; `u64::MAX`, `i64::MIN` are available | E001, E005 |
| `(n - 1) as nat` | nat minus nat is an int; cast back | E008 |
| `x / 2`, `x % 2` | spec: floor division (toward -inf), `%` in `0..d`; exec on `i64`: truncates toward 0 | E037 |
| `y as u8` (exec, narrowing) | allowed, but its value is known only when `y` fits; use `(x % 256) as u8` | E044 |
| `x as u64` (widening) | exact | E016, E023 |
| `a.wrapping_mul(b)`, `a.wrapping_add(b)` | result == (a op b) mod 2^bits | E043 |
| `a.checked_add(b)` | `Option`: `Some(a + b)` if it fits | M018 |
| `b'a'` | byte literal (`u8`), in exec and spec code | E042 |

Overflow-safe idioms: test `a > u64::MAX - b` before `a + b` → E005; midpoint `lo + (hi - lo) / 2` → M042;
`a / 2 + b / 2 + (a % 2 + b % 2) / 2` → E004; check `a >= b && a - b >= c` rather than `a >= b + c` → E020.

## 3. Control flow and loops

```rust
match x { 0 => a, y if y > 0 => b, _ => c }                    // E006
while r >= d
    invariant d > 0, rem(r as nat, d as nat) == rem(n as nat, d as nat),
    decreases r,
{ r = r - d; }                                                   // E011
for i in 0..v.len()
    invariant forall|j: int| 0 <= j < i ==> v[j] < b,           // i in scope, 0 <= i <= len known
{ if v[i] >= b { return false; } }                               // E013
loop
    invariant_except_break i < v.len(), ...                      // holds at the top, not at break
    ensures v[i as int] == 0,                                    // what is known after break
    decreases v.len() - i,
{ if v[i] == 0 { break; } i += 1; }                              // M009
```

- The loop body sees **only** its invariants (not the function's `requires`, not facts proved before
  the loop): restate what you need → E011. `#[verifier::loop_isolation(false)]` on the fn lifts this → M010.
- After the loop Verus knows the invariants plus the negated condition.
- `decreases e`: `e >= 0` and strictly smaller after every iteration, **including the last one** → E026.
- Exec recursion needs `decreases` too → E038, H018, H035. Lexicographic: `decreases m, n` → M007.
  Structural on data: `decreases self` / `decreases l` → H035, H036.
- `unreached()` marks an impossible branch (requires `false`) → H036.

## 4. Quantifiers and triggers

```rust
forall|i: int| 0 <= i < v.len() ==> v[i] >= 0          // `==>` under forall       E013
exists|i: int| 0 <= i < v.len() && v[i] < 0            // `&&` under exists         E014
forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]                       E045
forall|i: int| 0 <= i < n ==> #[trigger] f(s[i])       // explicit trigger          E027
choose|i: int| 0 <= i < s.len() && s[i] == 0           // a witness, if one exists  E028
assert forall|i: int| 0 <= i < s.len() implies P(i) by { lemma(s[i]); }             M003
```

- A quantified fact is used only on terms that match its trigger. If the goal does not mention such
  a term, mention it: `assert(is_pos(s[0]));` → E027.
- To prove `exists|k| P(k)`, make `P(w)` a known fact; the trigger term (`pow2(w)`) must appear → E018, E014.
- Auto-trigger quirks at this version: `forall|j| .. s[j] == s[0]` and chained `a <= v[i] <= b` may fail
  with "Could not automatically infer triggers". Write `s[0] == s[j]`, split the chain, or annotate
  `#[trigger] s@[j]` → E032, E045. Multi-triggers: `#[trigger] s[i] + #[trigger] s[j]` → H014.
- `verus --triggers file.rs` prints the triggers Verus chose.

## 5. Proofs

| Construct | Example | IDs |
|---|---|---|
| assert | `assert(pow2(1) == 2);` then use it below | E009 |
| assert-by | `assert(P) by { lemma(x); }` (facts inside stay local) | E018 |
| proof block in exec | `proof { lemma_tri(n as nat); }` | E017, M015 |
| lemma call | `lemma_mul_pos(x, x * x);` adds its ensures | E007 |
| induction | recursive call on a smaller argument + `decreases n,` | E010, M004, M005 |
| nonlinear | `assert(y * y <= u64::MAX) by (nonlinear_arith) requires y <= u32::MAX;` | E016, E017, M014 |
| bit-vector | `assert(x & 1 == x % 2) by (bit_vector);` (fixed-width operands only) | E029, H064 |
| compute | `assert(pow2(40) == 1099511627776) by (compute);` (closed terms) | E035 |
| fuel | `reveal_with_fuel(pow2, 4);` unfolds a recursive spec fn 4 levels | E077 |
| reveal | `reveal(f);` for `#[verifier::opaque]` fns | M001 |
| extensional eq. | `assert(s.push(x).drop_last() =~= s);` | E034, M004 |
| mutual recursion | `spec fn even(n)` calls `odd(n - 1)` and back; both `decreases n` | M006 |

- Products of variables are not reasoned about by default (`a*(i+1) == a*i + a` fails); multiplication
  by a literal and `/`, `%` by a literal are fine → E007, E011, E016. Commutativity is not automatic either:
  `lemma_fundamental_div_mod(x, d)` gives `x == d * (x / d) + x % d`, so write specs in that order → E030.
- Recursive spec fns unfold one level per occurrence (fuel 1): `pow2(4) == 16` needs the chain
  `pow2(0)`, ..., `pow2(3)` first → E009.
- `==` on `Seq`/`Set`/`Map` in asserts, ensures and invariants is proved element-wise automatically.
  Use `=~=` when the equality is needed *inside* a function argument → E034.

## 6. Collections (spec types)

| Type | Build | Query / update | IDs |
|---|---|---|---|
| `Seq<T>` | `seq![1, 2]`, `Seq::empty()`, `Seq::new(n, \|i: int\| f(i))`, `v@` | `s.len()`, `s[i]`, `s.push(x)`, `s + t`, `s.subrange(lo, hi)`, `s.update(i, x)`, `s.drop_last()`, `s.last()`, `s.drop_first()`, `s.first()`, `s.contains(x)`, `s.map_values(\|x: u32\| ..)`, `s.filter(\|x: u64\| ..)`, `s.reverse()`, `s.insert(i, x)`, `s.remove(i)` | E019, E034, E039, H022 |
| `Set<T>` (finite) | `set![a, b]`, `Set::empty()` | `s.contains(x)`, `s.insert(x)`, `s.remove(x)`, `s.len()`, `s.union(t)`, `s.filter(f)`, `s.subset_of(t)` | E021 |
| `Map<K, V>` | `map![k => v]`, `Map::empty()`, `Map::new(dom_set, \|k\| v)` | `m.dom().contains(k)`, `m[k]`, `m.insert(k, v)`, `m.remove(k)`, `m.union_prefer_right(m2)` | E022, H036 |
| `Multiset<T>` | `s.to_multiset()` | `m.count(x)`, `m.add(m2)`, `m.insert(x)` | E031, M047, H017 |

- `vstd::set::Set` is finite-only at this version; `Set::new(f)` returns `Option<Set<T>>`.
- Permutation lemmas: `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (push, update, remove,
  insert, len, contains) → E031, H017, H016. Put it at file level (outside any fn) when loops need it:
  inside a fn body it did not reach the loop bodies → M045. Multiset equalities between built-up
  sequences sometimes need an explicit `assert(a.to_multiset() =~= b.to_multiset())` → M045. `vstd::seq_lib::lemma_multiset_commutative(a, b)` gives
  `(a + b).to_multiset() =~= a.to_multiset().add(b.to_multiset())` → H018, M045.

## 7. Vec, slices, Option (exec types)

| Item | Spec effect | IDs |
|---|---|---|
| `v.len()`, `v[i]` | `v@.len()`, `v@[i]` (needs `i < v.len()`) | E012 |
| `Vec::new()`, `vec![0u64; n]` | empty; length `n`, all zeros | E015, H022 |
| `v.push(x)` | `v@ == old v@.push(x)` | E015 |
| `v.set(i, x)` | `v@ == old v@.update(i as int, x)` | E025, E033 |
| `v.pop()` | `Some(last)`, `v@ == old v@.drop_last()` | E041 |
| `v.insert(i, x)` | `v@ == old v@.insert(i as int, x)` | E041, M048 |
| `s: &[u64]` | `s@` is a `Seq`; `s.len()`, `s[i]` | E032 |
| `Some(x)`, `None`, `o.unwrap()` | `r is Some`, `r is None`, `r->0` (payload) | E020, E041 |
| `Option::take`, `Box::new`, `*b` | moving out of / into boxes | H035, H036 |
| `v[j as int]` | in spec quantifiers, index with an `int` | H022 |

## 8. Mutable references, structs, enums, traits

```rust
fn swap(a: &mut u64, b: &mut u64)
    ensures *final(a) == *old(b), *final(b) == *old(a),       // E024: old = entry, final = exit
fn clamp_all(v: &mut Vec<u64>, hi: u64)
    ensures final(v).len() == old(v).len(),                   // E025: in the body, old(v) = entry value
```

- `requires` may write `*a`/`v` (entry value) or `old(..)`; `ensures` must say `old(..)` or `final(..)`.
- `enum Cmd { Add(u32), Reset }`, `match c { Cmd::Add(k) => .., Cmd::Reset => .. }` in spec and exec → E023.
  Struct-like variants `Tree::Node { left, key, .. }`, tests `t is Node`, fields `t->key` → H036.
- `impl S { spec fn p(&self) -> bool { .. } fn m(&self) -> (r: S) ensures r.p() { .. } }` → E036.
- `impl View for S { type V = Seq<u64>; closed spec fn view(&self) -> Seq<u64> { self.v@ } }`, then
  `self@`, `old(self)@`, `final(self)@` → M049, H022. (`open` there would need `pub` struct and fields.)
- Struct invariant: `spec fn well_formed(&self) -> bool`, required and ensured by every `&mut self` method → M050, H022, H035.
- Generic exec fns: `fn swap_elems<T: Copy>(v: &mut Vec<T>, ..)` → E033.
- Traits: `trait Counter { spec fn value(&self) -> nat; fn inc(&mut self) requires .. ensures final(self).value() == ..; }`,
  `impl Counter for S { spec fn value(&self) -> nat { .. } fn inc(&mut self) { .. } }`, generic client `fn f<C: Counter>(c: &mut C)` → M061.
- Closures: `fn all<F: Fn(u64) -> bool>(v: &Vec<u64>, f: F) requires forall|x: u64| f.requires((x,))`,
  results via `f.ensures((x,), b)`; a closure with a contract: `|x: u64| -> (r: bool) ensures r == (x < 10) { x < 10 }` → M067.

## 9. Ghost code

| Item | Example | IDs |
|---|---|---|
| ghost local | `let ghost mut k: nat = 0;` then `proof { k = k + 1; }` | E026 |
| ghost parameter | `fn f(x: u64, Ghost(k): Ghost<nat>)`, call `f(7, Ghost(3))` | E040 |
| ghost value | `let g: Ghost<int> = Ghost(5); g@` | E040 |
| ghost struct field | `seen: Ghost<Seq<u64>>`, update `self.seen = Ghost(self.seen@.push(x));` | M050 |
| tracked | `tracked struct Key { pub ghost id: int }`, `fn f(Tracked(k): Tracked<&Key>)`, `let tracked k = ..;` | M086 |
| ghost snapshot | `let ghost r0 = r@;` | H021 |

## 10. vstd lemmas used in this track

| Lemma / group | Gives | IDs |
|---|---|---|
| `vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, d)` | `x == d * (x / d) + x % d` | E030, M027 |
| `vstd::arithmetic::div_mod::lemma_mod_multiples_basic`, `lemma_mod_self_0` | `(x * m) % m == 0`, `m % m == 0` | M027 |
| `vstd::arithmetic::div_mod::lemma_mul_mod_noop_left/right`, `lemma_small_mod` | move `% m` through `*`; `x < m ==> x % m == x` | M028 |
| `vstd::arithmetic::div_mod::lemma_add_mod_noop_right`, `lemma_mod_sub_multiples_vanish`, `lemma_mod_bound` | `%` through `+`/`-`, `0 <= x % m < m` | M036 |
| `vstd::seq_lib::group_seq_properties` | Dafny-style Seq facts (`contains`, take/skip) | M046 |
| `vstd::seq_lib::group_to_multiset_ensures` | multiset of push/update/remove/insert | E031, H017 |
| `vstd::seq_lib::lemma_multiset_commutative(a, b)` | multiset of `a + b` | H018 |
| `reveal(Seq::filter);` | unfold vstd's opaque `filter` | M038 |

## Cheatsheet

| Need | Write |
|---|---|
| file | `use vstd::prelude::*; verus! { .. } // verus!` |
| contract | `fn f(x: u64) -> (r: u64) requires P, ensures Q,` |
| math int | `x as int`, `(n - 1) as nat` |
| spec / proof fn | `spec fn f(n: nat) -> nat decreases n, { .. }`, `proof fn l(n: nat) ensures .., decreases n, { .. }` |
| view | `v@`, `v@.len()`, `v@[i]`, `v[i]` in specs |
| quantifiers | `forall\|i: int\| 0 <= i < n ==> P`, `exists\|i: int\| 0 <= i < n && P` |
| trigger | `#[trigger] f(s[i])`; fire it with `assert(f(s[k]));` |
| witness | `choose\|i: int\| P(i)` |
| while | `while c invariant I, decreases e, { .. }` |
| for | `for i in 0..n invariant I, { .. }` |
| loop/break | `loop invariant_except_break I, ensures E, decreases e, { .. break; }` |
| mut ref | `ensures *final(a) == *old(a) + 1`, `final(v)@ == old(v)@.push(x)` |
| Vec | `Vec::new()`, `v.push(x)`, `v.set(i, x)`, `v.pop()`, `v.insert(i, x)`, `vec![0; n]` |
| Seq | `seq![..]`, `s.push(x)`, `s + t`, `s.subrange(a, b)`, `s.update(i, x)`, `s.drop_last()`, `s.last()` |
| Set / Map | `set![..]`, `s.contains(x)`, `s.len()`; `map![k => v]`, `m.dom().contains(k)`, `m[k]` |
| permutation | `a.to_multiset() == b.to_multiset()`, `broadcast use vstd::seq_lib::group_to_multiset_ensures;` |
| Option | `r is Some`, `r->0`, `match r { Some(x) => .., None => .. }` |
| proof steps | `assert(P);`, `assert(P) by { .. }`, `proof { lemma(..); }` |
| solver modes | `by (nonlinear_arith) requires ..;`, `by (bit_vector);`, `by (compute);` |
| unfolding | `reveal_with_fuel(f, k);`, `reveal(f);` for opaque fns |
| ext. equality | `assert(a =~= b);` when `a`, `b` are arguments of a spec fn |
| ghost | `let ghost mut k: nat = 0;`, `proof { k = k + 1; }`, `Ghost(k): Ghost<nat>`, `g@` |
| overflow idioms | `a > u64::MAX - b`, `lo + (hi - lo) / 2`, widen with `as u64` before `*` |
| loops forget | restate `requires` facts and `v.len() == n` in every invariant |

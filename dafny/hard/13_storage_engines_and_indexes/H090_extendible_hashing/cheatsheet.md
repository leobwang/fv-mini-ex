# H090 · Extendible hashing: bucket split under a directory: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, datatypes, sequences and
slices, maps (`m[k]`, `m[k := v]`, `k in m`, `m.Keys`), lemma calls, `forall` statements with
`ensures`. **New here:** extendible hashing (directory, global and local depth, bucket split);
map comprehensions that filter or repoint; the sequence prefix test `p <= s`; sizes of sub-maps
through a lemma; opaque functions and `reveal`; helper lemmas proved by automatic induction;
map equality key by key; `var x :| …` from an `exists`; a `forall` test in compiled code.

**Extendible hashing.** A hash index that grows one bucket at a time, without rehashing the
whole table (Fagin, Nievergelt, Pippenger and Strong, *Extendible Hashing: a fast access method
for dynamic files*, ACM TODS 1979). Here a key's hash `H(k)` is 4 bits, those of `k % 16`, least
significant first (Dafny's `%` is never negative, so negative keys hash too). The **directory**
`dir` has one entry for every bitstring of length `gd`, the **global depth**; entry `s` holds a
bucket number. A key belongs to the bucket of the entry `H(k)[..gd]`, its **Target**. Several
entries may share one bucket: a bucket whose **local depth** `d = |prefix|` (at most `gd`) is
less than `gd` is named by all `2^(gd - d)` entries that start with its `prefix` (`prefix <= s`),
and by no other entry. `Inv` states exactly that: entry `s` names bucket `b` **if and only if**
`b`'s prefix is a prefix of `s`. Both directions matter: with only "if `s` names `b` then
`prefix <= s`", `|prefix|` would be a mere lower bound on the real depth, and a split that never
grows the prefix would pass. A bucket holds at most 2 items. When a key's bucket is full, the bucket **splits** by bit `d`: keys with that
bit set move to a new bucket, and the entries that named the old bucket and have bit `d` set
are **repointed** to the new one. Both buckets now have local depth `d + 1`. If `d == gd`, the
bucket has only one entry, so the directory first **doubles**: entry `s` becomes `s + [false]`
and `s + [true]`, both pointing where `s` did, and `gd` grows by one. Nothing moves when the
directory doubles (the given `DoubleInv` proves that the doubled state keeps `Inv` and `Abs`). The abstraction `Abs` is the union of all buckets' items: the key-value map
the index stores. Insert must refine `Abs(st)[k := v]`, and must not give up while one split can
still make room.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H090` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return the context does not imply that `ensures` | the lemma call or `reveal` that supplies it |
| … related location: this proposition could not be proved | the failing goal is `Inv(…)`; the second related location is the conjunct of `Inv` that does not hold | the step for that conjunct (for the size conjunct: R2) |
| a precondition for this call could not be proved | a lemma's or function's `requires` is not known at the call (`Inv(SplitBucket(…))`, the local depth below `gd`, `A <= B` for CardMono, room in the Target for InsertRoom) | call the lemma that ensures it first, or `reveal` |
| possible violation of postcondition of forall statement | the body of a `forall x ensures …` statement does not prove its `ensures` for an arbitrary `x` | the lookup lemma calls in its body (R7) |
| Verification out of resource (`Insert`, `SplitAbs`, …) | the verifier gave up within the limit; here it means a lemma call or `reveal` is missing, and the verifier is unfolding `Union` or `Inv` instead | add the missing call; check the SKELETON's list for that step |
| index out of range | `H(q)[d]` with `d` not known to be below 4 | test `d == 4` first (`d == 4 \|\| …` short-circuits) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | code branches on a ghost function (`Target`, `Abs`) | compute the bucket in code: `st.buckets[st.dir[H(k)[..st.gd]]]` |

---

## Part 1 · `Get`

Statement: return `Some(v)` when `k` maps to `v` in its Target bucket, else `None`, and show that
this is also what `Abs` holds at `k`. `Target` and `Abs` are ghost, so the code reads the bucket
through `st.dir` itself. The second `ensures` needs the milestone `AbsLookup`: "under `Inv`, `q`
is in `Abs(st)` exactly when it is in its Target, with the same value". `Abs` is `Union`, a
recursion over the bucket list, so its proof needs facts about `Union` on any list of buckets:
helper lemmas that Dafny proves by induction by itself.

### Helper lemmas by automatic induction

**R6 · a helper lemma about a recursive function, on a general argument** changes the
**context** where it is called. A lemma whose `ensures` mentions a recursive function (`Total`
in the guide, `Union` in the exercise) of one of its own parameters gets **automatic
induction**: Dafny assumes the lemma at smaller arguments, so an empty body often verifies. A
lemma whose parameter is something else (a `Shelf`, an `St`) gets no useful induction: the
sequence is only a field. So state the fact about any sequence as a helper, and call it at the
field. Placeholders: `xs: seq<int>`, `sh: Shelf` with field `boxes`.

| Experiment | Verifier |
|---|---|
| off R6 `TotalNonneg(sh.boxes);` | ✗ postcondition `ensures Total(sh.boxes) >= 0` |

In the exercise: one helper for a key found in exactly one bucket of `bs` (it is in `Union(bs)`
with that bucket's value) and one for a key in no bucket (it is not in `Union(bs)`). `Inv`'s home
conjunct says only the Target bucket can hold the key.

## Part 2 · `Insert`

Statement: put `k := v` into the Target bucket if it holds `k` or has room. Otherwise, unless
one split cannot help (local depth 4, or every key agrees with `k` on bit `d`), double the
directory if `d == gd`, split the bucket, and put `k` into its new Target, which then has room.
Always keep `Inv`; succeed with `Abs(st)[k := v]`, or fail with `Abs` unchanged.

### Writing the split

**R1 · a filter comprehension `map x | x in m && P(x) :: m[x]`** changes the **context**: `x` is
a key of the result exactly when it is a key of `m` that passes `P`, with `m`'s value. So its
keys are a subset of `m`'s. All of that is known with no step; its size is not (R2). In the
exercise the two halves of a bucket are the filters by `H(q)[d]` and by `!H(q)[d]`.
Placeholders: `m: map<int, int>`, the test `Odd(x)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in t ==> x in m && Odd(x) && t[x] == m[x];` | ✓ known |
| probe `assert forall x :: x in m && Odd(x) ==> x in t;` | ✓ known |
| probe `assert t.Keys <= m.Keys;` | ✓ known |
| probe `assert \|t\| <= \|m\|;` | ✗ unknown |

**R3 · a repointing comprehension `map t | t in d :: if C(t) then n else d[t]`** changes the
**context**: the result has `d`'s keys, the value `n` where `C` holds and `d`'s value elsewhere,
known case by case with no step. In the exercise `C(s)` is "entry `s` named the split bucket
**and** has bit `d` set": `st.dir[s] == b && s[d]`. Under `Inv`, `st.dir[s] == b` is the same
test as `bk.prefix <= s`; a slice comparison is not (see Traps). Placeholders: `owner: map<int, nat>`, `a n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert e.Keys == owner.Keys;` | ✓ known |
| probe `assert forall t :: t in owner && owner[t] == a && Odd(t) ==> e[t] == n;` | ✓ known |
| probe `assert forall t :: t in owner && owner[t] != a ==> e[t] == owner[t];` | ✓ known |
| probe `assert forall t :: t in owner && owner[t] == a ==> e[t] == a;` | ✗ unknown |

**R4 · `p <= s` on sequences** ("`p` is a prefix of `s`") changes the **context**: `|p| <= |s|`
and `p[i] == s[i]` below `|p|`, so `p == s[..|p|]`. Extending `p` by `s`'s next element keeps it
a prefix with no step. Extending it by a fixed bit needs that bit to be `s`'s: in the exercise,
the entries repointed to the new bucket have bit `d` set, so `prefix + [true]` is a prefix of
each, and `Inv`'s prefix conjunct (entry `s` names `b` exactly when `b`'s prefix `<= s`) after
the split needs no step. Placeholders:
`p s: seq<bool>` with `p <= s && |p| < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|p\| <= \|s\| && forall i :: 0 <= i < \|p\| ==> p[i] == s[i];` | ✓ known |
| probe `assert p == s[..\|p\|];` | ✓ known |
| probe `assert p + [s[\|p\|]] <= s;` | ✓ known |
| probe `assert p + [true] <= s;` | ✗ unknown |

### Proving facts about the split

**R5 · `opaque function F` and `reveal F();`** change the **context**. The body of an opaque
function is unknown except on the paths after `reveal F();`. A lemma about `F` reveals it; a
method that only calls those lemmas does not, and works from their `ensures`. `SplitBucket` is
opaque for that reason: with its body visible, `Insert` unfolds its comprehensions inside
every `Inv` and needs about nine times the verifier's work (most of your limit). Placeholders: `Evens(m)`, the even tickets of `m`.

| Experiment | Verifier |
|---|---|
| off R5 `reveal Evens();` | ✗ postcondition `ensures x in Evens(m)` |

**R2 · `CardMono(t.Keys, m.Keys);`** changes the **context**: `|t.Keys| <= |m.Keys|`, and the size of
a map is the size of its key set, so `|t| <= |m|`. The verifier never compares the sizes of two
sets by itself, even when one is a subset of the other; that takes a step, which the given
`CardMono` supplies (`assert m.Keys == t.Keys + (m.Keys - t.Keys);` would do too). In `SplitInv`,
this is the only `Inv` conjunct that needs a step: one call for each of the two halves.
Placeholders: `m: map<int, int>`, `t` its odd part.

| Experiment | Verifier |
|---|---|
| off R2 `CardMono(t.Keys, m.Keys);` | ✗ postcondition `ensures \|(map x \| x in m && Odd(x) :: m[x])\| <= \|m\|` |

**R7 · map equality, key by key** changes the **goal list**. Two maps are equal when they have the
same keys and the same value at each key. The statement
`forall x ensures (x in A <==> x in B) && (x in A ==> A[x] == B[x]) { … }` proves that for an
arbitrary key, and the equality `A == B` then follows with no step. Its body calls a **lookup
lemma** at `x` for each side. In the exercise that lemma is `AbsLookup`, before and after the
split (`SplitAbs`) or the put (`InsertRoom`), with `Abs(st)[k := v]` as `B` in `InsertRoom`.
Placeholders: `Evens`, its lookup lemma `EvensLook(m, x)`, `k` odd.

| Experiment | Verifier |
|---|---|
| probe `assert Evens(m[k := v]) == Evens(m);` | ✗ unknown |
| off R7 `EvensLook(m, x);` | ✗ forall postcondition `(x in Evens(m[k := v]) <==> x in Evens(m))` · ✗ forall postcondition `(x in Evens(m) ==> Evens(m[k := v])[x] == Evens(m)[x])` |
| off R7 `EvensLook(m[k := v], x);` | ✗ forall postcondition `(x in Evens(m[k := v]) <==> x in Evens(m))` · ✗ forall postcondition `(x in Evens(m) ==> Evens(m[k := v])[x] == Evens(m)[x])` |

**R8 · `var x :| P(x);` from a known `exists`** changes the **context**: the `exists` (here a
`requires`) becomes a named `x` with `P(x)`. Then `m.Keys - {x}` has one key fewer, with no step,
and `CardMono` against it bounds a sub-map that leaves `x` out strictly below `|m|`. In
`SplitTarget`, `x` is the key that disagrees with `k` on bit `d`: it lands in the other half, so
`k`'s half holds at most one key. Placeholders: `m: map<int, int>` with an odd key.

| Experiment | Verifier |
|---|---|
| probe `assert \|m.Keys - {x}\| == \|m\| - 1;` | ✓ known |
| off R8 `CardMono(t.Keys, m.Keys - {x});` | ✗ postcondition `ensures \|(map y \| y in m && !Odd(y) :: m[y])\| < \|m\|` |

### Insert's code

**R9 · `if forall x | x in m :: P(x) { … } else { … }`** in compiled code changes the
**context**: the quantifier is known in the then-branch and its negation in the else-branch, which
the verifier also reads as `exists x :: x in m && !P(x)`. So the fail test of `Insert` gives
`SplitTarget`'s `exists` requires with no step. Placeholders: `m: map<int, int>`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in m ==> Odd(x);` | ✓ known |
| probe `assert exists x :: x in m && !Odd(x);` | ✓ known |

### Worked combinations

**W1 · R1 + R5 + R2 + R4:** split a locker's stuff by parity into two lockers whose codes grow by
one bit, as `SplitBucket` splits a bucket's items. `Halves` is opaque, so the lemma reveals it,
then bounds each half with `CardMono`. The prefix `ensures` needs no step once revealed.

| Experiment | Verifier |
|---|---|
| off W1 `reveal Halves();` | ✗ postcondition `ensures lk.code <= Halves(lk).1.code` · ✗ precondition `CardMono(Halves(lk).0.stuff.Keys, lk.stuff.Keys);` · ✗ precondition `CardMono(Halves(lk).1.stuff.Keys, lk.stuff.Keys);` |
| off W1 `CardMono(Halves(lk).0.stuff.Keys, lk.stuff.Keys);` | ✗ postcondition `ensures \|Halves(lk).0.stuff\| <= \|lk.stuff\| && \|Halves(lk).1.stuff\| <= \|lk.stuff\|` |
| off W1 `CardMono(Halves(lk).1.stuff.Keys, lk.stuff.Keys);` | ✗ postcondition `ensures \|Halves(lk).0.stuff\| <= \|lk.stuff\| && \|Halves(lk).1.stuff\| <= \|lk.stuff\|` |

**W2 · R9 + R8 + R5:** the shape of `Insert`'s last steps. Give up when there is nothing to drop;
otherwise return the opaque `Evens(m)`, knowing only what the lemma `EvensShrink` says about it.
The lemma reveals, names the odd ticket (R8) and calls `CardMono`.

| Experiment | Verifier |
|---|---|
| off W2 `CardMono(Evens(m).Keys, m.Keys - {x});` | ✗ postcondition `ensures \|Evens(m)\| < \|m\|` |
| off W2 `EvensShrink(m);` | ✗ postcondition `ensures ok ==> r == Evens(m) && \|r\| < \|m\|` |

`Insert` chains four such lemmas (`SplitInv`, `SplitAbs`, `SplitTarget`, `InsertRoom`) on the
states it builds: the doubled-or-not state `s1` (the given `DoubleInv(st)` gives its `Inv` and
its `Abs`; `Double`'s `ensures` keep every key's bucket number), then `SplitBucket(s1, b)`.

## Traps

- **Repoint by bucket number (or by prefix), not by a slice.** The entries to repoint are those
  with `st.dir[s] == b && s[d]`; `bk.prefix <= s && s[d]` is the same set under `Inv` and
  verifies too. `s[..d] == bk.prefix && s[d]` also names the same entries, but the verifier does
  not relate the slice to `<=`: "Verification out of resource (SplitAbs)".
- **`Inv` pins the local depth.** Entry `s` names bucket `b` exactly when `b`'s prefix `<= s`.
  A `SplitBucket` that keeps the old prefix for both halves (or sets both to `[]`) fails in
  `SplitInv`: "a postcondition could not be proved on this return path", related locations
  `ensures Inv(SplitBucket(st, b))` and `Inv`'s `<==>` prefix conjunct.
- **`k` may already be in a full bucket.** Testing only `|bk.items| < 2` sends an overwrite of an
  existing key down the fail path: "a postcondition could not be proved on this return path" at
  `return st, false;`, related location `k !in Target(st, k).items`.
- **Test `d == 4` first.** `H(q)[d]` with `d` possibly 4 gives "index out of range"; `d == 4 || …`
  short-circuits, and a bucket of local depth 4 cannot split anyway (`gd <= 4`).
- **Double only when `d == gd`, and call `DoubleInv(st)`.** Splitting without doubling gives "a
  precondition for this call could not be proved" at `SplitInv` (local depth below `gd`).
  `DoubleInv` gives the doubled state's `Inv` and `Abs`; without it `Insert` still verifies at
  your limit, with about six times the work. "k's entry still names `b`" needs no step:
  `Double`'s `ensures` carry it.
- **Keep `SplitBucket` opaque.** Without `opaque`, `Insert` still verifies, but at about nine
  times the work: the verifier unfolds the comprehensions inside every `Inv`. Each lemma about
  it starts with `reveal SplitBucket();`; without it `SplitInv` reports the postcondition error
  five times (at `Inv`'s first five conjuncts), `SplitAbs` runs out of resource and
  `SplitTarget` reports the `CardMono` precondition error.
- **Out of resource means a missing call here.** Without `SplitAbs` or the last `InsertRoom` in
  `Insert`, or `CardMono` in `SplitTarget`, the verifier does not report the missing fact: it
  unfolds `Union` and gives up ("Verification out of resource"). Without `SplitTarget` it does
  report one: the room precondition of the last `InsertRoom` call.
- **`Target` and `Abs` are ghost.** `if k in Target(st, k).items { r := … }` in `Get` is rejected:
  "assignment to non-ghost variable is not allowed in this context, because the statement is in a
  ghost context". Read the bucket through `st.dir` in code.
- **Sizes need a step.** `|filter| <= |items|` is not known by itself (R1, R2); call `CardMono` on
  the key sets: `CardMono(t.items.Keys, bk.items.Keys)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a key in exactly one bucket is in the union | helper on `bs: seq<Bucket>`, empty body (automatic induction), called at `st.buckets` | R6 |
| the items of a bucket with bit `d` set | `map q \| q in bk.items && H(q)[d] :: bk.items[q]` | R1 |
| point the entries of bucket `b` with bit `d` set to `n` | `map s \| s in st.dir :: if st.dir[s] == b && s[d] then n else st.dir[s]` | R3 |
| replace bucket `b` and append a new one | `st.buckets[b := lo] + [hi]` | |
| prefix after the split | `bk.prefix + [false]`, `bk.prefix + [true]`; `p <= s` needs no step | R4 |
| use the body of an opaque function | `reveal SplitBucket();` first in the lemma | R5 |
| `\|sub-map\| <= \|map\|` | `CardMono(t.Keys, m.Keys);` | R2 |
| `\|sub-map\| < \|map\|` when one key is left out | `var x :\| …; CardMono(t.Keys, m.Keys - {x});` | R8 |
| `Abs(st') == Abs(st)` or `== Abs(st)[k := v]` | `forall q ensures (q in A <==> q in B) && (q in A ==> A[q] == B[q]) { AbsLookup(st, q); AbsLookup(st', q); }` | R7 |
| "every key agrees with k on bit d", in code | `forall q \| q in bk.items :: H(q)[d] == H(k)[d]` | R9 |
| double the directory | `DoubleInv(st); s1 := St(st.gd + 1, Double(st.dir, st.gd), st.buckets);` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

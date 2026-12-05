# E119 · Detect a torn page by sector stamps: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `bool`, `u32`, `Vec` and its view
`v@`, `Seq`, `spec fn`. **New here:** `Ghost` parameters that carry a crash scenario, a `bool`
equal to a `forall` over a fixed range, sequence extensionality (`=~=`) where Verus does not apply
it by itself, and a case split on a ghost value in a `proof { }` block. This topic's torn-write
model (`torn(old, new, mask)`) and its per-sector stamps are introduced here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E119` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `r == (forall … )` | some instance of the `forall` is not covered by the exec tests | a test for that instance (R2) |
| postcondition not satisfied on an `r <==> s == t` clause, tree `… == … ✘` with sequences | the sequences were never compared element by element: inside `<==>` Verus does not do it by itself | `assert(r ==> s =~= t);`, or a case split with one `=~=` per case (R3, R4) |
| assertion failed on `assert(s =~= t);` | some element differs as far as the verifier knows: a fact the comparison needs is missing | the test or `requires` that pins that element down (R2) |
| cannot access spec-mode place in executable context | exec code read a `Ghost` parameter (`let h = g;`) | compare exec data instead (R1) |
| error[E0608]: cannot index into a value of type `vstd::seq::Seq<bool>` | exec code indexed a ghost `Seq`, as in `if mask[0]` outside `proof { }` | move the `if` into `proof { }` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | look at the `✘` part only |

In the tree a parameter `x` appears as `old(x)`, ghost ones included, so the exercise's ghost
page `old` shows up as `old(old)`. `v[k]` is `v.view().index(k)`.

---

## Part 1 · `is_whole`

Statement: the model is torn-page detection by per-sector stamps, with no checksums. A **page** is
4 **sectors**, each a pair `(stamp: u8, payload: u64)`, so a page is a `Seq<(u8, u64)>` of length 4
and `p[i].0` is sector `i`'s stamp. A page is **stamped `g`** (`stamped(p, g)`) when all 4 stamps
equal `g`: `g` is the page's write **generation**. A write over a page stamped `g` writes 4
sectors, all stamped `g + 1`. One sector is written atomically, but a crash in the middle of the
page write leaves a **torn** page, `torn(old, new, mask)`: sector `i` holds `new[i]` where the
`mask: Seq<bool>` has `mask[i]` true and `old[i]` where it is false. Any mask of 4 bools can happen.
On restart the reader sees only the page `p`; `old`, `new`, `mask` and `g` are `Ghost` parameters,
the crash scenario the spec quantifies over. `uniform(p)` says all 4 stamps equal `p[0]`'s. Return
`r == uniform(p)` and prove `r <==> (p == old || p == new)`: equal stamps exactly when the page is
whole, either version. `g < 255` keeps `g + 1` inside a `u8`, so a stamp never wraps to `old`'s.

### Data the code cannot read

**R1 · a `Ghost(s): Ghost<T>` parameter** changes the **context**: `s` is a spec value, usable in
`requires`, `ensures` and proof code, but not in exec code (reading it there is the compile error
"cannot access spec-mode place in executable context"). A `requires` links it to exec data: without
`v@ == s`, `s` is an arbitrary sequence and `v[0]` says nothing about `s[0]`. Placeholders:
`v: &Vec<u32>` of length 3 and a ghost `s: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| off R1 `v@ == s,` | ✗ postcondition `x == s[0],` |
| probe `assert(v[0] == s[0]);` | ✓ known |

In the exercise, `p@ == torn(old, new, mask)` is that link. The code compares stamps with one
another, never with `g`, which is ghost (as it is for a real reader after a crash).

### All stamps equal

**R2 · `ensures r == (forall|i: int| 0 <= i < 3 ==> …)`** on a `bool` result adds a **goal** that
the verifier proves instance by instance: over a fixed small range it checks `i = 0, 1, 2` against
what the exec tests established. So every instance needs a test. Drop one and `r` can be true while
the `forall` is false. Comparing neighbours works as well, since equality chains. Placeholders:
`v: &Vec<u32>` of length 3.

| Experiment | Verifier |
|---|---|
| probe `return v[0] == v[1] && v[1] == v[2];` | ✓ known |
| off R2 `v[0] == v[1] &&` | ✗ postcondition `r == (forall\|i: int\| 0 <= i < 3 ==> #[trigger] v[i] == v[0]),` · ✘ `old(v).view().index(i) == old(v).view().index(0)` |

The exercise's `uniform` is the same shape over 4 sectors and the stamp field `.0`.

### Which page it is

**R3 · `assert(s =~= t);`** changes the **context**: Verus compares the two sequences element by
element (extensionality), and afterwards `s == t` is known. It does that by itself only when the
`==` is written directly in an `assert` or an `ensures` (also under `&&`, `||`, `==>`). Inside
`<==>`, and inside a spec fn's body, it does not. So `ensures r <==> v@ == w@` needs the step even
though the code compared every element. Placeholders: `v w: &Vec<u32>` of length 3.

| Experiment | Verifier |
|---|---|
| probe `assert(r ==> v@ == w@);` | ✓ known |
| off R3 `assert(r ==> v@ =~= w@);` | ✗ postcondition `r <==> v@ == w@,` · ✘ `old(v).view() == old(w).view()` |

The probe shows that writing `==` in an `assert` is enough too: there Verus compares element by
element. `=~=` says so explicitly, and it works in every position.

**R4 · `proof { if c { … } else { … } }`** in an exec fn changes the **context** of each branch: the
then branch knows `c`, the else branch knows `!c`. When `c` is ghost, the `if` must sit in a
`proof { }` block. Each branch then asserts the fact its case gives. Placeholders: the guide's
`spread(a, b, sel)`, 3 servers holding copies after an update from `a` to `b` reached the servers
with `sel[i]` true, and `settled(s, a, b)`, "the servers hold all of `a` or all of `b`". The update
is all-or-nothing (`sel[0] == sel[1] == sel[2]`), so `sel[0]` decides the rest.

| Experiment | Verifier |
|---|---|
| probe `assert(sel[2]);` | ✓ known |
| off R4 `assert(spread(a, b, sel) =~= b);` | ✗ postcondition `settled(spread(a, b, sel), a, b),` |
| off R4 `assert(spread(a, b, sel) =~= a);` | ✗ postcondition `settled(spread(a, b, sel), a, b),` |

The exercise combines the four: compare the stamps of the exec page (R1, R2); then, when `r` is
true, split on the ghost `mask[0]` (R4). If `mask[0]`, sector 0 is `new`'s and stamped `g + 1`, so
all 4 stamps are `g + 1`, which no sector of `old` carries, so every sector is `new`'s:
`p@ =~= new` (R3). Otherwise `p@ =~= old` the same way. When `r` is false the verifier needs
nothing: a whole page has equal stamps.

## Traps

- **The reader does not know `g`.** `g` is a `Ghost` parameter (R1), and after a real crash nobody
  has it either. Compare the stamps with one another.
- **Every stamp needs a test** (R2). With only 3 of the 4 sectors compared, `r` can be true on a
  torn page, and the `=~=` asserts fail ("assertion failed").
- **The `<==>` clause is not proved element by element by itself** (R3). With no assert that
  compares `p@` with a whole page, the second `ensures` is "postcondition not satisfied". (An
  `assert(p@ == new);` also works, as R3's probe shows: there the `==` is written in the assert.)
- **One branch is not enough** (R4). Asserting only `p@ =~= new` covers the crash where sector 0
  was rewritten; the crash where it was not needs `p@ =~= old`.
- **`if mask[0]` in exec code does not compile** (E0608, "cannot index into a value of type
  `vstd::seq::Seq<bool>`"): the mask is ghost. Put the split in `proof { }` (R4).
- **`g < 255` keeps the model honest**: the spec adds `g + 1` as an `int`, and at `g = 255` no
  `u8` stamp equals 256. A real 8-bit counter wraps to 0, which still differs from 255: what the
  detection needs is that `old`'s stamps and `new`'s stamps differ.
- **A shorter proof also verifies**: `assert(r ==> (p@ =~= old || p@ =~= new));` lets the solver do
  the case split. The split on `mask[0]` is the reason it is true, written out.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a spec value passed to an exec fn | `fn f(v: &Vec<u32>, Ghost(s): Ghost<Seq<u32>>) requires v@ == s` | R1 |
| a `bool` that is "all entries equal" over a fixed range | one exec test per entry, joined by `&&` | R2 |
| prove `s == t` for sequences where Verus does not compare them itself | `assert(s =~= t);` | R3 |
| a `bool` result `<==>` a sequence equality | `assert(r ==> s =~= t);` before returning | R3 |
| branch on a ghost value in exec code | `proof { if c { assert(…); } else { assert(…); } }` | R4 |
| a torn page (topic model) | `torn(old, new, mask)`: sector `i` is `new[i]` if `mask[i]`, else `old[i]` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

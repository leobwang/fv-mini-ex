# E097 · Move a permission between keys: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, the spec type `Map<K, V>`
with `m.contains_key(k)`, `m[k]`, `m.remove(k)` and `m.insert(k, v)`, `&mut` parameters with
`old(x)` (on entry) and `final(x)` (on return). E071 (*Tracked map of tokens*): tracked values,
`let tracked`, `tracked_remove` and `tracked_insert` on a tracked map. **New here:** a token made
unforgeable by module privacy; a whole-map postcondition `*final(m) == …`; a conditional take into
a tracked `Option` returned to the caller; `tracked_insert` overwriting, and why the spec must
make a displaced token come back.

**The model.** A permission is a **tracked** value: it exists only for the verifier (it is erased
from compiled code), proofs can move it, and nothing can copy it. `pages::Perm` adds one more
rule. Its field `frame` is private to `mod pages`, and the module exports no function that returns
a `Perm`, so code outside the module cannot make one:

| Fact | Consequence |
|---|---|
| `pages::Perm { frame: 0 }` outside `mod pages` is rejected | every `Perm` you hold came out of `m` |
| `p.frame()` is a `closed spec fn` | outside the module nothing about a `Perm`'s field is known; the spec compares whole `Perm`s |
| a tracked value can be dropped (used at most once, not exactly once) | a permission that is removed and never put back vanishes without a compile error; only the `ensures` notice |

The third fact is why `rekey` returns `evicted`: `tracked_insert` at an occupied key silently drops
the permission that was there, and the spec makes it come back to the caller instead.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E097` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `*final(m) == …` | the map at the return is not that map: a permission was not put back, or was put at the wrong key | the missing `tracked_insert` (R1) |
| postcondition not satisfied on `… ==> evicted == Some(old(m)[to])` only | the old permission at `to` was overwritten (dropped) instead of handed back | take it out first, into the result (R2, W1) |
| precondition not satisfied, on a `tracked_remove(k)` line | `k` is not known to be a key of the map at that point | remove only inside `if m.contains_key(k)` (R2) |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for that function; more clauses may be unproved | fix the listed ones and rerun |
| disallowed: constructor for an opaque datatype | code outside `mod pages` tried to build a `Perm` | take the permission out of `m` instead |
| The result of `final` must be dereferenced | a clause compares `final(m)` itself: write `*final(m)` for the whole map | `*final(m) == …` |
| cannot move out of a shared reference (E0507) | `*m.tracked_borrow(k)` tried to copy a permission out of a borrow | `tracked_remove` moves it out |

The ✔/✘ trees print the map this way:

| The tree shows | It means |
|---|---|
| `mut_ref_future(old(m))`, `mut_ref_current(old(m))` | `*final(m)` and `old(m)` |
| `m.dom().to_iset().contains(k)` | `m.contains_key(k)` |
| `old(k)`, `old(b)` for a by-value parameter | `k`, `b` as passed in |
| `A =~= B ✘` followed by `datatype is opaque here` | a failed `==` between maps, compared key by key; the note is not a separate error |

---

## Part 1 · `rekey`

Statement: `m` maps virtual page numbers to permissions. Move the permission at `from` to the
different key `to`, so that `*final(m)` is `old(m)` without `from` and with `to` mapped to the
permission that was at `from`. If `to` already held a permission, return it as
`evicted == Some(old(m)[to])`; otherwise `evicted is None`.

**R1 · `let tracked t = m.tracked_remove(k);` and `m.tracked_insert(k, t);`** change the
**context**, and a whole-map `ensures *final(m) == …` reads them as spec map operations. After
`tracked_remove` (which requires `m.contains_key(k)`), `*m` is the previous `m.remove(k)` and `t` is
the value that was at `k`. After `tracked_insert`, `*m` is the previous `m.insert(k, t)`. Inside the
body `*m` is the map as it stands. A whole-map clause pins every key at once: what was removed,
what was added, and that nothing else changed. Placeholders: `m: &mut Map<nat, desk::Pass>`, a fresh
pass `fresh`, a slot `k` that is in `m`.

| Experiment | Verifier |
|---|---|
| probe `assert(*m == old(m).remove(k));` | ✓ known |
| probe `assert(!m.contains_key(k));` | ✓ known |
| off R1 `m.tracked_insert(k, fresh);` | ✗ postcondition `*final(m) == old(m).insert(k, fresh),` · ✘ `(mut_ref_future(old(m))) =~= (mut_ref_current(old(m))).insert(old(k), old(fresh))` |

Without the insert, `fresh` is dropped with no compile error: only the postcondition notices.

**R2 · a conditional take into a tracked `Option`** changes the **context**.
`let tracked mut o: Option<desk::Pass> = None;` starts the result, and
`if m.contains_key(k) { o = Some(m.tracked_remove(k)); }` fills it only when the key is there. Proof
code may branch on a spec condition, and inside the branch the condition is known: exactly
`tracked_remove`'s precondition. A result `-> (tracked o: Option<desk::Pass>)` hands the value to the
caller, whose `ensures` say which case happened (`o == Some(..)`, `o is None`). Placeholders: as
R1, with `k` possibly absent.

| Experiment | Verifier |
|---|---|
| probe `let tracked x = m.tracked_remove(k);` | ✗ precondition `let tracked x = m.tracked_remove(k);` · ✗ postcondition `old(m).contains_key(k) ==> o == Some(old(m)[k]),` |
| probe `assert(m.contains_key(k));` | ✓ known |
| off R2 `o = Some(m.tracked_remove(k));` | ✗ postcondition `*final(m) == old(m).remove(k),` · ✗ postcondition `old(m).contains_key(k) ==> o == Some(old(m)[k]),` · ✘ `(mut_ref_future(old(m))) =~= (mut_ref_current(old(m))).remove(old(k))` |

The first probe removes `k` before the `if`, where `k` may be absent: the precondition fails. The
second is inside the branch, where `m.contains_key(k)` is known. With R2 off, Verus also prints
"not all errors may have been reported" for `r2_take`.

### Worked combination

**W1 · R2 + R1:** install the pass `b` at slot `k`, handing back the pass that was there, if any:
take first (R2), then insert (R1). `tracked_insert` overwrites, so without the take the old pass
vanishes with no error, and only the clause about `prev` notices.

| Experiment | Verifier |
|---|---|
| off W1 `prev = Some(m.tracked_remove(k));` | ✗ postcondition `old(m).contains_key(k) ==> prev == Some(old(m)[k]),` · ✘ `prev =~= Some((mut_ref_current(old(m))).index(old(k)))` |
| off W1 `m.tracked_insert(k, b);` | ✗ postcondition `*final(m) == old(m).insert(k, b),` · ✘ `(mut_ref_future(old(m))) =~= (mut_ref_current(old(m))).insert(old(k), old(b))` |

The first row is the lesson: the map clause still holds without the take, because the insert put
`b` at `k` either way. The exercise is W1 at `to`, with the permission taken from `from` (R1) as
the value inserted.

## Traps

- **You cannot make a `Perm`.** `pages::Perm { frame: 0 }` outside the module gives "disallowed:
  constructor for an opaque datatype". Every permission in the result must come out of `m`.
- **`tracked_insert` overwrites, and the old value is dropped silently.** Without the take at `to`
  (R2), the map clause still verifies; only the `evicted == Some(old(m)[to])` clause fails.
- **`tracked_remove` needs the key.** Taking at `to` without `if m.contains_key(to)` gives
  "precondition not satisfied" at that call, and the `evicted is None` clause fails too.
- **A forgotten insert still compiles.** The permission from `from` is dropped (tracked values are
  affine); only the `*final(m) == …` clause fails.
- **`*final(m)`, not `final(m)`.** A clause comparing `final(m)` with a map is rejected: "The result
  of `final` must be dereferenced". Inside the body, the current map is `*m`.
- **A borrow is not a copy.** `m.tracked_insert(to, *m.tracked_borrow(from))` is E0507, "cannot move
  out of a shared reference". Move the permission with `tracked_remove`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an unforgeable tracked token | `pub mod t { pub tracked struct Tok { ghost f: nat } }`: private field, no constructor exported | |
| spec access to a private field | `impl Tok { pub closed spec fn f(self) -> nat { self.f } }` | |
| take the value at `k` out of a tracked map | `let tracked t = m.tracked_remove(k);` (requires `m.contains_key(k)`) | R1 |
| put a tracked value into a tracked map | `m.tracked_insert(k, t);` (overwrites, dropping any value at `k`) | R1 |
| state the whole map at the return | `ensures *final(m) == old(m).remove(j).insert(k, v)` | R1 |
| the current map inside the body | `*m` | R1 |
| take a value only if the key is there | `let tracked mut o: Option<T> = None; if m.contains_key(k) { o = Some(m.tracked_remove(k)); }` | R2 |
| return a tracked value that may be absent | `-> (tracked o: Option<T>)` with `ensures o == Some(..)` / `o is None` | R2 |
| replace a value, handing the old one back | take (R2), then `tracked_insert` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

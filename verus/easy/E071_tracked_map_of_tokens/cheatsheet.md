# E071 · Tracked map of tokens: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, the spec type
`Map<K, V>` with `m.dom()` (its set of keys) and `m[k]`. E040 (*Ghost argument*): ghost values exist
only in proofs. E024/E057: `&mut` parameters with `old(x)` (on entry) and `final(x)` (on return).
**New here:** tracked values (`tracked` parameters, `let tracked`) and the tracked `Map` methods
`tracked_remove` and `tracked_insert`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E071` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | the map at the end is not the one the clause describes: a token was not put back, or was put at the wrong key | the missing `tracked_insert` (R1) |
| precondition not satisfied, on a `tracked_remove(k)` line | `k` is not known to be a key of the map at that point (it was never there, or was already removed) | remove each key once; for two keys, `requires` that they differ (W1) |
| expression has mode spec, expected mode proof | a ghost value was given where a tracked one is needed: the token was bound with a plain `let`, or the map was assigned a spec value such as `m.remove(k)` | `let tracked t = …;` and the `tracked_*` methods (R1) |
| cannot borrow `*m` as mutable more than once at a time | two `tracked_*` calls on `m` were nested, `m.tracked_insert(k, m.tracked_remove(j))` | bind the token first: `let tracked t = m.tracked_remove(j);` (R1) |

A failing domain clause such as `final(m).dom() == …` shows a ✔/✘ tree with one line:
`(mut_ref_future(old(m))).dom() =~= … ✘`. There `mut_ref_future(old(m))` is `final(m)` and
`mut_ref_current(old(m))` is `old(m)`; Verus compares the two key sets element by element (`=~=`).

---

## Part 1 · `move_token`

Statement: `m` is a tracked map from `int` keys to tokens `Tok`; `from` is a key of `m` and `to` is
not. Afterwards the keys are `old(m).dom()` minus `from` plus `to`, `final(m)[to] == old(m)[from]`,
and every other key `k` of `old(m)` has `final(m)[k] == old(m)[k]`.

### Moving a tracked value

**R1 · `let tracked t = m.tracked_remove(k);` and `m.tracked_insert(k, t);`** change the
**context**. A tracked value (a `tracked struct`, or a `tracked` parameter) exists only in proofs,
like a ghost value, but it cannot be copied: it is used at most once. A tracked map holds such
values, so it cannot be changed by assigning a spec value (`m.remove(k)`, `m.insert(k, v)` build a
new ghost map). It changes only through its tracked methods. After `tracked_remove(k)`, `m` is
`old(m)` without `k` and the returned `t` is `old(m)[k]`; the call requires `k` in `m.dom()`, so
the same token cannot be taken twice. After `tracked_insert(k, t)`, `m` maps `k` to `t` (any earlier
value at `k` is overwritten) and `t` is used up. The binding must be `let tracked`: a plain `let`
in proof code makes a ghost value. A tracked value may be dropped, so leaving out an insert compiles
and only the `ensures` notice the lost token. Placeholders: `Ticket` (a tracked struct with a ghost
`seat: nat`), `m: Map<nat, Ticket>`, a seat `s`, a new ticket `fresh`.

| Experiment | Verifier |
|---|---|
| probe `assert(!m.dom().contains(s));` | ✓ known |
| probe `assert(t == old(m)[s]);` | ✓ known |
| probe `let tracked again = m.tracked_remove(s);` | ✗ precondition `let tracked again = m.tracked_remove(s);` |
| off R1 `m.tracked_insert(s, fresh);` | ✗ postcondition `final(m).dom() == old(m).dom(),` · ✗ postcondition `final(m)[s] == fresh,` · ✘ `(mut_ref_future(old(m))).dom() =~= (mut_ref_current(old(m))).dom()` |
| probe `assert(m[s] == fresh);` | ✓ known |

### Worked combination

**W1 · R1 twice:** swap the tickets of two different seats `a` and `b`. Take both tickets out, each
with its own `let tracked`, then put each back at the other seat. Removing `a` does not touch `b`
(`a != b`), so the second `tracked_remove` still has its precondition. The other seats keep their
tickets with no extra step: the `Map` facts about `remove` and `insert` say so.

| Experiment | Verifier |
|---|---|
| probe `assert(m.dom().contains(b));` | ✓ known |
| off W1 `m.tracked_insert(a, tb);` | ✗ postcondition `final(m).dom() == old(m).dom(),` · ✗ postcondition `final(m)[a] == old(m)[b],` · ✘ `(mut_ref_future(old(m))).dom() =~= (mut_ref_current(old(m))).dom()` |
| off W1 `m.tracked_insert(b, ta);` | ✗ postcondition `final(m).dom() == old(m).dom(),` · ✗ postcondition `final(m)[b] == old(m)[a],` · ✘ `(mut_ref_future(old(m))).dom() =~= (mut_ref_current(old(m))).dom()` |
| probe `assert(forall\|k: nat\| old(m).dom().contains(k) && k != a && k != b ==> m[k] == old(m)[k]);` | ✓ known |

The exercise needs R1 once: one remove and one insert.

## Traps

- **A plain `let` makes a ghost copy.** `let t = m.tracked_remove(from);` compiles, but putting `t`
  back fails with "expression has mode spec, expected mode proof". Write `let tracked t`.
- **The two calls cannot be nested.** `m.tracked_insert(to, m.tracked_remove(from))` borrows `m`
  mutably twice; the borrow checker rejects it. Bind the token in between.
- **Spec map operations do not change a tracked map.** `*m = m.remove(from).insert(to, m[from]);`
  is rejected with the same mode error: a ghost map cannot become a tracked one.
- **A dropped token is not an error by itself.** Removing the token and forgetting the insert
  compiles; the domain clause and `final(m)[to] == old(m)[from]` then fail.
- **A look-alike token cannot be made.** `Tok`'s field is private to the module `token`, so
  `let tracked z = Tok { … };` in your proof is rejected ("constructor for an opaque datatype"). With
  a public field you could build a second token equal to the first and insert that one instead. A
  token that stands for a unique right needs this protection.
- **`tracked_insert` overwrites.** Inserting at a key that already holds a token silently drops the
  old one; the `requires` that `to` is unused rules this out here.
- **The frame clause is free.** The third `ensures` (every other key unchanged) needs no step: the
  Map facts about `remove` and `insert` give it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a tracked parameter (a value only proofs can use, never copied) | `proof fn f(tracked t: T)`, `tracked m: &mut Map<K, V>` | |
| take the value at `k` out of a tracked map | `let tracked t = m.tracked_remove(k);` (requires `m.dom().contains(k)`) | R1 |
| put a tracked value into a tracked map | `m.tracked_insert(k, t);` (overwrites any value at `k`) | R1 |
| move a value from key `j` to key `k` | remove into a `let tracked`, then insert; never nested | R1, W1 |
| an empty tracked map | `let tracked mut m = Map::tracked_empty();` | |
| read a value without removing it | `let tracked r = m.tracked_borrow(k);` (a tracked `&V`) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# E073 · Ghost variable pair: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `&mut` parameters with `old(x)`
(the value at the start) and `final(x)` (the value at the end). E040 (*Ghost argument*): `Ghost<T>`.
E071 (*Tracked map of tokens*): `tracked` parameters and `let tracked`, values that exist only in
proofs but cannot be copied. **New here:** the ghost resource pair
`vstd::resource::ghost_var::{GhostVarAuth, GhostVar}`: `new`, `id`, `@`, `agree`, `update`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E073` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | the context at the end does not imply that clause: usually a fact about one half was never carried over to the other | `agree` (R2) to read, `update` (R3) to write |
| precondition not satisfied at an `agree` or `update` call, `note: failed precondition` pointing into `ghost_var.rs` | the verifier does not know that the two halves have the same id | pass halves of the same ghost variable, and have that id equality in `requires` |
| `datatype is opaque here` under a ✔/✘ line | `id()` and `@` are closed spec fns of vstd: the verifier knows them only through vstd's `requires`/`ensures` | nothing to unfold: use `new`, `agree`, `update` |
| assertion failed | the asserted fact is not known there | the step that would supply it |

In the trees `x@` is `x.view()`. For an `&mut` parameter, `mut_ref_current(old(x))` is `old(x)` (the
value at the start) and `mut_ref_future(old(x))` is `final(x)` (the value at the end). `old(v)` for a
plain parameter `v` is just `v`.

---

## Part 1 · `peek`

Statement: `auth: &GhostVarAuth<int>` and `frag: &GhostVar<int>` are the two halves of one ghost
variable (`auth.id() == frag.id()`), and `frag@ > 0`. Prove `auth@ > 0`. Both halves are borrowed
read-only.

### The pair

**R1 · `GhostVarAuth::<T>::new(v)`** changes the **context**: it returns a tracked pair
`(auth, frag)`, the two halves of one fresh ghost variable, with `auth.id() == frag.id()`,
`auth@ == v` and `frag@ == v`. `auth` is the **authority** half and `frag` the **fragment** half;
`x.id()` is a `Loc`, an abstract name for the variable, and `x@` is the value that half reports.
The id is the only link between the halves. Two halves from different calls of `new` have ids the
verifier knows nothing about, even when their values agree. Later topics keep the authority inside
a lock or an invariant and hand the fragment to a thread. Placeholders: a pair `p` from `new(0)`,
then a second pair `p` from `new(v)` that shadows it.

| Experiment | Verifier |
|---|---|
| probe `assert(p.0.id() == p.1.id() && p.0@ == 0 && p.1@ == 0);` | ✓ known |
| off R1 `let tracked p = GhostVarAuth::<int>::new(v);` | ✗ postcondition `r.0@ == v,` · ✗ postcondition `r.1@ == v,` · ✘ `r.0.view() == old(v)` |
| probe `let tracked p = (p.0, GhostVarAuth::<int>::new(v).1);` | ✗ postcondition `r.0.id() == r.1.id(),` · ✘ `r.0.id() == r.1.id()` |

The last probe returns an authority and the fragment of a *different* fresh pair: both values are
`v`, but the ids are not known to be equal.

### Reading the shared value

**R2 · `a.agree(f);`** changes the **context**: it requires `a.id() == f.id()` (a goal at the call)
and then adds `a@ == f@`. It takes both halves by shared reference, so it only reads. Without it, a
fact about `f@` says nothing about `a@`. Placeholders: `a: &GhostVarAuth<int>`,
`f: &GhostVar<int>` with the same id and `f@ == 10`, and `g: &GhostVar<int>` with an unknown id.

| Experiment | Verifier |
|---|---|
| probe `assert(a@ == 10);` | ✗ unknown |
| off R2 `a.agree(f);` | ✗ postcondition `2 * a@ == 20,` |
| probe `a.agree(g);` | ✗ precondition `a.agree(g);` |

## Part 2 · `bump`

Statement: with `auth` and `frag` borrowed mutably and the same id, add one to the shared value:
at the end both ids are unchanged, `auth` holds `old(frag)@ + 1` and `frag` holds `old(auth)@ + 1`.

### Writing the shared value

**R3 · `a.update(f, x);`** changes the **context**: it requires `old(a).id() == old(f).id()` and
then gives, at once, `a@ == x` and `f@ == x`, with both ids unchanged. Its `ensures` **also** say
the values before the call were equal: `old(a)@ == old(f)@`. Only `update` changes the value, and
it takes both halves as `&mut`, so neither half can change the value without the other.
Placeholders: `a: &mut GhostVarAuth<int>`, `f: &mut GhostVar<int>`, new value `0`.

| Experiment | Verifier |
|---|---|
| probe `assert(a@ == f@);` | ✗ unknown |
| off R3 `a.update(f, 0);` | ✗ postcondition `final(a)@ == 0,` · ✗ postcondition `final(f)@ == 0,` · ✘ `(mut_ref_future(old(a))).view() == 0` · ✘ `(mut_ref_future(old(f))).view() == 0` |
| probe `assert(old(a)@ == old(f)@);` | ✓ known |

The first probe sits before the update and fails; the last sits after it and passes, with no
`agree` anywhere.

### Worked combinations

**W1 · R2 + R3:** copy one ghost variable (`a`, `f`, read-only) into another (`b`, `g`). `agree`
turns what the fragment `f` reports into a fact about `a`; `update` writes `f@` into both halves of
the second variable. Here `agree` **is** needed: nothing is written to `a` or `f`, so no `update`
reports their agreement.

| Experiment | Verifier |
|---|---|
| off W1 `a.agree(f);` | ✗ postcondition `final(b)@ == a@,` · ✘ `(mut_ref_future(old(b))).view() == old(a).view()` |
| off W1 `b.update(g, f@);` | ✗ postcondition `final(b)@ == a@,` |

The exercise needs R2 alone for `peek` (read-only halves) and R3 alone for `bump`.

## Traps

- **The halves are linked only by their id** (R1). A fragment from another pair can hold the same
  value and still be useless: `agree` and `update` require equal ids (R2's `a.agree(g)` probe).
- **`peek` cannot use `update`**: its halves are shared references, and `update` needs `&mut`.
  Only `agree` connects them there (R2).
- **`bump` does not need `agree`** (R3). `update`'s `ensures` already contain `old(a)@ == old(f)@`,
  so the clause `final(frag)@ == old(auth)@ + 1` follows from the update alone. Writing
  `auth.agree(frag);` first also verifies, and so does `auth.update(frag, auth@ + 1)`: the checker
  cannot force an `agree` here. `peek` is the half that forces it.
- **The id clauses of `bump` pass with an empty body**: nothing changed. Only the two value clauses
  fail, and only a call to `update` can change a value.
- **`final(x)` must be dereferenced**: in your own helper lemmas, `ensures final(a) == old(a)` is
  rejected with "The result of `final` must be dereferenced". Write `final(a)@`, `final(a).id()`
  or `*final(a)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fresh ghost variable with value `v` | `let tracked p = GhostVarAuth::<int>::new(v);` (`p.0` authority, `p.1` fragment) | R1 |
| the two halves belong together | `a.id() == f.id()` (in `requires`) | R1 |
| the value one half reports | `a@`, `f@` | R1 |
| learn `a@ == f@` (read only) | `a.agree(f);` | R2 |
| set both halves to `x` | `a.update(f, x);` (both `&mut`) | R3 |
| the values before an update were equal | nothing: `update` ensures `old(a)@ == old(f)@` | R3 |
| copy one ghost variable into another | `a.agree(f); b.update(g, f@);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

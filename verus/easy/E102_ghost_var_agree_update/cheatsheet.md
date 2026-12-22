# E102 · Ghost view: agree, then update: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, tuples, `if`, `&mut` parameters with
`old(x)` (the value at the start) and `final(x)` (the value at the end). E071 (*Tracked map of
tokens*): `Tracked<T>` holds a proof-only value that cannot be copied; for `t: Tracked<T>`, `t@` is
the `T` inside. E073 (*Ghost variable pair*): the two halves `GhostVarAuth<int>` (authority) and
`GhostVar<int>` (fragment), `id()`, `@`, `agree`, `update`. **New here:** an authority that arrives
inside an owned pair, as it does when a lock hands over what it protects; `agree` on a path where
nothing is written; `update` on only one path.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E102` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | on some path, the context at the end does not imply that clause | for a clause about the fragment's old value: `agree` (R2); for one about its new value: `update` on that path (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| possible arithmetic underflow/overflow | an exec `-` may go below 0 | subtract only where a test has shown it is safe |
| cannot call function `…::agree` with mode proof | a proof fn is called directly in exec code | put the call in `proof { … }` |
| assertion failed | the asserted fact is not known there | the step that would supply it |

In the trees `x@` is `x.view()`, and `r.1.1.view()` is `r.1.1@@` (the tree leaves out the `Tracked`
wrapper). For an `&mut` parameter, `mut_ref_current(old(x))` is `old(x)` and
`mut_ref_future(old(x))` is `final(x)`. `old(v)` for a plain parameter `v` is just `v`.

---

## Part 1 · `withdraw`

Statement: you own `p = (balance, Tracked(auth))`, the payload of a lock you hold. `lock_inv(p, id)`
says that `auth` has the id `id` and that `auth@` is the balance. `view` is your fragment of the same
ghost variable. Return `(ok, new payload)`: `ok` is true exactly when `view@` covered `amt`, `view@`
goes down by `amt` exactly when `ok`, and the new payload satisfies `lock_inv` again.

### The payload

**R1 · `let (n, Tracked(mut a)) = p;`** changes the **context**: it takes an owned pair apart. `n`
is an ordinary exec value. `a` is a proof-only variable that the function now owns, so a `proof { }`
block can update it. What was known about `p.0` and `p.1@` is known about `n` and `a`. The other
direction, `(e, Tracked(a))`, builds a pair again and gives `a` away. Placeholders:
`p: (u32, Tracked<GhostVarAuth<int>>)` with `p.1@@ == p.0`, and a fragment `f` with the same id. The
guide returns a pair holding `7`, so `a@` must become `7` too.

| Experiment | Verifier |
|---|---|
| probe `assert(a@ == n && a.id() == p.1@.id());` | ✓ known |
| off R1 `proof { a.update(f, 7); }` | ✗ postcondition `q.1@@ == q.0,` · ✘ `q.1.view() == q.0` |

### Connecting the balance with the view

**R2 · `proof { a.agree(f); }`** in an exec fn changes the **context**: `a@ == f@` becomes known (the
call requires equal ids). Exec code cannot read `f@`. It can read `n`, and `a@ == n` is given, so
after the `agree` a test on `n` answers a question about `f@`. Placeholders: `n: u32`, shared borrows
`a` and `f` with the same id, and `a@ == n`.

| Experiment | Verifier |
|---|---|
| probe `assert(f@ == n);` | ✗ unknown |
| off R2 `proof { a.agree(f); }` | ✗ postcondition `b == (f@ > 100),` |
| probe `assert(f@ >= 0);` | ✓ known |

The first probe sits before the `agree`, the last one after it: `f@ >= 0` is now known because `n` is
a `u32`.

### Writing on one path only

**R3 · `a.update(f, x);`** inside one branch changes the **context** of that branch only. There both
halves hold `x`, and the values before the call are known to be equal (E073). In the other branch
nothing is written, and nothing about `a@ == f@` is known. An `if` inside an `ensures` clause covers
both paths: each path proves its own case. Placeholders: `reset: bool`, `a` and `f` borrowed mutably
with the same id.

| Experiment | Verifier |
|---|---|
| off R3 `proof { a.update(f, 0); }` | ✗ postcondition `final(f)@ == if reset { 0 } else { old(f)@ },` |
| probe `assert(old(a)@ == old(f)@);` | ✓ known |
| probe `assert(a@ == f@);` | ✗ unknown |

The first probe sits in the branch with the update, the second in the branch without it. That is why
a path that writes nothing needs R2.

### Worked combinations

**W1 · R1 + R2:** the payload holds a queue's length and its authority, and `f` is a read-only
fragment. Take the pair apart, agree, answer "is it empty?" from the length, and put the same pair
back.

| Experiment | Verifier |
|---|---|
| off W1 `proof { a.agree(f); }` | ✗ postcondition `r.0 == (f@ == 0),` |

The exercise is W1's shape with a test on the balance, plus an update (R3) on one of its two paths.

## Traps

- **`update` alone is not enough here.** It reports the old agreement only on the path that calls it
  (R3's probes). On the refusing path `false` must mean "`view@` did not cover `amt`", so that path
  needs `agree`. An `update` that writes `view@` back would also do it, but `agree` says what you mean.
- **Three things must move together** when you pay out: the balance in the returned payload, `auth@`
  and `view@`. One `update` moves the last two. Returning the old balance next to the updated
  authority breaks `lock_inv`.
- **Returning `p` after taking it apart** is E0382, "use of partially moved value: `p`": the authority
  has moved into your variable. Build the pair again with `Tracked(auth)`.
- **`p.1@.agree(view)`** is rejected: "expression has mode spec, expected mode proof". `@` gives a
  value to talk about, not the tracked value itself. Take the pair apart first (R1).
- **Testing `view@ >= amt` in the exec `if`** is E0308, "mismatched types": `view@` is an `int`, which
  exists only in spec code. Test the balance.
- **A fresh pair from `GhostVarAuth::new` cannot replace the update**: its id is not known to be the
  old one, so the two `id` conditions fail.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take a payload `(value, Tracked(authority))` apart | `let (n, Tracked(mut a)) = p;` | R1 |
| build a payload again | `(e, Tracked(a))` | R1 |
| use a proof fn in exec code | `proof { … }` | R2 |
| make a test on `n` say something about `f@` | `proof { a.agree(f); }` (with `a@ == n` known) | R2 |
| move both ghost halves on one path | `proof { a.update(f, x); }` inside that branch | R3 |
| state both outcomes in one clause | `final(f)@ == if c { … } else { old(f)@ }` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

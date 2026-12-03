# H002 · Mirror a rose tree: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `ensures`, `assert`, a lemma call; enums and
`match` in spec code (E023); recursive spec fns at fuel 1 (E009); induction with a `proof fn` that
calls itself (M005); mutually recursive spec fns over `nat` (M006).
**New here:** mutually recursive enums through `Box`; `decreases` on a datatype (structural
induction); a pair of mutually recursive lemmas; asserting a constructor term to unfold it one more
level; equality of enum values in a postcondition.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H002` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| recursive function must have a decreases clause | a `proof fn` calls itself (directly, or through its partner lemma) and has no `decreases`; nothing is verified | `decreases t,` (or `f,`, `a,`) between the `ensures` and the body (R1) |
| could not prove termination (on a lemma call) | the call's argument is not shown to be inside the lemma's `decreases` value | call on a value the `match` took out of the argument: `*kids`, `*t`, `*rest` (R1) |
| postcondition not satisfied | what the verifier knows at the end does not imply that clause | the missing step: a recursive call (R1, R2), a milestone call (W1), an unfolding assert (R3) |
| a ✔/✘ tree under `mirror_t(mirror_t(old(t))) == old(t)`, with lines such as `mirror_t(mirror_t(old(t))).1 == old(t).1 ✘` | a failed equality of enum values, split field by field: `.0`, `.1` are the fields (for `Node`, the `int` and the children), `is Nil` a constructor test | read the first ✘ line under the top line: it names the field that is not proved equal (here `.1`, the children); the deeper lines are the same failure one field further down |
| note: automatically chose triggers … low confidence | information, not an error; only the `verification results::` line counts | nothing |

In the trees `old(t)` is the argument `t` (a `proof fn`'s parameters never change).

---

## Part 1 · `lemma_mirror_t_size`

Statement: `size_t(mirror_t(t)) == size_t(t)`: mirroring keeps the number of nodes. `size_t` of a
node is 1 plus `size_f` of its children, and `size_f` adds up the sizes of a forest's trees.

This part also plans the four milestones at the end of `problem.rs` (`lemma_app_nil`,
`lemma_app_assoc`, `lemma_app_size`, `lemma_mirror_f_app`). `app(a, b)` is the forest of `a`'s
trees followed by `b`'s trees. Each milestone is an induction on its first forest `a` (R1): `app`
recurses on `a`, so `app(Cons(t, rest), b)` unfolds to `Cons(t, app(*rest, b))` and the recursive
call on `*rest` closes the gap. `Box` breaks the cycle between `Tree` and `Forest` and is
transparent in spec code: `*b` is the value inside `b`.

### Structural induction

**R1 · `decreases a` on a datatype, `match`, a call on `*rest`** changes the **goal list**. With
`decreases a` the lemma may call itself on any value stored inside `a`, such as `*rest` in the
`Arg` case; each such call adds its `ensures` at that value (the induction hypothesis). Inside a
`match` arm the verifier knows `a == Args::Arg(s, rest)`, so the spec fns applied to `a` unfold one
level. `Box` is transparent in spec code: `*rest` is the value inside the box. Placeholders:
`a: Args`, `t: Term`, the lemma `nums_a(snoc(a, t)) == nums_a(a) + nums_t(t)`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases a,` | ✗ termination `proof fn r1_nums_snoc(a: Args, t: Term)` |
| probe `assert(nums_a(a) == nums_t(*s) + nums_a(*rest));` | ✓ known |
| probe `r1_nums_snoc(a, t);` | ✗ termination `r1_nums_snoc(a, t);` |
| off R1 `r1_nums_snoc(*rest, t);` | ✗ postcondition `nums_a(snoc(a, t)) == nums_a(a) + nums_t(t)` |

The first row is Verus's "recursive function must have a decreases clause": the file is rejected
before anything is verified. The second probe calls the lemma on `a` itself, which is not smaller:
"could not prove termination".

### Two lemmas that call each other

**R2 · a pair of mutually recursive lemmas** changes the **goal list** of each. A fact about a
`Term` needs the same fact about its `Args`, and the `Args` fact needs it about the first `Term`
and the rest. Write one lemma per type, each with `decreases` on its own argument, and let each
call the other on the values inside its argument. Verus checks the termination of the pair
together: every call, in either direction, must be on a value inside the caller's argument.
Placeholders: `t: Term`, `a: Args`, `neg_t`/`neg_a` (every number negated), the facts
`nums_t(neg_t(t)) == nums_t(t)` and `nums_a(neg_a(a)) == nums_a(a)`.

| Experiment | Verifier |
|---|---|
| probe `assert(nums_t(neg_t(t)) == nums_a(neg_a(*args)));` | ✓ known |
| off R2 `r2_neg_nums_a(*args);` | ✗ postcondition `nums_t(neg_t(t)) == nums_t(t)` |
| off R2 `r2_neg_nums_t(*t);` | ✗ postcondition `nums_a(neg_a(a)) == nums_a(a)` |
| off R2 `r2_neg_nums_a(*rest);` | ✗ postcondition `nums_a(neg_a(a)) == nums_a(a)` |

The probe shows what the `Call` case reduces to after one unfolding: exactly the `Args` lemma at
`*args`. In the exercise, `size_t(mirror_t(t))` unfolds to `1 + size_f(mirror_f(*kids))` the same
way.

## Part 2 · `lemma_mirror_f_size`

Statement: `size_f(mirror_f(f)) == size_f(f)`. For `f = Cons(t, rest)`, `mirror_f(f)` is
`app(mirror_f(*rest), one)`, where `one` is the forest holding the single tree `mirror_t(*t)`.

### Unfolding a term that an unfolding produced

**R3 · `assert(nums_a(Args::End) == 0);`** changes the **context**. A recursive spec fn unfolds
**one** level on a term that appears in the proof. The terms that unfolding produces (here
`nums_a(Args::End)`, inside `nums_a` of a one-element list) are not unfolded again. Asserting their
value puts them in the proof, and then they unfold. Placeholders: `t: Term`, the one-element list
`Args::Arg(Box::new(t), Box::new(Args::End))`.

| Experiment | Verifier |
|---|---|
| probe `assert(nums_a(Args::Arg(Box::new(t), Box::new(Args::End))) == nums_t(t) + nums_a(Args::End));` | ✓ known |
| off R3 `assert(nums_a(Args::End) == 0);` | ✗ postcondition `nums_a(Args::Arg(Box::new(t), Box::new(Args::End))) == nums_t(t)` |

The probe is the one level Verus does by itself. In a `match` arm for `End` no assert is needed:
there `a == Args::End`, and `nums_a(a)` is a term of the proof that unfolds. The assert is needed
when the `End` (or `Nil`) term exists only inside an unfolding, as `size_f(Forest::Nil)` does inside
`size_f(one)`.

### Worked combination

**W1 · R1 + a lemma at computed arguments:** `nums_a(rev_a(a)) == nums_a(a)`, where `rev_a`
reverses the list by adding each first element at the end (`snoc`). In the `Arg(t, rest)` case,
`rev_a(a)` is `snoc(rev_a(*rest), *t)`: call R1's lemma at that list and that term, and the
induction hypothesis on `*rest`.

| Experiment | Verifier |
|---|---|
| probe `assert(nums_a(rev_a(a)) == nums_a(snoc(rev_a(*rest), *t)));` | ✓ known |
| off W1 `w1_rev_nums(*rest);` | ✗ postcondition `nums_a(rev_a(a)) == nums_a(a)` |
| off W1 `r1_nums_snoc(rev_a(*rest), *t);` | ✗ postcondition `nums_a(rev_a(a)) == nums_a(a)` |

The exercise's forest case has this shape, with `lemma_app_size` in place of R1's lemma, the tree
lemma for the first tree (R2), and R3's assert for the `Nil` inside `one`.

## Part 3 · `lemma_mirror_t_involutive`

Statement: `mirror_t(mirror_t(t)) == t`: mirroring twice gives back the tree. This is an equality
of enum values, not of numbers.

### Worked combination

**W2 · R1 + R2 on an equality of enum values:** `neg_t(neg_t(t)) == t` and
`neg_a(neg_a(a)) == a`. Two values of an enum are equal when they have the same constructor and
equal fields, and `Box::new(x) == Box::new(y)` when `x == y`; the pair's calls supply the equal
fields. A failure prints a long ✔/✘ tree over the fields (`.0`, `.1`) and constructors (`is Num`):
its top line is the whole equality, and the first ✘ line under it names the field.

| Experiment | Verifier |
|---|---|
| probe `assert(neg_t(neg_t(t)) == Term::Call(Box::new(neg_a(neg_a(*args)))));` | ✓ known |
| off W2 `w2_neg_neg_a(*args);` | ✗ postcondition `neg_t(neg_t(t)) == t` · ✘ `neg_t(neg_t(old(t))).0 == old(t).0` |
| off W2 `w2_neg_neg_t(*t);` | ✗ postcondition `neg_a(neg_a(a)) == a` · ✘ `neg_a(neg_a(old(a))).0 == old(a).0` |
| off W2 `w2_neg_neg_a(*rest);` | ✗ postcondition `neg_a(neg_a(a)) == a` · ✘ `neg_a(neg_a(old(a))).1 == old(a).1` |

`.0` is the first field (the `Box<Args>` of `Call`, the first argument of `Arg`), `.1` the second
(the rest of the list): the ✘ line names the field the missing call would have supplied.

## Part 4 · `lemma_mirror_f_involutive`

Statement: `mirror_f(mirror_f(f)) == f`. No new entry: the `Cons(t, rest)` case chains R2's pair
of calls, the milestone `lemma_mirror_f_app` at `(mirror_f(*rest), one)` (a call at computed
arguments, as in W1), and R3's assert twice. Written as equalities:

```
mirror_f(mirror_f(f)) == mirror_f(app(mirror_f(*rest), one))          // mirror_f unfolds
                      == app(mirror_f(one), mirror_f(mirror_f(*rest))) // lemma_mirror_f_app
                      == app(mirror_f(one), *rest)                     // this lemma on *rest
mirror_f(one)         == app(mirror_f(Forest::Nil), Cons(mirror_t(mirror_t(*t)), Nil))
                      == Cons(*t, Nil)        // R3: mirror_f(Forest::Nil); the tree lemma on *t
app(Cons(*t, Nil), *rest) == Cons(*t, app(Forest::Nil, *rest))   // R3: app(Forest::Nil, *rest)
                          == Cons(*t, *rest) == f
```

Removing any of the five lines (three calls, two asserts) gives "postcondition not satisfied" on
`mirror_f(mirror_f(f)) == f`.

## Traps

- **No `decreases`, no verification.** A lemma that calls itself, or calls its partner which calls
  it back, needs `decreases` on its datatype argument; otherwise Verus stops with "recursive
  function must have a decreases clause" and checks nothing.
- **Call on what the `match` took out**, `*kids`, `*t`, `*rest`: those are inside the argument.
  A call on the argument itself, or on a value computed from it such as `mirror_f(*rest)`, gives
  "could not prove termination" when the lemma calls itself. Milestones may be called at any
  arguments: they do not recurse into this lemma.
- **One level of unfolding.** `size_f(one)` becomes `size_t(mirror_t(*t)) + size_f(Forest::Nil)`,
  and `size_f(Forest::Nil)` stays folded (R3). The same holds for `mirror_f(Forest::Nil)` inside
  `mirror_f(one)` and for `app(Forest::Nil, *rest)` inside `app(Cons(*t, Nil), *rest)`.
- **The milestones are general on purpose.** `lemma_mirror_f_app` holds for every `b`, which is
  what lets its proof use itself on `(*rest, b)` and lets the involution use it at
  `(mirror_f(*rest), one)`. A version specialised to one-tree forests, `mirror_f(app(a, one))`, is
  also provable by induction on `a` and avoids `lemma_app_assoc`; either works.
- **Enum equality trees are long.** A failed `==` on trees prints one ✘ line per field and
  constructor test, many levels deep. The top line is the whole equality; the first ✘ line under
  it names the field (in `lemma_mirror_t_involutive`, `.1 == old(t).1`: the children, while `.0`,
  the `int`, is ✔). The fix is the call that proves that field equal.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a datatype | `decreases a,` then `match a { Nil => {}, Cons(_, rest) => { lemma(*rest, …); } }` | R1 |
| the value inside a `Box` | `*rest`; build one with `Box::new(x)` | R1 |
| a fact about trees that needs the same fact about forests | two lemmas, each with `decreases` on its argument, calling each other on `*kids`, `*t`, `*rest` | R2 |
| a spec fn at `Nil` that one unfolding produced | `assert(size_f(Forest::Nil) == 0);` (its value, stated) | R3 |
| a general lemma at the terms in the goal | `lemma_app_size(mirror_f(*rest), one);` | W1 |
| equality of enum values | the calls that make every field equal; the first ✘ line under the top line names the field | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# M262 · Merkle proof binding: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, pattern-matching definitions, `List`,
`induction`, `exact`, `simp`, anonymous constructors `⟨…⟩`. **New here:** *Merkle proofs* and *binding as
extraction*. A Merkle tree commits to many leaves with one root digest; a proof that a leaf is in the tree is
the list of sibling digests on the way up, each with a bit saying on which side the current node sits.
"Binding" means nobody can open the same root at the same position to two different leaves without
breaking a hash, even with sibling digests of their own choosing. With an uninterpreted hash there is no
probability: the theorem turns a forgery into an explicit collision. Technically: replacing expressions by
variables (`generalize`) so an induction can generalize them, inducting on one list while splitting the
other, substituting with an `rfl` pattern, splitting pairs and `Bool`s, and building `∃` witnesses by
hand. Core Lean only, no Mathlib.

The objects, all frozen in the spec:

- `H : α → α → α` hashes a (left, right) pair of child digests into the parent digest. `Lf : β → α` hashes
  a leaf value into a digest. Both are arbitrary functions: the theorem holds for every hash. Using a
  separate `Lf` models *domain separation*: leaf hashes and node hashes are computed differently.
- A step `(isRight, sib) : Bool × α`: `isRight = true` means the current node is the RIGHT child, so the
  parent is `H sib a`; `false` means it is the left child, parent `H a sib`.
- `root H a p`: start at digest `a`, apply the steps of `p` from the leaf up, return the top digest.
- `Collision H`: there are pairs `(x₁, y₁) ≠ (x₂, y₂)` with `H x₁ y₁ = H x₂ y₂`.
- `merkle_binding`: two proofs `p`, `q` at the same position (`hpos : p.map Prod.fst = q.map Prod.fst`:
  the same list of `isRight` bits, so also the same length; the siblings are free), `x ≠ y`, and
  `root H (Lf x) p = root H (Lf y) q` give `Collision H` or a leaf collision `∃ u v, u ≠ v ∧ Lf u = Lf v`.
  `hpos` is needed: without it a proof could be one level shorter, and a leaf digest `Lf x` could pose
  as an inner node `H (Lf y) s`, which is neither kind of collision.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: `walk f c ks`, a left fold of a list of
  naturals into the start value `c`, and lists of `(Nat × Bool)` pairs read with `List.map Prod.snd`.
  `walk` plays the role of `root` in W1, where two start values move up along two lists of the same
  length; `List.map Prod.snd` plays `hpos` (R8, R9, W2); the toy `g` plays `H` or `Lf`. There is no toy
  `Collision`: W3 builds the same kind of witness for `∃ p q : Nat × Nat, p ≠ q ∧ …`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Bool × α` | a pair: a `Bool` and an `α`. `(r, s)` builds one |
| `List (Bool × α)` | a Merkle proof: a list of steps, leaf first |
| `List.map Prod.fst p` | the list of `isRight` bits of `p` (`p.map Prod.fst` in the spec) |
| `root H (Lf x) p` | the root reached from leaf `x` along `p` |
| `hl : ¬Lf x = Lf y` | the second goal of `by_cases hl : Lf x = Lf y` (R1); `¬a = b` is how Lean shows `a ≠ b` |
| `case neg.nil.cons` | the `no` branch of R1, `p = []` (R5), `q = _ :: _` (R7): `hpos` is impossible |
| `hroot : root H a ((false, s) :: p) = root H b ((false, s') :: q)` | by computation this IS `root H (H a s) p = root H (H b s') q`: the parents of `a` and `b` |
| `root H b ((true, s') :: q)` | the same as `root H (H s' b) q`: on `true` the sibling is on the LEFT |
| `(a, s) ≠ (b, s')` | the two child pairs differ (R12 reduces it to `¬a = b`) |
| `ih : ∀ (q : List (Bool × α)), List.map Prod.fst p = List.map Prod.fst q → ∀ (a b : α), ¬a = b → root H a p = root H b q → Collision H` | the IH after `generalizing q a b` (R5): for any second proof at the same position and any two different digests with the same root, a collision |
| `head✝`, `tail✝`, `tail_ih✝` | names Lean made up and you cannot type; `with \| cons st p ih` names them |
| `case neg.cons.cons.false` | the `no` branch of R1, `cons` for `p` (R5) and `q` (R7), the `false` case of `r` (R7) |

---

## Part 1 · `merkle_binding`

Statement: for different leaves `x ≠ y` and two proofs `p`, `q` with the same `isRight` bits (`hpos`), if
`hroot : root H (Lf x) p = root H (Lf y) q`, then `Collision H ∨ ∃ u v, u ≠ v ∧ Lf u = Lf v`. A forged
proof, whatever siblings it uses, reveals a collision of one of the two hashes, and the proof says which
one and where.

### Splitting into cases and picking a side

**R1 · `by_cases h : p`** changes the **goal list**: the goal is proved twice, once with `h : p` and once
with `h : ¬p`. It works for any proposition. Used twice: on the leaf hashes,
then at each level on the two parents. Placeholders: `(p Q : Prop)`.

| Before | After |
|---|---|
| `⊢ Q` | `h : p ⊢ Q` |
| | `h : ¬p ⊢ Q` |

**R2 · `left` / `right`** changes the **goal**: commit to one side of an `∨`. Placeholders: `(A B : Prop)`.

| Before | After `right` |
|---|---|
| `⊢ A ∨ B` | `⊢ B` |

**R3 · `exact ⟨u, v, huv, h⟩`** closes an `∃ u v, A ∧ B` goal: the bracket flattens, so it lists every
witness and then a proof of each part of the `∧`. Placeholders: `{γ δ : Type} (g : γ → δ) (u v : γ)`.

| Before | After |
|---|---|
| `huv : u ≠ v, h : g u = g v ⊢ ∃ u v, u ≠ v ∧ g u = g v` | ∅ |

### Making room for the induction

**R4 · `generalize e = d at h₁ h₂`** changes the **context**: every copy of the expression `e` in `h₁` and
`h₂` becomes a fresh variable `d`. You lose the fact that `d` is `e`, which is fine here: the H-part of the
proof works for any two different digests. Without `at`, only the goal changes (Traps). Placeholders:
`(g : Nat → Nat) (c : Nat) (P Q : Nat → Prop)`. In the exercise, `e` is `Lf x` (then `Lf y`) and the
hypotheses are `hl` and `hroot`.

| Before | After |
|---|---|
| `h₁ : P (g c), h₂ : Q (g c) ⊢ G` | `d : Nat, h₁ : P d, h₂ : Q d ⊢ G` |

**R5 · `induction l generalizing m c d`** changes the **goal list**: `nil` and `cons`, and the IH holds for
**every** `m`, `c` and `d`, with each hypothesis that mentions them (here `h`) as a premise. Climbing one
level replaces the digests `a`, `b` by their parents and the second proof `q` by its tail, so the IH is
needed at all three. Write `induction p generalizing q a b with | nil => … | cons st p ih => …` to name the
IH `ih`. Placeholders: `(Q : List Nat → List Nat → Nat → Nat → Prop) (R : Nat → Nat → Prop)
(l m : List Nat) (c d : Nat)`.

| Before | After |
|---|---|
| `h : R c d ⊢ Q l m c d` | `m : List Nat, c d : Nat, h : R c d ⊢ Q [] m c d` |
| | `tail_ih✝ : ∀ (m : List Nat) (c d : Nat), R c d → Q tail✝ m c d, m : List Nat, h : R c d ⊢ Q (head✝ :: tail✝) m c d` |

### Taking one step apart

**R6 · `obtain ⟨r, s⟩ := st`** changes the **context and the goal**: the pair `st` is replaced by its two
components everywhere. Placeholders: `(P : Nat × Bool → Prop) (st : Nat × Bool)`; the toy pair has its
`Bool` second.

| Before | After |
|---|---|
| `st : Nat × Bool ⊢ P st` | `r : Bool, s : Nat ⊢ P (s, r)` |

**R7 · `cases r`** changes the **goal list**: one goal per constructor. On `r : Bool`: `false` and `true`.
On a list `m`: `nil` and `cons`. With `cases r with | false => … | true => …` (or
`| nil => … | cons st' q => …`) you write each case in its own block. In the exercise it splits `q` inside
both cases of R5, and then the bit `r`. Placeholders: `(P : Bool → Prop) (r : Bool)`,
`(P : List Nat → Prop) (m : List Nat)`.

| Before | After |
|---|---|
| `r : Bool ⊢ P r` | `⊢ P false` |
| | `⊢ P true` |
| `m : List Nat ⊢ P m` | `⊢ P []` |
| | `head✝ : Nat, tail✝ : List Nat ⊢ P (head✝ :: tail✝)` |

**R8 · `simp at h`** changes the **context**, or closes the goal. `List.map` on `[]` and `_ :: _` computes,
`Prod.snd (c, r)` becomes `r`, and an equation of two `::` lists splits into "heads equal ∧ tails equal".
When `h` becomes `False` (`[] = _ :: _` never holds), the goal is closed. Placeholders:
`(c d : Nat) (r r' : Bool) (st : Nat × Bool) (l m : List (Nat × Bool))`. In the exercise `h` is `hpos`.

| Before | After |
|---|---|
| `h : List.map Prod.snd [] = List.map Prod.snd (st :: l) ⊢ Q` | ∅ |
| `h : List.map Prod.snd ((c, r) :: l) = List.map Prod.snd ((d, r') :: m) ⊢ Q` | `h : r = r' ∧ List.map Prod.snd l = List.map Prod.snd m ⊢ Q` |

**R9 · `obtain ⟨rfl, h⟩ := h`** changes the **context and the goal**: from `h : r = r' ∧ B`, the variable
`r'` disappears and every `r'` becomes `r` (the `rfl` pattern substitutes); `h` is now `B`. In the
exercise this makes both steps carry the same bit, so one `cases r` decides both parents. Placeholders:
`(P : Bool → Bool → Prop) (B : Prop) (r r' : Bool)`.

| Before | After |
|---|---|
| `r r' : Bool, h : r = r' ∧ B ⊢ P r r'` | `r : Bool, h : B ⊢ P r r` |

**R10 · `exact absurd h hn`** closes **any** goal from `h : p` and `hn : ¬p`. In the `nil`/`nil` case
`hroot : root H a [] = root H b []` already *is* `a = b` by computation, so `absurd hroot hl` takes it as it
stands. Placeholders: `(p Q : Prop)`.

| Before | After |
|---|---|
| `h : p, hn : ¬p ⊢ Q` | ∅ |

### Explicit witnesses

**R11 · `refine ⟨u, v, ?_, h⟩`** changes the **goal**: the witnesses and the proofs you already have go in
now, and each `?_` stays as a goal. For `Collision H` the list has four witnesses (`x₁ y₁ x₂ y₂`), then
the `≠` part, then the equation. Placeholders: `(A B : Nat → Nat → Prop) (u v : Nat)`.

| Before | After |
|---|---|
| `h : B u v ⊢ ∃ u v, A u v ∧ B u v` | `⊢ A u v` |

**R12 · `simp [hn]`** closes the goal: `simp` turns `(c, k) = (d, k')` into `c = d ∧ k = k'` (pairs are
equal when both components are), `hn` turns `c = d` into `False`, and `¬(False ∧ …)` is `True`. The
siblings `k`, `k'` play no role. Placeholders: `(c d k k' : Nat) (hn : ¬c = d)`.

| Before | After |
|---|---|
| `hn : ¬c = d ⊢ (c, k) ≠ (d, k')` | ∅ |

**R13 · `exact ih _ hm _ _ h1 h2`** closes the goal with the IH at **new** values. Each `_` is found from
the types of `hm`, `h1` and `h2`, so you never write the tail or the parents out. `exact` also unfolds a
definition applied to `_ :: _` by computation, so `hroot` fits the IH without being simplified first.
Placeholders: `(R S : Nat → Nat → Prop) (T : List Nat → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `ih : ∀ (m : List Nat), T m → ∀ (c d : Nat), R c d → S c d → G, hm : T m, h1 : R (c * 2) (d * 2), h2 : S (c * 2) (d * 2) ⊢ G` | ∅ |

### Worked combinations (W1–W3, on the toy objects)

**W1: two start values that are not variables, two lists.** `walk f (g u) ks = walk f (g v) ms` with
`ks.length = ms.length` and `f` cancelling on the left gives `g u = g v`. R4 twice turns `g u`, `g v` into
`c`, `d`; then R5 on `ks` generalizing `ms c d`, R7 on `ms` in both cases, R8 on the length equation (it
closes the mismatched cases), and R13 at the tail and the new values `f c k`, `f d k'`:

```lean-goal
⊢ g u = g v
⊢ c = g v
⊢ c = d
```

**W2: two steps with the same `Bool`.** R6 splits both steps, R8 splits the `map` equation, R9 makes the
two bits one, R7 splits it, and R2 picks the matching side of the `∨`.

**W3: a witness made of two pairs.** `refine ⟨(c, k), (d, k'), ?_, h⟩` (R11), then R12 on the `≠` part:

```lean-goal
⊢ ∃ p q, p ≠ q ∧ g p.fst p.snd = g q.fst q.snd
⊢ (c, k) ≠ (d, k')
```

---

## Traps

- **Generalize the digests, not the leaves.** `induction p generalizing q x y` (with no `generalize`)
  gives an IH about leaves only, `∀ x y q, … root H (Lf x) p = root H (Lf y) q → …`. One level up the
  digest is `H (Lf x) s`, not a leaf, and `ih _ _ _ hpos hxy hroot hl` fails with "Application type
  mismatch: The argument hroot has type root H (Lf x) ((false, s) :: p) = root H (Lf y) ((false, s') :: q)
  but is expected to have type root H (Lf x) p = root H (Lf y) q".
- **Generalize the digests.** With `induction p generalizing q` the IH is about the original `a`, `b`, and
  `ih _ hpos _ _ h hroot` fails with "Function expected at ih q hpos ?m… but this term has type
  Collision H" (after `hpos` and `hroot` the IH takes no more arguments).
- **Generalize `q`.** With `induction p generalizing a b` the IH is about the whole `q`, not its tail, and
  `ih _ hpos …` fails with "Application type mismatch: The argument hpos has type List.map Prod.fst p =
  List.map Prod.fst q of sort `Prop` but is expected to have type α" (the IH starts with `a`, not with a
  list).
- **`generalize … at`.** `generalize Lf x = a` without `at hl hroot` changes only the goal, which is
  `Collision H` and does not mention `Lf x`. You get a useless `a : α`, and `hl`, `hroot` still say `Lf x`.
- **Split `hpos` before using the IH.** Without R8 and R9, `ih _ hpos …` fails with "Application type
  mismatch: The argument hpos has type List.map Prod.fst ((false, s) :: p) = List.map Prod.fst
  ((r', s') :: q) but is expected to have type List.map Prod.fst p = List.map Prod.fst ?m…". With
  `obtain ⟨hr, hpos⟩` instead of `⟨rfl, hpos⟩`, `cases r` leaves `r'` unknown, so `hroot` does not
  compute on the right: "The argument hroot has type root H a ((false, s) :: p) = root H b ((r', s') :: q)
  but is expected to have type root H (H a s) p = root H (H b s') q".
- **The `≠` of pairs is not the `≠` of digests.** `exact ⟨a, s, b, s', hl, h⟩` fails with "Application
  type mismatch: The argument hl has type ¬a = b but is expected to have type (a, s) ≠ (b, s')". Leave a
  `?_` (R11) and close it with R12. `simpa using hl` does not work here: simp turns the goal into
  `a = b → ¬s = s'`, and fails with "Type mismatch: After simplification, term hl has type ¬a = b but is
  expected to have type a = b → ¬s = s'". `simp [hl]` uses `hl` inside the goal instead.
- **Witness order follows `h`.** In the `true` case the sibling comes first. Writing the `false` order there,
  `refine ⟨a, s, b, s', ?_, h⟩`, fails with "Application type mismatch: The argument h has type
  H s a = H s' b but is expected to have type H a s = H b s'".
- `grind` and `try?` are banned: once the induction and the splits of `q` and `hpos` are set up,
  `cases r <;> grind [root, Collision]` closes every case, and building the witnesses is the point.
  `simp`, `simp_all` (also `simp_all [root, Collision]` at that point), `decide` ("Expected type must not
  contain free variables"), `omega` and `exact?` do not prove the theorem.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| two cases on a proposition | `by_cases h : …` | R1 |
| pick a side of `∨` | `left` / `right` | R2 |
| prove `∃ u v, A ∧ B` with everything at hand | `exact ⟨…, …, …, …⟩` | R3 |
| turn an expression into a variable in hypotheses | `generalize … = a at h₁ h₂` | R4 |
| an IH for every second list and pair of digests | `induction … generalizing … with` | R5 |
| split a pair | `obtain ⟨r, s⟩ := …` | R6 |
| split a `Bool` or a list | `cases … with \| … => … \| … => …` | R7 |
| compute and split a `map` equation, or refute it | `simp at h` | R8 |
| use `r = r'` by substituting | `obtain ⟨rfl, h⟩ := …` | R9 |
| `h : p` and `hn : ¬p` | `exact absurd h hn` | R10 |
| witnesses now, one part later | `refine ⟨…, ?_, …⟩` | R11 |
| `(c, k) ≠ (d, k')` from `¬c = d` | `simp [hn]` | R12 |
| use the IH at new values | `exact ih _ … _ _ …` | R13 |
| see the state | infoview | |

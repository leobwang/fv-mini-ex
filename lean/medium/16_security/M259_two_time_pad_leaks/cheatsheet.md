# M259 · Reusing a pad leaks the message difference: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E149: the one-time pad on bit vectors. E150: `unfold`, and
one `rw` per occurrence when rewriting with an earlier theorem. M258: `PMF`, the uniform distribution
`PMF.uniformOfFintype` and the image distribution `PMF.map`. **New here:** composing two `PMF.map`s, the point
mass `PMF.pure`, proving two functions equal with `funext`, and refuting a "for all" statement by picking a
witness and comparing two point masses. The lesson: the pad is perfectly secret for ONE message (M258), and
using its key twice gives the attacker the difference of the two messages with certainty.

The objects, all frozen in the spec:

- `G` is a finite commutative group written additively (`[AddCommGroup G] [Fintype G]`): it has `+`, `-`
  and `0`, and finitely many elements. Bit strings `Fin n → ZMod 2`, where `+` is XOR, are one such `G`.
- `enc k m = m + k`: M258's pad, copied verbatim (stated for any `[AddGroup G]`, so a commutative `G` fits);
  the same shape as E149's `m ^^^ k`.
- `twoTime m`: draw ONE key `k` uniformly from `G`, encrypt both messages of the pair `m = (m.1, m.2)`
  with it, and output the ciphertext pair `(enc k m.1, enc k m.2)`. This is the two-time pad (the mistake
  behind the Venona decryptions).
- The attacker computes `c.1 - c.2` from the ciphertext pair `c`. `twoTime_diff` says the result is
  `m.1 - m.2` with probability 1: the key cancels.
- `[Nontrivial G]`: `G` has two different elements, so there is an `x ≠ 0`.

The guide's objects play these roles: `coinPair` (a fair coin `b` paired with its flip `!b`) stands for
`twoTime m`, the map `c ↦ c.1 != c.2` for the attacker's `c ↦ c.1 - c.2`, and `PMF.pure 0 ≠ PMF.pure 1`
on `ZMod 3` for the final contradiction. Every tactic behaves the same way on both.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed. (In this exercise `G` is also the name of the group; in `Γ ⊢ G` it
  means "the goal".)
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever
  it sits in a larger goal. A hypothesis `h` in an entry only finishes the example.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddGroup A]` is
  a requirement on `A` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `PMF α` | a probability distribution on `α`: a mass `p a` for every outcome `a`, summing to 1 |
| `PMF.uniformOfFintype G` | the uniform distribution: every element of the finite type `G` has mass `1 / card G` |
| `PMF.map f p`, written `p.map f` in the spec | the distribution of `f a` when `a` is drawn from `p` (the image of `p` under `f`) |
| `PMF.pure b` | the point mass at `b`: mass 1 on `b`, 0 elsewhere |
| `(PMF.pure b) x` | the mass that `PMF.pure b` gives to `x`: `if x = b then 1 else 0` (R12) |
| `g ∘ f` | the composition `fun a => g (f a)` |
| `Function.const α b` | the constant function `fun (_ : α) => b` |
| `(fun c => c.1 - c.2)` | the attacker: from a ciphertext pair `c`, subtract the second from the first |
| `(x, 0).1 - (x, 0).2` | `x - 0`, not yet simplified: `.1` and `.2` are the two components of a pair |
| `inst✝ : Nontrivial G` | the assumption "`G` has two different elements"; `✝` marks a hypothesis with no usable name |
| `¬ Q` | `Q → False` |
| `x ≠ 0` | `x = 0 → False` |

---

## Part 1 · `twoTime_diff`

Statement: `(twoTime m).map (fun c => c.1 - c.2) = PMF.pure (m.1 - m.2)`. Whatever the key, the attacker's
difference of the two ciphertexts is `(m.1 + k) - (m.2 + k) = m.1 - m.2`, so its distribution is the point
mass at `m.1 - m.2`.

**R1 · `unfold D`** changes the **goal**: the defined name is replaced by its body. `twoTime` is a `def`, so
`rw` with a `PMF` lemma cannot see the `map` inside it until it is unfolded. Placeholders: the guide's
`coinPair := (PMF.uniformOfFintype Bool).map fun b => (b, !b)`.

| Before | After `unfold coinPair` |
|---|---|
| `⊢ P coinPair` | `⊢ P (PMF.map (fun b => (b, !b)) (PMF.uniformOfFintype Bool))` |

**R2 · `rw [PMF.map_comp]`** changes the **goal**. The lemma is
`PMF.map_comp : map g (map f p) = map (g ∘ f) p`: mapping by `f` then by `g` is mapping by `g ∘ f`.
Placeholders: `{α β γ : Type} (p : PMF α) (f : α → β) (g : β → γ)`.

| Before | After |
|---|---|
| `⊢ P (PMF.map g (PMF.map f p))` | `⊢ P (PMF.map (g ∘ f) p)` |

Now prove, as a separate fact `h`, that the composed function is constant (TACTIC_STATES, "Adding facts":
`have h : T := by …`). R3–R5 prove it.

**R3 · `funext x`** changes the **goal and the context**: two functions are equal when they agree at every
argument. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `x : α ⊢ f x = g x` |

**R4 · `Function.comp_apply`, `Function.const_apply`** change the **goal**: `(g ∘ f) x` becomes `g (f x)` and
`Function.const α b x` becomes `b`. `simp` applies both by itself; the guide names them with `simp only`.
Placeholders: `{α β γ : Type} (f : α → β) (g : β → γ) (b : γ) (x : α)`.

| Before | After |
|---|---|
| `⊢ (g ∘ f) x = Function.const α b x` | `⊢ g (f x) = b` |

**R5 · `add_sub_add_right_eq_sub`** changes the **goal**. The lemma is `a + c - (b + c) = a - b`: a summand
common to both sides of a subtraction cancels. `simp` uses it by itself, but only once it sees the `+ c`, so
name the definitions that hide it: `simp [D]`. Placeholders: `{A : Type} [AddGroup A] (a b c : A)`;
`A` must be a group written additively (commutativity is not needed). `ℤ`, `ZMod n`, `ℝ` and bit strings
`Fin n → ZMod 2` are such groups, and so is the exercise's `G`.

| Before | After |
|---|---|
| `⊢ P (a + c - (b + c))` | `⊢ P (a - b)` |

**R6 · `rw [PMF.map_const]`** changes the **goal**. The lemma is
`PMF.map_const : map (Function.const α b) p = pure b`: the image of any distribution under a constant
function is the point mass at that constant. Its left side names `Function.const`, so for `rw` the function
must be written that way (Traps). Placeholders: `{α β : Type} (p : PMF α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (PMF.map (Function.const α b) p)` | `⊢ P (PMF.pure b)` |

**W1: the same chain on a fair coin and its flip.** `coinPair` pairs a coin `b` with `!b`, and the map
`c ↦ c.1 != c.2` ("the two differ") is always `true`. R1, R2, then `h` (by `funext b; simp`), `rw [h]`, R6:

```lean-goal
⊢ PMF.map (fun c => c.1 != c.2) coinPair = PMF.pure true
⊢ PMF.map (fun c => c.1 != c.2) (PMF.map (fun b => (b, !b)) (PMF.uniformOfFintype Bool)) = PMF.pure true
⊢ PMF.map ((fun c => c.1 != c.2) ∘ fun b => (b, !b)) (PMF.uniformOfFintype Bool) = PMF.pure true
⊢ PMF.map (Function.const Bool true) (PMF.uniformOfFintype Bool) = PMF.pure true
```

In the exercise the `funext` goal still mentions `enc`; `simp` alone stops at `enc k m.1 - enc k m.2 = m.1 - m.2`.

---

## Part 2 · `twoTime_insecure`

Statement: `¬ ∀ m m' : G × G, twoTime m = twoTime m'`. If the ciphertext distribution were the same for every
message pair, the attacker's views would be the same too. `twoTime_diff` (Part 1, usable here) says the views
are point masses at the two differences, so pick two pairs with different differences.

**R7 · `intro h`** on a negation changes the **goal and the context**: `¬ Q` is `Q → False`, so `intro`
assumes `Q` and the goal becomes `False`. Placeholders: `(Q : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬Q` | `h : Q ⊢ False` |

**R8 · `obtain ⟨y, hy⟩ := exists_ne x`** changes the **context**. The lemma is
`exists_ne : ∀ [Nontrivial α] (x : α), ∃ y, y ≠ x`; `obtain` unpacks the `∃` into the element and its
property. Placeholders: `{α : Type} [Nontrivial α] (x : α)`. In the exercise use `exists_ne (0 : G)`.

| Before | After |
|---|---|
| `inst✝ : Nontrivial α ⊢ G` | `y : α, hy : y ≠ x ⊢ G` |

**R9 · `have h1 := congrArg F e`** changes the **context**: from `e : a = b` it adds `h1 : F a = F b`. With
`F := PMF.map g`, equal distributions have equal images. `e` can be your universal hypothesis applied to two
chosen pairs, `h m m'`. Placeholders: `{α β : Type} (p q : PMF α) (g : α → β) (e : p = q)`.

| Before | After |
|---|---|
| `e : p = q ⊢ G` | `h1 : PMF.map g p = PMF.map g q ⊢ G` |

**R10 · `rw [hf] at h1`** changes the **hypothesis** `h1`. As in E150, the first match fixes the variables of
`hf`, so one `rw` rewrites one side; write it twice. A theorem proved earlier, such as `twoTime_diff`, works the
same way. Placeholders: `(F K : ℕ → ℕ) (hf : ∀ x, F x = K x) (a b : ℕ)`.

| Before | After the first `rw [hf] at h1` | After the second |
|---|---|---|
| `h1 : F a = F b ⊢ G` | `h1 : K a = F b ⊢ G` | `h1 : K a = K b ⊢ G` |

**R11 · `have h2 := DFunLike.congr_fun h1 x`** changes the **context**. A `PMF` is a function from outcomes to
masses, so `h1 : p = q` gives `h2 : p x = q x` at any outcome `x`. Use it because `simp` does not know that
`PMF.pure` is injective (Traps). Placeholders: `{α : Type} (p q : PMF α) (x : α)`.

| Before | After |
|---|---|
| `h1 : p = q ⊢ G` | `h2 : p x = q x ⊢ G` |

**R12 · `simp at h2`** changes the **hypothesis** `h2`. It uses `PMF.pure_apply : (pure a) x = if x = a then 1
else 0`, decides `x = x`, and turns `1 = if x = a then 1 else 0` into `x = a`. In the exercise one `simp at h2`
does all of this, the `.1`/`.2` and `- 0` included; the guide first rewrites with `PMF.pure_apply` to show the
middle state. Placeholders: `{α : Type} (a x : α)`.

| Before | After `rw [PMF.pure_apply, PMF.pure_apply] at h2` | After `simp at h2` |
|---|---|---|
| `h2 : (PMF.pure x) x = (PMF.pure a) x ⊢ G` | `h2 : (if x = x then 1 else 0) = if x = a then 1 else 0 ⊢ G` | `h2 : x = a ⊢ G` |

**R13 · `exact hx h2`** **closes** the goal `False`: `hx : a ≠ b` is a function from `a = b` to `False`.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `hx : a ≠ b, h2 : a = b ⊢ False` | `∅` |

**W2: R7, R11, R12 on `PMF.pure (0 : ZMod 3) ≠ PMF.pure 1`.** Evaluate both at `0`; `simp` turns `h2` into
`0 = 1` in `ZMod 3`, which it knows is false, and closes the goal itself:

```lean-goal
⊢ PMF.pure 0 ≠ PMF.pure 1
⊢ False
```

---

## Traps

- **`rw [PMF.map_comp]` before `unfold twoTime`** fails with "Did not find an occurrence of the pattern
  `PMF.map ?g (PMF.map ?f ?p)`": `twoTime m` is a name, not yet a `map`.
- **`fun _ => m.1 - m.2` instead of `Function.const G (m.1 - m.2)`.** The `have` is provable either way, but then
  `rw [PMF.map_const]` fails with "Did not find an occurrence of the pattern `PMF.map (Function.const ?m.88 ?b) ?p`"
  (the goal shows `PMF.map (fun x => m.1 - m.2) …`).
  For the same reason, after `unfold twoTime`, `simp [enc, PMF.map_comp, Function.comp_def]` stops at
  `PMF.map (fun x => m.1 - m.2) (PMF.uniformOfFintype G) = PMF.pure (m.1 - m.2)`.
  Only `rw` is this strict: `exact PMF.map_const _ _` still closes such a goal, because the two forms are
  definitionally equal.
- **`simp` without `enc`** inside the `funext` proof stops at `enc k m.1 - enc k m.2 = m.1 - m.2`: it cannot
  see the `+ k` to cancel (R5). Write `simp [enc]`.
- **`simp at h1` on two point masses** only tidies the arguments: `PMF.pure ((x, 0).1 - (x, 0).2) = …` becomes
  `PMF.pure x = PMF.pure 0` and stays there. `PMF.pure_injective` does not exist at this Mathlib version, and
  `exact?` times out on `pure x = pure y → x = y`. Evaluate at a point (R11, R12).
- **One `rw [twoTime_diff] at h1` rewrites one side.** Its `m` is fixed at the first match (R10).
- Pick two pairs whose differences differ, such as `(x, 0)` and `(0, 0)`. Pairs with equal differences, like
  `(x, x)` and `(0, 0)`, give `pure 0 = pure 0` and no contradiction.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `def` hides the `map` you want to rewrite | `unfold …` | R1 |
| a map of a map | `rw [PMF.map_comp]` | R2 |
| two functions are equal | `funext …`, then `simp [defs]` | R3–R5 |
| a map of a constant function | `rw [PMF.map_const]` (it matches only `Function.const α b`) | R6 |
| refute `¬ Q` | `intro …` | R7 |
| some element different from `x` | `obtain ⟨…, …⟩ := exists_ne …` | R8 |
| the same function on both sides of an equation | `congrArg F e` | R9 |
| rewrite an earlier theorem inside a hypothesis | `rw […] at …`, once per occurrence | R10 |
| equal distributions → equal masses at a point | `DFunLike.congr_fun h1 …` | R11 |
| evaluate point masses in a hypothesis | `simp at …` | R12 |
| `a ≠ b` together with `a = b` | `exact …` | R13 |
| see the state | infoview | |

# H195 · Dally–Seitz: an acyclic CDG guarantees wormhole progress: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `obtain`, `refine`, `rw`;
`by_contra` (E065). The CDG vocabulary of the topic warm-up E173: `Relation.TransGen` with its constructors `single` and `tail`,
and `Acyclic`. M330 (the single-flit Dally–Seitz argument with a numbering) helps but is not required.
**New here:** `Relation.ReflTransGen` (zero or more steps), `flip`, local type-class instances
(`IsTrans`, `Std.Irrefl`), well-founded relations and their minimal elements (`WellFounded.has_min`),
images `f '' S` and `Set.univ`, `List.IsChain` with `List.getLast`, and rewriting under a proof that
depends on the rewritten term. And the wormhole form of the Dally–Seitz theorem:

In wormhole switching a packet is split into flits (flow-control units) that travel in a pipeline: the
head flit reserves channels one by one, and the body follows. A blocked packet therefore holds a whole
**worm** of channels, from its tail to its head, and waits for one more channel ahead of its head. The
channel dependency graph (CDG) `dep c c'` lists the pairs "a packet holding `c` may request `c'`" that
the routing function allows, so consecutive channels of a worm, and the head with its request, are CDG
edges. A **deadlock** is a nonempty set of packets that wait on each other: each one requests a channel
that a worm of the set holds. Dally and Seitz (1987) showed that routing is deadlock-free when its CDG
is acyclic. This problem proves the core of that: in every frozen configuration no set of packets is
deadlocked (`no_deadlock`), so, when there is a packet at all, some packet's requested channel is free
and that packet can move (`wormhole_progress`). The worms need not be disjoint.

| Name | Definition | Meaning |
|---|---|---|
| `C`, `P` | types | channels (`[Finite C]`) and packets |
| `dep c c'` | a parameter `C → C → Prop` | a packet holding channel `c` may request channel `c'` next |
| `Acyclic dep` | `∀ c, ¬ Relation.TransGen dep c c` | no channel depends on itself through a chain |
| `s : Config C P dep` | a structure, five fields | one frozen configuration of worms and requests |
| `s.worm p` | field, `List C` | the channels packet `p` occupies, tail first, head last |
| `s.worm_ne p` | field, `s.worm p ≠ []` | every packet occupies at least one channel |
| `s.worm_chain p` | field, `List.IsChain dep (s.worm p)` | consecutive channels of a worm are CDG edges |
| `s.wants p` | field, `C` | the channel the head flit of `p` requests |
| `s.wants_dep p` | field, `dep ((s.worm p).getLast _) (s.wants p)` | the request is a CDG edge from the head |
| `s.head p` | `(s.worm p).getLast (s.worm_ne p)` | the channel holding the head flit |
| `s.CanAdvance p` | `∀ q, s.wants p ∉ s.worm q` | no worm holds what `p` requests |
| `s.Deadlocked S` | `S.Nonempty ∧ ∀ p ∈ S, ∃ q ∈ S, s.wants p ∈ s.worm q` | the packets of `S` wait on each other |

**The proof idea.** In a nonempty set `S` of packets, choose the packet `p` whose head is furthest along
the CDG: no head of a packet of `S` can be reached from it by a chain. Such a `p` exists because `C` is
finite and the CDG is acyclic. If the worm `s.worm q` of some `q ∈ S` held `s.wants p`, then
`s.head p → s.wants p` (one step) and `s.wants p →* s.head q` (along `q`'s worm) would make `s.head q`
reachable from `s.head p`, which the choice of `p` forbids. So `S` is not deadlocked. If no packet at
all could advance, the set of all packets would be deadlocked.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- The entries use the guide's own objects, not the exercise's. `r : α → α → Prop` is any relation,
  `f : ι → β` any function, `S : Set ι` any set, `P : α → Prop` "the rest of the goal", `G : Prop` any goal, and a
  hypothesis such as `(h : IsTrans α r → False)` is only there to finish the example.
- Placeholders are written as Lean binders. `{α : Type}`, `{ι β : Type}` are any types.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Relation.TransGen dep a b` | a chain of ONE or more `dep` steps leads from `a` to `b` |
| `Relation.ReflTransGen dep a b` | a chain of ZERO or more `dep` steps: `a = b` is allowed |
| `flip r a b` | `r b a`: the relation read backwards (R2) |
| `IsTrans α r`, `Std.Irrefl r` | type classes: `r` is transitive, `r` never relates `a` to itself |
| `inst✝ : Finite α` | an instance in the context; the name is made up and you never type it |
| `this` | the name `have` gives a fact when you write none: `have : T := …` |
| `this✝` | an older `this`, shadowed by a newer one; instances are still found |
| `WellFounded r` | no infinite chain `… r x₂ x₁`, `r x₁ x₀`: every nonempty set has an `r`-minimal element |
| `List.IsChain r l` | every two neighbours of `l` are related: `r l[0] l[1]`, `r l[1] l[2]`, … |
| `l.getLast hne`, `l.head hne` | the last and first element of `l`; `hne : l ≠ []` is required |
| `(l₁ ++ c :: l₂).getLast ⋯` | `⋯` is a proof Lean shows without its text (here, that the list is nonempty) |
| `f '' S` | the image `{f i \| i ∈ S}`: the values of `f` on the set `S` |
| `Set.univ` | the set of all elements of the type |
| `S.Nonempty`, `Set.univ.Nonempty` | the set has an element |
| `∃ q ∈ S, A q` | `∃ q, q ∈ S ∧ A q`: a witness, its membership, and the fact |
| `x✝ : p ∈ Set.univ` | a hypothesis you introduced as `_`; Lean names it `x✝` |
| `∀ x ∈ S, ¬r x m` | no element of `S` is `r`-related to `m`: `m` is minimal in `S` |
| `a ∉ l` | `¬ (a ∈ l)`, that is `a ∈ l → False` |
| `¬A` | `A → False` |

---

## Part 1 · `wf_of_acyclic` (milestone 1)

Statement: on a finite type of channels, an acyclic `dep` makes `flip (Relation.TransGen dep)`
well-founded. The backwards chain is transitive (two chains join) and irreflexive (that is `Acyclic`),
and Mathlib's `Finite.wellFounded_of_trans_of_irrefl` does the rest. It takes those two facts as
**instances**, so they are added with `have`, not passed as arguments.

**R1 · `have : IsTrans α r := ⟨ht⟩`** changes the **context**: it adds the instance "`r` is
transitive". `IsTrans α r` has one field, `∀ a b c, r a b → r b c → r a c`, and `⟨…⟩` builds it from a
proof of that field: a hypothesis, or a `fun a b c hab hbc => …`. Placeholders: `{α : Type}
(r : α → α → Prop) (ht : ∀ a b c, r a b → r b c → r a c)`.

| Before | After |
|---|---|
| `h : IsTrans α r → False ⊢ False` | `this : IsTrans α r ⊢ False` |

**R2 · `show r b a`** changes the **goal**: `flip r a b` is by definition `r b a`. `show` displays it
that way. You rarely need it: `exact` with a proof of `r b a` is accepted as it is. Placeholders:
`{α : Type} (r : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `⊢ flip r a b` | `⊢ r b a` |

**R3 · `exact Relation.TransGen.trans hab hbc`** **closes** the goal. The lemma is
`TransGen r a b → TransGen r b c → TransGen r a c`. For the backwards relation the arguments come in the
other order: `hab : flip _ a b` is a chain from `b` to `a`. Placeholders: `{α : Type}
(r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `hab : Relation.TransGen r a b, hbc : Relation.TransGen r b c ⊢ Relation.TransGen r a c` | no goals |

**R4 · `have : Std.Irrefl r := ⟨hi⟩`** changes the **context**: it adds the instance "`r` relates no
element to itself". The one field is `∀ a, ¬ r a a`. `Acyclic dep` unfolds to exactly that for
`r = flip (Relation.TransGen dep)`, so it fits in the brackets. Placeholders: `{α : Type}
(r : α → α → Prop) (hi : ∀ a, ¬ r a a)`.

| Before | After |
|---|---|
| `h : Std.Irrefl r → False ⊢ False` | `this : Std.Irrefl r ⊢ False` |

**R5 · `exact Finite.wellFounded_of_trans_of_irrefl r`** **closes** `WellFounded r`. The lemma is
`[Finite α] (r) [IsTrans α r] [Std.Irrefl r] : WellFounded r`. The relation is an explicit argument;
`_` works too. Placeholders: `{α : Type} [Finite α] (r : α → α → Prop)`.

| Before | After |
|---|---|
| `inst✝¹ : IsTrans α r, inst✝ : Std.Irrefl r ⊢ WellFounded r` | no goals |

**W1: "at least two apart" on `Fin 6` is well-founded.** `gap2 a b` is `a.val + 2 ≤ b.val`. Mathlib has
no instance for it, so R1 and R4 add both (`this✝ : IsTrans (Fin 6) gap2`, `this : Std.Irrefl gap2`),
each field proved by `unfold gap2` and `omega`, then R5 closes the goal:

```lean-goal
⊢ WellFounded gap2
```

In the exercise the fields are not arithmetic: they are R3 (with `flip`'s swap, Traps) and `hacyc`.

---

## Part 2 · `mem_worm_reaches_head` (milestone 2)

Statement: if `c ∈ s.worm q`, then `Relation.ReflTransGen dep c (s.head q)`. Split the worm at `c`,
keep the part from `c` to the head, which is still a chain, and use that a chain leads from its first
element to its last.

**R6 · `obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx`** changes the **context**: it splits the list at
a member. The lemma is `List.append_of_mem : a ∈ l → ∃ s t, l = s ++ a :: t`. Placeholders:
`{α : Type} (l : List α) (x : α) (hx : x ∈ l)`.

| Before | After |
|---|---|
| `hx : x ∈ l ⊢ G` | `l₁ l₂ : List α, hl : l = l₁ ++ x :: l₂ ⊢ G` |

To use `hl` on the chain, take the field `have h0 := s.worm_chain q` and `rw [hl] at h0`
(TACTIC_STATES, "Rewriting"); a plain `rw` works there because nothing in `h0` depends on the list.

**R7 · `have h2 := h.right_of_append`** changes the **context**. `List.IsChain.right_of_append :
IsChain r (l₁ ++ l₂) → IsChain r l₂`: the right part of a chain is a chain. Placeholders: `{α : Type}
(r : α → α → Prop) (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `h : List.IsChain r (l₁ ++ l₂) ⊢ List.IsChain r l₂` | `h2 : List.IsChain r l₂ ⊢ List.IsChain r l₂` |

**R8 · `have key := List.relationReflTransGen_of_exists_isChain l hch hne`** changes the **context**. The
lemma is `(l : List α) → IsChain r l → ∀ (hne : l ≠ []), ReflTransGen r (l.head hne) (l.getLast hne)`:
zero or more steps lead from the first element to the last. For a list `x :: t`, `hne` is
`List.cons_ne_nil x t`, and `(x :: t).head ⋯` is `x` by definition, so `exact key` accepts it for a goal
that says `x`. Placeholders: `{α : Type} (r : α → α → Prop) (x : α) (t : List α)
(hch : List.IsChain r (x :: t))`; in the exercise the chain is the one R7 produced.

| Before | After |
|---|---|
| `hch : List.IsChain r (x :: t) ⊢ Relation.ReflTransGen r x ((x :: t).getLast ⋯)` | `key : Relation.ReflTransGen r ((x :: t).head ⋯) ((x :: t).getLast ⋯) ⊢ Relation.ReflTransGen r x ((x :: t).getLast ⋯)` |

**R9 · `unfold D`** changes the **goal**: a defined name is replaced by its body. In the exercise this
turns `s.head q` into `(s.worm q).getLast ⋯`, so that `s.worm q` appears in the goal. The guide's
`lastOf l h` is defined as `l.getLast h`. Placeholders: `{α : Type} (l : List α) (hne : l ≠ [])`.

| Before | After |
|---|---|
| `⊢ P (lastOf l hne)` | `⊢ P (l.getLast hne)` |

**R10 · `simp only [he]`** changes the **goal**: it replaces `l` by `l'` with `he : l = l'`, also where a
proof depends on `l`. In `l.getLast hne` the proof `hne : l ≠ []` mentions `l`, and `rw [he]` fails
(Traps). `simp only` rewrites the list and makes a new proof for `l' ≠ []`, printed `⋯`. Placeholders:
`{α : Type} (l l' : List α) (hne : l ≠ []) (he : l = l')`.

| Before | After |
|---|---|
| `he : l = l' ⊢ P (l.getLast hne)` | `⊢ P (l'.getLast ⋯)` |

**R11 · `rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x t)]`** changes the **goal**. The lemma
is `(h₁ : l₁ ++ l₂ ≠ []) (h₂ : l₂ ≠ []) : (l₁ ++ l₂).getLast h₁ = l₂.getLast h₂`: the last element of
an append is the last element of its right part. Give `_` for `h₁` (it is the proof already in the
goal) and the proof for `h₂`. Placeholders: `{α : Type} (l₁ : List α) (x : α) (t : List α)`.

| Before | After |
|---|---|
| `⊢ P ((l₁ ++ x :: t).getLast ⋯)` | `⊢ P ((x :: t).getLast ⋯)` |

---

## Part 3 · `exists_maximal_head` (milestone 3)

Statement: in a nonempty set `S` of packets, some `p ∈ S` has a head from which no head of a packet of
`S` is reachable: `∃ p ∈ S, ∀ q ∈ S, ¬ Relation.TransGen dep (s.head p) (s.head q)`. Take the set of
the heads, the image `s.head '' S`, and a minimal element of it for milestone 1's well-founded
relation. "Minimal for the backwards chain" means "no head lies BELOW it for `flip`", that is, no head
lies beyond it for `Relation.TransGen dep`.

**R12 · `obtain ⟨m, hm, hmin⟩ := hwf.has_min S hS`** changes the **context**: it adds a minimal element
`m` of `S`. The lemma is `WellFounded.has_min : WellFounded r → ∀ S : Set α, S.Nonempty →
∃ a ∈ S, ∀ x ∈ S, ¬ r x a`. Placeholders: `{α : Type} (r : α → α → Prop) (hwf : WellFounded r)
(S : Set α) (hS : S.Nonempty)`.

| Before | After |
|---|---|
| `hS : S.Nonempty ⊢ G` | `m : α, hm : m ∈ S, hmin : ∀ x ∈ S, ¬r x m ⊢ G` |

**R13 · `hS.image f`** is a proof of `(f '' S).Nonempty` from `hS : S.Nonempty`: the lemma
`Set.Nonempty.image`. Here `have` adds it to the **context**; in the exercise pass it straight to
`has_min`, with `_` for `f`. Placeholders: `{ι β : Type} (f : ι → β) (S : Set ι) (hS : S.Nonempty)`.

| Before | After |
|---|---|
| `h : (f '' S).Nonempty → False ⊢ False` | `hT : (f '' S).Nonempty ⊢ False` |

**R14 · `obtain ⟨i, hi, rfl⟩ := hy`** changes the **context**, for `hy : y ∈ f '' S`. Membership in an
image means `∃ i, i ∈ S ∧ f i = y`; the pattern `rfl` uses the equation to replace `y` by `f i`
everywhere, and `y` and `hy` disappear. Nested in R12's pattern it reads `⟨_, ⟨p, hpS, rfl⟩, hmin⟩`.
Placeholders: `{ι β : Type} (f : ι → β) (S : Set ι) (y : β)`.

| Before | After |
|---|---|
| `hy : y ∈ f '' S, hQ : Q y ⊢ False` | `i : ι, hi : i ∈ S, hQ : Q (f i) ⊢ False` |

**R15 · `exact ⟨i, hi, rfl⟩`** **closes** `f i ∈ f '' S`: the witness `i`, the proof `hi : i ∈ S`, and
the proof of `f i = f i`. The lemma `Set.mem_image_of_mem f hi` says the same. Placeholders:
`{ι β : Type} (f : ι → β) (S : Set ι) (i : ι) (hi : i ∈ S)`.

| Before | After |
|---|---|
| `hi : i ∈ S ⊢ f i ∈ f '' S` | no goals |

**W2: the least even number above 5.** R12 with `<` on `ℕ` (`wellFounded_lt`) and the set
`{x | 5 < x ∧ Even x}`, nonempty because of `6`. Here `hmin` already has the right shape; in the
exercise the set is an image (R13–R15) and the relation is milestone 1's `flip`:

```lean-goal
⊢ ∃ m, (5 < m ∧ Even m) ∧ ∀ (x : ℕ), 5 < x ∧ Even x → ¬x < m
```

---

## Part 4 · `no_deadlock`

Statement: under `[Finite C]` and `Acyclic dep`, `¬ s.Deadlocked S` for every set `S` of packets.
Assume `S` is deadlocked and take the packet `p ∈ S` of milestone 3. Some `q ∈ S` holds its request in
its worm. One CDG step from the head of `p` to its request (`s.wants_dep p`), then milestone 2 along
`q`'s worm, give a chain from `s.head p` to `s.head q` of one or more steps, which milestone 3
forbids. The case `q = p` needs no special care: then the chain is a cycle, and milestone 3 still
forbids it.

**R16 · `rintro ⟨ha, hb⟩`** changes the **goal and the context**. When the goal is `¬ D` and `D` is
defined as a conjunction `A ∧ B` (as `Both` in the guide and `Deadlocked` in the exercise), `rintro`
assumes `D`, looks through the definition and splits the `∧`; the goal becomes `False`. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬Both A B` | `ha : A, hb : B ⊢ False` |

**R17 · `apply hn`** with `hn : ¬ A` changes the **goal**: `¬ A` is `A → False`, so the goal `False`
becomes `A`. Arguments may come first: in the exercise `apply hp q hqS` with
`hp : ∀ q ∈ S, ¬Relation.TransGen dep (s.head p) (s.head q)`, and in Part 5 `apply` with a lemma whose
conclusion is a `¬`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `hn : ¬A ⊢ False` | `⊢ A` |

**R18 · `exact Relation.TransGen.head' hab hbc`** **closes** a one-or-more chain from a first step
`hab : r a b` and zero or more steps `hbc : ReflTransGen r b c`. The lemma is
`r a b → ReflTransGen r b c → TransGen r a c`. In the exercise the first step is the field
`s.wants_dep p`, whose type says `(s.worm p).getLast _` where the goal says `s.head p`; they are the
same by definition, so `exact` accepts it. Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `hab : r a b, hbc : Relation.ReflTransGen r b c ⊢ Relation.TransGen r a c` | no goals |

**W3: a "+1" relay.** `up1 a b` is `b = a + 1` on `ℕ`. The list `[1, 2, 3]` is an `up1` chain (`simp
[up1]` proves it), so R8 gives zero or more steps from `1` to `3`. R18 with the first step `0 → 1`
(`show up1 0 1 from rfl`, E173) closes the goal:

```lean-goal
⊢ Relation.TransGen up1 0 3
```

---

## Part 5 · `wormhole_progress`

Statement: under `[Finite C]`, `[Nonempty P]` and `Acyclic dep`, `∃ p, s.CanAdvance p`. Suppose not.
Then every packet requests a channel some worm holds, so `Set.univ`, the set of all packets, is
deadlocked (it is nonempty because there is a packet), which `no_deadlock` forbids.

**R19 · `by_contra h`** changes the **goal and the context**: the goal `G` becomes `False`, with
`h : ¬G` added. It is used twice: on the theorem's `∃`, and on "packet `p` waits". Placeholders:
`(G : Prop)`.

| Before | After |
|---|---|
| `h0 : ¬G → False ⊢ G` | `h : ¬G ⊢ False` |

**R20 · `Set.univ_nonempty`** is a proof of `Set.univ.Nonempty` for a type with `[Nonempty ι]`. It is
the first part of `s.Deadlocked Set.univ`; give it in `refine ⟨Set.univ_nonempty, fun p _ => ?_⟩`.
Placeholders: `{ι : Type} [Nonempty ι]`.

| Before | After |
|---|---|
| `h : Set.univ.Nonempty → False ⊢ False` | `hU : Set.univ.Nonempty ⊢ False` |

**R21 · `Set.mem_univ x`** is a proof of `x ∈ Set.univ`: the membership part of `∃ q ∈ Set.univ, …`.
`CanAdvance p` is defined as `∀ q, s.wants p ∉ s.worm q`, so a `fun q hq => …` that derives `False`
from `hq` proves it, and `exact` accepts it inside `⟨p, …⟩`. Placeholders: `{ι : Type} (x : ι)`.

| Before | After |
|---|---|
| `⊢ x ∈ Set.univ` | no goals |

---

## Traps

- `rw [hl]` with `hl : s.worm q = l₁ ++ c :: l₂` fails twice. On `s.head q` it finds no `s.worm q`
  ("did not find an occurrence of the pattern"): `s.head` is a definition, so unfold it first (R9). On
  `(s.worm q).getLast ⋯` it fails with *motive is not type correct*: the hidden proof `s.worm_ne q`
  has type `s.worm q ≠ []`, and after the rewrite it would no longer fit. Use `simp only [hl]` (R10).
- Rewriting the chain hypothesis is fine: `rw [hl] at h0` with `h0 : List.IsChain dep (s.worm q)` has
  no proof inside that depends on the list.
- `Finite.wellFounded_of_trans_of_irrefl` reports *failed to synthesize* `IsTrans C (flip …)` if you
  skip R1: Mathlib has no instance for a flipped relation, even though `Relation.TransGen dep` itself
  is transitive. The same holds for `gap2` on `Fin 6` (W1).
- `flip` swaps the arguments everywhere: in R1's field for `flip (Relation.TransGen dep)`, `hab` is a
  chain from `b` to `a`, so the join is `Relation.TransGen.trans hbc hab`, not `… hab hbc`.
- `has_min` gives a MINIMAL element. For `Relation.TransGen dep` itself you would get a head that no
  other head reaches, which is the wrong end. Use the `flip`ped relation of milestone 1, whose minimal
  elements are the heads furthest along the CDG.
- `[Nonempty P]` and `[Finite C]` are both needed. With no packet, `∃ p` is false, so
  `wormhole_progress` fails (`no_deadlock` still holds: the empty set is not deadlocked by
  definition). With infinitely many channels the two theorems fail together: channels `ℕ`,
  `dep n (n + 1)`, packet `n` holds `[n]` and wants `n + 1`. That CDG is acyclic, every packet is
  blocked by the next one, and `Set.univ` is deadlocked. Finiteness is what gives a maximal head.
- The two spec theorems end in `:=`, and the `sorry` after `-- END SPEC` is the hole: write `by` there
  and indent the tactics below it. Without `by`, `rintro ⟨hne, hall⟩` gives "Unknown identifier
  `rintro`" and `by_contra h` gives "Unknown identifier `h`".
- `push_neg` (to turn `¬∃ p, …` into `∀ p, ¬…`) prints a deprecation warning at this pin, and it does
  not unfold `CanAdvance`. The second `by_contra` (R19) avoids it.
- `ReflTransGen` (zero or more) and `TransGen` (one or more) are different: milestone 2 gives
  `ReflTransGen`, and the contradiction needs `TransGen`. R18 puts the one guaranteed step in front.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a type-class fact as a hypothesis | `have : IsTrans α r := ⟨fun a b c hab hbc => …⟩` | R1 |
| see `flip r a b` as `r b a` | `show r b a` | R2 |
| join two chains | `Relation.TransGen.trans hab hbc` | R3 |
| irreflexivity as an instance | `have : Std.Irrefl r := ⟨hi⟩` | R4 |
| finite + transitive + irreflexive ⇒ well-founded | `exact Finite.wellFounded_of_trans_of_irrefl _` | R5 |
| split a list at a member | `obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx` | R6 |
| right part of a chain | `h.right_of_append` | R7 |
| a chain leads from first to last | `List.relationReflTransGen_of_exists_isChain l hch hne` | R8 |
| open a definition in the goal | `unfold D` | R9 |
| rewrite under `getLast` (a dependent proof) | `simp only [he]` | R10 |
| last of `l₁ ++ x :: t` | `rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x t)]` | R11 |
| a minimal element of a nonempty set | `obtain ⟨m, hm, hmin⟩ := hwf.has_min S hS` | R12 |
| the image of a nonempty set is nonempty | `hS.image _` | R13 |
| name the preimage of an image member | `obtain ⟨i, hi, rfl⟩ := hy` | R14 |
| `f i ∈ f '' S` | `⟨i, hi, rfl⟩` | R15 |
| assume a defined `∧` and split it | `rintro ⟨ha, hb⟩` | R16 |
| `False` from `¬ A` | `apply hn` | R17 |
| one step, then zero or more | `Relation.TransGen.head' hab hbc` | R18 |
| proof by contradiction | `by_contra h` | R19 |
| the set of all elements is nonempty | `Set.univ_nonempty` | R20 |
| `x ∈ Set.univ` | `Set.mem_univ x` | R21 |
| see the state | infoview | |

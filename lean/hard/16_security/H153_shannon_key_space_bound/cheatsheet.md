# H153 · Shannon key space bound: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `rw`, `simp`, `have`, `obtain`, the
anonymous constructor `⟨…⟩`. Mathlib's `PMF` as in M258 and M260 (`PMF.map`, `PMF.uniformOfFintype`).
**New here:** Shannon's theorem, the information-theoretic lower bound on key length: a perfectly secret
cipher needs at least as many likely keys as messages, so the one-time pad of M258 is optimal. Technically:
the *support* of a distribution, turning "for every `m` there is a `k`" into a function with `choose`,
the empty/nonempty split, injectivity, subtypes `⟨x, hx⟩`, and finiteness and counting with `Finite` and
`Nat.card`.

The objects, all frozen in the spec:

- `PMF α`: a probability distribution on `α`. `p a` is the probability of `a`.
- `p.support`: the set of outcomes of `p` with nonzero probability, a `Set α`. It is never empty
  (`PMF.support_nonempty`), since the probabilities sum to 1.
- `PMF.map f p` (`p.map f`): the distribution of `f a` when `a` is drawn from `p`.
- `Scheme K M C`: a structure with four fields. `S.keygen : PMF K` draws the key, `S.enc k m : C` encrypts,
  `S.dec k c : M` decrypts, and `S.correct : ∀ k m, S.dec k (S.enc k m) = m` is a proof stored in the
  structure: decryption undoes encryption under every key.
- `PerfectlySecret S`: `∀ m₀ m₁, S.keygen.map (S.enc · m₀) = S.keygen.map (S.enc · m₁)`. The ciphertext
  distribution is the same for every message, so seeing a ciphertext tells nothing about the message.
  `(S.enc · m)` is `fun k => S.enc k m`.
- `Nat.card T`: the number of elements of a type `T` (`0` if `T` is infinite). `Fintype.card T` is the same
  number for a type with a `[Fintype T]` instance (an explicit list of its elements).
- `Finite T`: `T` has finitely many elements. As a hypothesis `[Finite K]` it is an instance; in `shannon`'s
  conclusion `Finite M` is a claim to prove. It is needed: for an infinite `M`, `Nat.card M = 0` and the count
  alone would say nothing.
- `IsEmpty T`: `T` has no elements. `Nonempty T`: `T` has at least one.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`apply`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P` is "the rest of your goal". The step changes only the part shown inside `P (…)`.
- Entries use the guide's own objects, **not** the exercise's: a family `g : ι → PMF β` with
  `hg : AllSame g` plays the ciphertext distributions `fun m => S.keygen.map (S.enc · m)` with
  `h : PerfectlySecret S`; the structure `Codec` with its field `c.round` plays `Scheme` with `S.correct`;
  `p : PMF α` plays `S.keygen`; a set `s : Set β` plays `S.keygen.support`; `f : α → β` with
  `hf : ∀ a, f a ∈ s` plays the map from messages to keys that you build in `shannon`; `e : α → γ` with
  `he : Function.Injective e` plays the injective map into the support.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `PMF.map (fun x => S.enc x m) S.keygen` | the spec's `S.keygen.map (S.enc · m)`: the ciphertext distribution of `m` |
| `x ∈ p.support` | `x` has nonzero probability under `p` |
| `∃ a ∈ s, P a` | some `a` lies in `s` and satisfies `P a` (short for `∃ a, a ∈ s ∧ P a`) |
| `↑s`, `↑S.keygen.support` | the set used as a type: its elements are pairs `⟨x, hx⟩` with `hx : x ∈ s` |
| `⟨f m, ⋯⟩` | such a pair; Lean hides the proof part as `⋯` |
| `Function.Injective f` | distinct inputs give distinct outputs: `∀ a b, f a = f b → a = b` |
| `Nat.card α ≤ Nat.card ↑s` | `α` has at most as many elements as the set `s` |
| `inst✝ : Finite K` | an unnamed type-class assumption from the statement (`[Finite K]`) |
| `case inl`, `case inr` | the two goals after splitting an `∨` (left and right alternative) |
| `case left`, `case right` | the two goals after `constructor` on an `∧` |
| `a_1` | Lean's name for a bound variable that would clash with an `a` already in the context |

---

## Part 1 · `key_for` (milestone)

Statement: fix a key `k₀` of nonzero probability and a message `m₀`. Every message `m` has a key `k` of
nonzero probability with `S.enc k m = S.enc k₀ m₀`: the ciphertext `S.enc k₀ m₀` is possible for every
message. This is where perfect secrecy is used.

**R1 · `rw [← PMF.mem_support_map_iff]`** changes the **goal**. The lemma is
`PMF.mem_support_map_iff (f) (p) (b) : b ∈ (PMF.map f p).support ↔ ∃ a ∈ p.support, f a = b`: `b` is a
possible output exactly when some possible input produces it. Read right to left, an existential over
inputs becomes a membership in the support of a `map`. Placeholders:
`{α β : Type} (p : PMF α) (f : α → β) (b : β)`.

| Before | After |
|---|---|
| `⊢ ∃ a ∈ p.support, f a = b` | `⊢ b ∈ (PMF.map f p).support` |

**R2 · `rw [hg i j]`** changes the **goal**: `g i` becomes `g j`. `hg : AllSame g` has a defined name as
its type; giving it arguments unfolds it, so `hg i j : g i = g j` is an equation `rw` can use. Placeholders:
`{ι β : Type} (g : ι → PMF β) (hg : AllSame g) (i j : ι)`.

| Before | After |
|---|---|
| `⊢ P (g i)` | `⊢ P (g j)` |

**R3 · `rw [PMF.mem_support_map_iff]`** changes the **goal**: R1 read left to right. Placeholders as in R1.

| Before | After |
|---|---|
| `⊢ b ∈ (PMF.map f p).support` | `⊢ ∃ a ∈ p.support, f a = b` |

**R4 · `exact ⟨a, ha, rfl⟩`** **closes** a bounded existential. `∃ x ∈ s, Q x` is `∃ x, x ∈ s ∧ Q x`, so
the anonymous constructor takes the witness, the membership proof and the proof of `Q a`; here `f a = f a`
is `rfl`. Placeholders: `(a : α) (ha : a ∈ p.support)`.

| Before | After |
|---|---|
| `ha : a ∈ p.support ⊢ ∃ x ∈ p.support, f x = f a` | `∅` |

**W1** in the guide chains R3 and R4:

```lean-goal
⊢ f a ∈ (PMF.map f p).support
⊢ ∃ a_1 ∈ p.support, f a_1 = f a
```

---

## Part 2 · `inj_of_same_ct` (milestone)

Statement: if a map `f : M → K` sends every message to a key under which it encrypts to the same ciphertext
`c`, then `f` is injective. Decrypting `c` under the key `f a` gives `a`, so the key determines the message.

**R5 · `intro x y hxy`** changes the **goal and the context**. `Function.Injective f` is defined as
`∀ x y, f x = f y → x = y`, and `intro` sees through the definition. Placeholders:
`{α β : Type} (f : α → β)`.

| Before | After |
|---|---|
| `⊢ Function.Injective f` | `x y : α, hxy : f x = f y ⊢ x = y` |

**R6 · `rw [← c.round a]`** changes the **goal**. A structure field that is a proof is a lemma about each
value of the structure: `c.round a : c.unwrap (c.wrap a) = a`. Read right to left, it puts a round trip
around `a`. Give it its arguments: the bare `c.round` has the pattern `?a` (Traps). Placeholders:
`{A B : Type} (c : Codec A B) (a : A)`.

| Before | After |
|---|---|
| `⊢ P a` | `⊢ P (c.unwrap (c.wrap a))` |

After R6 on both sides, `rw` with your own hypotheses (`hf …`, then `hab`; TACTIC_STATES) finishes.

---

## Part 3 · `shannon`

Statement: with finitely many keys, a perfectly secret scheme has finitely many messages, and
`Nat.card M ≤ Nat.card ↑S.keygen.support`: the messages are no more than the keys of nonzero probability.
Keys with probability 0 do not count.

**R7 · `rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩`** changes the **goal list**: one goal becomes two.
`isEmpty_or_nonempty α : IsEmpty α ∨ Nonempty α`. In the first goal the context gains `hα : IsEmpty α`; in
the second the pattern `⟨⟨a⟩⟩` opens `Nonempty α` (a structure whose one field is an element), so the
context gains `a : α`. Placeholders: `{α : Type}`.

| Before | After |
|---|---|
| `⊢ P` | `hα : IsEmpty α ⊢ P` and `a : α ⊢ P` |

**R8 · `constructor`, then `exact inferInstance` and `simp`** **closes** `Finite α ∧ Nat.card α ≤ n` for an
empty `α`. `constructor` splits the `∧` into two goals. With `hα : IsEmpty α` in the context, Lean finds
`Finite α` as an instance (`inferInstance`), and `simp` rewrites `Nat.card α` to `0` (`Nat.card_of_isEmpty`).
`exact ⟨inferInstance, by simp⟩` does both. Placeholders: `{α : Type} (hα : IsEmpty α) (n : ℕ)`.

| Before | After `constructor` |
|---|---|
| `⊢ Finite α ∧ Nat.card α ≤ n` | `⊢ Finite α` and `⊢ Nat.card α ≤ n` |

**R9 · `obtain ⟨x, hx⟩ := p.support_nonempty`** changes the **context**: it adds an outcome `x` of nonzero
probability. The lemma is `PMF.support_nonempty (p) : p.support.Nonempty`, which is
`∃ x, x ∈ p.support`. Placeholders: `{α : Type} (p : PMF α)`.

| Before | After |
|---|---|
| `⊢ P` | `x : α, hx : x ∈ p.support ⊢ P` |

**R10 · `choose f hf hfq using h`** changes the **context**. From `h : ∀ a, ∃ b ∈ s, Q a b` it makes a
function `f` that picks one `b` for each `a`, with the two facts about it, and removes `h`. Placeholders:
`{α β : Type} (s : Set β) (Q : α → β → Prop)`.

| Before | After |
|---|---|
| `h : ∀ (a : α), ∃ b ∈ s, Q a b ⊢ P` | `f : α → β, hf : ∀ (a : α), f a ∈ s, hfq : ∀ (a : α), Q a (f a) ⊢ P` |

**R11 · `(⟨f a, hf a⟩ : s)` and `simp only [Subtype.mk.injEq] at hxy`.** A set `s : Set β` used as a type
(`↑s`) has as elements the pairs `⟨x, hx⟩` of a value and its membership proof. Write the type: `⟨f a, hf a⟩`
alone fails because Lean does not know what to build (Traps). `simp only [Subtype.mk.injEq] at hxy` changes
the **context**: two equal pairs have equal first parts. `Subtype.mk.injEq` says
`(⟨a, ha⟩ = ⟨b, hb⟩) = (a = b)`; `simp only` also applies the two `fun a => …` to `x` and `y`.
Placeholders: `(s : Set β) (f : α → β) (hf : ∀ a, f a ∈ s) (x y : α)`.

| Before | After |
|---|---|
| `hxy : (fun a => ⟨f a, ⋯⟩) x = (fun a => ⟨f a, ⋯⟩) y ⊢ f x = f y` | `hxy : f x = f y ⊢ f x = f y` |

**R12 · `Nat.card_le_card_of_injective e he`** **closes** a count comparison. The lemma is
`Nat.card_le_card_of_injective (e : α → γ) : Function.Injective e → Nat.card α ≤ Nat.card γ`, with
`[Finite γ]`. The target type `γ` must be the one in the goal: for `Nat.card ↑s` that is the set as a type,
so `e` must produce pairs (R11). `↑s` is finite when its ambient type is, so Lean finds `[Finite γ]` itself.
Placeholders: `{α γ : Type} [Finite γ] (e : α → γ) (he : Function.Injective e)`.

| Before | After |
|---|---|
| `⊢ Nat.card α ≤ Nat.card γ` | `∅` |

**R13 · `Finite.of_injective e he`** **closes** `Finite α`: a type that injects into a finite type is
finite. The lemma is `Finite.of_injective (e : α → γ) : Function.Injective e → Finite α`, with `[Finite γ]`.
Placeholders as in R12.

| Before | After |
|---|---|
| `⊢ Finite α` | `∅` |

**W2** in the guide chains R5 and R11: an injective map whose values lie in `s` stays injective as a map
into `↑s`.

```lean-goal
⊢ Function.Injective fun a => ⟨f a, ⋯⟩
⊢ x = y
```

---

## Part 4 · `shannon_card`

Statement: with `[Fintype K] [Fintype M]`, `Fintype.card M ≤ Fintype.card K`, the textbook form
`|M| ≤ |K|`. It follows from `shannon`, because the support is a subset of `K`.

**R14 · `rw [← Nat.card_eq_fintype_card]`** changes the **goal**. The lemma is
`Nat.card_eq_fintype_card : Nat.card α = Fintype.card α`; right to left it turns `Fintype.card` into
`Nat.card`. One `rw` fixes the type at its first match, so write it once per type. Placeholders:
`{α β : Type} [Fintype α] [Fintype β]`.

| Before | After one `rw` | After two |
|---|---|---|
| `⊢ Fintype.card α ≤ Fintype.card β` | `⊢ Nat.card α ≤ Fintype.card β` | `⊢ Nat.card α ≤ Nat.card β` |

**R15 · `apply le_trans h`** changes the **goal**. The lemma is `le_trans : a ≤ b → b ≤ c → a ≤ c`; given
the first step `h : a ≤ b`, the second is left to prove. `exact le_trans h₁ h₂` does both at once.
Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ a ≤ c` | `⊢ b ≤ c` |

**R16 · `exact Finite.card_subtype_le _`** **closes** `Nat.card ↑s ≤ Nat.card β`. The lemma is
`Finite.card_subtype_le (q : β → Prop) : Nat.card {x // q x} ≤ Nat.card β`, with `[Finite β]`. `↑s` is
`{x // x ∈ s}`, so `_` lets Lean find `q`. Placeholders: `{β : Type} [Finite β] (s : Set β)`.

| Before | After |
|---|---|
| `⊢ Nat.card ↑s ≤ Nat.card β` | `∅` |

---

## Traps

- **Give `h` both messages, in the right order.** `rw [h m₀ m]` in `key_for` fails with "Did not find an
  occurrence of the pattern `PMF.map (fun x => S.enc x m₀) S.keygen`": the goal mentions `m`, so `m` goes
  first. Plain `rw [h]` does work, but it leaves the target message open: the goal shows `?m₁` and a second
  goal `case m₁ ⊢ M` stays until the final `rfl` fills it with `m₀`. `h m m₀` keeps the state readable.
- **Skipping perfect secrecy.** Without R2, `rw [← PMF.mem_support_map_iff, PMF.mem_support_map_iff]` only
  goes round in a circle, and `⟨k₀, hk₀, rfl⟩` then fails ("Application type mismatch": `rfl` cannot prove
  `S.enc k₀ m = S.enc k₀ m₀`).
- **`S.correct` needs its arguments in `rw [← …]`.** `rw [← S.correct]` fails with "Invalid rewrite
  argument: The pattern to be substituted is a metavariable (`?m`)": the right side `m` matches anything.
- **One `rw [hf]` rewrites one side.** `rw` fixes `hf`'s `m` at its first match, so in `inj_of_same_ct`
  `rw [hf, hab]` leaves `S.dec (f b) c = S.dec (f b) (S.enc (f b) b)`. Write one `rw` per side
  (`hf a`, `hf b`) before `hab`.
- **There is no `Nonempty M` to open.** `obtain ⟨m₀⟩ := ‹Nonempty M›` fails ("Tactic `assumption` failed",
  goal `⊢ Nonempty M`): the statement does not assume a message exists. Split first (R7).
- **`simp` alone does not close the empty case.** It proves the count half but leaves `⊢ Finite M`; that
  half is an instance (R8).
- **Write the pair's type.** `have he : Function.Injective (fun m => ⟨f m, hf m⟩)` fails with "Invalid `⟨...⟩`
  notation: The expected type of this term could not be determined". Write `(⟨f m, hf m⟩ : S.keygen.support)`.
- **The map must land in the support.** With `he : Function.Injective f` (a map into `K`),
  `Nat.card_le_card_of_injective f he` fails with "Application type mismatch: … `f` has type `M → K` but is
  expected to have type `M → ↑S.keygen.support`".
- **Strip the pairs before using `hab`.** Without R11, `inj_of_same_ct S _ f hfc hab` fails with "Application
  type mismatch": `hab` is an equation of pairs `(fun m => ⟨f m, ⋯⟩) a = (fun m => ⟨f m, ⋯⟩) b`, not of
  keys.
- **Why `Nat.card` and not `Fintype.card` for the support.** `Fintype.card S.keygen.support` does not
  elaborate: "failed to synthesize instance of type class `Fintype ↑S.keygen.support`" (deciding membership
  in a support is not computable). `Nat.card` needs no instance.
- **`shannon` is a pair.** `le_trans (shannon S h) …` fails with "Application type mismatch": its type is
  `Finite M ∧ Nat.card M ≤ …`. Take the second half, `(shannon S h).2`.
- **Convert before chaining in `shannon_card`.** Without R14, `le_trans (shannon S h).2 (Finite.card_subtype_le _)`
  fails with "Application type mismatch": `Finite.card_subtype_le` speaks of `Nat.card`, the goal of
  `Fintype.card`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| support of a `map` ↔ a producing input | `rw [← PMF.mem_support_map_iff]`, or `rw [PMF.mem_support_map_iff]` | R1, R3 |
| use a hypothesis whose type is a definition | `rw [h …]`, arguments in the order the goal needs | R2 |
| prove `∃ x ∈ s, Q x` | `exact ⟨…, …, …⟩` | R4 |
| open `Function.Injective` | `intro x y hxy` | R5 |
| a round trip from a structure's proof field | `rw [← c.round …]` | R6 |
| empty or not | `rcases isEmpty_or_nonempty α with … \| ⟨⟨…⟩⟩` | R7 |
| an empty type: finite, count 0 | `inferInstance`; `simp` | R8 |
| an outcome of nonzero probability | `obtain ⟨x, hx⟩ := p.support_nonempty` | R9 |
| `∀ a, ∃ b ∈ s, …` → a function | `choose f hf hfq using …` | R10 |
| an element of a set as a type; equal pairs → equal first parts | `(⟨…, …⟩ : s)`; `simp only [Subtype.mk.injEq] at h` | R11 |
| count through an injective map | `Nat.card_le_card_of_injective …` | R12 |
| finite through an injective map | `Finite.of_injective …` | R13 |
| `Fintype.card` → `Nat.card` | `rw [← Nat.card_eq_fintype_card]`, once per type | R14 |
| chain two `≤` | `le_trans h₁ h₂` | R15 |
| a set is no bigger than its type | `Finite.card_subtype_le _` | R16 |
| see the state | infoview | |

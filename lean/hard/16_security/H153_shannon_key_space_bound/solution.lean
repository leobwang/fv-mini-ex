/- H153 | Shannon key space bound | 45-75 min | PMF, PMF.support, PMF.map, mem_support_map_iff, structure fields, isEmpty_or_nonempty, choose, Function.Injective, Subtype, Nat.card, Finite.of_injective, Nat.card_le_card_of_injective, perfect secrecy, mathlib
GOAL
  A scheme `S : Scheme K M C` (keys `K`, messages `M`, ciphertexts `C`) draws its key from `S.keygen : PMF K`
  (a probability distribution on `K`), encrypts with `S.enc k m`, decrypts with `S.dec k c`, and its field
  `S.correct` says decryption undoes encryption under every key. `PMF.map f p` is the distribution of `f k`
  for `k` drawn from `p`; `PerfectlySecret S`: every message gives the same ciphertext distribution.
  Prove Shannon's bound (`shannon`): if there are finitely many keys (`[Finite K]`), then a perfectly
  secret scheme has finitely many messages (`Finite M`; `M` is not assumed finite and may be empty), and
  no more messages than keys of nonzero probability (`S.keygen.support`). `Nat.card T` counts the elements
  of a type `T` (`0` when `T` is infinite, which is why `Finite M` is part of the conclusion). Then derive
  the textbook form `|M| ≤ |K|` (`shannon_card`).

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H153

-- BEGIN SPEC
/-- An encryption scheme: a key distribution, deterministic encryption and decryption, and
correctness under every key. -/
structure Scheme (K M C : Type) where
  keygen : PMF K
  enc : K → M → C
  dec : K → C → M
  correct : ∀ k m, dec k (enc k m) = m

/-- Perfect secrecy: the ciphertext distribution does not depend on the message. -/
def PerfectlySecret {K M C : Type} (S : Scheme K M C) : Prop :=
  ∀ m₀ m₁, S.keygen.map (S.enc · m₀) = S.keygen.map (S.enc · m₁)
-- END SPEC

/- SKELETON · key_for   (prove this first; used in `shannon`)
  Fix a key `k₀` of nonzero probability and a message `m₀`. Every message `m` reaches the
  ciphertext `S.enc k₀ m₀` under some key of nonzero probability.
  1. Turn the `∃ k ∈ …` into "`S.enc k₀ m₀` is a possible ciphertext of `m`":            R1
  2. Perfect secrecy moves the goal from message `m` to message `m₀`. Give `h` both
     messages; the goal mentions `m`, so `m` goes first:                                 R2
  3. Back to an existential over keys:                                                   R3
  4. That key is `k₀`:                                                                   R4
-/
-- MILESTONE (optional: change or delete)
theorem key_for {K M C : Type} (S : Scheme K M C) (h : PerfectlySecret S) (k₀ : K)
    (hk₀ : k₀ ∈ S.keygen.support) (m₀ m : M) :
    ∃ k ∈ S.keygen.support, S.enc k m = S.enc k₀ m₀ := by
  rw [← PMF.mem_support_map_iff, h m m₀, PMF.mem_support_map_iff]
  exact ⟨k₀, hk₀, rfl⟩

/- SKELETON · inj_of_same_ct   (second; used in `shannon`)
  1. Open `Function.Injective`:                                                         R5
  2. Write each side as the decryption of its own encryption: `S.correct` read right
     to left, given the key AND the message (one rewrite per side):                     R6
  3. Both ciphertexts are `c` (one `rw` with `hf` per side), then the two keys agree:  rw [hab]
-/
-- MILESTONE (optional: change or delete)
theorem inj_of_same_ct {K M C : Type} (S : Scheme K M C) (c : C) (f : M → K)
    (hf : ∀ m, S.enc (f m) m = c) : Function.Injective f := by
  intro a b hab
  -- WHY: give `S.correct` its arguments; `rw [← S.correct]` alone has a bare `?m` as its pattern.
  rw [← S.correct (f a) a, ← S.correct (f b) b, hf a, hf b, hab]

/- SKELETON · shannon   (milestones first: `key_for`, `inj_of_same_ct`)
  1. Split on whether `M` is empty:                                                      R7
  2. Empty: an empty type is finite and has no elements; prove the two halves:         R8
  3. Otherwise, with a message `m₀`, get a key `k₀` of nonzero probability:              R9
  4. `key_for` gives every message a key that sends it to the ciphertext `S.enc k₀ m₀`.
     Turn it into a function `M → K` and its two facts:                                 R10
  5. `have` that the map sending each message to its key, as an element of the support
     (write the pair's type), is injective; finish with `inj_of_same_ct`:    R5, R11, exact
  6. Both halves of the goal follow from that one injective map:                 R13, R12
-/
-- BEGIN SPEC
theorem shannon {K M C : Type} [Finite K] (S : Scheme K M C) (h : PerfectlySecret S) :
    Finite M ∧ Nat.card M ≤ Nat.card S.keygen.support :=
-- END SPEC
  by
    rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
    · exact ⟨inferInstance, by simp⟩
    · obtain ⟨k₀, hk₀⟩ := S.keygen.support_nonempty
      choose f hf hfc using key_for S h k₀ hk₀ m₀
      -- WHY: the map must land in the support, not in `K`, so pair each key with its proof.
      have he : Function.Injective (fun m => (⟨f m, hf m⟩ : S.keygen.support)) := by
        intro a b hab
        simp only [Subtype.mk.injEq] at hab
        exact inj_of_same_ct S _ f hfc hab
      exact ⟨Finite.of_injective _ he, Nat.card_le_card_of_injective _ he⟩

/- SKELETON · shannon_card   (uses `shannon`)
  1. Turn both `Fintype.card`s into `Nat.card`s (one rewrite per type):                R14
  2. Go through the support: the second half (`.2`) of `shannon` up to it, then the
     support is no bigger than `K`:                                              R15, R16
-/
-- BEGIN SPEC
theorem shannon_card {K M C : Type} [Fintype K] [Fintype M] (S : Scheme K M C)
    (h : PerfectlySecret S) : Fintype.card M ≤ Fintype.card K :=
-- END SPEC
  by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact le_trans (shannon S h).2 (Finite.card_subtype_le _)

end H153

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Shannon's argument: fix one ciphertext `c := S.enc k₀ m₀` that a likely key produces. Perfect secrecy
    says every message `m` also encrypts to `c` under some key of nonzero probability. Two messages
    cannot share that key, since decrypting `c` under one key gives one message. So the messages
    inject into the support, which is finite: that gives both `Finite M` and the count. An empty `M`
    has no `m₀` to start from, so it is a separate (easy) case.
H2. `key_for`: `rw [← PMF.mem_support_map_iff, h m m₀, PMF.mem_support_map_iff]`, then R4 with `k₀`.
    `shannon`: `rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩`; then
    `choose f hf hfc using key_for S h k₀ hk₀ m₀` and the map `fun m => (⟨f m, hf m⟩ : S.keygen.support)`.
H3. `inj_of_same_ct`: `intro a b hab`, then `rw [← S.correct (f a) a, ← S.correct (f b) b, hf a, hf b, hab]`.
    `shannon`: empty case `exact ⟨inferInstance, by simp⟩`. Otherwise, after `choose`:
    `have he : Function.Injective (fun m => (⟨f m, hf m⟩ : S.keygen.support))` by `intro a b hab`,
    `simp only [Subtype.mk.injEq] at hab`, `exact inj_of_same_ct S _ f hfc hab`; then
    `exact ⟨Finite.of_injective _ he, Nat.card_le_card_of_injective _ he⟩`.
    `shannon_card`: two `rw [← Nat.card_eq_fintype_card]`, then
    `exact le_trans (shannon S h).2 (Finite.card_subtype_le _)`.
-/

# M334 · A Clos network with m ≥ 2n − 1 never blocks: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `def`, `intro`, `exact`, `rw`, `simp`,
`have`, `rfl`. Finite sets, `.card`, `Finset.card_union_le`, `Finset.card_image_le` and `omega` as in
M328. **New here:** finite sets of structure values (`Finset (Conn r m)`) and filters on them,
the pigeonhole lemma for finite sets, case analysis on membership in an `insert`, and the Clos
strict-sense nonblocking theorem:

A **Clos network** (Charles Clos, 1953) builds a big switch out of small ones in three stages.
`r` ingress switches each serve `n` outside input ports, `r` egress switches each serve `n` outside
output ports, and `m` middle switches sit between them. Every ingress switch has one link to every
middle switch, and every middle switch has one link to every egress switch. A **connection** from
ingress `i` to egress `e` is a circuit through one middle switch `k`, and it occupies the links
`i → k` and `k → e`, each of which carries one connection at a time. The network is **strict-sense
nonblocking** when every new request between a free input and a free output can be routed without
moving any connection already in place. Clos's theorem: `m ≥ 2n − 1` middle switches suffice.
The argument counts: ingress `i` has at most `n − 1` other connections, so at most `n − 1` middles
are busy there; the same holds at `e`; so at most `2n − 2 < m` middles are busy at either end.
Leaf–spine datacenter networks are folded Clos networks.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[DecidableEq α]`
  is a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Conn r m` | a connection: a structure with fields `ing : Fin r`, `mid : Fin m`, `eg : Fin r` |
| `⟨i, k, e⟩`, `{ ing := i, mid := k, eg := e }` | the connection through ingress `i`, middle `k`, egress `e` (source form, printed form) |
| `x.ing`, `x.mid`, `x.eg` | the fields of the connection `x` |
| `{ ing := i, mid := k, eg := e }.ing` | the `ing` field of that literal, which is `i`; Lean does not print it as `i` until you simplify (R17) |
| `[DecidableEq …]`, `deriving DecidableEq` | equality of connections can be tested, so `insert` and `filter` work on `Finset (Conn r m)` |
| `S : Finset (Conn r m)` | the connections currently in place |
| `{x ∈ S \| x.ing = i}` | `S.filter (fun x => x.ing = i)`: the connections at ingress `i` |
| `Finset.filter p s` | the same notation when `p` is a variable (guide entries) |
| `Finset.image Conn.mid T` | `{x.mid \| x ∈ T}`: the middles used by the connections in `T` |
| `Finset.univ : Finset (Fin m)` | all `m` middle switches |
| `insert c S` | `S` with the connection `c` added |
| `Valid n S` | four clauses: no two connections share an ingress–middle link, none share a middle–egress link, every ingress and every egress switch has at most `n` connections |
| `2 * n - 1` | truncated subtraction in `ℕ`: `0` when `n = 0` |
| `case inl.inr` | after two `rcases … with rfl \| …`: `x` is the new connection, `y` an old one |
| `case pos`, `case neg` | after `split_ifs`: the `if` condition holds, does not hold |

---

## Part 1 · `clos_strict_nonblocking`

Statement: if `2n − 1 ≤ m`, `S` is valid, and ingress `i` and egress `e` each have fewer than `n`
connections in `S`, then some middle `k` gives a circuit `⟨i, k, e⟩` that is not already in `S` and
makes `insert ⟨i, k, e⟩ S` valid. (Without "not already in `S`", an old `i → e` circuit through a busy
middle would count as a witness, since inserting it changes nothing.) The proof has two halves: count
to find a `k` that no old connection uses at `i` or at `e`, then check that the circuit is new and the
four clauses of `Valid` for the insert.

### Taking a definition apart

**R1 · `obtain ⟨h1, h2, h3⟩ := h`** changes the **context**: a hypothesis whose definition is a
conjunction is replaced by its parts. `obtain` looks through the defined name to the `∧` by itself.
Placeholders: `(A B C G : Prop)`, `Both3 A B C := A ∧ B ∧ C`. In the exercise there are four parts.

| Before | After |
|---|---|
| `h : Both3 A B C ⊢ G` | `h1 : A, h2 : B, h3 : C ⊢ G` |

### Counting busy middles

**R2 · `refine lt_of_le_of_lt h ?_`** changes the **goal**: to prove `a < c`, go through a bound
`h : a ≤ b` and prove `b < c`. The lemma is `lt_of_le_of_lt : a ≤ b → b < c → a < c`. Placeholders:
`(a b c : ℕ)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ a < c` | `⊢ b < c` |

**R3 · `Finset.card_union_le s t`** is the bound `(s ∪ t).card ≤ s.card + t.card`. Used as the `h` of
R2 with `_ _`, Lean reads the two sets off the goal. Placeholders: `{α : Type} [DecidableEq α]
(s t : Finset α)`; `Fin m` qualifies.

| Before | After `refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_` |
|---|---|
| `⊢ (s ∪ t).card < c` | `⊢ s.card + t.card < c` |

**R4 · `have hi := Finset.card_image_le (s := s) (f := f)`** changes the **context**: it adds
`(s.image f).card ≤ s.card`. An image is never bigger than its source, since several elements can
have the same value. The arguments are implicit, so name them. Placeholders: `{α β : Type}
[DecidableEq β] (s : Finset α) (f : α → β)`. In the exercise `f` is the field `Conn.mid`, and `s` is
a filter.

| Before | After |
|---|---|
| `⊢ G` | `hi : (Finset.image f s).card ≤ s.card ⊢ G` |

**R5 · `rw [Finset.card_univ]`, then `rw [Fintype.card_fin]`** change the **goal**: the size of
`univ` is the number of elements of the type, and `Fin m` has `m`. Placeholders: `(m : ℕ)`.

| Before | After `rw [Finset.card_univ]` | After `rw [Fintype.card_fin]` |
|---|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card (Fin m))` | `⊢ P m` |

**R6 · `omega`** **closes** linear arithmetic over `ℕ` from the hypotheses in the context. Each
`.card` is one unknown, so it must be written the same way everywhere. It knows that `2 * n - 1` is
truncated. Placeholders: `(a b n m : ℕ)`.

| Before | After |
|---|---|
| `ha : a < n, hb : b < n, hm : 2 * n - 1 ≤ m ⊢ a + b < m` | closed |

### Pigeonhole: a free middle

**R7 · `obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h`** changes the **context**.
The lemma is `s.card < t.card → ∃ e ∈ t, e ∉ s`: a smaller set misses some element of a bigger one.
The pattern `-` drops the part `k ∈ t`, which is useless when `t` is `univ`. Placeholders:
`{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `h : s.card < t.card ⊢ G` | `k : α, hk : k ∉ s ⊢ G` |

**R8 · `simp at hk`** changes the **context**: "`k` is not a middle used at `i` or at `e`" becomes two
statements about the connections themselves. `simp` uses `Finset.mem_union`, `Finset.mem_image`,
`Finset.mem_filter` and moves the `¬` inside. Placeholders: `{α β : Type} [DecidableEq β]
(s : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] (f : α → β) (k : β)`.

| Before | After |
|---|---|
| `hk : k ∉ Finset.image f (Finset.filter p s) ∪ Finset.image f (Finset.filter q s) ⊢ G` | `hk : (∀ x ∈ s, p x → ¬f x = k) ∧ ∀ x ∈ s, q x → ¬f x = k ⊢ G` |

Use the halves as `hk.1` and `hk.2`.

### Putting a definition together

**R9 · `refine ⟨k, ?_, ?_, ?_⟩`** changes the **goal list**: an `∃` whose body is a conjunction,
with a defined conjunction inside, becomes one goal per part, with the witness `k` filled in. One flat
list of `?_` covers both the outer `∧` and the parts of the definition. Placeholders:
`(A B C : ℕ → Prop) (k : ℕ)`, `Both A B k := A k ∧ B k`. In the exercise,
`refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩` gives `⟨i, k, e⟩ ∉ S` and the four clauses of `Valid`.

| Before | After |
|---|---|
| `⊢ ∃ j, C j ∧ Both A B j` | `⊢ C k`, `⊢ A k`, `⊢ B k` |

### The new connection is not already there

**R10 · `intro h`, then `exact ht _ h rfl rfl`** changes the **goal**, then **closes** it. `c ∉ s`
means `c ∈ s → False`, so `intro h` takes `h : c ∈ s` and leaves `False`. A hypothesis
`ht : ∀ b ∈ B, b.who = p → ¬b.slot = t` applied to the literal `c`, to `h`, and to `rfl` for each
field equation (a field of a literal is its value by definition) gives `False`. Placeholders:
`(B : Finset Booking) (p : Fin 6) (t : Fin 4)`, with the guide's toy `Booking` (fields `who : Fin 6`,
`slot : Fin 4`, defined just before R10). In the exercise `ht` is `hk.1`.

| Before | After `intro h` | After `exact ht _ h rfl rfl` |
|---|---|---|
| `ht : ∀ b ∈ B, b.who = p → ¬b.slot = t ⊢ { who := p, slot := t } ∉ B` | `h : { who := p, slot := t } ∈ B ⊢ False` | closed |

### Membership in an insert (the link clauses)

**R11 · `rw [Finset.mem_insert] at hx hy`** changes the **context**: membership in `insert a s`
becomes "equal to `a`, or in `s`". One `rw … at` rewrites both hypotheses. Placeholders:
`{α : Type} [DecidableEq α] (a x y : α) (s : Finset α)`.

| Before | After |
|---|---|
| `hx : x ∈ insert a s, hy : y ∈ insert a s ⊢ G` | `hx : x = a ∨ x ∈ s, hy : y = a ∨ y ∈ s ⊢ G` |

**R12 · `rcases hx with rfl | hx`** changes the **goal list**: one goal for each side of the `∨`. The
pattern `rfl` substitutes the equation: the variable `x` disappears and the literal takes its place
everywhere. Write `rcases hx with rfl | hx <;> rcases hy with rfl | hy` for the four cases of `x` and
`y`. Placeholders: `{α : Type} (a b : α) (x : α × α) (s : Finset (α × α))`; the pair `(a, b)` plays the
role of the new connection.

| Before | After |
|---|---|
| `hx : x = (a, b) ∨ x ∈ s ⊢ P x` | `⊢ P (a, b)`, `hx : x ∈ s ⊢ P x` |

**R13 · `exact absurd h hn`** **closes** any goal from `h : A` and `hn : ¬A`. When the equation in `h`
is the wrong way round, `h.symm` flips it. Placeholders: `(a b : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `hm : a = b, hn : ¬b = a ⊢ G` | closed by `exact absurd hm.symm hn` |

### Counting after an insert (the port clauses)

**R14 · `rw [Finset.filter_insert]`** changes the **goal**. The lemma is
`filter p (insert a s) = if p a then insert a (filter p s) else filter p s`. Placeholders:
`{α : Type} [DecidableEq α] (p : α → Prop) [DecidablePred p] (a : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ P (Finset.filter p (insert a s))` | `⊢ P (if p a then insert a (Finset.filter p s) else Finset.filter p s)` |

**R15 · `split_ifs with ha`** changes the **goal list**: a goal containing `if c then u else v`
becomes two goals, one with `ha : c` and the `then` branch, one with `ha : ¬c` and the `else`
branch. Placeholders: `(c : Prop) [Decidable c] (u v : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (if c then u else v)` | `ha : c ⊢ P u`, `ha : ¬c ⊢ P v` |

**R16 · `have hc := Finset.card_insert_le a s`** changes the **context**: it adds
`(insert a s).card ≤ s.card + 1`. Write the element's type when it is a structure literal,
`(⟨i, k, e⟩ : Conn r m)`. Placeholders: `{α : Type} [DecidableEq α] (a : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ G` | `hc : (insert a s).card ≤ s.card + 1 ⊢ G` |

**R17 · `simp only at ha`** changes the **context**: a field of a structure literal is replaced by
its value. With no lemma list, `simp only` still does this reduction. Skip it and `subst ha` still
works, but the unreduced field then sits inside the filter, and `omega` cannot match that filter with
the one in `hi` (see Traps). Placeholders: `(p q : Fin 6)
(t : Fin 4)` and the guide's toy `Booking` with fields `who`, `slot`.

| Before | After |
|---|---|
| `ha : { who := p, slot := t }.who = q ⊢ G` | `ha : p = q ⊢ G` |

**R18 · `subst ha`** changes the **context and the goal**: with `ha : p = q` and `q` a variable, `q`
is replaced by `p` everywhere and `ha` disappears. It needs a variable on one side; after
`split_ifs`, `a` already is one. Placeholders: `(p q : Fin 6) (P : Fin 6 → Prop)`.

| Before | After |
|---|---|
| `ha : p = q, h : P p ⊢ P q` | `h : P p ⊢ P p` |

### Worked combinations (W1–W3, on a booking table, not the exercise's objects)

The guide's toy is `Booking`, with fields `who : Fin 6` and `slot : Fin 4`.

**W1: a slot free for two people (R2–R8).** Each of `p`, `q` has fewer than 2 bookings, so they use
at most 2 of the 4 slots. After `hlt` and R7 the goal is

```lean-goal
⊢ ∃ t, (∀ b ∈ B, b.who = p → ¬b.slot = t) ∧ ∀ b ∈ B, b.who = q → ¬b.slot = t
```

and the context has `ht : t ∉ Finset.image Booking.slot ({b ∈ B | b.who = p}) ∪ …`, and after `simp at ht` (R8),
`exact ⟨t, ht⟩` closes it.

**W2: one person per slot survives an insert (R11–R13).** After `rcases hx with rfl | hx <;> rcases hy
with rfl | hy` there are four goals, in this order: both new, `x` new and `y` old, `x` old and `y` new,
both old.

```lean-goal
⊢ { who := p, slot := t } = { who := p, slot := t }
⊢ { who := p, slot := t } = y
⊢ x = { who := p, slot := t }
⊢ x = y
```

The first is `rfl`. In the middle two, `hxy` says the old booking has slot `t`, which `ht` forbids
(R13). The last is the old hypothesis.

**W3: a cap of 3 survives an insert (R14–R18, R6).** After `rw [Finset.filter_insert]` and
`split_ifs with ha`, the first goal is

```lean-goal
⊢ (insert { who := p, slot := t } ({b ∈ B | b.who = q})).card ≤ 3
```

with `ha : { who := p, slot := t }.who = q`. Add R16, then `simp only at ha` and `subst ha` make
the filter the one `hp` is about, and `omega` finishes. The second goal is the old cap.

---

## Traps

- The proof starts with `by` on the line after `-- END SPEC`. Without it, `obtain` is read as a term:
  "Unknown identifier `obtain`".
- After `split_ifs`, `ha` is `{ ing := i, mid := k, eg := e }.ing = a`, not `i = a`. `subst ha`
  succeeds anyway (`a` is a variable), but it puts the unreduced projection into the filter:
  `{x ∈ S | x.ing = { ing := i, mid := k, eg := e }.ing}`. `omega` treats that `.card` as an unknown
  unrelated to the `{x ∈ S | x.ing = i}.card` in `hi`, and fails. Run `simp only at ha` first (R17).
- `omega` treats `(insert c T).card` and `T.card` as unrelated unknowns. Give it R16 before you call
  it, and make sure the filter in R16 is written exactly as in the goal.
- `Finset.card_image_le` has implicit arguments: `Finset.card_image_le S Conn.mid` is an error. Name
  them (R4).
- The count does not need the link clauses `h1`, `h2`, and the link clauses do not need the counts.
  Each link clause for the insert uses the matching link clause for `S` (`h1`, `h2`) and one half of
  `hk`. Each port clause uses `hk` not at all: it needs the matching port clause (`h3`, `h4`), the
  free port (`hi`, `he`) and R16.
- Do not drop `⟨i, k, e⟩ ∉ S` from the goal in your head: the free middle `k` is what proves it
  (R10), and without it the statement would accept a `k` that adds nothing.
- `2 * n - 1` is truncated subtraction. For `n = 0` it is `0`, and the hypothesis `hi : … < 0` is
  false, so the theorem holds vacuously; omega handles this without a case split.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split a defined conjunction in a hypothesis | `obtain ⟨h1, h2, h3, h4⟩ := hS` | R1 |
| bound `(A ∪ B).card < c` through `A.card + B.card` | `refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_` | R2, R3 |
| an image is no bigger than its source | `have := Finset.card_image_le (s := T) (f := Conn.mid)` | R4 |
| size of `univ : Finset (Fin m)` | `rw [Finset.card_univ, Fintype.card_fin]` | R5 |
| linear `ℕ` arithmetic, `2 * n - 1` included | `omega` | R6 |
| pigeonhole: an element outside a smaller set | `obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt` | R7 |
| `k ∉ image ∪ image` → statements about elements | `simp at hk` | R8 |
| witness and the clauses of a defined conjunction | `refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩` | R9 |
| the new connection is not in `S` | `intro h`, `exact hk.1 _ h rfl rfl` | R10 |
| `x ∈ insert c S` → `x = c ∨ x ∈ S` | `rw [Finset.mem_insert] at hx hy` | R11 |
| the four new/old cases | `rcases hx with rfl \| hx <;> rcases hy with rfl \| hy` | R12 |
| contradiction from `h` and `¬h` | `exact absurd h hn` | R13 |
| filter of an insert | `rw [Finset.filter_insert]`, then `split_ifs with ha` | R14, R15 |
| an insert adds at most one | `have := Finset.card_insert_le (⟨i, k, e⟩ : Conn r m) T` | R16 |
| field of a literal in a hypothesis | `simp only at ha` | R17 |
| replace a variable by its value | `subst ha` | R18 |
| see the state | infoview | |

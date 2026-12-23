# H235 · Rollback netcode converges to the authoritative simulation: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `inductive`, `List`, `have`, `intro`, `simp`.
E193 (restoring a snapshot and replaying) is the warm-up: there all inputs are known. M416 practises induction
with `generalizing`.
**New here:** a client that guesses inputs and repairs its past, finding the invariant yourself, and a property
of a list whose start value changes along the list.

*Rollback netcode* is used in fighting games. A frame must be drawn now, but the other player's input for it is
still on the network. The client guesses that the other player repeats the last known input, and it makes the
step. Before any input is known, it uses a fixed first guess, `a0`. When the true input arrives, a right guess
costs nothing. After a wrong guess, the client returns to a saved state (the *snapshot*) and makes all steps since
then again, before it draws the next frame.
The *authoritative* state is the one a computer would have that knew all inputs from the start.

An example. States and inputs are numbers, `step s x y = s + x + y`, the start state `s0` is 0, all local inputs
are 1, the first guess `a0` is 0, and the true remote inputs are 0, 5, …

| Action | `conf` | `base` | `hist` | `lastRem` | `cur` |
|---|---|---|---|---|---|
| start | 0 | 0 | `[]` | 0 | 0 |
| `advance` | 0 | 0 | `[(0, 1)]` | 0 | 1 |
| `advance` | 0 | 0 | `[(0, 1), (0, 2)]` | 0 | 2 |
| `advance` | 0 | 0 | `[(0, 1), (0, 2), (0, 3)]` | 0 | 3 |
| `receive 0` (guess right) | 1 | 1 | `[(0, 2), (0, 3)]` | 0 | 3 |
| `receive 5` (guess wrong) | 2 | 7 | `[(5, 13)]` | 5 | 13 |

If a remote input arrives while `hist` is empty, the client has not made the step of that frame yet. In this model
`receive` then changes nothing, not even `lastRem`: the input is ignored, and the frame stays unconfirmed until
the input arrives again.

**The model leaves out:** storing such an early input, more than two players, remote inputs that are lost or out of
order, input delay, a limit on the number of unconfirmed frames, checksums. The theorems do not say that an input
ever arrives.

A property is *inductive* when every action keeps it. The theorems hold in every state that can occur, but they
are not inductive. An *inductive invariant* is a property that holds at the start, is kept by every action, and
implies the claim you want.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` or `Q` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a
  larger goal. `G : Prop` is any goal.
- A name with a dagger, such as `c✝`, was chosen by Lean and cannot be typed. The `with` form of `induction` and
  `cases` lets you choose the names.
- Entries that need a concrete definition use the guide's toy, a climber. `Climb` has the fields `camp : ℕ` (the
  height of the base camp) and `stops : List ℕ` (the heights of the stops made above it, oldest first).
  `c.height` is the last stop, or the camp if there is none. `Can c` says that the state `c` can occur: by `start`,
  by `up` (append a stop `d` above the current height) and by `move` (the oldest stop becomes the camp).
  `Up m l` says that the heights in `l` never go down, starting from `m`. `up3 m n` is the list of `n` stops, each
  3 above the one before. `pow3 k` is the `k`-th power of 3.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Replace each `sorry` by a definition or by tactics. After the `-- END SPEC` of a theorem, write `by` first. Your
own lemmas go above the theorem that uses them.

## Reading the goals

| You see | It means |
|---|---|
| `step s x y` | the state after `s`, with local input `x` and remote input `y` |
| `loc k`, `rem k` | the true local input and the true remote input of frame `k` |
| `s0`, `a0` | the start state; the client's first guess, made before any remote input is known |
| `auth step s0 loc rem k` | the authoritative state at frame `k` |
| `Reach step s0 a0 loc rem c` | the client state `c` can occur: `advance` and `receive` lead to it from the start |
| `c.conf`, `c.base`, `c.hist`, `c.lastRem` | the fields of the client `c` |
| `{ conf := k, base := s, hist := l, lastRem := a }` | a client with its fields written out; you can type it as `NC.mk k s l a` or `⟨k, s, l, a⟩` |
| `{ conf := k, … }.base` | a field of such a client, so `s`. `exact` and `rw` see through it, `dsimp only` cleans it up (R4) |
| `c.cur`, `c.now` | the state on the screen, and its frame number |
| `p.1`, `p.2` | the two parts of an entry `p` of `hist`: the remote input used, the state after the step |
| `l.getLast?` | `some x` if `x` is the last element of `l`, and `none` if `l` is empty |
| `o.getD x` | the value in the option `o`, or `x` if `o` is `none` |
| `c.hist[j]` | the entry at position `j`, counted from 0; it needs a proof of `j < c.hist.length` |
| `match c.hist.getLast? with …` | the body of `cur`; it becomes one branch when Lean knows the option |

---

## Part 1 · `Chain`

Here you write a definition: what a correct history is. The toy has a definition of the same kind. Each stop is
compared with the one before it, so the recursive call gets a new start value:

```lean
def Up (m : ℕ) (l : List ℕ) : Prop :=
  match l with
  | [] => True
  | x :: l => m ≤ x ∧ Up x l
```

In your definition two things change along the list: the state and the frame number. Test it on the table above:
`[(0, 1), (0, 2), (0, 3)]` from state 0 at frame 0 is a correct history, although two of the three guesses may be
wrong. Every step was made correctly with the input written next to it.

---

## Part 2 · `Inv`

Here you write the facts that hold in every client state that can occur and that make the induction work.

**W1: a true claim that is not inductive.** For the climber, "the camp is not above the climber"
(`c.camp ≤ c.height`) always holds. But the state with `camp := 0` and `stops := [5, 2]` satisfies it, and after
`move` the camp is at 5 and the climber at 2. That state cannot occur, but the claim does not exclude it. The
first state of the example is

```lean-goal
⊢ { camp := 0, stops := [5, 2] }.camp ≤ { camp := 0, stops := [5, 2] }.height ∧ ¬{ camp := 5, stops := [2] }.camp ≤ { camp := 5, stops := [2] }.height
```

**W2: a claim about the whole list survives.** `Up c.camp c.stops` speaks about the stops too. After `move`, the
new fact is a part of the old one (R2).

If a proof of milestone 3 or 4 gets stuck at a fact you cannot get, ask whether your invariant is too weak (add
the fact) or claims too much (a wrong guess in `hist` breaks it).

---

## Part 3 · `inv_advance`

Statement: if `Inv` holds for the client `c`, it holds for `advance step loc c`. One entry is appended to the
history. You need two lemmas of your own: `cur_cons` (which state a client with a non-empty history shows) and
`chain_snoc` (a chain stays a chain when a correct step is appended).

**R2 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a fact becomes its two parts. Lean unfolds definitions
here by itself, so this works on `Inv …` and on a recursive property of `p :: l`. Placeholders:
`(m x : ℕ) (l : List ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : Up m (x :: l) ⊢ G` | `h1 : m ≤ x, h2 : Up x l ⊢ G` |

**R5 · `refine ⟨h1, ?_⟩`** changes the **goal**: the part you know is given, the other part is left. The goal may
be a definition that unfolds to `A ∧ B`. `exact ⟨h1, h2⟩` gives both parts. `rfl` proves a part whose two sides
compute to the same thing, and `trivial` closes a property that computes to `True`. Placeholders:
`(m x : ℕ) (l : List ℕ) (h1 : m ≤ x)`.

| Before | After |
|---|---|
| `⊢ Up m (x :: l)` | `⊢ Up x l` |
| `⊢ Up m []` | no goals (`trivial`) |

**R6 · `simp only [D]`** changes the **goal**: a defined name becomes its body, and fields of a written-out state
are evaluated. A `match` stays as long as Lean does not know the value it looks at. Placeholders:
`(m x : ℕ) (l : List ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P { camp := m, stops := x :: l }.height` | `⊢ P (match (x :: l).getLast? with \| none => m \| some x => x)` |

If you have `h0 : c.stops = []`, the value is known, and the `match` becomes its branch:
`simp only [Climb.height, h0, List.getLast?_nil]`. The lemma `List.getLast?_nil` says `[].getLast? = none`.

| Before | After |
|---|---|
| `h0 : c.stops = [] ⊢ P c.height` | `⊢ P c.camp` |

**R15 · `rw [List.getLast?_cons]`** changes the **goal**: the last element of `x :: l` is the last element of `l`,
or `x` if `l` is empty. Placeholders: `{α : Type} (x : α) (l : List α) (P : Option α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x :: l).getLast?` | `⊢ P (some (l.getLast?.getD x))` |

**R10 · `cases e with | none => … | some q => …`** changes the **goal list**: one goal per value of the option
`e`. `e` may be any expression, here `l.getLast?`; every copy of it in the goal is replaced. After it, `rfl` often
closes both goals. Placeholders: `{α : Type} (l : List α) (P : Option α → Prop)`.

| Before | After |
|---|---|
| `⊢ P l.getLast?` | `⊢ P none`, `⊢ P (some val✝)` |

**R12 · `induction l generalizing m with | nil => … | cons x l ih => …`** changes the **goal list**: one goal for
the empty list, one for `x :: l` with the induction hypothesis (IH). `generalizing m` makes the IH hold for every
start value. You need that when the recursive call changes the start value. Several names are allowed:
`generalizing s k`. Hypotheses about these names move into the IH as premises. Placeholders:
`(Q : ℕ → List ℕ → Prop) (m : ℕ) (l : List ℕ)`.

| Before | After |
|---|---|
| `m : ℕ, l : List ℕ ⊢ Q m l` | `⊢ Q m []`, `tail_ih✝ : ∀ (m : ℕ), Q m tail✝ ⊢ Q m (head✝ :: tail✝)` |

**R14 · `have h := ih v hv`** changes the **context**: it adds the IH at a value `v`. **You** choose `v`, and `hv`
proves the premise. Choosing `v` well is a step of the proof. Placeholders: `(A B : ℕ → Prop) (v : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (m : ℕ), A m → B m, hv : A v ⊢ G` | `h : B v ⊢ G` |

**R16 · `rw [List.length_cons]`** changes the **goal**: the length of `x :: l`. Placeholders:
`{α : Type} (x : α) (l : List α) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x :: l).length` | `⊢ P (l.length + 1)` |

**R17 · `rw [Nat.add_right_comm a b c]`** changes the **goal**: the last two summands change places. A frame
number inside `loc (…)` or `auth … (…)` must have the right form before `exact` accepts it; `omega` proves
equations, but it does not rewrite inside another term. `rw [← Nat.add_assoc]` removes brackets. Without arguments,
`rw` takes the first sum of three it finds. Placeholders: `(a b c n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a + b + c)` | `⊢ P (a + c + b)` |
| `⊢ P (a + (n + 1))` | `⊢ P (a + n + 1)` |

**W3: follow a list whose start value changes.** From `h : Up m l` prove that every stop is at least `m`, by R12
with `generalizing m`. In the case `x :: l`, R2 gives `h1 : m ≤ x` and `h2 : Up x l`. The IH is used at `x`, since
`h2` speaks about `x`: `have h3 := ih x h2` (R14).

---

## Part 4 · `inv_receive`

Statement: if `Inv` holds for `c`, it holds after the true remote input of frame `c.conf` arrives. You need a
lemma of your own, `chain_replay`: what `replay` returns is a `Chain`.

**R13 · `induction n generalizing m with | zero => … | succ n ih => …`** changes the **goal list**: the same as
R12, for a number. Use it for a function that recurses on a number, such as `replay`. Placeholders:
`(Q : ℕ → ℕ → Prop) (m n : ℕ)`.

| Before | After |
|---|---|
| `m n : ℕ ⊢ Q m n` | `⊢ Q m 0`, `a✝ : ∀ (m : ℕ), Q m n✝ ⊢ Q m (n✝ + 1)` |

**R3 · `obtain ⟨m, l⟩ := c`** changes the **context and the goal**: a variable of a structure type becomes one
variable per field. A client has four: `obtain ⟨conf, base, hist, a⟩ := c`. Now you can do cases or induction on a
field. Placeholders: `(Q : Climb → Prop) (c : Climb)`.

| Before | After |
|---|---|
| `c : Climb ⊢ Q c` | `m : ℕ, l : List ℕ ⊢ Q { camp := m, stops := l }` |

**R4 · `dsimp only at h`** changes the **context**: after R3, a field of the written-out state becomes its value.
Several names are allowed: `dsimp only at h1 h2`. Placeholders: `(m : ℕ) (l : List ℕ) (Q : List ℕ → Prop)`.

| Before | After |
|---|---|
| `h : Q { camp := m, stops := l }.stops ⊢ G` | `h : Q l ⊢ G` |

**R9 · `cases l with | nil => … | cons x l => …`** changes the **goal list**: one goal per shape of the list, and no
IH. Placeholders: `{α : Type} (P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `⊢ P (head✝ :: tail✝)` |

**R11 · `split`** changes the **goal list**: one goal per branch of an `if`. The new fact has a name made by Lean.
`rename_i hA` gives it the name `hA`. Placeholders: `(A : Prop) [Decidable A] (u v : β) (P : β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if A then u else v)` | `h✝ : A ⊢ P u`, `h✝ : ¬A ⊢ P v` |

**R7 · `rw [f]`** changes the **goal**: a call of the recursive function `f` at `k + 1` becomes the right side of
that equation. Placeholders: `(k : ℕ) (P : ℕ → Prop)`, and `pow3` with `pow3 0 = 1`, `pow3 (k + 1) = pow3 k * 3`.

| Before | After |
|---|---|
| `⊢ P (pow3 (k + 1))` | `⊢ P (pow3 k * 3)` |

**R8 · `rw [← h]`** changes the **goal**: with `h : a = b`, every `b` becomes `a`. Use it to replace
`auth … conf` by the snapshot, and a true input by the guess that equals it. If the goal is an equation that is
now true by computation, `rw` closes it. Placeholders: `{α : Type} (a b : α) (P : α → Prop)`.

| Before | After |
|---|---|
| `h : a = b ⊢ P b` | `⊢ P a` |

**W4: a function that builds a list.** `(up3 m n).length = n` by R13 with `generalizing m`. In the case `n + 1`,
after R7 and R16, the goal is

```lean-goal
⊢ (up3 (m + 3) n).length + 1 = n + 1
```

The start value is now `m + 3`, so the IH is used there: `rw [ih (m + 3)]`.

---

## Part 5 · `inv_correct`

Statement: if `Inv` holds for `c`, and the entry at each position `j` of `c.hist` used the true remote input of
frame `c.conf + j`, then `c.cur` is the authoritative state at frame `c.now`. By R3, then R12 on `hist` with
`generalizing conf base`. In the case `p :: l`, use the IH at a client with history `l` whose snapshot is one frame
later.
You also use `cur_cons`, R2, R4, R6, R7, R8, R14, R16 and R17.

**R18 · a fact about all positions of `x :: l`** changes the **context**. Position 0 of `x :: l` is `x`, and
position `j + 1` is position `j` of `l`. Lean checks that by computation, so write the type you want:
`have h0 : Q x 0 := h 0 (Nat.succ_pos _)`. For the later positions, use `h` at `j + 1`. The bound
`j + 1 < (x :: l).length` is `Nat.succ_lt_succ hj`. Placeholders: `{α : Type} (x : α) (l : List α) (Q : α → ℕ → Prop)`.

| Before | After both `have`s |
|---|---|
| `h : ∀ (j : ℕ) (hj : j < (x :: l).length), Q (x :: l)[j] j ⊢ G` | `h0 : Q x 0, h' : ∀ (j : ℕ) (hj : j < l.length), Q l[j] (j + 1) ⊢ G` |

---

## Part 6 · `confirmed_correct`

Statement: in every client state that can occur, the snapshot is the authoritative state at frame `c.conf`, and if
the history is empty, so is the state on the screen. First prove your own lemma `inv_reach`: every state that can
occur satisfies `Inv`.

**R1 · `induction hr with | init => … | advance c _ ih => … | receive c _ ih => …`** changes the **goal list**:
one goal per rule of the inductive predicate. A rule that starts from an older state gives an IH about that state.
In the toy the rules are `start`, `up` and `move`. Placeholders: `(Q : Climb → Prop) (c : Climb) (hr : Can c)`.

| Before | After |
|---|---|
| `hr : Can c ⊢ Q c` | `⊢ Q { camp := 0, stops := [] }`, `h_ih✝ : Q c✝ ⊢ Q { camp := c✝.camp, stops := c✝.stops ++ [c✝.height + d✝] }`, `h_ih✝ : Q { camp := m✝, stops := x✝ :: l✝ } ⊢ Q { camp := x✝, stops := l✝ }` |

The rest is R2 or R5 for the first claim, and R6 with the equation `c.hist = []` and `List.getLast?_nil` for the
second.

---

## Part 7 · `predicted_correct`

Statement: if every guess in the history is the true input of its frame, the state on the screen is the
authoritative one. Combine `inv_reach` and milestone 5; no new entry is needed.

---

## Traps

- Do not claim in `Inv` that the states in `hist` are authoritative. A wrong guess makes that false, and
  `inv_advance` cannot be proved.
- Without `generalizing`, the IH speaks about the old state and frame only, so you cannot give it a new state. In
  `chain_snoc` and `inv_correct` the IH still has premises, and the error is `Application type mismatch`. In
  `chain_replay` it has none, and the error is `Function expected at ih`.
- `rw` compares the frame number too, although `cur` does not look at it. If `cur_cons` has the frame `k` on both
  sides, `chain_snoc` still works, but in `inv_correct` the rewrite with the result of the IH stops with
  `Did not find an occurrence of the pattern`: the goal has `conf := conf`, the IH has `conf := conf + 1`.
- `rw [auth]` works when the frame number has the form `k + 1`. On `auth … (conf + (l.length + 1))` it stops with
  `Failed to rewrite using equation theorems`. You do not need it there: the IH already reaches the last frame.
- `induction c.hist` does not help: the goal and your `Inv` fact still speak about `c`, so R2 cannot open the
  `Chain`. Use R3 first.
- `{ conf := conf, … }.base` in the goal is only a long way to write `base`. R4 (`dsimp only`) helps you read; the
  proofs also work without it. A defined name such as `now` is different: unfold it (R6) before R17.
- `cur` looks at the end of the list, but the induction takes the list apart at the front. `cur_cons` is the bridge.
  Apart from `cur_cons`, unfold `cur` only when the history is empty.
- The case "guess right" needs the guess at one point only: the first half of the `Chain` mentions `p.1`, and `auth`
  mentions the true input.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per action of a run | `induction hr with` | R1 |
| parts of `Inv …` or of a property of `p :: l` | `obtain ⟨h1, h2⟩ := h` | R2 |
| a client → its fields | `obtain ⟨conf, base, hist, a⟩ := c` | R3 |
| `{ … }.base` → `base` | `dsimp only at h` | R4 |
| prove a property that unfolds to `A ∧ B` | `refine ⟨h1, ?_⟩`, `exact ⟨rfl, h2⟩`; for `[]`: `trivial` | R5 |
| unfold a definition; evaluate its `match` | `simp only [D]`; `simp only [D, h0, List.getLast?_nil]` | R6 |
| one step of a recursive function | `rw [f]` | R7 |
| replace the right side by the left side | `rw [← h]` | R8 |
| empty or non-empty list | `cases l with` | R9 |
| `none` or `some` | `cases l.getLast? with` | R10 |
| both branches of an `if` | `split`, then `rename_i hA` | R11 |
| induction on a list, for every start | `induction l generalizing s k with` | R12 |
| induction on a number, for every start | `induction n generalizing s k with` | R13 |
| the IH at a new start | `have h := ih v hv` | R14 |
| the last element of `p :: l` | `rw [List.getLast?_cons]` | R15 |
| the length of `p :: l` | `rw [List.length_cons]` | R16 |
| bring a frame number into the right form | `rw [Nat.add_right_comm]`, `rw [← Nat.add_assoc]` | R17 |
| positions of `p :: l` | `h 0 (Nat.succ_pos _)`, `h (j + 1) (Nat.succ_lt_succ hj)` | R18 |

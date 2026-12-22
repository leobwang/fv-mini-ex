# M369 · Write-ahead journaling makes a two-block update atomic: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the tactic `interval_cases`, `List.take` as a crash,
and a *write-ahead journal*. A disk writes one *block* at a time, and a crash can fall between any two writes. An
update is *atomic* if, after a crash and recovery, either all of it or none of it is there; a mix is called *torn*.
The journal gets this from a disk that is atomic only block by block: the new values go to a separate log first, and
one more block, the *commit flag*, says whether the log is complete.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (for example `P : List Ev → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- The guide's own example is a scoreboard. `Board` has the fields `home away : ℕ` and `over : Bool`. An event `Ev` is
  `.home n`, `.away n` (add `n` to that score) or `.whistle` (sets `over` to true). `score b e` is the board after one
  event, `play b es := es.foldl score b` the board after a list of events, `game` the list
  `[.home 2, .away 3, .whistle]`, and `bonus b` the list `[]` if `b.over`, else `[.home 1]`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List.take k ws`, `ws.take k` | the first `k` elements of `ws`; all of `ws` if `k` is at least its length |
| `List.foldl apply1 d ws` | the disk after the writes in `ws`, first to last: `applyAll d ws` unfolded |
| `W.l0 a` | the write that puts `a` into log block `l0`; the spec writes `.l0 a` |
| `{ d with l0 := v }` | the disk `d`, except that `l0` is `v`. Lean prints all five fields: `{ d0 := d.d0, d1 := d.d1, l0 := v, … }` |
| `if d.commit = true then … else …` | the spec's `if d.commit then … else …` |
| `(a, b) : ℤ × ℤ` | a pair of integers |
| `¬x = y` | the same as `x ≠ y` |
| `case pos`, `case neg` | after `by_cases`: the goal where the statement holds, and the one where it does not |
| `case pos.«3»` | after `interval_cases k`: the goal for `k = 3` |

---

## Part 1 · `inPlace_tears`

Statement: for some `k`, a crash after `k` writes of the in-place update leaves the data `(a, d.d1)`, even after
recovery: the first block new, the second old. That is neither the old pair `data d` nor the new pair `(a, b)`. The hypotheses `ha`, `hb` say that both new values really differ from the old
ones. Without them there may be nothing to tear.

One call of `simp` with all the names does R1–R5 together. The entries show what each name contributes.

**R1 · `simp [es]`** changes the **goal**: `es` is replaced by its elements, and `take` with a numeral is computed.
Placeholders: `(P : List Ev → Prop)`; here `es` is `game`.

| Before | After |
|---|---|
| `⊢ P (List.take 2 game)` | `⊢ P [Ev.home 2, Ev.away 3]` |

**R2 · `simp [f]`** for `f b es := es.foldl g b` changes the **goal**: a run over a known list becomes nested single
steps, the first one innermost. Placeholders: `(b : Board) (P : Board → Prop)`; here `f` is `play` and `g` is `score`.

| Before | After |
|---|---|
| `⊢ P (play b [Ev.home 2, Ev.whistle])` | `⊢ P (score (score b (Ev.home 2)) Ev.whistle)` |

**R3 · `simp [g]`** changes the **goal**: the `match` in `g` takes the branch of the known constructor, and the new
structure is written out. Reading a field of it, as in `{ home := 5, … }.home`, is then computed by `simp` too.
Placeholders: `(b : Board) (n : ℕ) (P : Board → Prop)`.

| Before | After |
|---|---|
| `⊢ P (score b (Ev.away n))` | `⊢ P { home := b.home, away := b.away + n, over := b.over }` |

**R4 · `simp` on pairs** changes the **goal**: pairs are equal when both components are. For `≠` you get an
implication. If one component is the same on both sides, only the statement about the other one is left (last two rows).
Placeholders: `(x y u v : ℤ) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P ((x, y) = (u, v))` | `⊢ P (x = u ∧ y = v)` |
| `⊢ P ((x, y) ≠ (u, v))` | `⊢ P (x = u → ¬y = v)` |
| `⊢ P ((x, y) ≠ (x, v))` | `⊢ P ¬y = v` |
| `⊢ P ((x, y) ≠ (u, y))` | `⊢ P ¬x = u` |

**R5 · `simp [h]`** for `h : b = false` or `h : b = true` changes the **goal**: an `if` on the boolean `b` becomes the
right branch. If you have no such `h`, **`cases h : b`** changes the **goal list and the context**: it gives one goal per
value and adds `h` to each. Placeholders: `(c : Board) (G : Prop) (x y : ℕ) (P : ℕ → Prop)`; here `b` is `c.over`.

| Before | After |
|---|---|
| `h : c.over = false ⊢ P (if c.over = true then x else y)` | `⊢ P y` |

| Before | After `cases h : c.over` |
|---|---|
| `⊢ G` | `h : c.over = false ⊢ G`, `h : c.over = true ⊢ G` |

**R6 · `exact h.symm`** **closes** the goal `¬y = x` or `y ≠ x`, given `h : x ≠ y`. Placeholders: `(x y : ℤ)`; the
example closes this goal:

| Before |
|---|
| `h : x ≠ y ⊢ ¬y = x` |

**W1: a game broken off after two events.** The claim is `∃ n`, after `n` events the away score has changed but the
game is not over. `refine ⟨2, ?_⟩` gives the witness:

```lean-goal
⊢ (play b (List.take 2 game)).away ≠ b.away ∧ (play b (List.take 2 game)).over = false
```

`simp [game, play, score]` computes the board. It proves the first part and leaves the second, which is a hypothesis:

```lean-goal
⊢ b.over = false
```

---

## Part 2 · `update_atomic`

Statement: let `k` be the number of writes that reached the disk. After recovery the data is the old pair `data d` if
`k < 3`, and the new pair `(a, b)` otherwise. So it is never torn, and the third write, `commit`, decides which pair you
get. For `k ≥ 6` nothing was lost, and the new pair is there. The hypothesis `h` says that no earlier update is waiting
in the log. `recover` always leaves a disk like that.

### From every `k` to finitely many

**R7 · `by_cases h : p`** changes the **goal list**: the same goal twice, first with `h : p`, then with `h : ¬p`.
Placeholders: `(n : ℕ) (P : ℕ → Prop)`; here `p` is `n ≤ 2`.

| Before | After |
|---|---|
| `⊢ P n` | `h : n ≤ 2 ⊢ P n`, `h : ¬n ≤ 2 ⊢ P n` |

**R8 · `interval_cases n`** changes the **goal list**: one goal per possible value of `n`. It looks for an upper bound of
`n` in the context; the lower bound 0 of a natural number is known. Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : n ≤ 2 ⊢ P n` | `⊢ P 0`, `⊢ P 1`, `⊢ P 2` |

**R9 · `t <;> u`** changes the **goal list**: it runs `u` on every goal that `t` leaves. If `u` closes each of them,
nothing is left. Write `interval_cases n <;> simp [names]`. Placeholders: `(n : ℕ)`; in the example
`interval_cases n <;> simp` closes this goal:

| Before |
|---|
| `h : n ≤ 2 ⊢ n * n ≤ 4` |

### When `take` cuts nothing off

**R10 · `rw [List.take_of_length_le]`** changes the **goal list**. The lemma is
`List.take_of_length_le : l.length ≤ i → List.take i l = l`, so the goal is rewritten and a side goal is added. Write
`rw [List.take_of_length_le (by …)]` to prove the side goal on the spot. Placeholders:
`{α : Type} (es : List α) (n : ℕ) (P : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (List.take n es)` | `⊢ P es`, `⊢ es.length ≤ n` |

**R11 · `simp [es]`** changes the **goal**: the length of a defined list becomes a numeral. Placeholders: `(n : ℕ)`; here
`es` is `game`.

| Before | After |
|---|---|
| `⊢ game.length ≤ n` | `⊢ 3 ≤ n` |

**R12 · `omega`** **closes** linear facts about `ℕ` and `ℤ`. It uses the hypotheses, also negated ones.
Placeholders: `(n : ℕ)`; the example closes this goal:

| Before |
|---|
| `h : ¬n ≤ 2 ⊢ 3 ≤ n` |

### When the number stays a variable

**R13 · `simp [h]`** for `h : ¬p` changes the **goal**: `if p then x else y` becomes `y`. With `h : p` it becomes `x`. If
`p` is about numbers, `have h : ¬p := by omega` proves such an `h` from the context. Placeholders:
`(n x y : ℕ) (P : ℕ → Prop)`; here `p` is `n < 2`.

| Before | After |
|---|---|
| `h : ¬n < 2 ⊢ P (if n < 2 then x else y)` | `⊢ P y` |

**W2: a game broken off early.** Given `hn : n ≤ 3`, the claim is that the away score has grown by 3 unless `n < 2`.
`interval_cases n` (R8) gives four goals. The one for 1 is

```lean-goal
⊢ (play b (List.take 1 game)).away = if 1 < 2 then b.away else b.away + 3
```

and `simp [game, play, score]` closes all four. It decides `1 < 2` by itself, because both sides are numerals.

**W3: a game played to the end.** The same claim, given `hn : ¬n ≤ 3`. R10 with `(by simp [game]; omega)` (R11, R12)
removes the `take`:

```lean-goal
⊢ (play b game).away = if n < 2 then b.away else b.away + 3
```

Now `have h2 : ¬n < 2 := by omega` and `simp [game, play, score, h2]` (R13) close it.

---

## Part 3 · `recover_restart`

Statement: `recover (applyAll d ((replay d).take j)) = recover d`. The machine crashes again after `j` writes of the
recovery, and recovery starts over. The final disk is the same as if the first recovery had finished, for every disk
`d`. For `j ≥ 3` nothing of the first recovery is lost, and the theorem says `recover (recover d) = recover d`:
recovery is *idempotent*, doing it twice is the same as doing it once.

The entries are those of Parts 1 and 2. New is the order: the list `replay d` is known only after `cases h : d.commit`
(R5), so split on the flag first.

**W4: a list that depends on a flag.** The claim is about the length of `bonus b`. After the split, two goals have the
same text, and only `h` tells them apart:

| Before | After `cases h : b.over` |
|---|---|
| `⊢ (bonus b).length ≤ 1` | `h : b.over = false ⊢ (bonus b).length ≤ 1`, `h : b.over = true ⊢ (bonus b).length ≤ 1` |

`simp [bonus, h]` closes each: `bonus` brings up the `if`, and `h` decides it.

---

## Traps

- `interval_cases k` alone fails with "interval_cases failed: could not find upper bound on k". Do `by_cases hk : k ≤ 6`
  first; the case `¬k ≤ 6` then needs R10.
- If `simp` stops at a goal full of `applyAll …` or `apply1 …`, that name is missing from its list. If it stops at
  `if d.commit = true then …`, the fact `h` is missing. If it stops at `k < 3 → …`, the fact `¬k < 3` is missing (R13).
- `cases d.commit` without `h :` changes nothing you can use in `recover_restart`. The flag is hidden inside `replay d`,
  and when `simp` brings it up, nothing is known about it.
- `omega` does not compute `(update a b).length`; it treats it as an unknown number. Use `simp [update]` first (R11).
- The order of the writes is the whole point. If `commit` were written before the log, a crash right after it would make
  `recover` copy whatever was left in the log, and `update_atomic` would be false. If recovery cleared the flag before
  copying, a second crash could leave torn data, and `recover_restart` would be false.
- What is not proved: real disks may reorder writes in their cache, so a real journal needs a flush before and after the
  commit write. The model has program order built in.
- There is a shorter route that skips R7, R8 and R10–R13. `rcases k with _|_|_|_|_|_|k` splits `k` into 0, 1, …, 5 and
  `k + 6`, and `simp` can compute `take (k + 6)` on a list of six elements. The entries here teach the route that does
  not need one `_` per element.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| give the witness of `∃ k, …` | `refine ⟨_, ?_⟩` with your number for `_` | W1 |
| compute a run over a known list | `simp [list, run, step]` | R1, R2, R3 |
| equal or different pairs | `simp` | R4 |
| decide `if b then … else …` | `simp [h]` with `h : b = true` or `h : b = false` | R5 |
| get such an `h` | `cases h : b` | R5 |
| turn `x ≠ y` around | `h.symm` | R6 |
| small `k` or large `k`? | `by_cases hk : k ≤ 6` | R7 |
| one goal per value of `k` | `interval_cases k` | R8 |
| the same tactic on all goals | `t <;> u` | R9 |
| remove a `take` that cuts nothing | `rw [List.take_of_length_le (by …)]` | R10, W3 |
| its length condition | `simp [list]; omega` | R11, R12 |
| decide `if k < 3 then … else …` for a variable `k` | `have h3 : ¬k < 3 := by omega`, then `simp [h3]` | R13, W3 |

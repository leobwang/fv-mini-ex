# M053 · Min-stack with a prefix-min column: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the guide item marked **Rn** there:
Playlist's `well_formed` for R1 (with `new` and `r1_last_pick`), function **rn_…** for the others.
Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs, `Vec` and its view `v@`,
`spec fn`, `proof fn`, `proof { }` blocks, `&mut self` with `old(self)`/`final(self)`; `exists`
and `s.contains(x)` in specs; Rust modules and private fields; `impl View` and `self@` (E088,
M049); a frozen client outside the module (M051). **New here:** an invariant you write yourself as
a plain `spec fn well_formed` threaded through `requires`/`ensures` (Style W), an auxiliary column
kept beside the data, an `exists` under a `forall` (and why it needs a name), and keeping the
`exists` witnesses valid when the Vecs change.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M053` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `final(self).well_formed()` | at the return, one conjunct of `well_formed` is not known for the new field values; the ✘ in the tree marks it | for an `occurs_in`/`heard` conjunct: carry the old witnesses (R5) and name the new one (R4); for a length conjunct: change both Vecs (R3) |
| postcondition not satisfied, on `new`'s `s.well_formed()` (and nothing else) | `well_formed` is `false`, or false for two empty Vecs | fill in `well_formed` (R1) |
| postcondition not satisfied, on `get_min`'s or `min_at`'s clauses | `well_formed` does not give what the frozen readers need: too weak | add the missing conjunct (R1) |
| possible arithmetic underflow/overflow on `self.mins.len() - 1` | `mins` is not known to be as long as `items` | the length conjunct (R1) |
| precondition not satisfied, on `min_at`'s `self.mins[i]` | `i < self@.len()` does not give `i < mins.len()` | the length conjunct (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| Could not automatically infer triggers for this quantifier | a `forall` whose only term with its variable sits inside an inner `exists` | name the `exists` with a spec fn (R2) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))`, `old(self)` as
`mut_ref_current(old(self))`, `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `well_formed`

Statement: `MinStack` holds two private `Vec<i64>` fields of `mod min_stack`: `items`, the stack
with its top last, and `mins`, a column with one entry per item. Its view `s@` is `items@`. You
write the body of `well_formed`, the invariant that `push`, `pop`, `get_min` and `min_at` require
and that `new`, `push` and `pop` ensure. It must say that `mins[i]` is the minimum of `items[0..=i]`
(`items[0]`, …, `items[i]`): no larger than any of them, and one of them. The given
`occurs_in(s, i, v)` is the spec fn "v is one of `s[0]`, …, `s[i]`". `get_min` is frozen with its
body: it returns the top of `mins`, so `well_formed` must make that entry exist, bound the whole
view from below, and occur in it. `min_at(i)` is frozen too: it returns `mins[i]` as the minimum
of `items[0..=i]`, so `well_formed` must say this for every index, not only the top.

### Writing the invariant

**R1 · the body of `spec fn well_formed(&self) -> bool`** is a choice, one conjunct per line with
`&&&`. Style W: it is an ordinary spec fn, so it changes the **context** only where a `requires`
says so, and the **goal list** wherever an `ensures` asks for it (a constructor's result, a
`&mut self` method's `final(self)`). Too weak, and a method that reads the fields fails. Too strong
(the stub's `false`), and only the constructor fails, because every `requires well_formed()` then
gives anything. Placeholders: `Playlist` with `songs: Vec<u32>` (track numbers) and a column
`picks: Vec<u32>`, one entry per song; `well_formed`: equal lengths, and `picks[i]` is one of
`songs[0]`, …, `songs[i]`, written `heard(songs@, i + 1, picks[i])`, where `heard(s, n, v)` says
"v is one of the first n entries of s". `r1_last_pick` reads `picks` at the last song.

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.picks.len() == self.songs.len()` | ✗ precondition `self.picks[self.songs.len() - 1]` · ✗ assertion `assert(forall\|k: int\| 0 <= k < n ==> self.songs[k] == old(self).songs[k]);` · ✗ assertion `assert(self.songs[n as int] == x);` |
| off R1 `&&& forall\|i: int\| 0 <= i < self.songs.len() ==> heard(self.songs@, i + 1, self.picks[i])` | ✗ postcondition `self.songs@.contains(r),` |
| probe `&&& false` | ✗ unknown: postcondition not satisfied, at `new`'s `p.well_formed()` only |

Without the length conjunct, `picks` may be shorter than `songs`, so the read in `r1_last_pick` may
be out of range; in `w1_play` (Part W) `n` is `picks.len()`, and `songs[n]` is no longer known to be
the new song. Without the `heard` conjunct only the reader that needs it fails: `w1_play` still
verifies, since it must now prove less.

### An `exists` under a `forall`

**R2 · a named spec fn for an `exists` that sits under a `forall`** changes what a **goal** of the
shape `forall i. … ==> exists k. …` can be proved from. To prove it, the verifier takes an
arbitrary `i` and must use the facts it has about that `i`. Those facts fire on a term such as
`p[i]` (their trigger), and a term counts only outside any quantifier. Spelled out,
`exists|k| … s[k] == p[i]`, the only `p[i]` sits inside the `exists`, so nothing fires and the
goal fails even when it is exactly a fact the verifier already has. Inside a named predicate,
`heard(s, i + 1, p[i])`, the `p[i]` is outside every quantifier, and it works. Verus also refuses
the spelled-out `forall` without a `#[trigger]` mark ("Could not automatically infer triggers").
In the exercise, `final(self).well_formed()` is such a goal in `push` and `pop`; the given
`occurs_in` is the name. Placeholders: `s: Seq<u32>`, `p: Seq<u32>` with
`forall|i| 0 <= i < p.len() ==> heard(s, i + 1, p[i])` known.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|i: int\| 0 <= i < p.len() ==> exists\|k: int\| 0 <= k < i + 1 && s[k] == #[trigger] p[i]);` | ✗ unknown |
| probe `assert(forall\|i: int\| 0 <= i < p.len() ==> heard(s, i + 1, p[i]));` | ✓ known |

Both lines say the same as the `requires`; only the named one is proved.

## Part 2 · `push`

Statement: `push(&mut self, x)` requires `old(self).well_formed()` and ensures
`final(self).well_formed()` and `final(self)@ == old(self)@.push(x)`. Aim for O(1) (Verus does
not check it): append one entry to `mins`, the minimum of `x` and the old top of `mins` (just `x`
on an empty stack). `new` (two empty Vecs), `get_min` and `min_at` are given.

### Changing the fields under a Style W invariant

**R3 · `requires old(self).well_formed()` and `ensures final(self).well_formed()`** on a
`&mut self` method: the first changes the **context** (the invariant of the value at the start
is known), the second the **goal list** (the invariant of the value at the return must be proved).
It is a goal only at the return, so a field may be changed by any `&mut` call, such as
`self.jars.push(x)`, and the state in between may break it. (Under a
`#[verifier::type_invariant]`, as in M052, such a call on a field is rejected.) In the body,
`old(self)` is the value at the start. Placeholders: `Pantry` with `jars` and `lids`, both
`Vec<u32>`, and `well_formed` = equal lengths; `r3_add` adds a jar and its lid.

| Experiment | Verifier |
|---|---|
| off R3 `old(self).well_formed(),` | ✗ postcondition `final(self).well_formed(),` · ✘ `(mut_ref_future(old(self))).well_formed()` |
| probe `assert(self.well_formed());` | ✗ unknown |
| probe `assert(self.jars@ == old(self).jars@.push(x));` | ✓ known |
| off R3 `self.lids.push(x);` | ✗ postcondition `final(self).well_formed(),` · ✘ `(mut_ref_future(old(self))).well_formed()` |

The first probe sits between the two pushes, where one jar has no lid yet: the invariant is false
there, and nothing requires it.

### Naming a witness

**R4 · `assert(t[w] == v);`** before a **goal** `exists|k| P(k)` (here hidden in `heard`) changes
the **context**: it puts the term `t[w]` there, and the verifier then finds `P(w)`. It never
searches for a `k` by itself. Placeholders: `s: Seq<u32>`, `x: u32`; the goal "x is one of the
entries of `s.push(x)`", with witness the last index `s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(heard(s.push(x), s.len() as int + 1, x));` | ✗ unknown |
| off R4 `assert(s.push(x)[s.len() as int] == x);` | ✗ postcondition `heard(s.push(x), s.len() as int + 1, x),` |

The probe sits above the step. In the exercise, the new top of `mins` is `x` or the old top: when
it is `x`, its witness is the new last index of `items`, and the verifier needs it named.

### Carrying the old witnesses over

**R5 · `assert(forall|k: int| 0 <= k < n ==> t[k] == s[k]);`** changes the **context** after a
sequence `s` became `t` (a push or a pop). Each old fact `heard(s, i + 1, p[i])` has its witness
`k` in `s`; the assert makes each such `s[k]` (with `k < n`) also `t[k]`, so the fact holds for
`t`. Without it the verifier does not connect the two. The witnesses must lie below `n`: here
`p.len() == s.len()` and `k <= i < p.len()`. In a `&mut self` method, `s` is the field at the
start, `old(self).items`. Placeholders: `s`, `p: Seq<u32>` with `p.len() == s.len()`, and
`t = s.push(x)`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(forall\|k: int\| 0 <= k < s.len() ==> s.push(x)[k] == s[k]);` | ✗ postcondition `forall\|i: int\| 0 <= i < p.len() ==> heard(s.push(x), i + 1, p[i]),` |

### Worked combination

**W1 · R1 + R3 + R4 + R5:** play song `x` on a `Playlist`. Its pick is `x`, or (with `keep`, on a
non-empty playlist) the previous pick again. Push onto both Vecs (R3), carry the old witnesses
over with `old(self)` (R5), and name the new last song (R4). Every pick, old or new, then has a
witness among the new songs.

| Experiment | Verifier |
|---|---|
| off W1 `assert(forall\|k: int\| 0 <= k < n ==> self.songs[k] == old(self).songs[k]);` | ✗ postcondition `final(self).well_formed(),` · ✘ `heard((mut_ref_future(old(self))).songs.view(), i + 1, (mut_ref_future(old(self))).picks.view().index(i))` |
| off W1 `assert(self.songs[n as int] == x);` | ✗ postcondition `final(self).well_formed(),` · ✘ `heard((mut_ref_future(old(self))).songs.view(), i + 1, (mut_ref_future(old(self))).picks.view().index(i))` |

The second step is needed because, when the pick is `x`, only index `n` witnesses it. The exercise's `push` is W1 with the pick rule "the smaller of `x` and the old top",
plus the lower-bound conjunct, which the verifier keeps by itself once `m` is right.

## Part 3 · `pop`

Statement: `pop(&mut self)` returns `None` and changes nothing on an empty stack; otherwise it
returns `Some(old(self)@.last())` and leaves `old(self)@.drop_last()`. It keeps `well_formed`.
Aim for O(1), unchecked: no new entry, the entries below the top are still right, so pop both
Vecs (R3). `Vec::pop` already has the contract the spec asks for,
stated on `items@`, so return its result. Then carry the remaining witnesses over as in R5, with
`old(self).items` for the start value and `self.items.len()` as the bound.

## Traps

- **The stub's `false` hides the other holes.** With `well_formed` false, every `requires` gives
  anything, so only `new` fails. Fill `well_formed` first.
- **Too weak fails in `get_min` or `min_at`, too strong fails in `new`.** The frozen readers take
  one entry of `mins` and must prove their clauses from `well_formed` alone. Read the error's
  location.
- **A top-only invariant is too weak.** "The top of `mins` is the minimum of `items`" satisfies
  `get_min`, but `min_at` fails on both of its clauses, which are about any index `i`: the
  whole column must be right.
- **Write the "is one of" conjunct through `occurs_in`** (R2). Spelled out as a nested `exists`
  without a mark, Verus refuses it ("Could not automatically infer triggers for this
  quantifier") and verifies nothing. With `#[trigger] self.mins[i]` added, `get_min` and `min_at`
  verify, but `push` and `pop` then fail on `final(self).well_formed()` with ✘ on that conjunct,
  whatever proof you add.
- **Do not mark the `occurs_in` call as the trigger.** With
  `#[trigger] occurs_in(self.items@, i, self.mins[i])`, the `forall` fires only on a whole
  `occurs_in` term, which `get_min` never mentions: `self@.contains(r)` fails, and so do `push`
  and `pop` (`min_at`, whose `ensures` names `occurs_in`, still verifies). Unmarked, Verus picks
  `self.mins[i]` (with a low-confidence note), which is right.
- **Every witness must be named in the new `items`** (R4, R5): the old ones by "the prefix is
  unchanged", the new top's by the value at index `n`. Neither is found automatically.
- **Pop both Vecs.** Popping only `items` breaks the length conjunct (✘ on it at the return).
- **O(1) is not verified.** Verus checks what `push` and `pop` return and leave, not how long
  they take. A `pop` that rescans `items` to rebuild the top of `mins` also passes, but misses the
  point: the entries below the top are already right. The frozen `get_min` and `min_at` force the
  column to be correct at every index; they do not force it to be kept cheaply.
- **Style W, not a type invariant.** `self.items.push(x)` is a `&mut` call on a field: fine here,
  rejected under `#[verifier::type_invariant]` (M052).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant on the fields, Style W | `spec fn well_formed(&self) -> bool { &&& … &&& … }` | R1 |
| "v is one of s[0..=i]" under a `forall` | a named spec fn (`occurs_in(s, i, v)`), never a nested `exists` | R2 |
| keep the invariant across a `&mut self` method | `requires old(self).well_formed()`, `ensures final(self).well_formed()` | R3 |
| change a Vec field | `self.v.push(x);`, `self.v.pop();` (allowed under Style W) | R3 |
| the value at the start, in the body | `old(self).items` | R3, R5 |
| prove an `exists` | `assert(t[w] == v);` with the witness `w` | R4 |
| keep old witnesses after a push or pop | `assert(forall\|k: int\| 0 <= k < n ==> t[k] == s[k]);` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

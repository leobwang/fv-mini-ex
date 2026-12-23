# H124 · KV-cache offload never reads a block in flight: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R3 is the
method `arrive`), and entries **W1**, **W2** are `w1_check_in` and `w2_find_vacant`. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `usize`, `Vec` and its
view `v@`, `v.set(i, x)`, `v.push(x)`, `for` loops with invariants, `&mut self` with
`old`/`final`, `spec fn`, `assert forall … implies … by { … }`, `Option` results with `is` and
`matches`. **Seen before, repeated here** so the sheet stands alone: a ghost field written in a
`proof { }` block (M192), two-state lemmas with `let ghost pre = *self;` and a bridging
`assert forall` (H107), an `exists` goal that needs its witness named (M192). **New here:**
writing the whole struct invariant for a state machine kept in a `Vec` of enum entries; slot
ownership stated in both directions (named ⇒ used, used ⇒ some entry names it); "no slot named
twice"; where the valid copy of data lives while a transfer is in flight; firing a forall whose
body is an `exists` to refute "free"; `match` on an enum entry of a `Vec`.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. With
**RDMA** (remote direct memory access) the **NIC** (network interface card) copies memory between
two hosts, and no CPU touches the bytes: an **RDMA WRITE** copies local memory into the remote
host's memory, an **RDMA READ** copies remote memory into local memory. Each transfer is posted
on a **QP** (queue pair: a send queue and a receive queue that the NIC serves), and the NIC
reports a **completion** when the transfer is done. Only then is the destination written and the
source free to reuse; before it, the destination holds garbage and the source must not change.
Transfers on one QP complete in order, but nothing orders completions across QPs, and an offload
manager uses several, so here `complete(b)` may come for any block in flight. The application:
an LLM server keeps its **KV cache** (the attention keys and values of the tokens seen so far,
cut into blocks) in GPU memory, and moves cold blocks to a remote host's memory (*evict*, an RDMA
WRITE) and back (*fetch*, an RDMA READ). Its bugs are the DMA hazards: reading a block whose READ
has not landed (stale GPU slot), writing a block whose WRITE is still reading it (the remote copy
gets half-old data), and reusing a slot that a transfer in flight still names. In the exercise a
block's data is a ghost int tag: `content@[b]` is what block `b` should hold, `gpu_mem@[g]` and
`rem_mem@[r]` are what the slots hold.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H124` checks that.
To try a step of the exercise on its own, copy your `problem.rs` somewhere, edit the copy, and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `post.wf()` / `final(self).wf()` | some conjunct of your invariant is not known for the new state; the tree marks it `✘` | a bridging `assert forall` (R4), a witness (R5), or a stronger invariant |
| postcondition not satisfied on `r is Some <==> (… && exists …)` | a return gives the wrong variant for some input, or the `exists` lacks its witness | assert the fact at the witness before returning Some (R5); before None, refute every candidate (R6) |
| assertion failed on an `assert forall … implies !…free(…) by { … }` | the body never mentions the term that fires the invariant's `exists` | mention the used bit inside the body (R6) |
| precondition not satisfied at a lemma call | the state you pass does not match one of the lemma's `requires` (a bit not set or cleared, a tag not copied) | do the missing update before the call |
| unexpected ghost block attribute None | `Ghost(seq![…])` written inside an exec expression; reported before verification | `let ghost t = seq![…];` first, then `Ghost(t)` |
| note: function body check: not all errors may have been reported | printed beside a real error | nothing; fix the errors listed |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`,
`old(self)`/`final(self)` of a `&mut self` as `mut_ref_current(old(self))`/`mut_ref_future(old(self))`,
and a proof fn's parameter `post` as `old(post)`. For `bool` and `Option` results specified with
`<==>`, the `✔/✘` marks are not reliable: find the input that breaks the clause instead.

---

## Part 1 · `wf`

Statement: write the invariant that `new` establishes and every method keeps. It is yours: the
frozen spec only says what each method must do. It has to be strong enough that `read_block`'s
"`gpu_mem@[g] == content@[b]`" follows, that `find_free`'s answer is really a free slot, and that a
landing transfer disturbs no other block.

The six roles, as in the SKELETON: (a) sizes; (b) named slots in range; (c) a named slot is used;
(d) a used slot is named by some block, an `exists`; (e) no slot named twice; (f) each block's tag
matches its **valid copy**, which is the *source* while a transfer is in flight: `Evicting(g, _)`
still reads GPU slot `g`, and `Fetching(_, r)` still has its data only in remote slot `r`. Role (f)
is the whole safety argument. Roles (c) and (d) make the bits mean "named"; (e) makes a landing
copy, or an `append`, touch one block only.

Write (c) and (d) as two foralls, not as one `gpu_used[g] == !gpu_free(st, g)`: in the `==` form,
every lemma proves an equality between two foralls, both directions, for every slot. With (c) and
(d) each step is the pattern of W1: one bridge and one witness.

Role (e) is a `forall` over two indices into the same sequence. Mark both reads with
`#[trigger]`: the two marked terms form **one** trigger, which fires on each pair of entries the
proof mentions. The shape, on a plain `s: Seq<u8>` and a spec fn `f`:
`forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j ==> f(#[trigger] s[i]) != f(#[trigger] s[j])`.
Mark only the `s[i]` read and Verus stops before verifying: "trigger does not cover variable j".
Mark neither, and it picks the same pair by itself, with a "low confidence" trigger note that is
harmless (`tools/check-file` prints it; plain `./check` hides such notes and says how many).

Role (e) also needs the "names a slot at all" guard (`gslot(…) >= 0`): every `Remote` entry has
`gslot` -1, so without it "postcondition not satisfied" on `s.wf()` in `new` (blocks 2 and 3) and
on `post.wf()` in `lemma_evict_done`.

## Part 2 · `new`

Statement: four blocks (two on the GPU, two remote), 2 GPU slots, 4 remote slots, the tags given.
`vec![…]` literals give `st`, `gpu_used` and `rem_used` with known views. The ghost sequences must
be bound first: `Ghost(seq![10int, 11, 12, 13])` inside the struct literal is rejected before
verification ("unexpected ghost block attribute None"); `let ghost content = seq![…];` and then
`content: Ghost(content)` works. With a right `wf`, nothing else is needed.

## Part 3 · `read_block`

Statement: `Some(g)` exactly when `st[b]` is `Gpu(g)`, and then `gpu_mem@[g] == content@[b]`. A
block in flight reads as absent: the policy of the GOAL.

**R1 · `match v[i] { Stay::In(x) => …, Stay::Out => … }` on a Copy enum** changes the **context**:
in each arm the verifier knows that `v[i]` is that variant, with `x` its payload, and a spec fn
with a `match` (`room_of`) unfolds on it by itself. `#[derive(Clone, Copy)]` is what lets
`let s = v[i];` copy an entry out of the `Vec` (without it: E0507, "cannot move out of index");
a `match v[i]` that binds only `usize` payloads compiles either way. Placeholders:
the guide's `enum Stay { Out, In(usize) }`, `v: &Vec<Stay>`, `i: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(v[i as int] == Stay::In(x));` | ✓ known |
| probe `assert(room_of(v[i as int]) == x);` | ✓ known |

The exercise's `read_block` is R1 with four variants; its second `ensures` is your `wf`'s role (f).

## Part 4 · `append`

Statement: succeed exactly on `Gpu(g)`, and then write `v` into both `content@[b]` and
`gpu_mem@[g]`. An `Evicting` block is refused: its WRITE is still reading slot `g`.

**R2 · `proof { h.tab@ = h.tab@.update(i as int, amt@); }`** changes the **context**: a `Ghost`
field is written only in ghost code, and afterwards `h.tab@` is the new sequence. Exec fields are
untouched. Placeholders: the guide's `struct Hotel { stay, taken, tab: Ghost<Seq<int>> }`,
`amt: Ghost<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `proof { h.tab@ = h.tab@.update(i as int, amt@); }` | ✗ postcondition `final(h).tab@ == old(h).tab@.update(i as int, amt@),` · ✘ `(mut_ref_future(old(h))).tab == (mut_ref_current(old(h))).tab.update(old(i), old(amt))` |

`wf` survives `append` with no step: slot `g` is named by `b` alone (role e), so no other block's
tag depends on `gpu_mem@[g]`.

## Part 5 · `evict`

Statement: for a `Gpu(g)` block with a free remote slot, return `Some(x)` for a slot `x` that no
block names, and set `st[b]` to `Evicting(g, x)`. No tag moves yet. Otherwise return `None` and
change nothing. The `<==>` rules out "never evict", and "`x` is free" rules out reusing a slot that
a transfer in flight still names.

### Two states

**R3 · `let ghost pre = *self;` and `proof { lemma(pre, *self); }`** change the **context**: `pre`
names the whole state before the changes, and after the call the lemma's `ensures` about `*self`
(here `post.ok()`) are known. The method does the exec changes; the lemma, a `proof fn` over two
states, carries the invariant across. Placeholders: the guide's method `arrive`, which adds a
guest who is `Out`.

| Experiment | Verifier |
|---|---|
| off R3 `proof { r4_arrive(pre, *self); }` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |

**R4 · a bridging `assert forall|k| … implies post.stay[k] == pre.stay[k] by {}`** changes the
**context**. `ok(post)` quantifies over terms `post.stay[k]`, while the facts from `ok(pre)` fire
only on terms `pre.stay[k]`. Saying which entries did not change connects them; in particular the
witness of `ok(pre)`'s `exists` becomes a witness for `post`. Placeholders: `pre post: Hotel`,
`post.stay@ == pre.stay@.push(Stay::Out)`.

| Experiment | Verifier |
|---|---|
| probe `assert(post.ok());` (before the bridge) | ✗ unknown |
| off R4 `assert forall\|k: int\| 0 <= k < pre.stay.len() implies post.stay[k] == pre.stay[k] by {}` | ✗ postcondition `post.ok(),` · ✘ `room_of(old(post).stay.view().index(k)) == r` |

In the exercise the change is an `update` at `b`, so the bridge is
`… && k != b implies post.st[k] == pre.st[k]`, and entry `b` is the witness of R5.

### Witnesses

**R5 · a goal `exists|k| P(k)`** changes with a **witness**: the verifier does not search, it only
tries terms already present that match the trigger. An `assert` that mentions the term at the
witness supplies it. After `update` the term `s2[i]` is new, so nothing else mentions it.
Placeholders: `s1 s2: Seq<Stay>`, `s2 == s1.update(i, Stay::In(r))`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| 0 <= k < s2.len() && room_of(s2[k]) == r);` (before the witness) | ✗ unknown |
| off R5 `assert(room_of(s2[i]) == r);` | ✗ postcondition `exists\|k: int\| 0 <= k < s2.len() && room_of(s2[k]) == r,` |

The exercise needs R5 twice: in `evict`, `assert(rem_free(self.st@, x as int));` before returning
`Some(x)` puts the witness of the `exists` in the `r is Some <==>` clause in front of the verifier
(role c gives the fact itself); in the lemmas, `assert(gslot(post.st[b]) == g);` names the block
that now uses a slot (role d for `post`).

### Refuting "free"

**R6 · a forall in the context whose body is an `exists`** (the guide's "a taken room is named by
some guest") fires only at a term `taken[r]`. To prove "room `r` is not vacant" for every `r`,
mention `taken[r]` inside the `assert forall`: the `exists` then names a guest in room `r`, which
refutes `vacant`'s forall. Placeholders: `h: &Hotel` with every bit true.

| Experiment | Verifier |
|---|---|
| probe `assert(!vacant(h.stay@, r));` (before the mention of the bit) | ✗ unknown |
| off R6 `assert(h.taken[r]);` | ✗ assertion `assert forall\|r: int\| 0 <= r < h.taken.len() implies !vacant(h.stay@, r) by {` |

### The search

**R7 · a search loop with an early `return Some(i)`** changes the **goal list**: the `return`
proves the `Some` clause from the test it sits under, and the code after the loop proves the
`None` clause from the invariant at `i = v.len()`. The invariant says what the scanned part is
like. Placeholders: `v: &Vec<u8>`, the first zero.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|k: int\| 0 <= k < i ==> v[k] != 0,` | ✗ postcondition `r is None ==> forall\|i: int\| 0 <= i < v.len() ==> v[i] != 0,` · ✘ `!(old(v).view().index(i) == 0)` |

### Worked combinations

**W1 · R4 + R5:** guest `i`, who is `Out`, checks in to room `r`, whose bit was false. The bridge
covers every guest but `i`; the witness covers the room that `i` now names. This is the shape of
all four milestone lemmas: `pre.st[b]` changes to a new variant, one bit flips, and the slot `b`
names is the witness.

| Experiment | Verifier |
|---|---|
| off W1 `assert forall\|k: int\| 0 <= k < post.stay.len() && k != i implies post.stay[k] == pre.stay[k] by {}` | ✗ postcondition `post.ok(),` |
| off W1 `assert(room_of(post.stay[i]) == r);` | ✗ postcondition `post.ok(),` |

**W2 · R6 + R7:** find a vacant room or show there is none. The loop scans the bits (R7). A false
bit is vacant by "a named room is taken", with no step. When every bit is true, the `assert forall`
that mentions `taken[y]` (R6) refutes `vacant` for every room.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|y: int\| 0 <= y < x ==> h.taken[y],` | ✗ assertion `assert(h.taken[y]);` |
| off W2 `assert(h.taken[y]);` | ✗ assertion `assert forall\|y: int\| 0 <= y < h.taken.len() implies !vacant(h.stay@, y) by {` |

The exercise splits W2: `find_free` is the loop (a milestone, over a bare `&Vec<bool>`), and the
`None` arm of `evict` holds the `assert forall`. Then the `Some` arm is R5 + R3 + W1.

## Part 6 · `fetch`

Statement: `evict`'s mirror: a `Remote(r)` block, a free GPU slot `g`, and `st[b]` becomes
`Fetching(g, r)`. Nothing new: R1, R5, R3, then `lemma_fetch_issue` as W1, and R6 in the `None`
arm. Here the witness in the lemma is required: without `assert(gslot(post.st[b]) == g);` the
lemma fails on `post.wf()`. Note what does *not* happen: `gpu_mem@[g]` is not written. Slot `g`
holds garbage until the READ lands, which is why role (f) reads `Fetching` from the remote copy.

## Part 7 · `complete`

Statement: the transfer of an in-flight block lands. For `Evicting(g, x)`: `rem_mem@[x]` becomes
`gpu_mem@[g]` and `st[b]` becomes `Remote(x)`. For `Fetching(g, x)`: `gpu_mem@[g]` becomes
`rem_mem@[x]` and `st[b]` becomes `Gpu(g)`. The source slot is no longer named, so clear its bit.
The copy is a ghost write (R2), named `pre` first (R3), and the two `done` lemmas are W1 again.
Two facts make them short: the released slot was named by `b` alone (role e), and `b`'s new tag
matches because the copied tag is the source's, which role (f) said was `content@[b]`.

## Traps

- **The data moves at completion, not at issue.** `evict` and `fetch` write no tag (their
  frozen `ensures` say so): the NIC copies when the transfer completes, and the model does too.
  The copy belongs in `complete`, in the proof block before the `done` lemma.
- **A block in flight is not on the GPU** for readers: `read_block` returns `None` for
  `Evicting` and `Fetching`, and `append` refuses them. For `Fetching(g, _)` the GPU slot holds
  garbage; for `Evicting(g, _)` a write would race the WRITE that is reading it. Reading an
  `Evicting` block would be safe (its GPU copy is still valid, role f), but it is refused by
  policy (GOAL): the scheduler stops using a block once its eviction is issued.
- **Release the source slot only at completion.** Clearing `gpu_used[g]` when the eviction is
  issued lets a later `fetch` hand `g` to another block while the WRITE still reads it: `wf`
  fails (role c), and the frozen "`x` is free" clause with it.
- **The bits must mean "named", in both directions.** "Named ⇒ used" makes `find_free`'s answer
  free; "used ⇒ some block names it" makes `None` honest. With one direction only, the proof of
  one side of a `<==>` clause fails.
- **Every `<==>` has two sides.** "Never evict" fails the clause as surely as evicting into a
  named slot.
- **`Ghost(seq![…])` inside an exec struct literal is rejected** ("unexpected ghost block
  attribute None"). Bind the sequence with `let ghost` first.
- **While `wf` is `true // TODO`, the milestone lemmas pass with empty bodies.** Their goal is
  `post.wf()`, which is then `true`. They are not done until `wf` is written.
- **The bridge is about `post`'s terms.** `post.st@ == pre.st@.update(b, x)` is known, but
  `wf(post)`'s quantifiers fire on `post.st[k]` and `wf(pre)`'s on `pre.st[k]`: say
  `k != b ==> post.st[k] == pre.st[k]` once, in an `assert forall` (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read an enum entry and branch on it | `match self.st[b] { Blk::Gpu(g) => …, _ => … }` | R1 |
| write a ghost field | `proof { self.f@ = self.f@.update(i as int, v@); }` | R2 |
| hand the invariant to a two-state lemma | `let ghost pre = *self;` … `proof { Self::lemma(pre, *self, …); }` | R3 |
| connect `wf(post)` to `wf(pre)` after `update(b, x)` | `assert forall\|k: int\| 0 <= k < post.st.len() && k != b implies post.st[k] == pre.st[k] by {}` | R4 |
| prove `exists\|k\| P(k)` | `assert(P(w));` for the witness `w` (a term the verifier has not seen) | R5 |
| "every bit true" ⇒ "no slot free" | `assert forall\|y\| … implies !free(st, y) by { assert(used[y]); }` | R6 |
| first false bit or None | `for i in 0..v.len() invariant forall\|k\| 0 <= k < i ==> v[k] { if !v[i] { return Some(i); } } None` | R7 |
| a two-state lemma for one changed entry | bridge (R4) + witness for the slot it names (R5) | W1 |
| "no two entries share a value" (two indices, one trigger) | `forall\|i: int, j: int\| … && i != j ==> f(#[trigger] s[i]) != f(#[trigger] s[j])` | Part 1 |
| the valid copy while in flight | the source: GPU slot for `Evicting`, remote slot for `Fetching` | Part 1 |
| ghost sequence in a struct literal | `let ghost t = seq![…];` then `Ghost(t)` | Part 2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

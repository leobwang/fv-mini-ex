# H045 · RefCell borrow flags with permissions and reader tokens: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut self` with `old`/`final`, structs,
`u64`, spec `Map` and `Set` (`contains_key`, `dom()`, `len()`), `proof fn` and `proof { }` blocks.
From E098: a `PCell<u64>` (`vstd::cell::pcell`) and its permission `PointsTo<u64>` (`p.id()`,
`*p.value()`), `PCell::new`, `c.read(Tracked(&p))`. From M087: tracked values, `let tracked`, a
`Tracked<T>` field changed in place through `.borrow_mut()`. From M089: a permission kept in a
`Tracked<Option<PointsTo<u64>>>` field, put there as `Tracked(Some(p))` and taken out with
`.borrow_mut().tracked_take()`. From E099 and M094: a `GhostMapAuth` (the authority over a ghost
map) and a `GhostPointsTo` (one entry), `GhostMapAuth::new`, `insert`, `agree` (through `.borrow()`
in a `Tracked` field), and ids of type `Loc`. **New here:** fresh keys from a ghost counter;
`dom().len()` as a count that an exec number mirrors; a token that proves the count is positive;
handing a token back with `delete_points_to`; a lemma whose receiver is `tracked &self`, called
from exec code; and lending a permission out of an `Option` in a field with `tracked_borrow()`.

**Terms.** `std::cell::RefCell` lets code borrow its contents through a shared reference, and
checks at **run time** that borrows follow Rust's rule: any number of **readers** (shared borrows,
`Ref`) or one **writer** (a mutable borrow, `RefMut`), never both. Its **borrow flag** counts the
readers, or marks the writer. Here the flag is the exec pair `readers`, `writing`, and each borrow
is also a tracked (proof-only, uncopyable) value: a writer holds the cell's permission, a reader a
**token** (`ReadTok`), a points-to of the authority `rauth` with the value `()`: only its key
matters. `rauth@@.dom()` is the set of **live** keys (tokens handed out and not given back). A
**fresh** key is one that is not live. Tracked values can be dropped silently, so "every token is
counted" is not automatic: `wf` and the frozen ensures make the counts match. In the exercise,
`self.rauth@@` is the map (the first `@` opens the `Tracked`, the second gives the map), and
`r->0@` is the token inside `r: Option<Tracked<ReadTok>>`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H045` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `self.readers > 0`, `!self.writing` or `self.perm@ is Some` in `lemma_token_live` | the token is not linked to the flags: agree is missing, or `wf` lacks the count clause, the "readers exclude a writer" clause or the "writing iff perm is None" clause | `tok.agree(self.rauth.borrow());` (R3), and those clauses in `wf` (R2) |
| precondition not satisfied at `self.rauth.borrow_mut().insert(..)` | the key is not known to be fresh | key `next_key`, and the `wf` clause "every live key is below `next_key`" (R1) |
| postcondition not satisfied on `final(self).wf()`, ✘ on `k < … next_key` | `next_key` did not move on after its key was used | `self.next_key = Ghost(self.next_key@ + 1);` (R1) |
| possible arithmetic underflow/overflow on `self.readers - 1` | the token is not known to be live, so `readers` may be 0 | agree first (R3), with the count clause in `wf` (R2) |
| possible arithmetic underflow/overflow on `self.readers + 1` | the count may be at `u64::MAX` | refuse (`None`) there first |
| precondition not satisfied at `self.cell.read(Tracked(self.perm.borrow().tracked_borrow()))` | `perm` is not known to hold a permission (or not the cell's) | the lemma call in `proof { }` first (R5), and the id clause in `wf` |
| precondition not satisfied at the `add_reader` call, ✘ `!(mut_ref_current(tmp%)).writing` | add_reader requires no writer, and that is not known | test `self.writing` (try_borrow), or the lemma (clone_borrow, R5) |
| precondition not satisfied at `self.perm.borrow_mut().tracked_take()` | `perm` is not known to be `Some` | refuse while `writing`, with the `wf` clause "writing iff perm is None" |
| postcondition not satisfied on `final(self).wf()`, ✘ on `….rauth.view().dom().len() == ….readers` | the live keys and `readers` disagree: a token was dropped, or the count not updated | `delete_points_to(tok)` (R4) and the decrement; or count the inserted key |
| ``cannot call function `…` with mode proof`` | a proof fn (`insert`, `agree`, `delete_points_to`, `lemma_token_live`) in a plain exec statement | put it in `proof { }` or on the right of `let tracked` |
| `cannot take mutable borrow of ghost-mode place` | `self.rauth@.insert(..)` or `self.rauth@.delete_points_to(..)`: `@` is a spec copy of the authority. Mode errors come before verification: there is no `verification results` line | `self.rauth.borrow_mut()…` |
| `expression has mode spec, expected mode proof` | `self.perm@.tracked_borrow()` (a spec copy where a tracked value is needed), or in a lemma with a spec `&self` receiver, `self.rauth.borrow()` | `self.perm.borrow().tracked_borrow()` (R6); a `tracked &self` receiver (R5) |
| E0507 `cannot move out of self.perm which is behind a shared reference` (`self.rauth`: `…a mutable reference`) | `let Tracked(o) = self.perm;` on a borrowed RefCell: that would leave it without its permission | lend it (R6), or change it in place with `.borrow_mut()` |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(o) = &self.perm;` (or `&mut self.rauth`): rustc's "consider borrowing here" help for the error above. The pattern `Tracked(o)` still moves the value out; the further `clone`/`Copy` help does not apply to tracked values | `.borrow()` / `.borrow_mut()`, not a pattern |
| E0382 `borrow of moved value: tok` | `tok` used after `delete_points_to(tok)` consumed it | agree first, then delete (R4) |
| `cannot access proof-mode place in executable context` | `self.perm@ = Some(p);` | `self.perm = Tracked(Some(p));` |
| E0308 `mismatched types` at `insert(self.readers, ())` | a `u64` where the key type is `nat` | the ghost counter `self.next_key@` (and `x as nat` elsewhere) |

In the trees, `m.contains_key(k)` prints as `m.dom().to_iset().contains(k)`, `self.rauth@@` as
`self.rauth.view()`, `e as nat` as `clip(nat, e)`, and for `&mut self` `mut_ref_current(old(self))`
is `old(self)` and `mut_ref_future(old(self))` is `final(self)`. A failed `==` between maps prints
as `=~=` with "datatype is opaque here"; that note is not a separate error.

---

## Part 1 · `wf`

Statement: write the body of `wf()` (stub: `true`). It is all that every function knows about
`self`, and `new` must make it true for a fresh RefCell. The ensures about `value()`, `readers`,
`writing`, the ids and the tokens are frozen, so a `wf` that says too little makes those functions
fail, and one that says something false fails in `new` or in a function that must keep it.

### Fresh keys from a counter

**R1 · the clause "every key is below `n`"**, `forall|k: nat| m.contains_key(k) ==> k < n`,
changes the **context**: `n` itself is then not a key, so it is a fresh key, and
`b.insert(n, ..)` may use it (insert's `requires`, a **goal** at the call, is that the key is
new). After the insert `n` is a key, so the counter moves on: the clause then holds for `n + 1`,
not for `n`. In the exercise `n` is the ghost field `next_key`. Placeholders: `b` a tracked
`&mut GhostMapAuth<nat, u32>` (the garage's ticket book), `n: nat`, `bay: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|k: nat\| #[trigger] old(b)@.contains_key(k) ==> k < n,` | ✗ precondition `let tracked t = b.insert(n, bay);` |
| probe `assert(!b@.contains_key(n));` | ✓ known |
| probe `assert(forall\|k: nat\| #[trigger] b@.contains_key(k) ==> k < n);` | ✗ assertion `assert(forall\|k: nat\| #[trigger] b@.contains_key(k) ==> k < n);` |
| probe `assert(forall\|k: nat\| #[trigger] b@.contains_key(k) ==> k < n + 1);` | ✓ known |

### A map's keys as a count

**R2 · `m.dom().len()`** is the number of keys of `m`, and it changes the **goal** of a count
update: inserting a key adds one only if the key is new (with `k` already there, `insert` only
changes its value), and removing one subtracts one only if the key was there (R4). The verifier
does this arithmetic by itself once the `contains_key` fact is known. In the exercise, `wf` says
that `readers` equals `rauth@@.dom().len()`. Placeholders: `m: Map<nat, u32>`, `k: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `!m.contains_key(k),` | ✗ postcondition `m.insert(k, 5).dom().len() == m.dom().len() + 1` |
| probe `assert(m.insert(k, 5).dom().len() >= m.dom().len());` | ✓ known |

The exercise's other `wf` clauses: "writing iff `perm` is `None`" and "a held permission has the
cell's id" (as M089's `ok()`), and "some readers means no writer". That last one, with R2's count
and R3, is what lets a token prove that no writer is active.

## Part 2 · `new`

Statement: return a RefCell holding `v`, with no readers and no writer, and `wf()` true. Nothing
new here: `PCell::new` (E098 R4), `GhostMapAuth::<nat, ()>::new(Map::empty())` in a `let tracked`
(M094 R2), and the permission put into `perm` as `Tracked(Some(p))` (M089 R2). The stub's
`GhostMapAuth::dummy()` is an authority whose map nothing is known about.

## Part 3 · `try_borrow` (and the milestone `add_reader`)

Statement: refuse (`None`) while a writer is active, or when `readers` is at `u64::MAX`; otherwise
return a token of this RefCell (id `rid()`) and count it. Writing, `value()` and the ids do not
change. The milestone `add_reader` is the part shared with `clone_borrow`: with no writer, mint a
token under the fresh key `next_key` (R1, with `insert` as in M094 R4), move `next_key` on, and
count up (R2). `insert` is a proof fn of the authority in the `Tracked` field `rauth`, so it runs
on the right of a `let tracked`, through `self.rauth.borrow_mut()`. W2 (in Part 6) does the same
steps in proof code.

## Part 4 · `clone_borrow`

Statement: like `Ref::clone`, a reader who holds `tok` gets a second token. It is refused only at
`u64::MAX`, never because of a writer: the frozen ensures has no `writing` case, so `tok` must
prove that there is no writer.

### A token proves the count is positive

**R3 · `t.agree(b)`** changes the **context**: `t`'s key is a key of `b@`, so `b@.dom()` is not
empty and `b@.dom().len() > 0`. The verifier derives `len > 0` from "contains a key" by itself;
`agree` is the missing link, since before it nothing ties `t` to `b@` (E099). With `wf` (the count
is `readers`; some readers means no writer), this turns a token into "no writer". In exec code the
authority in a `Tracked` field is lent as `self.rauth.borrow()`. Placeholders: `b` a tracked
`&GhostMapAuth<nat, u32>`, `t` a tracked `&GhostPointsTo<nat, u32>` (a parking ticket).

| Experiment | Verifier |
|---|---|
| probe `assert(b@.dom().len() > 0);` | ✗ assertion `assert(b@.dom().len() > 0);` |
| off R3 `t.agree(b);` | ✗ postcondition `b@.dom().len() > 0` |
| probe `assert(b@.dom().contains(t.key()));` | ✓ known |

### A lemma whose receiver is tracked

**R5 · `proof { s.card_keeps_saw_home(c); }`** in an exec fn changes the **context**: the lemma's
`ensures`, facts about `s`'s tracked fields, become known. The lemma is a `proof fn` with the
receiver `tracked &self`: its body lends `self.cards.borrow()` to `agree`, which needs a tracked
authority. With a plain `&self` the receiver is spec, and that line is "expression has mode spec,
expected mode proof". Exec code may pass its own `s` and a lent `c` to such a lemma, inside
`proof { }` only. In the exercise the lemma is the milestone `lemma_token_live`. Placeholders:
`s: &Shed` (`ok()`: while a card is out the saw is home), `c` a lent card.

| Experiment | Verifier |
|---|---|
| probe `s.card_keeps_saw_home(c);` | ✗ unknown: ``cannot call function `guide::Shed::card_keeps_saw_home` with mode proof`` (no verification) |
| off R5 `proof { s.card_keeps_saw_home(c); }` | ✗ postcondition `s.hook@ is Some` |

The exercise calls `lemma_token_live` (R3's agree inside, R5's receiver) before `add_reader`, whose
`requires` includes "no writer".

## Part 5 · `read`

Statement: with a token `tok` of this RefCell, return `value()`. There is no failure path and no
runtime check: the token must prove that the permission is home.

### Lending a permission out of an `Option` field

**R6 · `s.hook.borrow().tracked_borrow()`** lends the permission inside the `Option` inside the
`Tracked` field as `&PointsTo<u32>`, without moving it. `.borrow()` lends the `Option`, and
`tracked_borrow()` its `Some` content; it adds the **goal** `s.hook@ is Some`. A borrowed struct
cannot give up a tracked field, so no `Tracked(..)` pattern can take the permission out, and
`s.hook@` is a spec copy that cannot be lent. Placeholders: `s: &Shed`, the saw's wear `w: u32`.

| Experiment | Verifier |
|---|---|
| off R6 `s.hook@ is Some,` | ✗ precondition `s.saw.read(Tracked(s.hook.borrow().tracked_borrow()))` |
| probe `let Tracked(o) = s.hook;` | ✗ unknown: rustc error E0507, cannot move out of `s.hook` which is behind a shared reference |
| probe `let Tracked(o) = &s.hook;` | ✗ unknown: rustc error E0507, cannot move out of a shared reference (rustc's "consider borrowing here" help for the probe above) |
| probe `let w2 = s.saw.read(Tracked(s.hook@.tracked_borrow()));` | ✗ unknown: expression has mode spec, expected mode proof |

The `off R6` failure is two "precondition not satisfied" errors on that line: `tracked_borrow`'s
`is Some`, and `read`'s id check.

### Worked combination

**W1 · R5 + R6:** a member with a card reads the saw's wear. The card proves the saw is home (R5),
then the permission is lent off the hook to `read` (R6).

| Experiment | Verifier |
|---|---|
| off W1 `proof { s.card_keeps_saw_home(c); }` | ✗ precondition `s.saw.read(Tracked(s.hook.borrow().tracked_borrow()))` |

The exercise is the same chain with a longer lemma: the token gives a live key (R3), `wf` turns
that into "no writer, so `perm` is `Some`", and `read` lends `self.perm`'s permission (R6).

## Part 6 · `release`

Statement: give a token `tok` of this RefCell back; `readers` drops by one, with no runtime check
against 0. Writing, `value()` and the ids do not change.

### Handing a token back

**R4 · `b.delete_points_to(t)`** changes the **context**: it consumes `t` (moved into the call,
gone afterwards) and `b@` loses `t`'s key; the id is unchanged. The count drops by one only if the
key was there, which `agree` says (R3): without it, `len - 1` is not known. Both are proof fns,
called on `self.rauth.borrow()` and `self.rauth.borrow_mut()` in the exercise, in one
`proof { }` block, agree first. Placeholders: `b` a tracked `&mut GhostMapAuth<nat, u32>`, `t` an
owned ticket.

| Experiment | Verifier |
|---|---|
| off R4 `t.agree(b);` | ✗ postcondition `final(b)@.dom().len() + 1 == old(b)@.dom().len()` · ✘ `clip(nat, (mut_ref_future(old(b))).view().dom().len() + 1) == (mut_ref_current(old(b))).view().dom().len()` |
| off R4 `b.delete_points_to(t);` | ✗ postcondition `final(b)@.dom().len() + 1 == old(b)@.dom().len()` |
| probe `let tracked again = t;` | ✗ unknown: rustc error E0382, use of moved value `t` |

Without `delete_points_to`, `t` is simply dropped at the end: Verus allows that, and the error is
the count that did not change.

### Worked combination

**W2 · R4 + R1 in proof code:** one car leaves and another comes in. Returning ticket `t` drops
the count (R4, agree first); the new ticket gets number `n`, below which every number lies (R1).
The count ends where it started. A second ticket with the same number is refused: `n` is a key now.

| Experiment | Verifier |
|---|---|
| off W2 `t.agree(b);` | ✗ postcondition `final(b)@.dom().len() == old(b)@.dom().len()` · ✘ `(mut_ref_future(old(b))).view().dom().len() == (mut_ref_current(old(b))).view().dom().len()` |
| probe `let tracked u2 = b.insert(n, 2);` | ✗ precondition `let tracked u2 = b.insert(n, 2);` |

The exercise's `release` is W2's first half on `self.rauth` (agree through `.borrow()`, delete
through `.borrow_mut()`, both in one `proof { }` block), then `self.readers - 1`. `add_reader` is
its second half, then `next_key` moves on and `readers + 1`.

## Part 7 · `try_borrow_mut`

Statement: hand out the cell's permission (`Some`) exactly when there are no readers and no
writer; then `writing` is true and the permission holds `value()`. Nothing new here: refuse
first, then M089 R3's `self.perm.borrow_mut().tracked_take()`, and set `writing` so that `wf`
holds again.

## Part 8 · `release_mut`

Statement: a writer gives a permission of the cell back; afterwards no writer, and `value()` is
what the permission holds. Nothing new here: M089 R2's `self.perm = Tracked(Some(p));`, and clear
`writing`. The `wf` clause "some readers means no writer" gives `readers == 0` here for free.

## Traps

- **A token says nothing until it agrees.** `tok.id() == self.rid()` alone does not make its key
  live: call `agree` (R3), here inside `lemma_token_live`.
- **Agree before `delete_points_to`** (R4): afterwards `tok` is gone (E0382), and without it the
  count's `- 1` is unknown ("possible arithmetic underflow/overflow" on `self.readers - 1`).
- **Tracked values are dropped silently.** A token not handed back, or a permission not put back
  into `perm`, is no error by itself; `wf` (the count, "writing iff `perm` is `None`") is what
  fails.
- **`@` is a spec copy.** `self.rauth@.insert(..)` and `self.perm@.tracked_borrow()` are mode
  errors; use `self.rauth.borrow_mut()` and `self.perm.borrow().tracked_borrow()`.
- **Behind `&self` or `&mut self`, a `Tracked(..)` pattern cannot take a field out**, and rustc's
  `&self.perm` help is E0507 again. Lend (R6) or change in place (`.borrow_mut()`).
- **The lemma needs `tracked &self`** (R5): with a spec `&self` it cannot lend `self.rauth` to
  `agree`.
- **Keys are `nat`, the count is `u64`.** Fresh keys come from the ghost `next_key`, not from
  `readers` (not fresh after a release, and a `u64`).
- **`u64::MAX` is a refusal, not a precondition**: the frozen `None` cases name it, so test it
  before the `+ 1`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fresh key, kept fresh | `wf`: `forall\|k: nat\| m.contains_key(k) ==> k < next`; then insert `next` and `next + 1` | R1 |
| an exec count of live keys | `wf`: `self.rauth@@.dom().len() == self.readers` | R2 |
| mint a token | `let tracked t = self.rauth.borrow_mut().insert(self.next_key@, ());` | R1, M094 R4 |
| a token proves its key is live | `tok.agree(self.rauth.borrow());` in proof code | R3 |
| give a token back | `proof { tok.agree(self.rauth.borrow()); self.rauth.borrow_mut().delete_points_to(tok); }` | R4 |
| a lemma about a struct's tracked fields | `proof fn l(tracked &self, tracked t: &T) requires … ensures …`; call `proof { self.l(t); }` | R5 |
| read through a permission inside an `Option` field | `self.cell.read(Tracked(self.perm.borrow().tracked_borrow()))` | R6 |
| take the permission out / put it back | `let tracked p = self.perm.borrow_mut().tracked_take();` / `self.perm = Tracked(Some(p));` | M089 R3, R2 |
| a ghost counter moves on | `self.next_key = Ghost(self.next_key@ + 1);` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

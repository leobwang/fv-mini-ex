# H051 · Spinlock over a cell: no lost updates: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`, `for`
loops with invariants, `Option` and `Result`, `spec fn`, `proof fn`. A cell with a permission (E098),
the two halves of a ghost variable (E073), `struct_with_invariants!` and `atomic_with_ghost!` with
authorities stored in the atomic (E076, M102). The entries below repeat what this problem uses.
**New here:** an atomic that stores a *permission* and gives it to whoever changes the flag:
`compare_exchange` with a ghost block for both outcomes, moving tracked values in and out with
`tracked_swap`, and unique tokens as evidence that an attempt cannot fail.

**Terms.** A **spinlock** is a lock made of one atomic flag. To take it, a thread changes the flag from
false to true in one atomic step (a **compare-and-exchange**: "if the value is `old`, make it `new`",
as one step). If the flag was already true, the attempt fails and the thread may try again. The
**critical section** is the code between taking and releasing the lock. A **lost update** happens
when two threads read the same number, both add 1, and both write: one increment is gone. An **id**
names a ghost object: a `CellId` for a cell and its permission, a `Loc` for a ghost variable or a set
of tokens.

**Who owns what.** Every proof-only (tracked) value below exists once and cannot be copied:

| Value | While the lock is free | While user X holds it |
|---|---|---|
| the `Payload`: the cell's permission and the authorities of both counts | stored with `locked` | X |
| X's token, a `Token` | X | stored with `locked` |
| X's half `f` of his own count | X | X |

So the holder can change the cell and his own count (he has both halves of it), but not the other
user's count, for which he has only the authority. `payload_ok` ties the cell to the sum of both
counts, so every increment of the cell has to appear in the holder's own count.

**Why `other`.** "The attempt succeeds, or it is refused and nothing happened" is also true of a
`try_lock` that always refuses. The ensures `other is Some ==> r is Ok` rules that out. A caller who can
show the tokens of both users knows that nobody holds the lock. `other` is erased when the program
is compiled, so the code cannot ask whether it is there and has to try in every call.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H051` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Cannot show invariant holds at end of block (pointing at the whole `atomic_with_ghost!`) | the invariant is not known for the new flag and for `g` as the block left it | move the right things in and out (R5); `assert` the invariant on the last line of the block to see which part fails |
| precondition not satisfied on `AtomicBool::new` | the invariant is not known for the start value and the start content | the case of the invariant that fits the start value (R1, R2) |
| precondition not satisfied on `x.tracked_unwrap()` or `g.tracked_take()` | the Option is not known to be Some | the invariant must say it (R1), and you must be in the right case (R4, R7) |
| precondition not satisfied on `unreached()` | the branch is not known to be impossible | the evidence that rules it out (R6, W2) |
| precondition not satisfied on `x.disjoint(y)`, or on an `update` or `agree` | the ids are not known to be equal | the `requires` or the invariant clause that ties them (R3, R8) |
| postcondition not satisfied on `false` in a lemma | the facts do not contradict each other yet | one more pair to compare (R3) |
| cannot access proof-mode place in executable context | exec code looked at a tracked value | ask in the ghost block instead (R6) |
| expression has mode spec, expected mode proof | `g->0` or `x@` is only a spec copy | `g.tracked_borrow()`, `g.tracked_take()` or `x.tracked_unwrap()` (R5, R7) |
| E0382 `borrow of moved value`, `use of moved value` | a tracked value was given away and is used again | use it before, or work with what you got back (W1, R9) |
| E0502 ``cannot borrow `(Verus spec f)` as immutable because it is also borrowed as mutable`` | `a.update(&mut f, f@ + 1)` with an owned `f` | `let ghost v = f@;` first, then `a.update(&mut f, v + 1)` |
| E0308 `mismatched types` on `p.a.update(f, f@ + 1)`, or "cannot call function `…::agree` with mode proof" | a proof fn was called in exec code | put the call in `proof { }` |
| E0423 `expected function, tuple struct or tuple variant, found struct Tracked` | `Tracked(x, y)` | the pair needs its own parentheses: `Tracked((x, y))` (R2) |
| E0532 `expected tuple struct or tuple variant, found struct Tracked` | `Ok(Tracked(p)) =>` in a `match` | `Ok(p) =>`, then `let Tracked(p) = p;` or `p.get()` (W1) |

In the trees `mut_ref_current(old(j))` is `*old(j)`, `mut_ref_future(old(j))` is `*final(j)`, and
`tmp%` is an argument computed before the call.

---

## Part 1 · `lock_inv`

Statement: say what is stored with `locked`, a `payload` and a `holder` (both an `Option`), for each
value of the flag. It is a hole, but not a free choice: `new_lock` must establish it, and every other
function lives on it.

**R1 · an invariant with one case per value of the flag** changes the **context** and the **goal list**.
Whoever finds the flag true learns the first case, and whoever leaves the flag true must prove the first
case. So say in each case everything that the next one needs: that something is there, what it
belongs to, and what is known of its value. Placeholders: `draft`, a copy of the guide's `rule`: a
locker is `full` of a parcel, and then a permission for its shelf is `inside`; `id: CellId`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& inside is Some` | ✗ precondition `inside.tracked_unwrap()` |
| off R1 `&&& inside->0.id() == id` | ✗ postcondition `p.id() == id,` · ✘ `p.id() == old(id)` |
| off R1 `&&& *inside->0.value() <= 100` | ✗ postcondition `*p.value() <= 100,` · ✘ `p.value() <= 100` |
| off R1 `full,` | ✗ precondition `inside.tracked_unwrap()` · ✗ postcondition `p.id() == id,` · ✗ postcondition `*p.value() <= 100,` |
| probe `assert(draft(id, false, None));` | ✓ known |
| probe `assert(draft(id, false, inside));` | ✗ assertion `assert(draft(id, false, inside));` · ✘ `inside is None` |

The last row: the flag cannot go to false while the permission stays inside. The two change in one
step. `x matches Some(p) && P(p)` is a shorter way to write `x is Some` and `P(x->0)`.

## Part 2 · `new_lock`

Statement: make a free lock over a cell that holds 0. Return it with each user's token and each user's
half of a ghost count of 0.

**R2 · `AtomicBool::new(Ghost(k), v, Tracked(g))`** adds a **goal**: the invariant for the start value `v`,
the ghost content `g` and the constant `k`. `k` is the `with` field exactly as the struct has it. Here
that field is a `Ghost<CellId>`, so the first argument is `Ghost(Ghost(id))`. Note an id in a
`let ghost` as soon as its object exists. When the atomic stores a pair, `g` is a pair with its own
parentheses: `Tracked((x, y))`. Placeholders: `w: u32`, the weight of the first parcel; `shelf`, a new
cell; `perm`, its permission. In `r2_pair`: `s`, a unique slip (R3).

| Experiment | Verifier |
|---|---|
| off R2 `w <= 100,` | ✗ precondition `let full = AtomicBool::new(Ghost(Ghost(id)), true, Tracked(Some(perm)));` |
| probe `return Locker { full: AtomicBool::new(Ghost(Ghost(id)), false, Tracked(Some(perm))), shelf, id: Ghost(id) };` | ✗ precondition `AtomicBool::new(Ghost(Ghost(id)), false, Tracked(Some(perm)))` |
| probe `return Locker { full: AtomicBool::new(Ghost(id), true, Tracked(Some(perm))), shelf, id: Ghost(id) };` | ✗ unknown: Rust says E0308 *mismatched types* |
| probe `return Tracked(Some(s), None);` | ✗ unknown: Rust says E0423 *expected function, tuple struct or tuple variant, found struct Tracked* |
| probe `return Tracked((None, None));` | ✗ postcondition `r@.0 is Some,` |

**R3 · unique tokens: `GhostSetAuth`, `insert`, `disjoint`** change the **context**.
`GhostSetAuth::<nat>::new(Set::empty())` gives an authority over an empty set (and a second value that is
not needed). `a.insert(k)` adds `k` and gives a token `t: GhostSingleton<nat>` with `t@ == k` and
`t.id() == a.id()`. Its **goal** is that `k` was not in the set. `x.disjoint(y)` (`x` a tracked `&mut`, `y` a
tracked `&`) says `x@ != y@`. Its **goal** is that the ids are equal. An owned parameter must be rebound
before it can be lent as `&mut`: `let tracked mut x = x;` (otherwise E0596). Placeholders: `Slip`s with
the numbers 3 and 8.

| Experiment | Verifier |
|---|---|
| probe `let tracked twice = a.insert(3);` | ✗ precondition `let tracked twice = a.insert(3);` |
| off R3 `x.id() == y.id(),` | ✗ precondition `x.disjoint(y);` |
| off R3 `x.disjoint(y);` | ✗ postcondition `false,` |

Two slips with number 3 contradict each other. In the exercise the tokens have a number *below* 2.
Then two of them are fine, and it takes three, compared in pairs, to get `false`.

The two halves of a ghost count are made with `let tracked (coins, h) = GhostVarAuth::<int>::new(v);`. That is
in R8 (Part 5), function `r8_new_jar`.

## Part 3 · `try_lock`

Statement: one attempt. `Ok` hands out the payload and keeps the token. `Err` gives the same token back.
If the other user's token is lent, the result is `Ok`.

**R4 · `compare_exchange(old, new); returning res; ghost g => { … }`** changes the **context**. `res` is
`Ok(old)` when the flag was `old` and is now `new`, and `Err(value)` when it was different and has not
changed. The ghost block is one piece of code for both outcomes, so it asks `if res is Ok`. In each
branch the invariant's case for that flag is known. At the end of the block, the invariant for the
new flag is a **goal** in both. Placeholders: `k: &Locker`; `old` and `new` are both true, so nothing
changes.

| Experiment | Verifier |
|---|---|
| probe `assert(g is Some);` | ✗ unknown |
| probe `assert(g is Some && g->0.id() == k.id@);` | ✓ known |
| probe `assert(g is None);` | ✓ known |
| probe `let res = atomic_with_ghost!(&k.full => compare_exchange(true, false); returning res; ghost g => { });` | ✗ unknown: Verus says *Cannot show invariant holds at end of block* |

The first probe is above the `if`, the second in the `Ok` branch and the third in the `Err` branch. The
last one empties the locker but leaves the permission stored with the atomic.

**R5 · `tracked_swap(&mut g, &mut out)`** changes the **context**: the two tracked values change places. It
is the way to take something out of the atomic and leave something else there, in the same step as the
flag. Before the block, `out` holds what shall go in; after it, `out` holds what came out, but the type
is still an `Option`, and opening it with `out.tracked_unwrap()` has the **goal** `out is Some`. Outside
the block Verus knows that only in the `Ok` arm. When the atomic stores a pair, use `&mut g.0` and
`&mut g.1`. Placeholders: `out`, None before the block; `next`, the new flag, named by `update prev -> next;`.

| Experiment | Verifier |
|---|---|
| off R5 `tracked_swap(&mut g, &mut out);` | ✗ assertion `assert(rule(k.id@, next, g));` · ✘ `g is None` |
| probe `assert(out is Some);` | ✗ unknown |

The `assert` on the last line of the block is not needed. It is a good habit while you work: without it
the same mistake gives "Cannot show invariant holds at end of block", with no tree.

**R6 · evidence that is lent: `Tracked(seen): Tracked<Option<&Slip>>`** changes the **context** in the
branch that should not happen. There the slip that is stored and the slip that is lent contradict each
other. After `false` is known, everything else in the branch is proved, also the invariant. So the
lemma may consume what it wants, and `g.tracked_take()` can take the stored slip out for it.
Placeholders: a `Booth` that keeps slip number 3 while it is closed; `seen`, maybe that slip.

| Experiment | Verifier |
|---|---|
| probe `assert(g is Some && g->0@ == 3);` | ✓ known |
| off R6 `r3_only_one(g.tracked_take(), seen.tracked_unwrap());` | ✗ postcondition `seen is Some ==> r,` |
| probe `assert(false);` | ✓ known |
| probe `if seen.is_some() { return true; }` | ✗ unknown: Verus says *cannot access proof-mode place in executable context* |

`Option<&Slip>` can be used several times, since a shared reference is `Copy`. So a loop can lend it
again in every round.

## Part 4 · `unlock`

Statement: put the payload back and get a token. Nothing in the exec code checks that the lock was
taken: the payload itself is the proof.

**R7 · `p.is_exclusive(q)`** (`p` a tracked `&mut`, `q` a tracked `&`, both permissions) changes the
**context**: `p.id() != q.id()`. A permission exists once, so if `p` is for the shelf and the invariant says
that a stored one would be too, nothing is stored. That excludes one case of the invariant, and the
other case is what you need. `g.tracked_borrow()` lends the content of `g`, and needs `g is Some`, so the
call sits in an `if`. If the permission is a field of what is stored, `q` is a reference to that field:
`&g.tracked_borrow().perm`. Placeholders: `p`, the shelf's permission; `swap(true)`, which writes true and
returns the old flag; in `r7_not_in_a_jar`, `stored`, maybe a jar (R8) with a permission inside.

| Experiment | Verifier |
|---|---|
| probe `assert(g is Some ==> !prev);` | ✗ unknown |
| off R7 `p.is_exclusive(g.tracked_borrow());` | ✗ postcondition `!was_full,` |
| probe `assert(!prev);` | ✓ known |
| off R7 `*p.value() <= 100,` | ✗ assertion `assert(rule(k.id@, next, g));` · ✘ `p.value() <= 100` |
| off R7 `p.is_exclusive(&stored.tracked_borrow().perm);` | ✗ postcondition `stored is None,` |
| probe `p.is_exclusive(stored.tracked_borrow().perm);` | ✗ unknown: Rust says E0308 *mismatched types* |

## Part 5 · `try_inc`

Statement: one attempt to add 1 to the cell. `r.0` says whether it happened, and the user's own count
changes exactly then.

**R8 · a critical section on a borrowed payload** changes the **context** line by line. `j: &mut Jar` is
tracked, so its fields can be lent one at a time: `Tracked(&j.perm)` to read, `Tracked(&mut j.perm)` to
write. `j.coins.update(h, v)` sets both halves to `v` and also says that they agreed before. Between the
update and the write, the payload is not `ok`. Nobody can see that, and `ok` is a **goal** only at the end.
Placeholders: a jar of coins that weigh 5 each; `h`, the owner's half of the number of coins, already a
`&mut`.

| Experiment | Verifier |
|---|---|
| probe `let y = x - 5;` | ✗ overflow `let y = x - 5;` · ✘ `0 <= x - 5` |
| off R8 `proof { j.coins.update(h, h@ - 1); }` | ✗ overflow `x - 5` · ✗ postcondition `final(j).ok(*c, old(h).id()),` |
| probe `assert(j.ok(*c, h.id()));` | ✗ assertion `assert(j.ok(*c, h.id()));` · ✘ `(mut_ref_current(j)).perm.value() == 5 * (mut_ref_current(j)).coins.view()` |
| off R8 `c.write(Tracked(&mut j.perm), x - 5);` | ✗ postcondition `final(j).ok(*c, old(h).id()),` · ✘ `(mut_ref_future(old(j))).perm.value() == 5 * (mut_ref_future(old(j))).coins.view()` |
| off R8 `old(h)@ >= 1,` | ✗ overflow `x - 5` · ✘ `0 <= x - 5` |

The first probe sits before the update: the payload says `x == 5 * coins@`, but nothing yet connects that
number with `h@`, which is at least 1.

Two more operations on the halves of a ghost variable. `GhostVarAuth::<int>::new(v)` makes both: the
authority first, then the owner's half, with one new id and the value `v` (**context**).
`j.coins.agree(h)` says that both halves have the same value (**context**). The authority stands before
the dot, and `h` is a shared reference to the other half. Its **goal** is that the two ids are
equal. Placeholders: `n: u32`, the number of coins in a new jar; `w`, the weight of the jar.

| Experiment | Verifier |
|---|---|
| off R8 `n <= 1000,` | ✗ overflow `5 * n` · ✗ postcondition `r.1@.ok(r.0, r.2@.id()),` |
| probe `assert(coins.id() == h.id() && coins@ == h@);` | ✓ known |
| probe `let tracked (coins, _h2) = GhostVarAuth::<int>::new(n as int);` | ✗ postcondition `r.1@.ok(r.0, r.2@.id()),` |
| probe `assert(w == 5 * j.coins@);` | ✓ known |
| off R8 `proof { j.coins.agree(h); }` | ✗ postcondition `w == 5 * h@,` |

The third row: every call makes a new pair with a new id, so an authority and a half from two calls do
not belong together.

### Worked combination

**W1 · R5 + R7:** take the permission out, work with it, put it back. Between the two atomic steps other
threads find the locker empty. `Some(p)` binds a `Tracked<..>`; `p.get()` opens it into a tracked variable.

| Experiment | Verifier |
|---|---|
| probe `k.shelf.write(Tracked(&mut p), w + 1);` | ✗ precondition `r7_put(k, Tracked(p));` · ✘ `p.value() <= 100` |
| probe `let w = k.shelf.read(Tracked(&p));` | ✗ unknown: Rust says E0382 *borrow of moved value* |

The second row is why a verified program has no data race on the cell: after giving the permission
back, no code can read or write the cell.

## Part 6 · `inc_many`

Statement: `n` attempts, and the number of successes. With the other token lent, all `n` succeed.

**R9 · an owned tracked value in a loop** changes the **context**: at the start of a round, only the
invariant says anything about the variable `t`. Each round moves `t` into the call and stores the returned
value in it. The start value, `roll`, can still be used in spec code after it has moved, and the
invariant describes `t` relative to it. Placeholders: `draw`, which takes one ticket off a `Roll` or
none; `got`, how many it took.

| Experiment | Verifier |
|---|---|
| off R9 `t@.ok(),` | ✗ precondition `let (yes, t2) = draw(t, lucky);` |
| off R9 `t@.left() == roll.left() - got,` | ✗ postcondition `r.1@.left() == roll.left() - r.0,` |
| off R9 `got <= i,` | ✗ overflow `got = got + 1;` · ✘ `got + 1 < 4294967296` |
| off R9 `lucky ==> got == i,` | ✗ postcondition `lucky ==> r.0 == n,` |
| probe `assert(t2@.left() < roll.left());` | ✗ unknown |
| probe `let again = Tracked(roll);` | ✗ unknown: Rust says E0382 *use of moved value* |

## Part 7 · `read_total`

Statement: with both tokens and both halves, return the number in the cell, `fa@ + fb@`, and a token.

**W2 · R6 for the caller:** lend the evidence as `Tracked(Some(s))`, and the answer is known. The other
branch is dead code, and `unreached()` has any type you need there. Its **goal** is `false`.

| Experiment | Verifier |
|---|---|
| off W2 `s@ == 3,` | ✗ precondition `let open = r6_is_open(b, Tracked(Some(s)));` · ✘ `s.view() == 3` |
| probe `let open = r6_is_open(b, Tracked(None));` | ✗ precondition `unreached()` · ✗ postcondition `r == 1,` |

The payload relates the number to its two authorities. To relate it to `fa@` and `fb@`, call `agree` once for
each authority, as in `r8_weigh` (R8). Both are proof calls, so they stand in a `proof { }` block.

## Traps

- **The lost update is a real error here.** A `bump` that moves the ghost count but forgets the write leaves
  the cell one behind the sum, and `payload_ok` fails at its end. A `load()` followed by a `store(true)`
  in `try_lock` fails too: between the two another user may take the payload away.
- **An `inc_many` that stops at its first refusal verifies** when it stops only there: with `other` lent
  there is no refusal, and with None the spec does not say how many attempts are made.
- **A forgotten `unlock` does not verify in `try_inc` and `read_total`.** Both return a token, and after
  `try_lock` the only source of a token of this lock is `unlock`. (With vstd's `RwLock`, M099, a
  missing release verifies.)
- **A weak `lock_inv` shows up as an error in `unlock`.** If the case for the free lock says only that a
  payload is there, and not `payload_ok`, that payload could be for another cell. Then `is_exclusive`
  excludes nothing, and a correct `unlock` fails too. Check `lock_inv` before you change `unlock`.
- **True for taken is only a convention.** With false for taken in `lock_inv`, `new_lock`, `try_lock` and
  `unlock`, everything verifies too: it is the same lock. Exchanged in only some of them, it fails.
- **`unlock` gives back *a* token, not provably yours.** The ensures says only `token_ok`. To know that it
  differs from another one you hold, call `disjoint`.
- **The same number twice.** Two tokens from two authorities have different ids, so `disjoint` cannot
  compare them, and one of them cannot satisfy `token_ok`. Insert both into one authority.
- **Show that the lock was taken before you overwrite `g.0`.** After `g.0 = Some(p)` the old content is gone,
  and `p` has moved (E0382).
- **`other.tracked_unwrap()` needs `other is Some`.** Ask for it in the same `else if`.
- **Safety only.** The program is correct whenever it answers. Nothing says that a user ever gets the
  lock while the other one is active, or that the two get it in turn. Verus also does not check which
  thread does the work.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant that depends on the flag | `if v { x matches Some(p) && … } else { y matches Some(t) && … }` | R1 |
| an atomic with its start content | `AtomicBool::new(Ghost(Ghost(k)), v, Tracked(g))` (goal: the invariant) | R2 |
| the same for an atomic that stores a pair | `Tracked((x, y))` for the last argument | R2 |
| both halves of a new ghost variable | `let tracked (coins, h) = GhostVarAuth::<int>::new(v);` | R8 |
| two unique tokens | `let tracked (mut a, _none) = GhostSetAuth::<nat>::new(Set::empty());`, then `a.insert(k)` twice | R3 |
| two tokens have different numbers | `x.disjoint(y);` (`x: &mut`, `y: &`, equal ids) | R3 |
| one attempt to change the flag | `atomic_with_ghost!(&k.full => compare_exchange(old, new); returning res; ghost g => { … })` | R4 |
| different ghost code for success and refusal | `if res is Ok { … } else { … }` in the block | R4 |
| exchange a stored value and a local one | `tracked_swap(&mut g.0, &mut out);` with `let tracked mut out = None;` | R5 |
| open a tracked Option | `out.tracked_unwrap()` (owned), `g.tracked_take()` (behind `&mut`), `g.tracked_borrow()` (lend) | R5, R6, R7 |
| see which part of the invariant fails | `assert(rule(…, next, g));` on the last line of the block, with `update prev -> next;` | R5 |
| rule out a branch with lent evidence | `if refused && seen is Some { lemma(g.tracked_take(), seen.tracked_unwrap()); }` | R6 |
| the flag, from holding the permission | `if g is Some { p.is_exclusive(g.tracked_borrow()); }` | R7 |
| the same, when the stored value is a struct | `p.is_exclusive(&stored.tracked_borrow().perm);` | R7 |
| read and write under a payload | `c.read(Tracked(&j.perm))`, `c.write(Tracked(&mut j.perm), v)` | R8 |
| change your own count | `proof { j.coins.update(h, h@ + 1); }` (also: the halves agreed before) | R8 |
| the count that the owner's half shows | `proof { j.coins.agree(h); }` | R8 |
| a `Tracked` result into a tracked variable | `let tracked mut p = p.get();` | W1 |
| an owned tracked value in a loop | `let mut t = Tracked(x);`, in the body `t = t2;`, in the invariant facts about `t@` | R9 |
| a branch that cannot happen | `unreached()` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

# M092 · Device bring-up typestate with a ghost variable: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, enums, `u32`, `spec fn`, `proof fn`, `proof { }` blocks in exec code. From E073: a vstd
ghost variable is two tracked halves with the same `id()`, an authority `GhostVarAuth<T>` and a
fragment `GhostVar<T>`; `auth.agree(frag)` gives `auth@ == frag@`, and `auth.update(frag, v)`
sets both to `v`. From M086: `Tracked<T>` in parameters, results and patterns. From M087:
`.borrow_mut()` on a `Tracked` field, and an exec number that must match a tracked value again at
the return (`wf`). **New here:** the two halves owned by different parties, one in a field of an
exec struct and one passed in as `Tracked<&mut GhostVar<T>>` or `Tracked<&GhostVar<T>>`; making
the pair in an exec fn; `update` through `.borrow_mut()` and `agree` through `.borrow()`; and the
**typestate** reading of a token: its value is a precondition that, through `agree` and `wf()`,
says what the exec registers hold, with no run-time check.

**Terms.** NVMe is the standard interface of PCIe solid-state drives. The exercise keeps two of
its controller registers: **AQA** (Admin Queue Attributes, the sizes of the admin queues; here
any nonzero value means "set up") and **CC.EN** (the enable bit of the Controller Configuration
register). Bring-up writes AQA, then sets CC.EN; admin commands may be sent only after that.
Real bring-up also programs the admin queue base addresses (ASQ/ACQ) and, after setting CC.EN,
waits for CSTS.RDY (the ready bit of Controller Status) before the first admin command; the model
leaves those out. A reset clears CC.EN, after which the controller must be set up again. A
**typestate** is a state that lives in a type or token rather than in a run-time flag: here the
driver's `GhostVar<DevState>` token. `@` on a `Tracked<X>` field gives the `X` inside, and `@` on a
ghost-variable half gives its value, so `c.auth@@` is the controller's state and `tok@` the
token's. `id()` returns a `Loc`, vstd's name for one ghost resource.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M092` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(c).wf()` | the registers and the ghost value disagree at the return: the value was not updated, or a register was not written | the missing `update` (R2), or the register write (W1) |
| postcondition not satisfied on `final(tok)@ == …` | the token still holds its old value | `update` (R2) |
| postcondition not satisfied on `r.1@.id() == r.0.auth@.id()` | the token and the authority come from two different calls of `new` | one call, both halves (R1) |
| postcondition not satisfied on `old(c).cc_en && old(c).aqa != 0`, ✘ `(mut_ref_current(old(c))).cc_en` | nothing ties the token's `Enabled` to `c.auth@@`, so `wf()` says nothing usable | `agree` (R3) |
| precondition not satisfied at an `update` or `agree` call, pointing into `ghost_var.rs` | the two halves are not known to have the same id | pass the token whose id the `requires` ties to `c.auth@` |
| ``cannot call function `…::update` with mode proof`` (or `…::agree`, `…::new`) | a proof fn called in a plain exec statement, or `let (a, t) = GhostVarAuth::new(..)` without `tracked` | wrap the call in `proof { }`, or write `let tracked` (R1) |
| `cannot take mutable borrow of ghost-mode place` | `c.auth@.update(..)`: `@` gives a spec copy of the authority, which cannot change. Mode errors come before verification: there is no `verification results` line | `c.auth.borrow_mut().update(..)` (R2) |
| `expression has mode spec, expected mode proof` | `c.auth@.agree(tok)`: the same spec copy, given where a tracked borrow is needed | `c.auth.borrow().agree(tok)` (R3) |
| E0507 `cannot move out of c.auth which is behind a mutable reference` | `let Tracked(a) = c.auth;` on a borrowed controller | lend it with `.borrow_mut()` (R2) or `.borrow()` (R3) |
| E0507 `cannot move out of a shared reference` | `let Tracked(a) = &c.auth;`, rustc's "consider borrowing here" help for the error above: the pattern `Tracked(a)` still moves the authority out. The further help line (`clone`) does not apply: a tracked value is never copied | `.borrow_mut()` / `.borrow()`, not a pattern |
| E0596 `cannot borrow tok as mutable, as it is not declared as mutable` | `update(&mut tok, ..)`: `tok` from `Tracked(tok): Tracked<&mut GhostVar<_>>` is already a `&mut` | pass `tok` itself |
| `datatype is opaque here` under a ✘ `==` line (the `cmds` clause in the stub) | a failed `==` between sequences, compared element by element; the note is not a separate error | the missing log update |

In the trees, for a `&mut` parameter `mut_ref_current(old(c))` is `old(c)` and
`mut_ref_future(old(c))` is `final(c)`; `c.auth@@` prints as `c.auth.view()`, and the match in
`wf()` as `let tmp%% = ….auth.view(); tmp%% is Reset ==> …`.

---

## Part 1 · `new_ctrl`

Statement: return a controller in the Reset state (`wf()`, so AQA is 0 and CC.EN is off) with an
empty command log, together with the driver's token: its id is the controller authority's id, and
its value is `Reset`.

### Making the pair in an exec fn

**R1 · `let tracked (a, s) = GhostVarAuth::<Mode>::new(m);`** in an exec fn changes the
**context**: `a` and `s` are the two halves of one fresh ghost variable, with `a.id() == s.id()`,
`a@ == m` and `s@ == m`. A bare `let tracked` is proof code, so it needs no `proof { }` block; a
plain `let` is a mode error (``cannot call function `…::new` with mode proof``). Wrap each half as
`Tracked(..)` to store it in a field or return it. Two calls of `new` give ids that the verifier
knows nothing about: a half from another pair cannot be used with this one. There is no step to
toggle: without the line, `a` and `s` do not exist. Placeholders: `a: GhostVarAuth<Mode>`,
`s: GhostVar<Mode>` (tracked), `m = Mode::On`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.id() == s.id() && a@ == s@);` | ✓ known |
| probe `let tracked (_, s) = GhostVarAuth::<Mode>::new(Mode::On);` | ✗ postcondition `r.0@.id() == r.1@.id(),` · ✘ `r.0.id() == r.1.id()` |

The second probe is the stub of the exercise: the switch is the half of another pair (the `_`
drops its authority, which Verus allows).

## Part 2 · `configure`

Statement: the controller `c` (held by `&mut`) is `wf()` and the token `tok` (a tracked `&mut`)
has its id and says `Reset`. Write the nonzero `aqa` into AQA and move the shared state to
`Configured`: `c` stays `wf()`, both ids are kept, the token now says `Configured`, and the log is
unchanged.

### Updating through a field

**R2 · `proof { l.mode.borrow_mut().update(s, m); }`** changes the **context**. The authority
sits in a `Tracked` field behind `&mut l`: `.borrow_mut()` lends it as a `&mut` (as in M087). The
switch arrived as `Tracked(s): Tracked<&mut GhostVar<Mode>>`, so `s` is already a `&mut` and is
passed on as it is. The call's `requires` (equal ids) is a **goal**. Afterwards both halves hold
`m`, both ids are unchanged, and the halves are known to have agreed *before* the call: what the
switch said about the old value is now known about `old(l).mode@@`. Placeholders:
`l: &mut Lamp`, `s: &mut GhostVar<Mode>` (tracked), `m = Mode::On`.

| Experiment | Verifier |
|---|---|
| probe `assert(old(l).mode@@ == Mode::Off);` | ✗ unknown |
| off R2 `proof { l.mode.borrow_mut().update(s, Mode::On); }` | ✗ postcondition `final(s)@ == Mode::On,` · ✗ postcondition `old(l).mode@@ == Mode::Off,` · ✘ `(mut_ref_future(old(s))).view() == On` |

The probe sits before the update: until then `old(l).mode@@ == Mode::Off` is not known, although
the switch says `Off`. The ensures `old(l).mode@@ == Mode::Off` is proved by the update alone.

### Worked combination

**W1 · R2 + the exec field following it:** switch a lamp off from whatever mode it is in. The
update changes the ghost value; then `watts` must match the new mode, so that `ok()` holds again
at the return. Either order works: `ok()` is a goal only at the return.

| Experiment | Verifier |
|---|---|
| off W1 `proof { l.mode.borrow_mut().update(s, Mode::Off); }` | ✗ postcondition `final(l).ok(),` · ✗ postcondition `final(s)@ == Mode::Off,` · ✘ `(mut_ref_future(old(l))).ok()` · ✘ `(mut_ref_future(old(s))).view() == Off` |
| off W1 `l.watts = 0;` | ✗ postcondition `final(l).ok(),` · ✘ `(mut_ref_future(old(l))).watts == 0` |

The exercise does the same with `DevState::Configured` and the AQA write, and in `reset` with
`DevState::Reset` and both registers.

## Part 3 · `enable`

Statement: as `configure`, from `Configured` to `Enabled`, setting CC.EN and leaving AQA as it
was. No new entry: R2 and W1 again. The requires say nothing about AQA, yet `wf()` at `Enabled`
needs it nonzero. R2's last point supplies it: after the update, `old(c).auth@@ == Configured`
is known, and `old(c).wf()` at `Configured` says `old(c).aqa != 0`. So only CC.EN is written.

## Part 4 · `reset`

Statement: the controller is `wf()` and the token has its id, in any state. Move the shared state
to `Reset` and clear both registers: `c` stays `wf()`, both ids are kept, the token says `Reset`,
AQA is 0, CC.EN is off, and the log is unchanged. No new entry: R2 and W1 again. This is the one
update from an unknown state: `update`'s only `requires` is the id equality, so the old state is
never needed, and `wf()` at `Reset` fixes both registers whatever they held. W1 switches a lamp
off the same way; here two registers follow the new value, so both are written (leaving out
either one fails `final(c).wf()` and that register's own `ensures`).

## Part 5 · `submit_admin`

Statement: the controller is `wf()`, and the token (a shared tracked borrow) has its id and says
`Enabled`. Append `cmd` to the ghost log, leave the registers and the id as they are, and prove
that the registers were enabled on entry: `old(c).cc_en && old(c).aqa != 0`. No run-time test
is allowed to stand in for that proof.

### Reading the controller through the token

**R3 · `proof { l.mode.borrow().agree(s); }`** changes the **context**: it adds
`l.mode@@ == s@`. A shared borrow of the authority (`.borrow()`) is enough, since `agree` only
reads; `.borrow_mut()` also works on a `&mut` struct. Its `requires` (equal ids) is a **goal**.
Before the call, the switch's value says nothing about the lamp; after it, `ok()` turns "the
switch says On" into a fact about the exec field `watts`. Placeholders: `l: &Lamp`,
`s: &GhostVar<Mode>` (tracked).

| Experiment | Verifier |
|---|---|
| probe `assert(l.watts > 0);` | ✗ unknown |
| off R3 `proof { l.mode.borrow().agree(s); }` | ✗ postcondition `w > 0,` |

### Worked combination

**W2 · R3 + an exec write that is right in one mode only:** put a new bulb (`w > 0` watts) into a
lamp the switch says is On. An Off lamp must draw 0, so `l.watts = w` keeps `ok()` only in the
On mode, and only `agree` says the lamp is On. The lamp is a `&mut` here: `.borrow()` on its field
works the same.

| Experiment | Verifier |
|---|---|
| off W2 `proof { l.mode.borrow().agree(s); }` | ✗ postcondition `final(l).ok(),` · ✘ `(mut_ref_future(old(l))).watts == 0` |

The ✘ is the Off branch of `ok()`: without `agree`, the verifier must consider an Off lamp. The
exercise agrees first, then extends the log; its first ensures is about `old(c)`, which `agree`
and `old(c).wf()` give directly.

## Traps

- **Two calls of `new` make two unrelated ghost variables.** Take both halves from one
  `let tracked (auth, tok) = …;` (R1). The stub of `new_ctrl` shows the wrong way.
- **`@` is a spec copy, not the tracked value.** `c.auth@.update(..)` and `c.auth@.agree(..)` are
  mode errors. Lend the authority with `.borrow_mut()` (R2) or `.borrow()` (R3).
- **Behind `&mut c`, the authority cannot be moved out.** `let Tracked(a) = c.auth;` is E0507, and
  rustc's suggested `&c.auth` is E0507 again: a `Tracked(a)` pattern always moves.
- **`tok` is already a borrow.** Pass it on as `tok`, not `&mut tok` (E0596).
- **A run-time test does not replace `agree`.** `if c.cc_en && c.aqa != 0 { … }` leaves the
  other branch, where the postcondition `old(c).cc_en && …` is false and the log is not
  extended. The token proves the branch is never taken; `agree` (R3) is how you say so.
- **`update` does not need the old value.** In `reset`, the token's state is unknown; no `agree`
  or case split is needed before `update` (an extra `agree` is harmless).
- **`update` already agrees.** In `enable`, the old state comes from the update's ensures, so no
  separate `agree` is needed (E073 showed the same on bare halves).
- **Tracked values can be dropped.** A second pair's authority dropped with `_` is not an error;
  the id clause is what fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| make both halves in an exec fn | `let tracked (auth, tok) = GhostVarAuth::<T>::new(v);` | R1 |
| store / return a half | `S { …, auth: Tracked(auth) }`, `Tracked(tok)` | R1 |
| change the value, authority in a field of `&mut c` | `proof { c.auth.borrow_mut().update(tok, v); }` | R2 |
| learn the old value of the authority | read it off `update`'s ensures (`old(c).auth@@ == old(tok)@`) | R2 |
| keep the exec registers in step | write the register that the new value's `wf` case needs | W1 |
| learn the authority's value from the token | `proof { c.auth.borrow().agree(tok); }` | R3 |
| turn the token's value into register facts | `agree`, then the `wf()` in `requires` does the rest | R3, W2 |
| extend a `Ghost<Seq<_>>` field | `s.log = Ghost(s.log@.push(x));` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

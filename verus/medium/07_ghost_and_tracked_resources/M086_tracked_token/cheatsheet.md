# M086 · Tracked permission token: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `for` loops with invariants, `u32`/`u64`, that spec code (`ensures`, `assert`) may use
`int` while exec code may not, and modules with `pub closed spec fn` (M002: outside the module the
body is hidden). **New here:** ghost values in exec code (`Ghost<T>`, `Ghost(e)`,
`g@`), tracked (proof-only) objects (`tracked struct`, `let tracked`), and moving them through exec
code (`Tracked<T>` in parameters, results and patterns, `Tracked(&t)` to lend one), and private
fields as the lock that makes a token unforgeable.

**Terms.** A **ghost** value exists only for the verifier: specs may read it, the compiled program
does not store it. A **tracked** value is a ghost value that is also *owned* like an exec value: it
cannot be copied, only moved or borrowed, so holding one proves you were given it. Both cost nothing
at run time. **Proof code** (proof mode) is code the verifier checks but that is erased like spec
code; unlike spec code it may own tracked values. The right side of `let tracked` is proof code.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M086` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with ✘ on a clause about a tracked value (`r.1.id() == old(id)`) | the tracked value returned does not carry the ghost data the `ensures` promises | build it from the right ghost value: `Key { id: id@ }` (R2, R3) |
| precondition not satisfied on a token clause (`k.id() == v.id()`, `t.show == h.show@`) | the token passed is not known to match: the wrong token, or a fact the verifier lost (a missing `ensures`, a missing invariant) | pass the token the `ensures` describes (R3); in a loop, keep the fact in the invariant (R4) |
| postcondition not satisfied on a balance / count clause | a call or an assignment is missing | add the call |
| `cannot perform operation with mode spec, Unary(CoerceMode { … })`, pointing at `id@` | a spec value is used in exec code, e.g. `let k = Key { id: id@ };` without `tracked`. Mode errors come before verification: there is no `verification results` line | `let tracked k = …` (R2), or wrap the value as `Ghost(…)` (R1) |
| `mismatched types: expected Ghost<int>, found int` at `id@` | a plain spec value where a `Ghost` is wanted (`Vault { id: id@, … }`) | pass the `Ghost` itself (`id`), or `Ghost(e)` |
| `mismatched types: expected Ghost<int>, found integer` | a literal where a ghost argument is wanted (`new_vault(42)`) | `new_vault(Ghost(42))` (R1) |
| `mismatched types … expected &Key, found Key` | an owned key passed where a borrow is wanted | `Tracked(&k)` (R2) |
| `field balance of struct bank::Vault is private` | outside `bank`, code reads or writes a private field (`v.balance = …`) | go through `bank`'s functions (`deposit`); in specs use the accessors `v.balance()`, `v.id()` |
| `disallowed: constructor for an opaque datatype` | outside `bank`, a literal `Vault { … }` or `Key { … }`: its fields are private, so only `bank` can build one | get the vault and its key from `new_vault` |
| `use of moved value: k` … `Key`, which does not implement the `Copy` trait | a tracked value was moved twice | lend it with `&` instead |

In the trees `old(x)` is the argument `x` as passed in. For a `&mut` parameter,
`mut_ref_current(old(v))` is `v` at the start and `mut_ref_future(old(v))` is `final(v)`. `tmp%` is a
temporary Verus makes for a call's argument: in `tmp%.show == (mut_ref_current(tmp%)).show` the
first is the ticket passed, the second the hall at the call.

---

## Part 1 · `new_vault`

Statement: given a ghost id, return a new `Vault` with that id and balance 0, together with a tracked
`Key` whose id is the same. `Key` is a `tracked struct` with one ghost field `id: int`; `Vault` is an
exec struct whose `id` field is a `Ghost<int>`. Both live in module `bank`, with **private** fields:
outside `bank` no code can build a `Key` or a `Vault`, or touch a balance, so the key `deposit` asks
for really is the only way in. Specs read them through `pub closed spec fn` accessors (`k.id()`,
`v.id()`, `v.balance()`), which unfold to the fields only inside `bank`. `new_vault` and `deposit`
are written inside `bank`; their bodies may use the fields. The card says `BANNED: pub, impl`: code
you add may not use either word, so a helper you put inside `bank` stays private to `bank` and
cannot hand a field write, a `Vault` or a `Key` to the code outside.

### Ghost values in exec code

**R1 · `Ghost(e)` and `g@`** change the **context**. A field `show: Ghost<int>` lives in an exec
struct but holds a spec value: an `int`, which exec code cannot hold. `Ghost(e)` wraps the spec
expression `e` (which may use `@` and `int`), and `g@` reads the value back: in spec or proof code
(including the right side of `let tracked`) or inside another `Ghost(…)`, but not in exec code.
After `h.show = Ghost(e);` the verifier knows `h.show@ == e`. At run time the field is gone. A `Ghost<T>` value can be copied and passed on as it is. Placeholders: `h: &mut Hall`
with `show: Ghost<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert(h.show@ == old(h).show@);` | ✓ known |
| off R1 `h.show = Ghost(h.show@ + 1);` | ✗ postcondition `final(h).show@ == old(h).show@ + 1,` · ✘ `(mut_ref_future(old(h))).show == (mut_ref_current(old(h))).show + 1` |

### Making a tracked value

**R2 · `let tracked t = Ticket { show: e };`** changes the **context**: a tracked value `t` exists
and `t.show == e` is known. A plain `let` cannot build it, since its field is a spec value:
`let tracked` runs the right side as proof code (see Terms), which may read it. `Tracked(&t)` lends
it to a function that takes `Tracked<&Ticket>`, and that function's `requires` about `t` become a goal at the call. A tracked
value is never copied, only lent with `&` or moved. `Ticket` has no module around it, so **any**
code in `guide.rs` may build a ticket for any show, as `r2_walk_in` does: a tracked struct alone is a
reminder, not a security boundary. M087 (*Coins that cannot be forged or copied*, later in this topic) closes that
hole with module privacy. Placeholders: `Ticket { show: int }` (tracked), `enter(h, Tracked(t))`,
which lets one person in and requires `t.show == h.show@`.

| Experiment | Verifier |
|---|---|
| probe `assert(t.show == h.show@);` | ✓ known |
| probe `let tracked t = Ticket { show: h.show@ + 1 };` | ✗ precondition `enter(h, Tracked(&t));` · ✘ `tmp%.show == (mut_ref_current(tmp%)).show` |
| off R2 `enter(h, Tracked(&t));` | ✗ postcondition `final(h).seated == old(h).seated + 1,` |

The second probe shadows `t` with a ticket for another show: the call is rejected. That is the whole
point of a token: the callee's `requires` decides which token opens it.

### Returning a tracked value

**R3 · `Tracked<T>` in a result and in a pattern** changes the caller's **context**. The result type
`(u32, Tracked<Ticket>)`, the value `(25, Tracked(t))`, and the caller's pattern
`let (price, Tracked(t)) = r3_sell(…);`, after which `t` is the `Ticket` itself. In an `ensures`,
`r.1@` is the `Ticket` inside the `Tracked`. The caller knows about the returned ticket **only**
what that `ensures` says: the line about `r.1@` is what puts `t.show == …` into its context.
Placeholders: `r3_sell(show: Ghost<int>)`, which returns a price and a ticket;
`r3_buy_and_enter(h)`, which buys one and enters.

| Experiment | Verifier |
|---|---|
| off R3 `r.1@.show == show@,` | ✗ precondition `enter(h, Tracked(&t));` · ✗ precondition `r4_group(h, n, Tracked(&t));` · ✘ `tmp%.show == (mut_ref_current(tmp%)).show` |
| probe `let tracked t = Ticket { show: 0 };` | ✗ postcondition `r.1@.show == show@,` · ✘ `r.1.show == old(show)` |

Without the `ensures` line `r3_sell` still verifies, but **every caller** fails (here
`r3_buy_and_enter` and W1). The probe goes the other way: a wrong ticket breaks `r3_sell`'s own
promise.

## Part 2 · `deposit`

Statement: add `amount` to `v`'s balance and keep its id, for a caller holding a key with
`k.id() == v.id()`, when the sum fits in `u64`.

No new construct. The body is one assignment to the private field (allowed: `deposit` is inside
`bank`) and does not touch the key: the tracked parameter is there only so that
`requires k.id() == v.id()` binds every caller (R2).

## Part 3 · `deposit_twice`

Statement: deposit `a`, then `b`, through the same borrowed key. This function is outside `bank`:
the balance is private here, so `deposit` is the only way to change it.

### Passing a borrowed token on

**R4 · a borrowed token `Tracked(t): Tracked<&Ticket>`** can be passed on as `Tracked(t)` as often as
needed: the shared borrow is copied, the ticket is not. `r4_group` lets in a group of `n` with one
ticket, in a loop. The fact `enter` needs, `t.show == h.show@`, changes the **goal list**: inside a
loop the `requires` are not known and `h` changes, so the invariant must carry the fact. Without a
loop, as in the exercise, the fact for the next call comes from the previous call's `ensures` (the id
is unchanged). Placeholders: `r4_group(h, n, Tracked(t))`.

| Experiment | Verifier |
|---|---|
| off R4 `t.show == h.show@,` | ✗ precondition `enter(h, Tracked(t));` · ✘ `tmp%.show == (mut_ref_current(tmp%)).show` |

## Part 4 · `open_and_fund`

Statement: return a vault with id 42 and balance `a`. No key is passed in, and outside `bank` there
is no `Vault { … }` literal: get the vault and its key from `new_vault`.

No new construct: `Ghost(42)` builds the ghost argument (R1), a `Tracked(k)` pattern takes the key
out of the result (R3), and `Tracked(&k)` lends the owned key to `deposit` (R2).

### Worked combinations

**W1 · R1 + R3 + R4:** the hall moves on to the next show (R1), sells a ticket for it (R3), and lets
in a group of `n` on that one ticket, lent to `r4_group` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `h.show = Ghost(h.show@ + 1);` | ✗ postcondition `final(h).show@ == old(h).show@ + 1,` |
| probe `let (price, Tracked(t)) = r3_sell(Ghost(h.show@ - 1));` | ✗ precondition `r4_group(h, n, Tracked(&t));` |
| off W1 `r4_group(h, n, Tracked(&t));` | ✗ postcondition `final(h).seated == old(h).seated + n,` |

The probe buys a ticket for last night's show: `r4_group`'s `requires t.show == h.show@` rejects it.

The exercise combines them the same way: `new_vault` makes a key (R2) and returns it (R3), and
`open_and_fund` takes it out (R3) and lends it (R2), with a ghost argument built by `Ghost(…)` (R1).

## Traps

- **No way around the key outside `bank`.** The fields are private, so
  `Vault { id: Ghost(42), balance: a }` as the body of `open_and_fund` gives "disallowed: constructor
  for an opaque datatype", `v.balance = v.balance + a + b;` in `deposit_twice` gives "field `balance`
  of struct `bank::Vault` is private", and a forged `let tracked f = Key { id: v.id() };` gives the
  constructor error again. The guide's `Ticket` has no module around it on purpose (R2 builds one
  freely); the exercise's `Key` is locked inside `bank`.
- **The lock is the module boundary, and `BANNED: pub, impl` keeps it shut.** Code inside `mod bank`
  sees the private fields, so a helper there could skip the key, but only if it were exported: a
  `pub fn` that writes the balance or builds a `Key`, or an `impl` of a trait declared outside
  `bank` that builds a `Vault`. `./check` rejects both words outside the frozen regions ("banned
  for this problem: pub"). A private helper inside `bank` is allowed but useless to the code
  outside it; keep your own helpers outside `bank`.
- **`new_vault` issues a key for any id it is given.** So `deposit_twice` could get a second key with
  `new_vault(Ghost(v.id()))` (it verifies, and opens a throwaway vault). Use the `k` you were lent
  (R4). A bank that controls who gets which key needs a capability, as M087's `MintCap` does.
- **`let` without `tracked`** gives the mode error "cannot perform operation with mode spec" at
  `id@`: a plain `let` is exec code, and exec code cannot read a ghost value.
- **`Vault { id, … }`, not `Vault { id: id@, … }`.** The field is a `Ghost<int>`; `id@` is an `int`
  (mismatched types).
- **`new_vault(Ghost(42))`, not `new_vault(42)`** (mismatched types).
- **Owned or borrowed?** In `deposit_twice`, `k` is already a `&Key`: pass `Tracked(k)`. In
  `open_and_fund`, `k` is the `Key` itself: lend it with `Tracked(&k)`; `Tracked(k)` there is the
  type error "expected `&Key`, found `Key`".
- **Other forms that also verify:** building the key inline, `Tracked(Key { id: id@ })`, as the stub
  does; and `let (mut v, k) = new_vault(…)` without the `Tracked(k)` pattern, where `k` is then a
  `Tracked<Key>` and `Tracked(&k)` still reaches the `Key` inside. The forms in the hints are the
  clearer ones.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a ghost value in exec code | `Ghost(e)` (e is spec code: `int`, `@`) | R1 |
| read a ghost value | `g@` (in spec or proof code, e.g. the right side of `let tracked`, or inside `Ghost(…)`; not in exec code) | R1 |
| a ghost argument | `f(Ghost(42))`, or pass a `Ghost` you hold as it is | R1 |
| make a tracked value | `let tracked k = Key { id: id@ };` | R2 |
| lend an owned tracked value | `f(Tracked(&k))` | R2 |
| return a tracked value | `-> (r: (Vault, Tracked<Key>))`, value `(v, Tracked(k))`, `ensures r.1@.id() == …` | R3 |
| take a tracked value out of a result | `let (mut v, Tracked(k)) = f(…);` | R3 |
| pass on a borrowed tracked value | `Tracked(k)` with `k: &Key`, any number of times | R4 |
| a token fact inside a loop | restate `t.show == h.show@` in the invariant | R4 |
| make a token unforgeable | private fields inside a `mod`, read in specs through `pub closed spec fn` accessors | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |

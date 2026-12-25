// M086 | Tracked permission token | 10 min | tracked struct, Tracked<T>, Ghost<T>, let tracked
// GOAL
//   deposit asks for the matching Key, a proof-only (tracked) object that costs nothing at run
//   time: its id must equal the vault's. Module `bank` keeps the fields of Vault and Key private,
//   so outside it a balance changes only through deposit, and the only keys are those new_vault
//   hands out. Implement new_vault and deposit (inside bank), then deposit_twice and open_and_fund
//   (outside it); open_and_fund opens vault 42 and funds it with a, threading the key through.
//   Your code may not write `pub` or `impl`, so a helper added inside bank cannot hand anything
//   (a field write, a Vault, a Key) out of it.
//   The check does not see which vault a key was made for, only its id: new_vault takes any id, so
//   the key of a second vault 42 also opens the first one.
// BANNED: pub, impl
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · new_vault
  new_vault and deposit sit inside module `bank`, so their bodies may use the private fields
  (`v.balance`, `Vault { … }`, `Key { … }`), and there the closed spec fns id() and balance()
  unfold to the fields. Outside bank none of that is allowed, and BANNED keeps helpers you add
  inside bank from exporting it: without `pub` (or an `impl` of a trait) they are private to bank.
  1. Build the key with `let tracked k = Key { id: … };`. Its right side is proof code: checked by
     the verifier, erased like spec code, and allowed to own tracked values. The id comes from the
     ghost argument, read with `id@`: proof code may read a ghost value, exec code may not.   R2 R1
  2. Return the pair: the Vault, whose id field takes the Ghost argument as it is, and the key
     wrapped as `Tracked(k)`. The ensures about r.1@ (the Key inside) checks the key's id.      R3
  Checkpoints. With a key built from another id (`Key { id: 0 }`): "postcondition not satisfied"
  with ✘ `r.1.id() == old(id)`. With `Vault { id: Ghost(0), .. }`: the same error, ✘ on
  `r.0.id() == old(id)`. Without the word `tracked` (`let k = Key { … };`): no verification at
  all, but the mode error "cannot perform operation with mode spec" pointing at `id@`.
*/
// BEGIN SPEC
mod bank {
    use vstd::prelude::*;

    pub tracked struct Key {
        ghost id: int,
    }

    impl Key {
        pub closed spec fn id(self) -> int {
            self.id
        }
    }

    pub struct Vault {
        id: Ghost<int>,
        balance: u64,
    }

    impl Vault {
        pub closed spec fn id(self) -> int {
            self.id@
        }

        pub closed spec fn balance(self) -> u64 {
            self.balance
        }
    }

    pub fn new_vault(id: Ghost<int>) -> (r: (Vault, Tracked<Key>))
        ensures r.0.id() == id@, r.0.balance() == 0, r.1@.id() == id@,
// END SPEC
    {
        let tracked k = Key { id: id@ };
        (Vault { id, balance: 0 }, Tracked(k))
    }

    /* SKELETON · deposit
      1. One assignment adds amount to the private balance field. No entry needed: the key is not
         used in the body. The tracked parameter is there so that `requires k.id() == v.id()`
         binds every caller (R2), and the second `requires` rules out the overflow.
      Checkpoints. Without the assignment: "postcondition not satisfied" with ✘ on the balance
      clause `final(v).balance() == old(v).balance() + amount`.
    */
// BEGIN SPEC
    pub fn deposit(v: &mut Vault, amount: u64, Tracked(k): Tracked<&Key>)
        requires k.id() == v.id(), v.balance() + amount <= u64::MAX,
        ensures final(v).id() == old(v).id(), final(v).balance() == old(v).balance() + amount,
// END SPEC
    {
        v.balance = v.balance + amount;
    }
// BEGIN SPEC
} // mod bank

use bank::{Key, Vault, new_vault, deposit};
// END SPEC

/* SKELETON · deposit_twice
  1. Two calls of deposit: outside bank, `v.balance` is private, so deposit is the only way to
     change it. k is already a borrow (`&Key`): pass it on as `Tracked(k)` each time; a shared
     borrow can be passed on any number of times.                                               R4
  2. Each call's requires is a goal. At the second call k.id() == v.id() still holds because
     deposit ensures the id is unchanged; the overflow bound holds because a + b fit.
  Checkpoints. Without the second call: "postcondition not satisfied" with ✘ on the balance clause
  `final(v).balance() == old(v).balance() + a + b`. With `v.balance = v.balance + a + b;` in
  place of the calls: no verification at all, but "field `balance` of struct `bank::Vault` is
  private".
*/
// BEGIN SPEC
fn deposit_twice(v: &mut Vault, a: u64, b: u64, Tracked(k): Tracked<&Key>)
    requires k.id() == v.id(), v.balance() + a + b <= u64::MAX,
    ensures final(v).id() == old(v).id(), final(v).balance() == old(v).balance() + a + b,
// END SPEC
{
    deposit(v, a, Tracked(k));
    deposit(v, b, Tracked(k));
}

/* SKELETON · open_and_fund
  1. Outside bank there is no `Vault { … }` literal: the vault and its key come from new_vault.
     Call it with a ghost argument built by `Ghost(…)`, and take the pair apart with a pattern
     `let (mut v, Tracked(k)) = …;`. k is then the Key itself, and new_vault's ensures say what
     its id is.                                                                               R1 R3
  2. Lend the key to deposit as `Tracked(&k)`: k is owned here, deposit takes a borrow.          R2
  3. Return v.
  Checkpoints. Without the deposit call: "postcondition not satisfied" with ✘ `r.balance() ==
  old(a)`. With new_vault(Ghost(7)): the same error, ✘ on `r.id() == 42`. With the key of another
  vault (a second new_vault(Ghost(7))): "precondition not satisfied" on `k.id() == v.id()`. With
  `Tracked(k)` instead of `Tracked(&k)`: the type error "mismatched types … expected `&Key`, found
  `Key`". With a literal `Vault { id: Ghost(42), balance: a }`: "disallowed: constructor for an
  opaque datatype" (the fields are private to bank).
*/
// BEGIN SPEC
fn open_and_fund(a: u64) -> (r: Vault)
    ensures r.balance() == a, r.id() == 42,
// END SPEC
{
    let (mut v, Tracked(k)) = new_vault(Ghost(42));
    deposit(&mut v, a, Tracked(&k));
    v
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Tracked and ghost values follow the same code shape as exec values, just wrapped: Ghost(..)
    and @ (R1), `let tracked` (R2), Tracked(..) in results and patterns (R3), and a borrowed key
    passed on (R4). Outside bank the fields are private: use new_vault and deposit.
H2. new_vault builds the key with `let tracked` (R2) and returns it wrapped in Tracked(..) (R3).
    deposit writes the private field and does not touch the key. deposit_twice already holds a tracked borrow `k: &Key`: pass
    it on as Tracked(k) (R4). open_and_fund takes new_vault's result apart with a `Tracked(k)`
    pattern (R3) and lends the key to deposit as Tracked(&k) (R2).
H3. new_vault: let tracked k = Key { id: id@ };
    open_and_fund: let (mut v, Tracked(k)) = new_vault(Ghost(42));
*/

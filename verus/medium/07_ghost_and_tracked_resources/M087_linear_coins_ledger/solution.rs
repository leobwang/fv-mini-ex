// M087 | Coins that cannot be forged or copied | 10-15 min | module privacy, closed spec fn, tracked &mut self, Tracked::borrow_mut, wf
// GOAL
//   Module `money` (frozen, already proved) defines Coins, a tracked (proof-only) object worth
//   amt() coins. Its field is private, so no code outside `money` can build Coins: they come
//   only from mint, which needs the bank's MintCap (nothing below is given one), or from split,
//   which carves k coins off Coins you already hold; join puts two together again. A tracked value
//   is never copied. A Wallet pairs an exec balance `bal: u64` with the Coins it holds, and
//   wf() says the two agree. Implement pay (move k coins between two wallets held by &mut) and
//   merge (two wallets, taken by value, into one). The coins must move, since none can be made.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
mod money {
    use vstd::prelude::*;

    pub tracked struct Coins {
        ghost amount: nat,
    }

    pub tracked struct MintCap {
        ghost sealed: (),
    }

    impl Coins {
        pub closed spec fn amt(self) -> nat {
            self.amount
        }

        pub proof fn split(tracked &mut self, k: nat) -> (tracked out: Coins)
            requires
                k <= old(self).amt(),
            ensures
                final(self).amt() == old(self).amt() - k,
                out.amt() == k,
        {
            self.amount = (self.amount - k) as nat;
            Coins { amount: k }
        }

        pub proof fn join(tracked &mut self, tracked other: Coins)
            ensures
                final(self).amt() == old(self).amt() + other.amt(),
        {
            self.amount = self.amount + other.amount;
        }
    }

    pub proof fn mint(tracked cap: &MintCap, n: nat) -> (tracked c: Coins)
        ensures
            c.amt() == n,
    {
        Coins { amount: n }
    }
} // mod money

use money::Coins;

struct Wallet {
    bal: u64,
    coins: Tracked<Coins>,
}

impl Wallet {
    spec fn wf(&self) -> bool {
        self.bal == self.coins@.amt()
    }
}
// END SPEC

/* SKELETON · pay
  Outside `money`, amt() is only a name: what you know about it comes from the ensures of split
  and join (R1). The coins sit in the Tracked fields from.coins and to.coins, behind &mut.
  1. In one `proof { }` block (split and join are proof fns), take k coins off from's coins in
     place: borrow the Coins inside the field with .borrow_mut() (R2) and call split on it (R1),
     keeping the result with `let tracked`. split takes a nat: pass `k as nat`.            R2 → R1
  2. In the same block, join those coins into to's coins, again through .borrow_mut().    R2 → R1
  3. After the block, change both exec balances by k, so that wf() holds again (R3). The
     requires rule out underflow and overflow.                                                R3
  Checkpoints. Without the join: "postcondition not satisfied" on `final(to).wf()`. Without the
  update of to.bal: "postcondition not satisfied" on `final(to).wf()` and on
  `final(to).bal == old(to).bal + k`. With `let Tracked(c) = from.coins;` (moving the coins out
  of a borrowed wallet): no verification, but E0507 "cannot move out of `from.coins` which is
  behind a mutable reference". Its help line ("consider borrowing here": `&from.coins`) does not
  fix it: that is E0507 again, "cannot move out of a shared reference" (and `&mut from.coins`,
  "...of a mutable reference"); use .borrow_mut() (R2). With `from.coins@.split(..)`: "cannot
  take mutable borrow of ghost-mode place" (`@` gives a spec copy, not the tracked value).
*/
// BEGIN SPEC
fn pay(from: &mut Wallet, to: &mut Wallet, k: u64)
    requires
        old(from).wf(),
        old(to).wf(),
        k <= old(from).bal,
        old(to).bal + k <= u64::MAX,
    ensures
        final(from).wf(),
        final(to).wf(),
        final(from).bal == old(from).bal - k,
        final(to).bal == old(to).bal + k,
// END SPEC
{
    proof {
        let tracked c = from.coins.borrow_mut().split(k as nat);
        to.coins.borrow_mut().join(c);
    }
    from.bal = from.bal - k;
    to.bal = to.bal + k;
}

/* SKELETON · merge
  a and b are owned here, so their coins can be moved out (in pay they could not).
  1. Take both wallets apart with a struct pattern whose coins field is `Tracked(c)`: c is then
     the Coins themselves, and wf() of the wallet becomes a fact about its two parts. Write
     `Tracked(mut c)` for a's coins, which the join will change.                               R4
  2. In a `proof { }` block, join b's coins into a's (R1).                                       R1
  3. Build the result: a Wallet literal with the summed balance and the coins wrapped back as
     `Tracked(c)` (W1, W2 build one the same way).
  Checkpoints. Without the join: "postcondition not satisfied" on `r.wf()`. Returning `a` (the
  stub): "postcondition not satisfied" on `r.bal == a.bal + b.bal`. With
  `Wallet { bal: a.bal + b.bal, coins: a.coins }`: "postcondition not satisfied" on `r.wf()`,
  since b's coins are dropped.
*/
// BEGIN SPEC
fn merge(a: Wallet, b: Wallet) -> (r: Wallet)
    requires
        a.wf(),
        b.wf(),
        a.bal + b.bal <= u64::MAX,
    ensures
        r.wf(),
        r.bal == a.bal + b.bal,
// END SPEC
{
    let Wallet { bal: x, coins: Tracked(mut c) } = a;
    let Wallet { bal: y, coins: Tracked(d) } = b;
    proof {
        c.join(d);
    }
    Wallet { bal: x + y, coins: Tracked(c) }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. No function here can make coins, so pay must split k coins off from's Coins and join them
    into to's, and merge must join b's Coins into a's (R1). The exec balances follow (R3).
H2. pay works in place through `.borrow_mut()` on the Tracked fields, inside `proof { }` (R2).
    merge owns its wallets: take them apart with `coins: Tracked(c)` patterns (R4), join, and
    build a new Wallet with `coins: Tracked(c)`.
H3. pay:   inside proof { }:  let tracked c = from.coins.borrow_mut().split(k as nat);
    merge: let Wallet { bal: x, coins: Tracked(mut c) } = a;
*/

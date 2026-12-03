// E031 | Move money | 1-2 min | datatype update
// GOAL
//   Implement Deposit with a datatype update expression (copy with one field changed).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Deposit
  1. The body is ONE expression (Deposit is a function): a copy of a in which only the field
     balance changes. Write it as an update expression on a, not a call to the constructor.      R2
  2. The new balance is computed from the old record: a's balance (a field read) plus amount.
     owner and frozen are not mentioned in the update, so they stay as in a; that is what the
     second ensures asks for.                                                                    R1, R2
  Checkpoints. Body just `a` (the stub): one error, "a postcondition could not be proved on this
  return path", pointing at `a`, with the related location the balance ensures. The new
  balance set to amount alone, a.(balance := amount): the same message and related location,
  but the error points at the update's `.(` rather than at `a`. Also adding `frozen := true`
  to the update: that error at the `.(`, with the related location the second ensures, at the
  frozen conjunct. (`frozen := false` verifies: requires !a.frozen makes it equal a.frozen.)
*/

// BEGIN SPEC
datatype Account = Account(owner: string, balance: int, frozen: bool)

function Deposit(a: Account, amount: nat): Account
  requires !a.frozen
  ensures Deposit(a, amount).balance == a.balance + amount
  ensures Deposit(a, amount).owner == a.owner && Deposit(a, amount).frozen == a.frozen
// END SPEC
{
  a.(balance := a.balance + amount)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only one field changes; the other two must come out as they were in a (R1).
H2. An update expression (R2) copies a and replaces only the fields you name; the new value may
    read the old record's fields, as `p.x + dx` does in W1.
H3. a.(balance := …), where … is a's old balance plus amount.
*/

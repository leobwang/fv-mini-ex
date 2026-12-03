// E062 | Deposit with a ghost history | 1-2 min | ghost datatype field, datatype update, compiled shadow
// GOAL
//   An account Acct has a balance bal, a count of the deposits made so far, and a ghost field
//   deposits: the list of every amount deposited, oldest first, kept only for the verifier.
//   Implement Deposit: add x to the balance, append x to the history, and return n, the number of
//   deposits so far. Compiled code may write the ghost field but not read it.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Deposit
  1. Build b from a with one update that changes all three fields: the balance, the compiled
     count, and the ghost history (a field you leave out keeps its old value).                 R1, W1
  2. Return n. The ensures speaks of |b.deposits|, but compiled code may not read a ghost
     field: return the compiled field that shadows it (the requires says how they agree).      R2
  Checkpoints. The update without deposits := …: one error, "a postcondition could not be
  proved on this return path", on ensures b.deposits == a.deposits + [x]. Without count := …:
  the same error on ensures b.count == |b.deposits|. n := |b.deposits|; for step 2: the
  resolution error "a ghost field is allowed only in specification contexts", and nothing is
  verified. An empty body: that postcondition error on each of the four ensures, plus
  "out-parameter 'n' … might be uninitialized at this return point".
*/

// BEGIN SPEC
datatype Acct = Acct(bal: int, count: nat, ghost deposits: seq<nat>)

method Deposit(a: Acct, x: nat) returns (b: Acct, n: nat)
  requires a.count == |a.deposits|
  ensures b.bal == a.bal + x
  ensures b.deposits == a.deposits + [x]
  ensures b.count == |b.deposits|
  ensures n == |b.deposits|
// END SPEC
{
  b := a.(bal := a.bal + x, count := a.count + 1, deposits := a.deposits + [x]);
  n := b.count;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. deposits is ghost, yet compiled code may still write it: in an update, the new value of a
    ghost field is a specification expression (R1). Reading it into n is what is not allowed (R2).
H2. One update a.( … ) with all three fields, as W1 does; then n from the compiled count, which
    the requires ties to |a.deposits| (R2).
H3. b := a.(bal := a.bal + x, count := a.count + 1, deposits := …);  n := b.count;
*/

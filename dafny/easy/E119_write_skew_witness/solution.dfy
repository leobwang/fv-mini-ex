// E119 | Write skew under snapshot isolation | 3 min | exists witness, map literals, map merge, snapshot isolation, write skew
// GOAL
//   Two doctors: key 0 is "Alice is on call", key 1 "Bob is on call" (1 = yes, 0 = no). A DB maps
//   keys to values and always has keys 0 and 1. Inv(db): both values are 0 or 1 and at least one
//   doctor is on call. Transaction i (0 = Alice, 1 = Bob) reads both keys and, if both doctors are
//   on call, takes doctor i off call; Writes(i, snap) is what it writes, read from the state snap.
//   One after the other (SerialRun) they keep Inv in either order (SerialPreserves, given). Under
//   snapshot isolation both read the same starting snapshot and their writes are merged (SIRun);
//   first-committer-wins lets both commit, as their write sets are disjoint (FCWAllows). Prove that
//   some db with Inv passes FCWAllows and breaks Inv under SI: the write-skew anomaly.
//
// GUIDE
//   Entries R1–R2 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · SkewExists
  1. Choose the starting database: the state in which both transactions act. Name it with a
     typed local, `var db: DB := map[…];` (the type makes the verifier check keys 0 and 1).   R1
  2. The verifier never invents a witness. Assert the whole body of the exists at db, all three
     conjuncts in one assert. It works out Inv, Writes, the merges + and the !! of the key sets
     on a literal by itself, so nothing else is needed.                                 R1, R2, W1
  Checkpoints. Step 1 alone: "a postcondition could not be proved on this return path".
  Step 2 with only Inv(db) asserted: the same error, although that assert verifies. A db with one
  doctor off call, such as map[0 := 1, 1 := 0]: "assertion might not hold".
*/

// BEGIN SPEC
// A database: keys are nat, values int; keys 0 and 1 are always present.
type DB = m: map<nat, int> | 0 in m && 1 in m witness map[0 := 1, 1 := 1]

// The rule: each doctor is on call (1) or not (0), and at least one is on call.
predicate Inv(db: DB) { 0 <= db[0] <= 1 && 0 <= db[1] <= 1 && db[0] + db[1] >= 1 }

// Transaction i reads both keys in snap; if both doctors are on call, it writes key i := 0.
function Writes(i: nat, snap: DB): map<nat, int>
{
  if snap[0] + snap[1] >= 2 then map[i := 0] else map[]
}

// Serial execution: transaction `first` runs and commits, then the other reads the result.
function SerialRun(first: nat, db: DB): DB
  requires first <= 1
{
  var mid := db + Writes(first, db);
  mid + Writes(1 - first, mid)
}

// Snapshot isolation: both read the same snapshot db; their writes are merged on commit.
function SIRun(db: DB): DB
{
  db + Writes(0, db) + Writes(1, db)
}

// First-committer-wins aborts the later committer only if both wrote a common key.
predicate FCWAllows(db: DB) { Writes(0, db).Keys !! Writes(1, db).Keys }

// Given: every serial order keeps the rule (the verifier proves it with no steps).
lemma SerialPreserves(first: nat, db: DB)
  requires first <= 1 && Inv(db)
  ensures Inv(SerialRun(first, db))
{
}

lemma SkewExists()
  ensures exists db: DB :: Inv(db) && FCWAllows(db) && !Inv(SIRun(db))
// END SPEC
{
  var db: DB := map[0 := 1, 1 := 1];
  // WHY: assert the whole body at db; `assert Inv(db);` alone does not make the verifier try db.
  assert Inv(db) && FCWAllows(db) && !Inv(SIRun(db));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each transaction writes only when it sees both doctors on call. Which starting state is that,
    and does it satisfy Inv? The lemma needs that one state as its witness (R1).
H2. Name the state with a typed local, then assert the exists body at it in one assert (R1, W1).
    The merges and key sets on a literal are evaluated by themselves (R2).
H3. var db: DB := map[0 := 1, 1 := 1];  assert Inv(db) && FCWAllows(db) && !Inv(SIRun(db));
*/

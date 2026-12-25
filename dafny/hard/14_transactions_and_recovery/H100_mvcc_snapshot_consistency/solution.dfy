// H100 | MVCC readers see a consistent snapshot | 1-2 h | datatypes, Option, maps, map comprehension, ghost functions, ghost parameter, two results, induction from the back, {:induction false}, seq extensionality, backward while loop, early return, sorted version chain, MVCC, snapshot isolation, milestones
// GOAL
//   Multi-version concurrency control (MVCC) logically keeps every value: every commit adds a new
//   VERSION. The history cs: seq<Txn> lists the committed transactions in commit order.
//   Txn(cts, ws) has the commit timestamp cts: nat and the write set ws: map<nat, int> (key to
//   the value written; keys are nat, values int). Increasing(cs): the timestamps strictly increase
//   along cs (the clock only goes up). Store(cs) is the version store those commits build: it maps
//   each key k to k's VERSION CHAIN, a seq<Version> in commit order, where Version(val, cts) is a
//   value with the timestamp of the commit that wrote it. AddCommit(store, c) appends
//   Version(c.ws[k], c.cts) to the chain of every key k that c writes. Chain(store, k) is k's chain
//   ([] when k has none). D0: map<nat, int> is the database before the first commit, and
//   Get(db, k) reads k (0 when k is absent). Option<T> is None or Some(v) (no standard library).
//   A transaction that started at time s reads under SNAPSHOT ISOLATION: a version is VISIBLE to
//   it when its cts < s, and it reads the visible version with the LARGEST cts. Latest(ch, s) finds
//   that version with a fold over ch that keeps the best visible version so far (None when no
//   version is visible). ReadAt(store, D0, k, s) is its value, or Get(D0, k) when none is visible.
//   The serial reference: Before(cs, s) keeps the commits of cs with cts < s, in order, and
//   SerialState(D0, cs) applies their write sets one after another (map +: a later write wins).
//   Prove (1) SnapshotConsistent: a read at s returns k's value in the serial state of the commits
//   before s; (2) SnapshotStable: commits with cts >= s added later never change what a read at s
//   returns (repeatable reads; this one needs no Increasing). (3) Write SnapshotRead, the reader
//   an MVCC engine runs: scan k's chain ch = Chain(store, k) from its newest end and stop at the
//   first visible version. It returns that version's value v and its position n: n > 0 means
//   ch[n - 1] is the version read, n == 0 that none is visible; either way every version at
//   position n or later is invisible. The first visible version from the end is the one Latest
//   picks only because every chain is sorted by cts, so the ensures on n make the proof use that.
//   cs is a ghost parameter: specs may use it, code may not. Every spec function except
//   Increasing, Get and Chain is ghost. Both spec lemmas carry {:induction false}, so Dafny
//   assumes no induction hypothesis by itself: the induction is a recursive call you write, on a
//   shorter history.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas and the method below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(v: T)

datatype Version = Version(val: int, cts: nat)

datatype Txn = Txn(cts: nat, ws: map<nat, int>)

predicate Increasing(cs: seq<Txn>) {
  forall i, j :: 0 <= i < j < |cs| ==> cs[i].cts < cs[j].cts
}

function Get(db: map<nat, int>, k: nat): int {
  if k in db then db[k] else 0
}

function Chain(store: map<nat, seq<Version>>, k: nat): seq<Version> {
  if k in store then store[k] else []
}

ghost function AddCommit(store: map<nat, seq<Version>>, c: Txn): map<nat, seq<Version>> {
  map k | k in store.Keys + c.ws.Keys ::
    Chain(store, k) + (if k in c.ws then [Version(c.ws[k], c.cts)] else [])
}

ghost function Store(cs: seq<Txn>): map<nat, seq<Version>> {
  if |cs| == 0 then map[] else AddCommit(Store(cs[..|cs| - 1]), cs[|cs| - 1])
}

ghost function Latest(ch: seq<Version>, s: nat): Option<Version> {
  if |ch| == 0 then None
  else
    var best := Latest(ch[..|ch| - 1], s);
    var x := ch[|ch| - 1];
    if x.cts < s && (best.None? || best.v.cts <= x.cts) then Some(x) else best
}

ghost function ReadAt(store: map<nat, seq<Version>>, D0: map<nat, int>, k: nat, s: nat): int {
  match Latest(Chain(store, k), s)
  case None => Get(D0, k)
  case Some(x) => x.val
}

ghost function Before(cs: seq<Txn>, s: nat): seq<Txn> {
  if |cs| == 0 then []
  else Before(cs[..|cs| - 1], s) + (if cs[|cs| - 1].cts < s then [cs[|cs| - 1]] else [])
}

ghost function SerialState(D0: map<nat, int>, cs: seq<Txn>): map<nat, int> {
  if |cs| == 0 then D0 else SerialState(D0, cs[..|cs| - 1]) + cs[|cs| - 1].ws
}
// END SPEC

/* SKELETON · SnapshotConsistent
  Prove three milestones first (they sit after SnapshotRead). ./check accepts your own
  declarations after END SPEC, so add helpers there if you want them.
  1. ChainBound: when every commit of cs has cts < b, so does every version of k's chain. An
     induction on cs from the back: if |cs| > 0, the recursive call on cs[..|cs| - 1]. Nothing
     else: for a store st and a commit c, Chain(AddCommit(st, c), k) unfolds by itself to
     Chain(st, k), plus c's new version when c writes k.                                       R1
  2. LatestIn: the version Latest returns is in the chain. The same induction, on the chain.   R1
  3. AddStep: one commit c added to a store st. Split on k in c.ws. If c writes k, its version is
     the chain's new last version; when it is visible it beats the old best, because that best
     is IN the old chain (LatestIn) and the requires makes every old version older. If c does
     not write k, k's chain gains []: the step that drops the empty append.               R2, R4
  4. SnapshotConsistent: induction on cs from the back. Name the shorter history p and the last
     commit c, and call SnapshotConsistent on p (Increasing(p) is known by itself). Then split
     on c.cts < s, with one step in each case: if c is visible, ChainBound at p with bound
     c.cts (it gives AddStep's requires); otherwise Before gains [], so the R2 step for
     Before(p, s). After the split, ONE call AddStep at Store(p) and c serves both cases.  R1, R2, W1
  Checkpoints (with AddStep after the split, as in step 4). Without the recursive call: "a
  postcondition could not be proved on this return path" at `if |cs| > 0`. Without the
  ChainBound call: "a precondition for this call could not be proved" at the AddStep call,
  related location AddStep's requires. Without the R2 step: the postcondition error at
  `if |cs| > 0`. Without the AddStep call: the postcondition error at `} else {` (the verifier
  reports one failing path of an ensures, not all of them). If you call AddStep inside each
  case instead, the locations move into the cases: without the R2 step, or without the else
  case's AddStep, the error is at `} else {`; without the visible case's AddStep, at
  `if c.cts < s {`. In AddStep, without the LatestIn call: the postcondition error at
  `if k in c.ws`; without the R2 step: at `} else {`. In ChainBound or LatestIn, without the
  recursive call: the postcondition error at its `if`.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} SnapshotConsistent(cs: seq<Txn>, D0: map<nat, int>, k: nat, s: nat)
  requires Increasing(cs)
  ensures ReadAt(Store(cs), D0, k, s) == Get(SerialState(D0, Before(cs, s)), k)
  decreases |cs|
// END SPEC
{
  if |cs| > 0 {
    var p, c := cs[..|cs| - 1], cs[|cs| - 1];
    SnapshotConsistent(p, D0, k, s);
    if c.cts < s {
      ChainBound(p, k, c.cts);
    } else {
      assert Before(p, s) + [] == Before(p, s);
    }
    AddStep(Store(p), c, D0, k, s);
  }
}

/* SKELETON · SnapshotStable
  1. Induction on more from the back. Base case |more| == 0: the step that turns cs + more
     into cs.                                                                                 R3
  2. Otherwise name m, more without its last commit. The step that splits that last commit off:
     (cs + more)[..|cs + more| - 1] == cs + m. Then the recursive call on m, and AddStep at
     Store(cs + m) and more's last commit (its requires holds by itself: that commit is not
     visible at s).                                                                       R1, R3
  Checkpoints. Without the base-case step: "a postcondition could not be proved on this return
  path" at `if |more| == 0`. Without the split step, the recursive call or the AddStep call: the
  same error at `} else {`.
*/

// BEGIN SPEC
lemma {:induction false} SnapshotStable(cs: seq<Txn>, more: seq<Txn>, D0: map<nat, int>, k: nat, s: nat)
  requires forall i :: 0 <= i < |more| ==> more[i].cts >= s
  ensures ReadAt(Store(cs + more), D0, k, s) == ReadAt(Store(cs), D0, k, s)
  decreases |more|
// END SPEC
{
  if |more| == 0 {
    assert cs + more == cs;
  } else {
    var m := more[..|more| - 1];
    assert (cs + more)[..|cs + more| - 1] == cs + m;
    SnapshotStable(cs, m, D0, k, s);
    AddStep(Store(cs + m), more[|more| - 1], D0, k, s);
  }
}

/* SKELETON · SnapshotRead
  Prove the milestones ChainsSorted and NewestVisible first (Sorted is given with them).
  1. ChainsSorted: induction on cs from the back. The chain of the shorter history is sorted
     (recursive call), and the new version is newer than all of it: ChainBound at the shorter
     history with bound the last commit's cts. Nothing else: Increasing at the shorter history
     and ChainBound's requires follow from Increasing(cs) by themselves.                     R1
  2. NewestVisible: in a sorted chain whose last version is visible, Latest is that version.
     LatestIn on the chain without its last version: the old best is in it, so it is older. W2
  3. SnapshotRead. The lemma calls first: SnapshotConsistent at cs (the goal becomes ReadAt's
     value), and ChainsSorted at cs and k. cs is ghost, so the code reads store only.         R5
  4. ch := Chain(store, k) (compiled: code may call it), i := |ch|, and a loop while i > 0 whose
     body decreases i first. Three invariants: the bound 0 <= i <= |ch| (i is an int); "the
     versions already skipped are invisible", a forall over the positions i to |ch| - 1; and
     "the versions already skipped change nothing": Latest of the whole chain equals Latest of
     the part not yet scanned, ch[..i]. Before the loop, the step that makes ch[..i] the whole
     chain.                                                                                   R6
  5. Body: if ch[i] is visible, NewestVisible at ch[..i + 1] and return ch[i].val, i + 1 at
     once. Otherwise the step that unfolds Latest(ch[..i + 1], s) to Latest(ch[..i], s).  R6, W2
  6. After the loop no version is visible: return Get(D0, k), 0.
  Checkpoints. Without the SnapshotConsistent call: "a postcondition could not be proved on
  this return path" at `return Get(D0, k), 0`. Without the ChainsSorted call: "a precondition
  for this call could not be proved" at the NewestVisible call, related location Sorted's
  forall. Without the step before the loop: "this loop invariant could not be proved on entry"
  on the Latest invariant. Without the Latest invariant: the postcondition error at
  `return Get(D0, k), 0`. Without the invisible-versions invariant: the same error at the same
  return, related location the ensures with the forall over positions n and up. Without the
  NewestVisible call: the postcondition error at `return ch[i].val, i + 1`. Without the step in
  the body: "this invariant could not be proved to be maintained by the loop" on the Latest
  invariant. In ChainsSorted, without either call: the postcondition error at `if |cs| > 0`,
  related location Sorted's forall. In NewestVisible, without the LatestIn call: the
  postcondition error at its `{`.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method SnapshotRead(ghost cs: seq<Txn>, store: map<nat, seq<Version>>, D0: map<nat, int>, k: nat, s: nat)
  returns (v: int, n: nat)
  requires Increasing(cs) && store == Store(cs)
  ensures n <= |Chain(store, k)|
  ensures forall j :: n <= j < |Chain(store, k)| ==> Chain(store, k)[j].cts >= s
  ensures n > 0 ==> Chain(store, k)[n - 1].cts < s && v == Chain(store, k)[n - 1].val
  ensures v == Get(SerialState(D0, Before(cs, s)), k)
// END SPEC
{
  SnapshotConsistent(cs, D0, k, s);
  ChainsSorted(cs, k);
  var ch := Chain(store, k);
  var i := |ch|;
  assert ch[..i] == ch;
  while i > 0
    invariant 0 <= i <= |ch|
    invariant forall j :: i <= j < |ch| ==> ch[j].cts >= s
    invariant Latest(ch, s) == Latest(ch[..i], s)
  {
    i := i - 1;
    if ch[i].cts < s {
      NewestVisible(ch[..i + 1], s);
      return ch[i].val, i + 1;
    }
    // WHY: Latest unfolds on ch[..i + 1] only once it is seen as ch[..i] plus one version.
    assert ch[..i + 1][..i] == ch[..i];
  }
  return Get(D0, k), 0;
}

// MILESTONE (optional: change or delete)
// Every version in k's chain was written by a commit of cs, so it is older than any bound b on
// cs's timestamps.
lemma {:induction false} ChainBound(cs: seq<Txn>, k: nat, b: nat)
  requires forall i :: 0 <= i < |cs| ==> cs[i].cts < b
  ensures forall j :: 0 <= j < |Chain(Store(cs), k)| ==> Chain(Store(cs), k)[j].cts < b
  decreases |cs|
{
  if |cs| > 0 {
    ChainBound(cs[..|cs| - 1], k, b);
  }
}

// MILESTONE (optional: change or delete)
// Latest returns a version of the chain (or None).
lemma {:induction false} LatestIn(ch: seq<Version>, s: nat)
  ensures Latest(ch, s).Some? ==> Latest(ch, s).v in ch
  decreases |ch|
{
  if |ch| > 0 {
    LatestIn(ch[..|ch| - 1], s);
  }
}

// MILESTONE (optional: change or delete)
// One more commit: a read at s now sees c's write to k when c is visible, and otherwise the
// same as before. Visible c must be newer than k's whole chain.
lemma AddStep(st: map<nat, seq<Version>>, c: Txn, D0: map<nat, int>, k: nat, s: nat)
  requires c.cts < s ==> forall j :: 0 <= j < |Chain(st, k)| ==> Chain(st, k)[j].cts < c.cts
  ensures ReadAt(AddCommit(st, c), D0, k, s) ==
          (if c.cts < s && k in c.ws then c.ws[k] else ReadAt(st, D0, k, s))
{
  if k in c.ws {
    LatestIn(Chain(st, k), s);
  } else {
    // WHY: on this path the chain is Chain(st, k) + [], which the verifier does not simplify.
    assert Chain(st, k) + [] == Chain(st, k);
  }
}

// MILESTONE (optional: change or delete; ChainsSorted and NewestVisible use Sorted)
// Under Increasing every chain is sorted by cts (Sorted is given).
ghost predicate Sorted(ch: seq<Version>) {
  forall i, j :: 0 <= i < j < |ch| ==> ch[i].cts < ch[j].cts
}

lemma {:induction false} ChainsSorted(cs: seq<Txn>, k: nat)
  requires Increasing(cs)
  ensures Sorted(Chain(Store(cs), k))
  decreases |cs|
{
  if |cs| > 0 {
    ChainsSorted(cs[..|cs| - 1], k);
    ChainBound(cs[..|cs| - 1], k, cs[|cs| - 1].cts);
  }
}

// MILESTONE (optional: change or delete)
// On a sorted chain the newest version, when visible, is the one Latest picks.
lemma {:induction false} NewestVisible(ch: seq<Version>, s: nat)
  requires Sorted(ch) && |ch| > 0 && ch[|ch| - 1].cts < s
  ensures Latest(ch, s) == Some(ch[|ch| - 1])
{
  LatestIn(ch[..|ch| - 1], s);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every proof here is an induction from the back (R1): peel off the last commit or version,
    call the lemma on the rest. The one-commit step is AddStep: a visible new version wins
    because the old best is in the old chain (LatestIn, R4) and that chain is older (ChainBound).
    The sequence facts the verifier does not see by itself are R2, R3 and R6.
H2. SnapshotConsistent: the recursive call on p, then AddStep(Store(p), c, D0, k, s), with
    ChainBound(p, k, c.cts) first when c.cts < s and the R2 step for Before(p, s) otherwise (W1).
    SnapshotStable: the base step, the split step, the recursive call, AddStep (R3).
    SnapshotRead: a backward loop like R6, with ChainsSorted before it and NewestVisible before
    the early return (W2).
H3. assert Before(p, s) + [] == Before(p, s);                     (SnapshotConsistent, c.cts >= s)
    assert (cs + more)[..|cs + more| - 1] == cs + m;              (SnapshotStable)
    AddStep: if k in c.ws { LatestIn(Chain(st, k), s); }
             else { assert Chain(st, k) + [] == Chain(st, k); }
    SnapshotRead: assert ch[..i] == ch; before the loop, and the invariants
                    invariant forall j :: i <= j < |ch| ==> ch[j].cts >= s
                    invariant Latest(ch, s) == Latest(ch[..i], s)
                  in the body, after the visible test, assert ch[..i + 1][..i] == ch[..i];
*/

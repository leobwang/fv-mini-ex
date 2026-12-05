/* Guide for M148 (NAPT mapping table stays a bijection).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M148_napt_mapping_table/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M148` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: R1 and R2 combined on a map of claimed numbers (no ports, no endpoints, no tables).
Assumed: Dafny basics (methods with `requires`/`ensures`, `while` loops with invariants,
datatypes, sets, `forall` in specs).
*/
module M148Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // K = 6: the guide's numbers are 0 .. K - 1. A map `m: map<int, int>` is a finite table from
  // keys to values; `k in m` asks whether k is a key, `m[k]` is its value (only for keys), and
  // `m.Keys` is the set of its keys.
  // Inverse(f, b): f and b undo each other: every key of f leads, through f then b, back to
  // itself, and every key of b, through b then f. Opt is the guide's own option type.
  const K: int := 6

  datatype Opt = Nothing | Just(x: int)

  ghost predicate Inverse(f: map<int, int>, b: map<int, int>)
  {
    && (forall x :: x in f ==> f[x] in b && b[f[x]] == x)
    && (forall y :: y in b ==> b[y] in f && f[b[y]] == y)
  }

  // ==== Part R ===============================================================================

  // R1 · `m[k := v]` changes the CONTEXT: the new map has k as a key with value v, and every
  // other key keeps its membership and value. When k was already a key, its old value is gone:
  // so "every old entry is unchanged" needs k to be a NEW key.
  lemma R1_update(m: map<int, int>, k: int, v: int)
    requires k !in m   // ◀ R1
    ensures forall j :: j in m ==> j in m[k := v] && m[k := v][j] == m[j]
  {
    // ? assert m[k := v][k] == v;
    // ? assert m[k := v].Keys == m.Keys + {k};
    // ? assert m[k := v].Keys == m.Keys;
  }

  // R2 · a search loop with the invariant "every number below the cursor is taken" changes the
  // GOAL LIST. The loop stops at the first free number or at the end. After it, the verifier knows
  // only the invariants and the negated guard: the bound says where i is, the "taken below i"
  // invariant says that reaching the end means everything is taken.
  method R2_scan(used: set<int>) returns (i: int)
    ensures 0 <= i <= K
    ensures i == K ==> forall j :: 0 <= j < K ==> j in used
    ensures i < K ==> i !in used
  {
    i := 0;
    while i < K && i in used
      invariant 0 <= i <= K                               // ◀ R2
      invariant forall j :: 0 <= j < i ==> j in used      // ◀ R2
    {
      i := i + 1;
    }
    // ? assert i == K || i !in used;
  }

  // R3 · Inverse(f, b) with a new pair changes nothing by itself, but its GOAL needs two facts:
  // adding the pair (k, v) to both maps keeps them inverse only when k is a new key of f AND v
  // is a new key of b. An old k would leave b pointing at k's old value; an old v would leave
  // f pointing at v from another key. With both new, Dafny proves it with no further step.
  lemma R3_link(f: map<int, int>, b: map<int, int>, k: int, v: int)
    requires Inverse(f, b)
    requires k !in f   // ◀ R3
    requires v !in b   // ◀ R3
    ensures Inverse(f[k := v], b[v := k])
  {
    // ? assert forall x :: x in f ==> f[x] != v;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2, an early return and an option result: `owner` maps each claimed number to
  // its claimant. Claim the first unclaimed number in [0, K) for `who`: return the map with
  // i ↦ who added and Just(i), or the map unchanged and Nothing when all K are claimed. The
  // early `return` sends the full case out before the claim; each return is checked against
  // every `ensures`. The search (R2) is what makes i a NEW key, so the update keeps every old
  // claim (R1).
  method W1_claim(owner: map<int, int>, who: int) returns (owner': map<int, int>, r: Opt)
    ensures forall j :: j in owner ==> j in owner' && owner'[j] == owner[j]
    ensures r.Just? ==> 0 <= r.x < K && r.x !in owner && owner' == owner[r.x := who]
    ensures r.Nothing? ==> (forall j :: 0 <= j < K ==> j in owner) && owner' == owner
  {
    var i := 0;
    while i < K && i in owner
      invariant 0 <= i <= K
      invariant forall j :: 0 <= j < i ==> j in owner     // ◀ W1
    {
      i := i + 1;
    }
    if i == K { return owner, Nothing; }                   // ◀ W1
    // ? assert i !in owner;
    return owner[i := who], Just(i);
  }
}

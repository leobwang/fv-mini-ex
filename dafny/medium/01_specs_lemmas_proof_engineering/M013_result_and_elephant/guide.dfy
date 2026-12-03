/* Guide for M013 (Result and :-).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M013_result_and_elephant/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M013` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no division, no Result).
Assumed: Dafny basics (datatypes with discriminators `Ok?` and destructors `.v`, methods,
`requires`/`ensures`).
*/
module M013Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Outcome<T>: either a value v, or an error code. The member block after the constructors makes
  // it failure-compatible (R1, R2), so methods returning an Outcome can be called with `:-` (R4).
  datatype Outcome<T> = Ok(v: T) | Err(code: int)
  {
    predicate IsFailure() { Err? }
    function PropagateFailure<U>(): Outcome<U> requires IsFailure() { Err(code) }
    function Extract(): T requires !IsFailure() { v }
    // ? function Code(): int { code }
  }

  // ==== Part R ===============================================================================

  // R1 · the member block `predicate IsFailure()`, `function PropagateFailure<U>()`,
  // `function Extract()` makes a datatype failure-compatible: `:-` may be used on it. Extract's
  // `requires !IsFailure()` changes the GOAL LIST of every direct call: the caller must prove the
  // value is not a failure. (Without that requires, the body `v` would be a destructor applied
  // to a value that may be an Err.)
  method R1_extract(o: Outcome<int>) returns (x: int)
    requires !o.IsFailure()      // ◀ R1
  {
    // ? assert o.Ok?;
    x := o.Extract();
    // ? assert x == o.v;
  }

  // R2 · `PropagateFailure<U>()` turns a failure of Outcome<T> into a failure of Outcome<U> with
  // the same error code: U may differ from T. Its `requires IsFailure()` changes the GOAL LIST of
  // every direct call, as for Extract. The probe member Code() above shows why it is needed:
  // `code` alone is a destructor that only an Err value has.
  method R2_propagate(o: Outcome<string>) returns (e: Outcome<bool>)
    requires o.IsFailure()       // ◀ R2
  {
    e := o.PropagateFailure();
    // ? assert e.Err?;
    // ? assert e.code == o.code;
  }

  // R3 · `return e;` in a method with a named result r changes the GOAL LIST: it sets r := e and
  // leaves the method, so the `ensures` must hold right there, and the code after it runs only when
  // the method did not return. Inside `if c { return e; }`, the lines after the `if` know !c.
  method R3_abs(n: int) returns (m: int)
    ensures m >= 0
    ensures m == n || m == -n
  {
    if n < 0 { return -n; }      // ◀ R3
    // ? assert n >= 0;
    return n;
  }

  // R4 · `var x :- M(args);` (the "elephant" operator) changes the GOAL LIST and the CONTEXT. It
  // runs M, giving tmp. If tmp.IsFailure(), the method returns at once with
  // r := tmp.PropagateFailure(): one more return path, where the `ensures` must hold. Otherwise
  // the lines after it know !tmp.IsFailure() and x == tmp.Extract(). All the caller knows about tmp
  // is M's `ensures`: the two steps below are Dec's.
  method Dec(n: int) returns (r: Outcome<int>)
    ensures r.Err? <==> n <= 0            // ◀ R4
    ensures r.Ok? ==> r.v == n - 1        // ◀ R4
  {
    r := if n <= 0 then Err(1) else Ok(n - 1);
  }

  method R4_elephant(n: int) returns (r: Outcome<int>)
    ensures r.Err? <==> n <= 0
    ensures r.Ok? ==> r.v == 2 * (n - 1)
  {
    var m :- Dec(n);
    // ? assert n > 0;
    // ? assert m == n - 1;
    return Ok(2 * m);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: a method that checks its input before using it. The guard returns an Err early
  // (R3), so the indexing after it is safe and the iff in the first ensures holds on both paths.
  method W1_lookup(s: seq<int>, i: int) returns (r: Outcome<int>)
    ensures r.Err? <==> !(0 <= i < |s|)
    ensures r.Ok? ==> 0 <= i < |s| && r.v == s[i]
  {
    if !(0 <= i < |s|) { return Err(4); }   // ◀ W1
    // ? assert 0 <= i < |s|;
    return Ok(s[i]);
  }

  // W2 · R2 + R4: two `:-` calls in a row, the second on the value the first produced, in a method
  // whose result is an Outcome<bool>: a failed lookup (an Outcome<int>) is carried across the type
  // change by PropagateFailure (R2). Each `:-` adds a return path (R4), so the first ensures must
  // hold if EITHER lookup fails; the requires says the second one cannot.
  method W2_returns_home(s: seq<int>, i: int) returns (r: Outcome<bool>)
    requires forall k :: 0 <= k < |s| ==> 0 <= s[k] < |s|   // ◀ W2
    ensures r.Err? <==> !(0 <= i < |s|)
    ensures r.Ok? ==> 0 <= i < |s| && 0 <= s[i] < |s| && (r.v <==> s[s[i]] == i)
  {
    var j :- W1_lookup(s, i);
    // ? assert 0 <= j < |s|;
    var x :- W1_lookup(s, j);
    return Ok(x == i);
  }
}

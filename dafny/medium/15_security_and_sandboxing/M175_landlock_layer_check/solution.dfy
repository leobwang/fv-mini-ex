// M175 | Landlock layer check | 5-8 min | ghost spec functions, set accumulation invariant, set comprehension, seq prefix test, set operators, sandbox
// GOAL
//   Landlock (Linux sandboxing), ABI v1, 4 of its 13 filesystem rights, path-beneath rules only,
//   one ruleset (a layer). A path is a resolved absolute path as its components (["usr", "bin"]
//   is /usr/bin, [] is /); p <= q on sequences says p is a prefix of q. Rule(parent, access)
//   grants the rights in access on parent and on everything beneath it, and Granted(rules, path)
//   is the set of rights some rule grants on path. A layer handles some rights (l.handled): a
//   right it does not handle is always allowed, a handled one only when granted. On sets, A * B
//   is the intersection, A - B the difference and A <= B "A is a subset of B". LayerAllows(l,
//   path, req) says the layer lets a request for the rights req through. Write CheckLayer: in ONE
//   pass over l.rules, return ok exactly when the layer allows req, and in denied the rights the
//   kernel refuses (EACCES): requested, handled and not granted. Granted and LayerAllows are
//   ghost: specs, invariants and asserts may use them, code may not, so the code tests each
//   rule's prefix itself.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CheckLayer
  1. A set of the rights granted so far, starting empty, and one loop over the rules:
     for i := 0 to |l.rules|.                                                                   R1
  2. One invariant, its role: "the set holds exactly what the rules scanned so far grant on
     path". Granted is a comprehension over rule indices, not a fold, so it may be stated on
     the scanned part, and one pass keeps it with no assert.                                   R1
  3. In the body, rule i counts only when its directory is a prefix of the path: test that in
     code (which side of <= is the prefix matters), and add the rule's rights.                 R2
  4. After the loop, narrow the request to the rights the layer handles first (an unhandled
     right is always allowed), then decide ok with the same comparison LayerAllows makes, and
     compute denied with the set difference.                                                   R3, R4
  Checkpoints. Steps 1 and 3 without the invariant: two errors, "a postcondition could not be
  proved on this return path", one on each postcondition. Adding the rights of every rule (no
  prefix test), or testing the prefix the other way round: "this invariant could not be proved
  to be maintained by the loop", on the invariant. Comparing the whole request, without
  narrowing it: "a postcondition could not be proved on this return path" on the ok
  postcondition only. Deciding ok as denied == {}: the same error on the same postcondition
  (R4). Calling Granted in the code: rejected before verification, "a call to a ghost function
  is allowed only in specification contexts".
*/

// BEGIN SPEC
datatype Right = Execute | WriteFile | ReadFile | ReadDir

// a LANDLOCK_RULE_PATH_BENEATH rule: the rights `access` on `parent` and everything beneath it
datatype Rule = Rule(parent: seq<string>, access: set<Right>)

ghost function Granted(rules: seq<Rule>, path: seq<string>): set<Right>
{
  set x, i | 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access :: x
}

// one ruleset (landlock_create_ruleset): the rights it handles, and its rules
datatype Layer = Layer(handled: set<Right>, rules: seq<Rule>)

ghost predicate LayerAllows(l: Layer, path: seq<string>, req: set<Right>)
{
  req * l.handled <= Granted(l.rules, path)
}

method CheckLayer(l: Layer, path: seq<string>, req: set<Right>) returns (ok: bool, denied: set<Right>)
  ensures ok <==> LayerAllows(l, path, req)
  ensures denied == req * l.handled - Granted(l.rules, path)
// END SPEC
{
  var g: set<Right> := {};
  for i := 0 to |l.rules|
    // WHY: Granted is a comprehension over indices, so the scanned part l.rules[..i] works here
    // (a front fold, as in M172, would need the done + remaining form instead).
    invariant g == Granted(l.rules[..i], path)
  {
    if l.rules[i].parent <= path {
      g := g + l.rules[i].access;
    }
  }
  ok := req * l.handled <= g;
  denied := req * l.handled - g;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Granted is ghost, so the code builds the granted set itself, one rule at a time, as W1
    builds Visible. The request matters only where the layer handles it (R3).
H2. One invariant: your set equals Granted of the rules already scanned (R1's shape, on a slice
    of l.rules). In the body, the prefix test in code, the rule's directory on the left (R2).
    After the loop, narrow req with l.handled, then <= for ok and - for denied (R3, R4); do not
    decide ok by testing denied == {}.
H3. invariant g == Granted(l.rules[..i], path)
    body: if l.rules[i].parent <= path { g := g + l.rules[i].access; }
*/

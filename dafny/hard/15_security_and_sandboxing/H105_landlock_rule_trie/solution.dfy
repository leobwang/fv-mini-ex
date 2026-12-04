// H105 | Compile a Landlock ruleset to a trie | 40-75 min | recursive datatype in a map, map update, decreases, induction over every query, fold lemma for every start, tree-walk loop, ghost parameter, set comprehension, sandbox
// GOAL
//   Landlock (Linux sandboxing), ABI v1, 4 of its 13 filesystem rights, path-beneath rules only,
//   one ruleset (a layer). A path is a resolved absolute path as its components (["usr", "bin"]
//   is /usr/bin, [] is /); p <= q on sequences says p is a prefix of q, A <= B on sets says A is
//   a subset of B, and A * B is the intersection. Rule(parent, access) grants the rights in
//   access on parent and on everything beneath it, and Granted(rules, path) is the set of rights
//   some rule grants on path. A layer handles some rights: a right it does not handle is always
//   allowed (LayerAllows). The kernel does not scan the rules on every access: it attaches each
//   rule's rights to the rule's directory, and an access collects the rights attached to the
//   path's directories (the kernel walks up from the file to /; the model walks down from /,
//   which gives the same union). Model that with a trie: a Node holds the rights acc attached
//   there and one child per next component (kids). Lookup(t, path) unions acc over the nodes the
//   walk visits; the walk stops at a missing child. Build(rules) adds the rules in order with
//   Insert, from the empty trie (AddRules). Write Insert; prove InsertLookup (what one Insert
//   does to every query q) and BuildCorrect (the trie gives every path exactly what the flat
//   ruleset grants); write FastCheck, which walks the trie in a loop. Lookup, Granted and
//   LayerAllows are ghost (specs only), and FastCheck's rules is a ghost parameter: the code
//   sees only the trie. InsertLookup and the lemma milestone carry {:induction false}, which
//   turns off Dafny's automatic induction (it would prove InsertLookup's empty body), so their
//   proofs call themselves explicitly. Each frozen region ends after the body's opening {.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, or uncomment its
//   probes, and see what the verifier knows).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · Insert
  1. Recurse on p (the frozen decreases |p| is the measure). Empty p: t is the node for the
     rule's directory. Add a to its acc, and keep its kids.
  2. Nonempty p: the child to recurse into is t's child for p[0] when p[0] is a key of t.kids,
     and a fresh empty node otherwise: a rule may name a directory no earlier rule reached.    R1, R2
  3. The result keeps t's acc, and t's kids with only the entry for p[0] replaced by the
     inserted child (a map update, not a new map).                                            R1
  Steps 1-3 are the guide's Tag, plus the rights attached at the last node.
  Checkpoints. Insert is judged by InsertLookup, so check it with your proof of that lemma (or
  the one in H3). The stub, adding a at every node on the way down, replacing acc instead of
  adding to it, building a kids map that holds only p[0], or returning t unchanged when p[0]
  is not a key: each gives one error, "a postcondition could not be proved on this return
  path", on InsertLookup's ensures.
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

// a trie node: the rights attached to this directory, and one child per next component
datatype Trie = Node(acc: set<Right>, kids: map<string, Trie>)

// the rights the trie gives path: acc unioned over the nodes visited walking down along path
ghost function Lookup(t: Trie, path: seq<string>): set<Right>
  decreases |path|
{
  if |path| == 0 then t.acc
  else if path[0] in t.kids then t.acc + Lookup(t.kids[path[0]], path[1..])
  else t.acc
}

// landlock_add_rule, once per rule and in order
function AddRules(t: Trie, rules: seq<Rule>): Trie
  decreases |rules|
{
  if |rules| == 0 then t else AddRules(Insert(t, rules[0].parent, rules[0].access), rules[1..])
}

function Build(rules: seq<Rule>): Trie
{
  AddRules(Node({}, map[]), rules)
}

// attach the rights a to the node for directory p, creating the missing nodes on the way
function Insert(t: Trie, p: seq<string>, a: set<Right>): Trie
  decreases |p|
{
// END SPEC
  if |p| == 0 then Node(t.acc + a, t.kids)
  else
    // WHY: a rule may name a directory no earlier rule reached, so the child may be fresh;
    // that is why the frozen measure is |p| and not t.
    var child := if p[0] in t.kids then t.kids[p[0]] else Node({}, map[]);
    Node(t.acc, t.kids[p[0] := Insert(child, p[1..], a)])
}

/* SKELETON · InsertLookup
  1. Only one case needs a step: p and q both nonempty and starting with the same component.
     There, call InsertLookup itself at the child Insert recursed into (the same expression
     as in your Insert: the old child or the fresh empty node), with p[1..] and q[1..]. The
     frozen decreases |p| covers the call even when that child is fresh.                      R2, W1
  2. Every other case needs no step: when q is empty or takes another first component, the
     map update leaves its walk alone; and the prefix test splits at the first component by
     itself, so p <= q moves along with the call.                                             R1, R3
  Checkpoints. The empty body (the stub), or the call with q instead of q[1..], or at t
  instead of the child: one error, "a postcondition could not be proved on this return path",
  on InsertLookup's ensures. Reading the child as t.kids[p[0]] with no test for p[0] in
  t.kids: "element might not be in domain" at that read.
*/

// BEGIN SPEC
lemma {:induction false} InsertLookup(t: Trie, p: seq<string>, a: set<Right>, q: seq<string>)
  ensures Lookup(Insert(t, p, a), q) == Lookup(t, q) + (if p <= q then a else {})
  decreases |p|
{
// END SPEC
  if |p| > 0 && |q| > 0 && p[0] == q[0] {
    var child := if p[0] in t.kids then t.kids[p[0]] else Node({}, map[]);
    InsertLookup(child, p[1..], a, q[1..]);
  }
}

/* SKELETON · BuildCorrect
  Build is a front fold: AddRules calls itself on a trie that is no longer the empty one, so a
  statement about the empty start alone has no usable induction hypothesis. Milestone first:
  AddRulesLookup.
  1. AddRulesLookup: AddRules from ANY start trie. Induction on rules: write its decreases
     (the trie argument changes, so the default measure fails), call the lemma on rules[1..]
     at the trie after the first Insert, and call InsertLookup for that Insert.               R2, R4
     Granted(rules, q) splits into rules[0]'s part and Granted(rules[1..], q) with no step.
  2. BuildCorrect: one call of AddRulesLookup at the empty trie; Lookup of the empty trie is
     known to be {} with no step.                                                             R4
  Checkpoints. Empty BuildCorrect: one error, "a postcondition could not be proved on this
  return path", on its ensures. AddRulesLookup's recursive call without a decreases: "cannot
  prove termination; try supplying a decreases clause" at the call. AddRulesLookup without its
  recursive call, with that call at t instead of the trie after the first Insert, or without
  the InsertLookup call: the postcondition error on AddRulesLookup's ensures.
*/

// BEGIN SPEC
lemma BuildCorrect(rules: seq<Rule>, path: seq<string>)
  ensures Lookup(Build(rules), path) == Granted(rules, path)
{
// END SPEC
  AddRulesLookup(Node({}, map[]), rules, path);
}

// MILESTONE (optional: change or delete)
lemma {:induction false} AddRulesLookup(t: Trie, rules: seq<Rule>, q: seq<string>)
  ensures Lookup(AddRules(t, rules), q) == Lookup(t, q) + Granted(rules, q)
  decreases |rules|
{
  if |rules| > 0 {
    var r := rules[0];
    // WHY: the hypothesis is needed at the trie after the first Insert, not at t: this is why
    // the lemma is stated for every start trie and not only for the empty one.
    AddRulesLookup(Insert(t, r.parent, r.access), rules[1..], q);
    InsertLookup(t, r.parent, r.access, q);
  }
}

/* SKELETON · FastCheck
  Milestone first: Collect, the walk alone.
  1. Collect walks down from t: a node variable, an index i and a set of the rights collected
     so far (start empty). Loop while i < |path| and path[i] is a key of the node's kids: the
     walk stops early at a missing child, as Lookup does.                                     R5
  2. Two invariants. A bound on i (the slices in the next one need it). And "finishing from
     here gives the answer": what is collected, together with what Lookup still gives from
     the current node on the rest of the path, is Lookup(t, path). That is R5's invariant
     with a collected set added (the done + remaining form of M172).                          R5
  3. Body order: collect the current node's acc first, then go down to the child, then i + 1.
  4. After the loop the node where the walk stopped still counts: collect its acc too.
  5. FastCheck: call Collect; connect the trie to the rules with a call of BuildCorrect at path
     (t == Build(rules)); then decide ok as in M175: narrow req to the handled rights and
     compare with <=.
  Checkpoints. In Collect: the loop with no invariants, or without the "finishing from here"
  invariant: one error, "a postcondition could not be proved on this return path", on Collect's
  ensures. Without the bound on i: also "lower bound out of range" on the other invariant.
  Collecting the node's acc after going down: "this invariant could not be proved to be
  maintained by the loop" on that invariant. Leaving out step 4: the postcondition error. A
  scanned-part invariant, collected == Lookup of t on path[..i]: "this loop invariant could
  not be proved on entry" and "... maintained by the loop" on it, and the postcondition error.
  In FastCheck: leaving out the BuildCorrect call, or the narrowing: the postcondition error on
  FastCheck's ensures.
*/

// BEGIN SPEC
method FastCheck(t: Trie, handled: set<Right>, ghost rules: seq<Rule>, path: seq<string>, req: set<Right>) returns (ok: bool)
  requires t == Build(rules)
  ensures ok <==> LayerAllows(Layer(handled, rules), path, req)
{
// END SPEC
  var acc := Collect(t, path);
  BuildCorrect(rules, path);
  ok := req * handled <= acc;
}

// MILESTONE (optional: change or delete)
method Collect(t: Trie, path: seq<string>) returns (acc: set<Right>)
  ensures acc == Lookup(t, path)
{
  var node := t;
  acc := {};
  var i := 0;
  while i < |path| && path[i] in node.kids
    invariant 0 <= i <= |path|
    // WHY: done + remaining; the scanned-part form acc == Lookup(t, path[..i]) is false at i = 0
    invariant acc + Lookup(node, path[i..]) == Lookup(t, path)
  {
    acc := acc + node.acc;
    node := node.kids[path[i]];
    i := i + 1;
  }
  acc := acc + node.acc;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Insert is the guide's Tag (R2) with the rights added at the end of p, and InsertLookup is
    W1 with those rights on the right side when p <= q. The flat ruleset and the trie meet only
    through a lemma about every start trie (R4): the AddRulesLookup milestone, then the empty
    start.
H2. InsertLookup: recurse at the child Insert used, with p[1..] and q[1..], only when both are
    nonempty and p[0] == q[0] (R1, R3). AddRulesLookup: decreases |rules|; the hypothesis at
    the trie after inserting rules[0], then InsertLookup at t. Collect: R5's walk with a
    collected set; the stopping node's acc after the loop. FastCheck: Collect,
    BuildCorrect(rules, path), then M175's comparison.
H3. Insert, nonempty p (InsertLookup reuses child, under if |p| > 0 && |q| > 0 && p[0] == q[0]):
      var child := if p[0] in t.kids then t.kids[p[0]] else Node({}, map[]);
      Node(t.acc, t.kids[p[0] := Insert(child, p[1..], a)])
    InsertLookup(child, p[1..], a, q[1..]);
    AddRulesLookup(Insert(t, rules[0].parent, rules[0].access), rules[1..], q);
    InsertLookup(t, rules[0].parent, rules[0].access, q);
    invariant acc + Lookup(node, path[i..]) == Lookup(t, path)
*/

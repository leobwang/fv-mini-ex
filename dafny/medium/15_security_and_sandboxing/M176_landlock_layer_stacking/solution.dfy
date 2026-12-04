// M176 | Stacked Landlock layers only restrict | 15-20 min | characterization lemma, recursive lemma call, multiset membership, trigger term, forall statement, :|, seq prefix, lemma as specification, sandbox [R52]
// GOAL
//   Landlock (Linux sandboxing), ABI v1, 4 of its 13 filesystem rights, path-beneath rules only.
//   A path is a resolved absolute path as its components ([] is /): the kernel has already
//   resolved "", "." and ".." away. No lemma here depends on that, so the type is plain
//   seq<string>. p <= q on sequences says p is a prefix of q. Rule and Granted are E121's:
//   Granted(rules, path) is the set of rights some rule grants on path. A Layer is one ruleset:
//   handled is the set of rights it restricts, rules its allow-list. LayerAllows(l, path, req)
//   says every requested right that l handles is granted on path (req * l.handled is set
//   intersection), so a right l does not handle is always allowed. Each landlock_restrict_self
//   call stacks one more layer on the process, and Allows(ls, path, req) holds when every layer
//   of the stack ls allows, checking ls[0] first, then the rest. Prove AddLayerRestricts:
//   stacking a layer never grants access the stack lacked. Prove LayerOrderIrrelevant: the
//   order the layers were stacked in does not matter (multiset(a) == multiset(b) says a and b
//   hold the same layers, each as often, in any order). Prove AddRuleKeepsAccess: AddRule(l, r)
//   is the ruleset l with one more rule r (one more landlock_add_rule before l is enforced), and
//   giving the newest layer that rule never takes access away. The first two lemmas carry
//   {:induction false}: Dafny does no induction on them by itself. A lemma you add may leave
//   the attribute out.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three lemmas below have SKELETONs: the order in which those entries are used.

/* SKELETON · AddLayerRestricts
  1. First write a helper lemma of your own (outside the spec regions) that says what Allows
     means with the order taken out: the stack allows exactly when each layer that is IN the
     stack allows. Say "in the stack" with sequence membership (`in`), not with indices: the
     other two lemmas reach their layers through membership (R3, R4). Prove the helper by
     induction on the stack: when it is not empty, one recursive call on the stack without its
     first layer.                                                                             R1
  2. In this lemma, call the helper once at each stack the statement mentions, the longer and
     the shorter. Every layer of the shorter stack is in the longer one, and the verifier
     knows that by itself.                                                                    R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on the
  ensures, with a related location ("this proposition could not be proved") at the || of
  Allows. The helper called at only one of the two stacks: the same error. The helper marked
  {:induction false} with no recursive call: that postcondition error on the helper's ensures.
  The helper stated with indices (forall i :: 0 <= i < |ls| ==> …): it verifies, but then this
  lemma fails as with an empty body, and so do the other two.
*/

// BEGIN SPEC
datatype Right = Execute | WriteFile | ReadFile | ReadDir

// a LANDLOCK_RULE_PATH_BENEATH rule: the rights `access` on `parent` and everything beneath it
datatype Rule = Rule(parent: seq<string>, access: set<Right>)

function Granted(rules: seq<Rule>, path: seq<string>): set<Right>
{
  set x, i | 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access :: x
}

// one ruleset (landlock_create_ruleset + landlock_add_rule): it restricts only the rights it handles
datatype Layer = Layer(handled: set<Right>, rules: seq<Rule>)

predicate LayerAllows(l: Layer, path: seq<string>, req: set<Right>)
{
  req * l.handled <= Granted(l.rules, path)
}

// the stack after one landlock_restrict_self per layer: every layer must allow
predicate Allows(ls: seq<Layer>, path: seq<string>, req: set<Right>)
  decreases |ls|
{
  |ls| == 0 || (LayerAllows(ls[0], path, req) && Allows(ls[1..], path, req))
}

lemma {:induction false} AddLayerRestricts(ls: seq<Layer>, l: Layer, path: seq<string>, req: set<Right>)
  requires Allows(ls + [l], path, req)
  ensures Allows(ls, path, req)
// END SPEC
{
  AllowsEach(ls + [l], path, req);
  AllowsEach(ls, path, req);
}

// Allows with the order taken out: the stack allows exactly when each layer in it allows.
lemma {:induction false} AllowsEach(ls: seq<Layer>, path: seq<string>, req: set<Right>)
  ensures Allows(ls, path, req) <==> forall l :: l in ls ==> LayerAllows(l, path, req)
{
  if |ls| > 0 {
    AllowsEach(ls[1..], path, req);
  }
}

/* SKELETON · LayerOrderIrrelevant
  1. Call your step-1 helper at a and at b: each side becomes a statement about the layers in
     that stack.                                                                              R2
  2. That leaves "a and b have the same members". The multiset equation gives that only
     through multiset membership: one assert, R3's step written for a.                        R3
  W1 is this lemma with <= between the multisets and only one direction of the ==.
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on the
  ensures (at its ==). Step 1 without step 2, or step 2 without step 1: the same error.
  Asserting forall l :: l in a <==> l in b directly: "assertion might not hold" on that assert.
*/

// BEGIN SPEC
lemma {:induction false} LayerOrderIrrelevant(a: seq<Layer>, b: seq<Layer>, path: seq<string>, req: set<Right>)
  requires multiset(a) == multiset(b)
  ensures Allows(a, path, req) == Allows(b, path, req)
// END SPEC
{
  AllowsEach(a, path, req);
  AllowsEach(b, path, req);
  // WHY: multiset(a) == multiset(b) speaks about multiset membership only; this assert makes
  // the verifier read every `l in a` as `l in multiset(a)`, and back.
  assert forall l :: l in a <==> l in multiset(a);
}

/* SKELETON · AddRuleKeepsAccess
  1. Write a second helper (outside the spec regions): E121's lemma, that one more rule at the
     end of a rule list never takes a right out of Granted, with E121's proof.              E121
  2. Call your AddLayerRestricts step-1 helper at both stacks the statement mentions.         R2
  3. Call the helper of step 1 at the rules of the top layer l.                             E121
  4. The verifier now knows that every layer in the first stack allows, but it uses that fact
     only for layers it sees named as members of that stack, and nothing names l so. One
     assert that mentions l as a member of the first stack.                                   R4
  W2 is this lemma with a set union t + u in place of the layer with one more rule, which
  needs no step 3.
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on the
  ensures, with the related location at the || of Allows. Leaving out any one of steps 2, 3
  or 4: the same error. The step-1 helper without E121's index assert: "possible violation of
  postcondition of forall statement" on its forall's ensures.
*/

// BEGIN SPEC
// landlock_add_rule once more on a ruleset before it is enforced: one more path-beneath rule
function AddRule(l: Layer, r: Rule): Layer
{
  Layer(l.handled, l.rules + [r])
}

lemma AddRuleKeepsAccess(ls: seq<Layer>, l: Layer, r: Rule, path: seq<string>, req: set<Right>)
  requires Allows(ls + [l], path, req)
  ensures Allows(ls + [AddRule(l, r)], path, req)
// END SPEC
{
  AllowsEach(ls + [l], path, req);
  AllowsEach(ls + [AddRule(l, r)], path, req);
  GrantedWidens(l.rules, r, path);
  // WHY: the first stack's "every layer in it allows" is used only at layers named as its
  // members; this names l, so l's old grants carry over to AddRule(l, r).
  assert l in ls + [l];
}

// E121's lemma: inside one ruleset, one more rule never takes a right away.
lemma GrantedWidens(rules: seq<Rule>, r: Rule, path: seq<string>)
  ensures Granted(rules, path) <= Granted(rules + [r], path)
{
  forall x | x in Granted(rules, path) ensures x in Granted(rules + [r], path) {
    var i :| 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access;
    assert (rules + [r])[i] == rules[i];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Allows checks the layers front to back, but all three lemmas are about WHICH layers are in
    the stack, not their order. Prove once, by induction (R1), that Allows means "every layer
    in the stack allows"; then each lemma starts with calls to that helper (R2). The third one
    also needs E121's fact about one ruleset: one more rule only adds to Granted.
H2. The helper ensures Allows(ls, path, req) <==> (a forall over the layers l in ls); its body
    is the R1 recursive call on ls[1..] when |ls| > 0. AddLayerRestricts calls it at ls + [l]
    and at ls. LayerOrderIrrelevant calls it at a and at b, then adds the R3 assert.
    AddRuleKeepsAccess calls it at both stacks, calls E121's lemma at l.rules, and asserts the
    membership of l (R4).
H3. lemma {:induction false} AllowsEach(ls: seq<Layer>, path: seq<string>, req: set<Right>)
      ensures Allows(ls, path, req) <==> forall l :: l in ls ==> LayerAllows(l, path, req)
    { if |ls| > 0 { AllowsEach(ls[1..], path, req); } }
    In LayerOrderIrrelevant:  assert forall l :: l in a <==> l in multiset(a);
    The second helper is GrantedWidens(rules, r, path) ensures Granted(rules, path) <=
    Granted(rules + [r], path), proved as in E121. In AddRuleKeepsAccess:
      AllowsEach(ls + [l], path, req); AllowsEach(ls + [AddRule(l, r)], path, req);
      GrantedWidens(l.rules, r, path); assert l in ls + [l];
*/

/* Guide for E100 (Evaluation depends only on free variables).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    piece of code rather than an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E100_eval_agree_free_vars/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E100` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the two entries combined, on objects that are not the exercise's (binary trees of keys and
functions on keys, no expressions or states).
Assumed: Dafny basics (`datatype`, functions defined by `match`, lemmas with `requires`/`ensures`,
sets with `{}`, `{k}`, `+` (union), `in` and `<=` (subset)).
*/
module E100Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A binary tree of int keys: a Leaf, or a Node with a left subtree, a key and a right subtree.
  //   Keys(t)       = the set of keys stored in t;
  //   Total(t)      = the sum of the keys of t;
  //   MapSum(t, f)  = the sum of f(k) over the keys k of t, for a function f: int -> int.
  // All three recurse on both subtrees, like a function on a binary operator.
  datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

  function Keys(t: Tree): set<int> {
    match t
    case Leaf => {}
    case Node(l, k, r) => Keys(l) + {k} + Keys(r)
  }

  function Total(t: Tree): int {
    match t
    case Leaf => 0
    case Node(l, k, r) => Total(l) + k + Total(r)
  }

  function MapSum(t: Tree, f: int -> int): int {
    match t
    case Leaf => 0
    case Node(l, k, r) => MapSum(l, f) + f(k) + MapSum(r, f)
  }

  // ==== Part R ===============================================================================

  // R1 · structural induction over a datatype with TWO recursive parts. `match t` changes the
  // GOAL LIST: one goal per constructor, and in `case Node(l, k, r) =>` the context knows
  // t == Node(l, k, r), so MapSum(t, f) unfolds one level to MapSum(l, f) + f(k) + MapSum(r, f).
  // Each call of the lemma on a part changes the CONTEXT: its `ensures` at that part becomes
  // known (an induction hypothesis). Two parts need two calls. `{:induction false}` stops Dafny
  // from trying an induction of its own, so the calls are needed. Here the `requires` does not
  // mention t, so at each call it is the same fact again and holds by itself.
  lemma {:induction false} R1_nonneg(t: Tree, f: int -> int)
    requires forall k :: f(k) >= 0
    ensures MapSum(t, f) >= 0
  {
    match t
    case Leaf =>
    case Node(l, _, r) =>
      // ? assert MapSum(l, f) >= 0;
      R1_nonneg(l, f);                              // ◀ R1
      R1_nonneg(r, f);                              // ◀ R1
      // ? R1_nonneg(t, f);
  }

  // R2 · a lemma call `L(x);` changes the GOAL LIST: L's `requires` at x becomes a goal at the
  // call. When the `requires` talks about the argument (every key of t is positive), the goal at
  // a part l is a NEW fact: every key of l is positive. It follows because every key of l is a
  // key of t, but the verifier sees that only after Keys(t) has unfolded to
  // Keys(l) + {k} + Keys(r), and it unfolds Keys(t) only when that term turns up outside a
  // quantifier. Here Keys(t) occurs only inside the `requires`'s forall, and the goals
  // (x > 0 for a key x of l) do not mention it (first two probes). So mention it: the step
  // asserts the unfolded equation. Afterwards every key of l, of r, and k itself is known to be
  // a key of t, so one step serves both calls and the Node's own key (third probe).
  lemma {:induction false} R2_total_nonneg(t: Tree)
    requires forall k :: k in Keys(t) ==> k > 0
    ensures Total(t) >= 0
  {
    match t
    case Leaf =>
    case Node(l, k, r) =>
      // ? assert forall x :: x in Keys(l) ==> x > 0;
      // ? assert k > 0;
      assert Keys(t) == Keys(l) + {k} + Keys(r);    // ◀ R2
      // ? assert forall x :: x in Keys(r) ==> x > 0;
      R2_total_nonneg(l);
      R2_total_nonneg(r);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: if two functions f and g agree on every key of t, then MapSum gives the same
  // value with either. The two parts need two calls (R1), and at each call the hypothesis must
  // hold for the part's keys (R2). This time no step is needed for that (second probe): the
  // goal f(x) == g(x) mentions f(x), which the hypothesis is about, so the verifier uses the
  // hypothesis at x by itself, and that brings the term Keys(t) out of the quantifier, where it
  // unfolds. At the Node's own key, f(k) and g(k) agree for the same reason (first probe).
  // The probe after the lemma is the same lemma without `{:induction false}` and with an empty
  // body: Dafny proves it by an induction of its own, which is why lemmas of this shape that
  // must be proved by hand carry the attribute.
  lemma {:induction false} W1_agree(t: Tree, f: int -> int, g: int -> int)
    requires forall k :: k in Keys(t) ==> f(k) == g(k)
    ensures MapSum(t, f) == MapSum(t, g)
  {
    match t
    case Leaf =>
    case Node(l, k, r) =>
      // ? assert f(k) == g(k);
      // ? assert forall x :: x in Keys(l) ==> f(x) == g(x);
      W1_agree(l, f, g);                            // ◀ W1
      W1_agree(r, f, g);                            // ◀ W1
  }
  // ? lemma W1_auto(t: Tree, f: int -> int, g: int -> int) requires forall k :: k in Keys(t) ==> f(k) == g(k) ensures MapSum(t, f) == MapSum(t, g) { }
}

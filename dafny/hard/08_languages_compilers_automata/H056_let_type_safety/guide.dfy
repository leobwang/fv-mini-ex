/* Guide for H056 (Type safety with let-bindings).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/08_languages_compilers_automata/H056_let_type_safety/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H056` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a value-environment frame
lemma instead of a typing lemma, and a tree that shrinks instead of a term that keeps its type).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, maps), and
structural induction under {:induction false} (M091, M093).
*/
module H056Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The guide's own optional value, spelled like the exercise's: None, or Some(value).
  datatype Option<A> = None | Some(value: A)

  // A binary tree with an int key at every node; Size(t) counts the nodes.
  datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

  function Size(t: Tree): nat {
    match t
    case Leaf => 0
    case Node(l, _, r) => Size(l) + 1 + Size(r)
  }

  // Trim(t) removes the leftmost node: None for a Leaf (nothing to remove). It works inside the
  // left subtree until that subtree is a Leaf, the way a small step works inside a left operand.
  function Trim(t: Tree): Option<Tree> {
    match t
    case Leaf => None
    case Node(l, k, r) =>
      if l.Leaf? then Some(r)
      else (match Trim(l) case Some(l2) => Some(Node(l2, k, r)) case None => None)
  }

  // TrimN(t, n): n trims, or fewer if Trim gives None first.
  function TrimN(t: Tree, n: nat): Tree
    decreases n
  {
    if n == 0 then t
    else match Trim(t)
      case None => t
      case Some(t2) => TrimN(t2, n - 1)
  }

  // Next(x): one Collatz step; Iter(x, n): n of them. x can grow, so only n goes down.
  function Next(x: int): int { if x % 2 == 0 then x / 2 else 3 * x + 1 }

  function Iter(x: int, n: nat): int
    decreases n
  {
    if n == 0 then x else Iter(Next(x), n - 1)
  }

  // Terms with names and a binder: Lit(k) is k, Name(s) the value of s, Sub(l, r) is l - r, and
  // Pin(s, k, body) is body with s set to k (an inner Pin of the same name wins). The
  // environment env is a map from names to values; a name it does not hold is worth 0. The map
  // comes first in Val, Bound and the lemmas, as the context does in the exercise.
  datatype T = Lit(k: int) | Name(s: string) | Sub(l: T, r: T) | Pin(s: string, k: int, body: T)

  function Val(env: map<string, int>, t: T): int
    decreases t
  {
    match t
    case Lit(k) => k
    case Name(s) => if s in env then env[s] else 0
    case Sub(l, r) => Val(env, l) - Val(env, r)
    case Pin(s, k, body) => Val(env[s := k], body)
  }

  // Free(t): the names t reads from its environment (a Pin's own name is not free in its body).
  function Free(t: T): set<string> {
    match t
    case Lit(_) => {}
    case Name(s) => {s}
    case Sub(l, r) => Free(l) + Free(r)
    case Pin(s, _, body) => Free(body) - {s}
  }

  // Names(t): how many Name leaves t has. Bound(env, t): how many of them the environment holds
  // at the point where they are read (each Pin adds its name).
  function Names(t: T): nat {
    match t
    case Lit(_) => 0
    case Name(_) => 1
    case Sub(l, r) => Names(l) + Names(r)
    case Pin(_, _, body) => Names(body)
  }

  function Bound(env: map<string, int>, t: T): nat
    decreases t
  {
    match t
    case Lit(_) => 0
    case Name(s) => if s in env then 1 else 0
    case Sub(l, r) => Bound(env, l) + Bound(env, r)
    case Pin(s, k, body) => Bound(env[s := k], body)
  }

  // ==== Part R ===============================================================================

  // R1 · a guarded induction call changes the CONTEXT: inside `if l.Node? { … }` the call
  // R1_can(l) adds the lemma's ensures at l. The function works in the left subtree only while
  // that subtree is not finished, so the hypothesis is needed only on that branch; the other
  // branch is settled by unfolding Trim one level, which the verifier does by itself.
  lemma {:induction false} R1_can(t: Tree)
    requires t.Node?
    ensures Trim(t).Some?
  {
    match t
    case Node(l, k, r) =>
      if l.Node? {
        // ? assert Trim(l).Some?;
        R1_can(l);                  // ◀ R1
      }
  }

  // R2 · naming the result of a step with `.value` changes the CONTEXT. From
  // Trim(t) == Some(t2) and l.Node?, unfolding Trim gives Trim(l).Some? (else Trim(t) would be
  // None), so Trim(l).value is allowed, and t2 is Node(Trim(l).value, k, r). The call
  // R2_size(l, Trim(l).value) meets its requires Trim(l) == Some(Trim(l).value) by itself and
  // adds the hypothesis about the trimmed subtree.
  lemma {:induction false} R2_size(t: Tree, t2: Tree)
    requires Trim(t) == Some(t2)
    ensures Size(t2) + 1 == Size(t)
  {
    match t
    case Node(l, k, r) =>
      if l.Node? {
        // ? assert Trim(l) != None;
        // ? assert t2 == Node(Trim(l).value, k, r);
        R2_size(l, Trim(l).value);  // ◀ R2
      }
  }

  // R3 · an equality of two updated maps changes the CONTEXT. env[s := a][s := b] and
  // env[s := b] agree at every key, but a function applied to them, Val(…, t), is a different
  // term for each map until the verifier knows the maps are equal. `assert m1 == m2;` proves it
  // key by key (extensionality); afterwards Val(m1, t) and Val(m2, t) are the same term.
  // Two shapes: a second update of the same key wins (shadowing), and updates of two different
  // keys commute (swapping, needs s != x).
  lemma R3_shadow(env: map<string, int>, s: string, a: int, b: int, t: T)
    ensures Val(env[s := a][s := b], t) == Val(env[s := b], t)
  {
    assert env[s := a][s := b] == env[s := b];               // ◀ R3
  }

  lemma R3_swap(env: map<string, int>, s: string, x: string, a: int, b: int, t: T)
    requires s != x
    ensures Val(env[x := a][s := b], t) == Val(env[s := b][x := a], t)
  {
    // ? assert env[x := a][s := b][x] == env[s := b][x := a][x];
    assert env[x := a][s := b] == env[s := b][x := a];       // ◀ R3
  }

  // R4 · a lemma for EVERY map, called at an updated map, changes the GOAL LIST. Below a Pin the
  // environment is env[s := k], so the hypothesis for the body must be about that map: the
  // lemma takes env as a parameter, and the Pin case calls it at env[s := k]. Two goals come
  // with it. Termination: the default measure starts with env, which is not smaller at that
  // call, so the lemma says `decreases t`. And the call must be at the map the function uses.
  lemma {:induction false} R4_le(env: map<string, int>, t: T)
    ensures Bound(env, t) <= Names(t)
    decreases t                                               // ◀ R4
  {
    match t
    case Lit(_) =>
    case Name(_) =>
    case Sub(l, r) =>
      R4_le(env, l); R4_le(env, r);
    case Pin(s, k, body) =>
      // ? assert Bound(env, t) == Bound(env[s := k], body);
      R4_le(env[s := k], body);                              // ◀ R4
  }

  // What a call at the old map, R4_le(env, body), would add is not the fact the Pin case needs.
  lemma R4_wrong(env: map<string, int>, s: string, k: int, body: T)
    requires Bound(env, body) <= Names(body)
  {
    // ? assert Bound(env[s := k], body) <= Names(body);
  }

  // R5 · induction on a step count changes the GOAL LIST: the recursive call is on n - 1 and on
  // the value after one step, Next(x), which is not smaller than x (it may be 3x + 1). The
  // default measure (x, n) fails there, so the lemma says `decreases n`. The call adds the
  // hypothesis for the rest of the run.
  lemma {:induction false} R5_pos(x: int, n: nat)
    requires x > 0
    ensures Iter(x, n) > 0
    decreases n                                               // ◀ R5
  {
    if n > 0 {
      // ? assert Iter(x, n) == Iter(Next(x), n - 1);
      R5_pos(Next(x), n - 1);                                 // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: setting a name x that t does not read leaves t's value unchanged, for every
  // environment. Structural induction (R1's match), each call at the map the function uses.
  //   Pin(s, k, body) with s == x: the Pin overwrites x, so the shadow step (R3) is all.
  //   Pin(s, k, body) with s != x: the call on body at env[s := k] (R4), then the swap step (R3)
  //   to put the hypothesis's map, env[s := k][x := a], into the goal's order.
  lemma {:induction false} W1_frame(env: map<string, int>, x: string, a: int, t: T)
    requires x !in Free(t)
    ensures Val(env[x := a], t) == Val(env, t)
    decreases t
  {
    match t
    case Lit(_) =>
    case Name(_) =>
    case Sub(l, r) =>
      W1_frame(env, x, a, l); W1_frame(env, x, a, r);
    case Pin(s, k, body) =>
      if s == x {
        assert env[x := a][s := k] == env[s := k];           // ◀ W1
      } else {
        W1_frame(env[s := k], x, a, body);                    // ◀ W1
        assert env[x := a][s := k] == env[s := k][x := a];   // ◀ W1
      }
  }

  // W2 · R2 + R5: n trims never make the tree bigger. Induction on n (R5): when a trim happens,
  // R2's lemma at that step, then the lemma on the trimmed tree and n - 1.
  lemma {:induction false} W2_shrink(t: Tree, n: nat)
    ensures Size(TrimN(t, n)) <= Size(t)
    decreases n
  {
    if n > 0 && Trim(t).Some? {
      R2_size(t, Trim(t).value);                              // ◀ W2
      W2_shrink(Trim(t).value, n - 1);                        // ◀ W2
    }
  }
}

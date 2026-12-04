/* Guide for H064 (Bisimulation is finer than trace equivalence).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole declaration shows an alternative on purpose, broken or not.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/09_refinement_modules_coinduction/H064_process_equivalence_bisimulation/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H064` runs every experiment and prints what it says.
    To try an idea on a scratch copy outside the repo:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an unlabelled graph, no
actions, no traces).
Assumed: M112 and M115 (a greatest predicate, a greatest lemma that calls itself at the next
state, `{:induction false}`), E102 (abstract module, refines) and Dafny basics.
*/
module H064Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Graph is an abstract module, like the exercise's: V is a type of vertices and Edge(u, v) says
  // there is an edge from u to v (no labels). Ring, at the end, refines it with six concrete
  // vertices. Sim(u, v): v can copy every move of u, forever: for each edge u -> u' there is an
  // edge v -> v' with Sim(u', v') again (a one-sided simulation). Inf(u): there is an infinite
  // path from u. Walk(u, k): u can make k moves in a row (an ordinary recursive predicate on k).
  // Twin(u, v): Sim in both directions at every pair, used by W2.
  abstract module Graph {
    type V(!new)

    ghost predicate Edge(u: V, v: V)

    greatest predicate Sim(u: V, v: V)
    {
      forall u' :: Edge(u, u') ==> exists v' :: Edge(v, v') && Sim(u', v')
    }

    greatest predicate Inf(u: V)
    {
      exists u' :: Edge(u, u') && Inf(u')
    }

    ghost predicate Walk(u: V, k: nat)
      decreases k
    {
      k == 0 || exists u' :: Edge(u, u') && Walk(u', k - 1)
    }

    greatest predicate Twin(u: V, v: V)
    {
      && (forall u' :: Edge(u, u') ==> exists v' :: Edge(v, v') && Twin(u', v'))
      && (forall v' :: Edge(v, v') ==> exists u' :: Edge(u, u') && Twin(u', v'))
    }

    // ==== Part R =============================================================================

    // R1 · a known greatest predicate with an existential successor changes the CONTEXT: Sim(u, v)
    // unfolds by itself, so at any edge u -> u' the verifier knows that SOME v' answers it, with
    // Sim(u', v'). It knows that v' exists; it has no name for it.
    lemma R1_known(u: V, v: V, u': V)
      requires Sim(u, v)                          // ◀ R1
      requires Edge(u, u')
      ensures exists v' :: Edge(v, v') && Sim(u', v')
    {
      // ? assert exists v' :: Edge(v, v');
    }

    // R2 · a witness function, `ghost function W(..): (x: T) requires R ensures P(x) { var x :|
    // P(x); x }`, changes the CONTEXT of every caller: W(..) is a NAME for a value with P, and the
    // caller must prove R. The body is a let-such-that: it picks some x with P(x), and its goal is
    // that such an x exists, which R must give (the probe without the requires fails). This is how
    // lemmas in an abstract module name witnesses: a `var x :| P(x);` statement in such a lemma
    // crashes Dafny 4.11 once a module refines it (Ring refines Graph).
    ghost function Copy(u: V, v: V, u': V): (v': V)
      requires Sim(u, v) && Edge(u, u')
      ensures Edge(v, v') && Sim(u', v')
    {
      var v' :| Edge(v, v') && Sim(u', v'); v'
    }
    // ? ghost function R2_bad(u: V, v: V, u': V): (v': V) requires Edge(u, u') ensures Edge(v, v') && Sim(u', v') { var v' :| Edge(v, v') && Sim(u', v'); v' }

    ghost function Succ(u: V): (u': V)
      requires Inf(u)
      ensures Edge(u, u') && Inf(u')
    {
      var u' :| Edge(u, u') && Inf(u'); u'
    }

    // R3 · a forall statement in a greatest lemma, `forall x | Q(x) ensures G(x) { … }`, changes
    // the GOAL LIST. A greatest predicate whose body is a forall is proved one instance at a time:
    // the statement's ensures is the body of the forall, copied from the predicate at the
    // lemma's arguments, and its own body proves it for one arbitrary x. A co-call is the greatest
    // lemma calling itself. Dafny proves a greatest lemma at every finite depth k (Sim at depth k:
    // v copies k moves of u); the goal at depth k unfolds to Sim at depth k - 1 at the successor
    // pair, "one level down", and a co-call gives exactly that. Here the co-call is at u' itself,
    // so the witness v' is u'. Without the co-call only the forall statement fails.
    greatest lemma {:induction false} R3_refl(u: V)
      ensures Sim(u, u)
    {
      forall u' | Edge(u, u')
        ensures exists v' :: Edge(u, v') && Sim(u', v')
      {
        R3_refl(u');                              // ◀ R3
      }
    }

    // R4 · a co-call at named witnesses changes the GOAL LIST: Inf(v) needs an edge v -> v' with
    // Inf(v') one level down. Succ names u's next vertex u', Copy names v's answer v' to it, and
    // the co-call at (u', v') gives Inf(v') one level down. Its requires is a goal at the call:
    // Sim(u', v') and Inf(u') are what the two witness functions' ensures say (the probe calls it
    // at a pair that lacks them).
    greatest lemma {:induction false} R4_inf(u: V, v: V)
      requires Sim(u, v) && Inf(u)
      ensures Inf(v)
    {
      var u' := Succ(u);
      var v' := Copy(u, v, u');
      // ? R4_inf(u', u');
      R4_inf(u', v');                             // ◀ R4
    }

    // R5 · induction on a finite path with a witness changes the CONTEXT: Walk(u, k) is an
    // ordinary recursive predicate, so a plain lemma proves it by induction on k (decreases k).
    // Its exists needs a witness at each step: Succ(u) names it, and the recursive call at
    // (Succ(u), k - 1) gives the rest of the walk. The goal Walk(u, k) then follows by itself.
    lemma {:induction false} R5_walk(u: V, k: nat)
      requires Inf(u)
      ensures Walk(u, k)
      decreases k
    {
      if k > 0 {
        var u' := Succ(u);
        R5_walk(u', k - 1);                       // ◀ R5
      }
    }

    // ==== Part W (generic) ===================================================================

    // W2 · R2 + R3 + R4, both directions, and `{:isolate_assertions}`. Twin(u, v) ==> Twin(v, u):
    // two forall statements, one per conjunct of Twin's body at (v, u), each with a witness
    // function and a co-call. The attribute makes the verifier check each assertion (each forall,
    // each co-call's requires, each postcondition conjunct) as its own problem. Without it the
    // verifier runs out of resource on this lemma even though the proof is complete; with it but
    // a co-call missing, it still runs out of resource, at that forall's ensures, instead of
    // reporting a postcondition.
    ghost function Fore(u: V, v: V, u': V): (v': V)
      requires Twin(u, v) && Edge(u, u')
      ensures Edge(v, v') && Twin(u', v')
    {
      var v' :| Edge(v, v') && Twin(u', v'); v'
    }

    ghost function Back(u: V, v: V, v': V): (u': V)
      requires Twin(u, v) && Edge(v, v')
      ensures Edge(u, u') && Twin(u', v')
    {
      var u' :| Edge(u, u') && Twin(u', v'); u'
    }

    greatest lemma {:induction false}
      {:isolate_assertions}                       // ◀ W2
      W2_swap(u: V, v: V)
      requires Twin(u, v)
      ensures Twin(v, u)
    {
      forall v' | Edge(v, v')
        ensures exists u' :: Edge(u, u') && Twin(v', u')
      {
        var u' := Back(u, v, v');
        W2_swap(u', v');                          // ◀ W2
      }
      forall u' | Edge(u, u')
        ensures exists v' :: Edge(v, v') && Twin(v', u')
      {
        var v' := Fore(u, v, u');
        W2_swap(u', v');
      }
    }
  }

  // Ring: a 3-cycle A -> B -> C -> A, a self-loop L -> L, and a short path E -> F where F has no
  // edges. In a refining module the vertices are concrete, so the verifier enumerates the edges
  // of a given vertex by itself.
  module Ring refines Graph {
    datatype V = A | B | C | L | E | F

    ghost predicate Edge(u: V, v: V)
    {
      match u
      case A => v == B
      case B => v == C
      case C => v == A
      case L => v == L
      case E => v == F
      case F => false
    }

    // R6 · coinduction up to a relation changes the GOAL LIST. Sim(L, A) is an infinite claim: an
    // assert does not prove it (the second probe), and a plain lemma proves it only by calling a
    // greatest lemma. So prove Sim(u, v) for every pair in a relation (here the requires: L
    // against each cycle vertex) by one greatest lemma: split on the pair, and make a co-call at
    // the successor pair the unfolded goal needs (u is L, whose only edge goes back to L); that
    // pair must be in the relation again (the first probe's relation is too small). The theorem
    // about one pair is then a single call (R6_from).
    greatest lemma {:induction false} R6_up(u: V, v: V)
      requires u == L && (v == A || v == B || v == C)
      ensures Sim(u, v)
    {
      if v == A {
        R6_up(u, B);                              // ◀ R6
      } else if v == B {
        R6_up(u, C);                              // ◀ R6
      } else {
        R6_up(u, A);                              // ◀ R6
      }
    }
    // ? greatest lemma {:induction false} R6_small(u: V, v: V) requires u == L && v == A ensures Sim(u, v) { R6_small(L, B); }

    lemma R6_from()
      ensures Sim(L, A)
    {
      // ? assert Sim(L, A);
      R6_up(L, A);                                // ◀ R6
    }

    // R7 · refuting a greatest predicate changes the CONTEXT: !Sim(A, E) is proved by assuming
    // Sim(A, E) (`if Sim(A, E) { … }`) and reaching a contradiction from what it unfolds to. The
    // known forall is used only at terms in the proof (triggers), so mention the edges the
    // argument goes along: A -> B (then E's only answer is F, and Sim(B, F) is known), and
    // B -> C (which F cannot answer). Each assert is one such term.
    lemma R7_not()
      ensures !Sim(A, E)
    {
      if Sim(A, E) {
        assert Edge(A, B);                        // ◀ R7
        assert Edge(B, C);                        // ◀ R7
      }
    }

    // ==== Part W (concrete) ==================================================================

    // W1 · R5 + R7: Walk(A, k) for every k, by induction on k. The statement about A alone is
    // not an induction hypothesis that works: after one move the walk continues from B, so the
    // hypothesis must speak about B too, and then C (the first probe). State all three, recurse
    // at k - 1, and mention each vertex's edge so the exists in Walk finds its witness. Without
    // `{:induction false}` Dafny inducts on k by itself and the recursive call is not needed (the
    // second probe): that is why a lemma whose step is the recursive call carries the attribute.
    lemma {:induction false} W1_all(k: nat)
      ensures Walk(A, k) && Walk(B, k) && Walk(C, k)
      decreases k
    {
      if k > 0 {
        W1_all(k - 1);                            // ◀ W1
        assert Edge(A, B);                        // ◀ W1
        assert Edge(B, C);                        // ◀ W1
        assert Edge(C, A);                        // ◀ W1
      }
    }
    // ? lemma {:induction false} W1_alone(k: nat) ensures Walk(A, k) decreases k { if k > 0 { W1_alone(k - 1); assert Edge(A, B); } }
    // ? lemma W1_auto(k: nat) ensures Walk(A, k) && Walk(B, k) && Walk(C, k) { if k > 0 { assert Edge(A, B); assert Edge(B, C); assert Edge(C, A); } }
  }
}

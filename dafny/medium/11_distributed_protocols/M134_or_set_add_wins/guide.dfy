/* Guide for M134 (OR-set: unique tags and add-wins).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M134_or_set_add_wins/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M134` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no replicas, tags or ops).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sets, maps, `exists`/`forall`), and M127's witness, `:|` and split-on-Next moves.
*/
module M134Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A coat check. A Ticket(num, coat) is a ticket number with the coat it was given for; Hooks(ts)
  // is the set of (number, coat) pairs those tickets put on the hooks, and Coats(h) the coats on
  // hooks h.
  datatype Ticket = Ticket(num: nat, coat: int)

  ghost function Hooks(ts: set<Ticket>): set<(nat, int)>
  {
    set t | t in ts :: (t.num, t.coat)
  }

  ghost function Coats(h: set<(nat, int)>): set<int>
  {
    set e | e in h :: e.1
  }

  // The room: next is the next ticket number, hooks what hangs, log the tickets handed out (ghost
  // history). Hang(c) gives coat c ticket next and moves next on; Clear empties hooks and log.
  // Owns(r, m): the hooks are what the log produces, the map m from ticket numbers to coats agrees
  // with every hook, and every number in m is below next (three conjuncts, one per line, so an
  // error can point at the one that fails). TicketInv(r) says such an m exists.
  datatype Room = Room(next: nat, hooks: set<(nat, int)>, log: set<Ticket>)

  ghost predicate Owns(r: Room, m: map<nat, int>)
  {
    && r.hooks == Hooks(r.log)
    && (forall k: nat, c: int :: (k, c) in r.hooks ==> k in m && m[k] == c)
    && (forall k: nat :: k in m ==> k < r.next)
  }

  ghost predicate TicketInv(r: Room)
  {
    exists m: map<nat, int> :: Owns(r, m)
  }

  ghost predicate Hang(r: Room, r': Room, c: int)
  {
    r' == Room(r.next + 1, r.hooks + {(r.next, c)}, r.log + {Ticket(r.next, c)})
  }

  ghost predicate Clear(r: Room, r': Room)
  {
    r' == r.(hooks := {}, log := {})
  }

  ghost predicate Step(r: Room, r': Room)
  {
    || (exists c: int :: Hang(r, r', c))
    || Clear(r, r')
  }

  // ==== Part R ===============================================================================

  // R1 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT: the verifier never
  // invents a witness, it only tries terms already in the proof. Asserting P at a concrete t puts
  // the term P(t) in, and the `exists` follows. The witness can be any value, a map included. A
  // wrong witness fails, and the error's related location is the conjunct of P that fails at t.
  lemma R1_witness(r: Room)
    requires r.next == 0 && r.hooks == {} && r.log == {}
    ensures TicketInv(r)
  {
    // ? assert TicketInv(r);
    // ? assert Owns(r, map[0 := 5]);
    assert Owns(r, map[]);   // ◀ R1
  }

  // R2 · `var m: map<nat, int> :| Owns(r, m);` changes the CONTEXT: from a known `exists` (here
  // the requires TicketInv(r)) it takes a name m with Owns(r, m) known, and nothing else about m.
  // The name is what you build the next witness from (the line after the step, an R1 step). Usually
  // you declare and choose at once; here m is declared first (as the empty map) only so that the
  // file still resolves when the step is commented out.
  lemma R2_name(r: Room)
    requires TicketInv(r)
    ensures TicketInv(r.(next := r.next + 1))
  {
    var m: map<nat, int> := map[];
    // ? assert Owns(r, m);
    m :| Owns(r, m);   // ◀ R2
    assert Owns(r.(next := r.next + 1), m);
  }

  // R3 · `if exists c: int :: Hang(r, r', c) { var c: int :| Hang(r, r', c); … } else { … }`
  // changes the GOAL LIST: one goal for the Hang steps, one for all the others. In the first branch
  // the condition is a known `exists`, so `:|` names the step's parameter. In the else branch the
  // Hang disjunct of Step is false, so the rest of Step is known: there it is Clear, and with more
  // kinds of step it is their disjunction, which the verifier case-splits by itself. c starts at 0
  // only so that the file resolves when the step is commented out.
  lemma R3_split(r: Room, r': Room) returns (c: int)
    requires Step(r, r')
    ensures Clear(r, r') || Hang(r, r', c)
  {
    c := 0;
    if exists c1: int :: Hang(r, r', c1) {
      // ? assert Hang(r, r', c);
      c :| Hang(r, r', c);   // ◀ R3
    } else {
      // ? assert Clear(r, r');
    }
  }

  // R4 · `m[k := v]` with a fresh key k changes the CONTEXT: k maps to v, and every other key keeps
  // its value. An old key keeps its value only if it is not k, so "nothing is overwritten" needs k
  // to be fresh: here, every key of m is below k.
  lemma R4_fresh(m: map<nat, int>, k: nat, v: int)
    requires forall j: nat :: j in m ==> j < k   // ◀ R4
    ensures forall j: nat :: j in m ==> j in m[k := v] && m[k := v][j] == m[j]
  {
    // ? assert k in m[k := v] && m[k := v][k] == v;
    // ? assert k !in m;
  }

  // R5 · `assert (k, c) in Hooks(ts);` changes the CONTEXT. A set comprehension
  // `set e | e in h :: f(e)` contains y when some e in h has f(e) == y, and the verifier never
  // invents that e: it only tries terms already in the proof. Here e is the pair (k, c), which
  // nothing mentions until the step does (the requires mentions the Ticket, not the pair).
  lemma R5_member(ts: set<Ticket>, k: nat, c: int)
    requires Ticket(k, c) in ts
    ensures c in Coats(Hooks(ts))
  {
    // ? assert c in Coats(Hooks(ts));
    assert (k, c) in Hooks(ts);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4 + R1: Step keeps TicketInv. Name the old map m (R2), split on Hang (R3), and
  // give each branch its map (R1): Hang(c) hands out ticket r.next, so its map is m with that key
  // set to c, which overwrites nothing because every key of m is below r.next (R4); Clear keeps m.
  // The new map is named with a var before the assert, as in the exercise.
  lemma W1_step(r: Room, r': Room)
    requires TicketInv(r) && Step(r, r')
    ensures TicketInv(r')
  {
    var m: map<nat, int> :| Owns(r, m);
    if exists c: int :: Hang(r, r', c) {
      var c: int :| Hang(r, r', c);
      // ? assert Owns(r', m);
      // ? assert r.next !in m;
      var m' := m[r.next := c];
      assert Owns(r', m');               // ◀ W1
    } else {
      assert Owns(r', m);                // ◀ W1
    }
  }

  // W2 · R5 behind an `exists`: a coat whose ticket is in the log is on the hooks. TicketInv(r) is
  // a known `exists`, and the verifier uses the facts inside it (hooks == Hooks(log)) by itself,
  // with no name. What it still needs is the comprehension's witness, the pair (k, c) (R5).
  lemma W2_on_hooks(r: Room, k: nat, c: int)
    requires TicketInv(r)
    requires Ticket(k, c) in r.log
    ensures c in Coats(r.hooks)
  {
    // ? assert r.hooks == Hooks(r.log);
    assert (k, c) in r.hooks;   // ◀ W2
  }
}

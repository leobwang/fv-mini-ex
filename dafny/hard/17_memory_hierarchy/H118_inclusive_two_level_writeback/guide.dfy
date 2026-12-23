/* Guide for H118 (Inclusive two-level write-back hierarchy).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate: commenting it out
    removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H118_inclusive_two_level_writeback/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H118` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a one-level notepad).
Assumed: Dafny basics (functions, methods, lemmas, `requires`/`ensures`, datatypes with update
syntax, maps and sets, ghost predicates), and the simulation-relation work of M197.
*/
module H118Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Slot is a subset type: an int in 0..7. AllSlots(b) says the map b has every slot as a key,
  // so b[k] is safe for every k: Slot. A Tag(n, changed) is a note: a value n, and whether it
  // was changed since it was copied from the base. Changed(c) keeps the changed notes' values;
  // Cover(b, d) is b with d's values on top. A Pad is a base map with at most two notes over it,
  // and Seen(p) is what a reader sees: the changed notes over the base.
  type Slot = k: int | 0 <= k < 8

  datatype Tag = Tag(n: int, changed: bool)

  ghost predicate AllSlots(b: map<Slot, int>)
  {
    forall k: Slot :: k in b
  }

  ghost function Changed(c: map<Slot, Tag>): map<Slot, int>
  {
    map k | k in c && c[k].changed :: c[k].n
  }

  ghost function Cover(b: map<Slot, int>, d: map<Slot, int>): map<Slot, int>
  {
    map k: Slot | k in b :: if k in d then d[k] else b[k]
  }

  datatype Pad = Pad(base: map<Slot, int>, notes: map<Slot, Tag>)

  ghost function Seen(p: Pad): map<Slot, int>
  {
    Cover(p.base, Changed(p.notes))
  }

  // ==== Part R ===============================================================================

  // R1 · `requires` on a ghost predicate changes the CONTEXT of its body: there the requires is
  // known, so `p.Keys <= q.Keys` makes q[k] safe wherever k in p is known. It also adds a GOAL
  // at every use: wherever Backed(p, q) is written (a lemma's requires or ensures), the verifier
  // must know p.Keys <= q.Keys there. NoReq has no requires: the same line, as a probe, fails.
  ghost predicate Backed(p: map<Slot, Tag>, q: map<Slot, Tag>)
    requires p.Keys <= q.Keys
  {
    forall k :: k in p && !p[k].changed ==> p[k].n == q[k].n
  }

  ghost predicate NoReq(p: map<Slot, Tag>, q: map<Slot, Tag>)
  {
    && |p| <= 2
    // ? && (forall k :: k in p && !p[k].changed ==> p[k].n == q[k].n)
  }

  lemma R1_drop(p: map<Slot, Tag>, q: map<Slot, Tag>, k: Slot)
    requires p.Keys <= q.Keys                                   // ◀ R1
    requires Backed(p, q)
    ensures Backed(p - {k}, q)
  {
  }

  // R2 · a conjunct about the UNCHANGED notes changes the CONTEXT where an unchanged note's
  // value is used. Seen reads only changed notes, so an unchanged note is invisible to it:
  // dropping one never changes Seen (R2_drop's first probe, with no invariant at all). But a
  // hit returns the note's value whatever its flag (R2_hit), and for an unchanged note that is
  // right only if the invariant says the note equals the base below it.
  ghost predicate R2_Inv(p: Pad)
    requires AllSlots(p.base)
  {
    && |p.notes| <= 2
    && (forall k :: k in p.notes && !p.notes[k].changed ==> p.notes[k].n == p.base[k])   // ◀ R2
  }

  lemma R2_hit(p: Pad, k: Slot)
    requires AllSlots(p.base) && R2_Inv(p) && k in p.notes
    ensures p.notes[k].n == Seen(p)[k]
  {
  }

  lemma R2_drop(p: Pad, k: Slot)
    requires AllSlots(p.base) && k in p.notes && !p.notes[k].changed
  {
    // ? assert Seen(Pad(p.base, p.notes - {k})) == Seen(p);
    // ? assert Seen(Pad(p.base[k := 0], p.notes - {k})) == Seen(p);
  }

  // R3 · a composed abstraction function (a map comprehension whose argument is another one)
  // changes the CONTEXT with no step: at any key the verifier evaluates both layers, and an
  // equation between two such maps is proved key by key (extensionality), with no assert. Only
  // true equations pass: the last probe forgets the changed notes.
  lemma R3_cover(b: map<Slot, int>, c: map<Slot, Tag>, e: map<Slot, Tag>, k: Slot, v: int)
    requires AllSlots(b)
  {
    // ? assert Seen(Pad(b, c))[k] == (if k in c && c[k].changed then c[k].n else b[k]);
    // ? assert Changed(c[k := Tag(v, false)]) == Changed(c) - {k};
    // ? assert Changed(c[k := Tag(v, true)]) == Changed(c)[k := v];
    // ? assert Cover(Cover(b, Changed(e)), Changed(c))[k] == (if k in c && c[k].changed then c[k].n else if k in e && e[k].changed then e[k].n else b[k]);
    // ? assert Cover(b, Changed(c))[k] == b[k];
  }

  // R4 · `var k :| k in m;` (assign such that, in compiled code) changes the GOAL LIST: first
  // the goal "some key exists", then k is a key and nothing else is known about it. A map whose
  // size is known to be positive has a key with no step (|m| == 2 here); a map that may be
  // empty does not, so test the size first.
  method R4_pick(m: map<Slot, Tag>) returns (k: Slot)
    requires |m| == 2
    ensures k in m
  {
    k :| k in m;
  }

  method R4_maybe(m: map<Slot, Tag>)
    requires |m| <= 2
  {
    // ? var j :| j in m;
    // ? if |m| == 2 { var j :| j in m; }
  }

  // R5 · map sizes change the CONTEXT with no step after `m - {k}` and `m[j := t]`: removing a
  // key shrinks the size by one, adding a new key grows it by one, and updating an old key or
  // removing a missing one keeps it. Key-set inclusions follow too. A size comparison between two
  // maps from an inclusion of their keys is NOT known (it needs a step:
  // assert q.Keys == m.Keys + (q.Keys - m.Keys);).
  lemma R5_sizes(m: map<Slot, Tag>, q: map<Slot, Tag>, k: Slot, j: Slot, t: Tag)
    requires k in m && j !in m && m.Keys <= q.Keys
  {
    // ? assert |m - {k}| == |m| - 1;
    // ? assert |m[j := t]| == |m| + 1;
    // ? assert |m[k := t]| == |m|;
    // ? assert |m - {j}| == |m|;
    // ? assert (m - {k}).Keys <= q.Keys - {k};
    // ? assert |m| <= |q|;
  }

  // R6 · a method call changes the CONTEXT: the caller learns the callee's ensures and nothing
  // else, because a method's body is never looked at from outside (a function's body is). A
  // helper METHOD must therefore ensure everything its callers use.
  method R6_drop(m: map<Slot, Tag>, k: Slot) returns (m': map<Slot, Tag>)
    requires k in m
    ensures m' == m - {k}                                        // ◀ R6
  {
    m' := m - {k};
  }

  method R6_caller(m: map<Slot, Tag>) returns (r: map<Slot, Tag>)
    requires |m| == 2
    ensures |r| == 1
  {
    var k :| k in m;
    r := R6_drop(m, k);
    // ? assert k !in r;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: flushing one note of a Pad. A changed note is written to the base first, then
  // the note is dropped; Seen does not change (a stutter step) and R2_Inv is kept. Neither ensures
  // needs an assert: once the new value is right, R3 proves the map equation.
  method W1_flush(p: Pad, k: Slot) returns (p': Pad)
    requires AllSlots(p.base) && R2_Inv(p) && k in p.notes
    ensures AllSlots(p'.base) && R2_Inv(p')
    ensures Seen(p') == Seen(p)
    ensures p'.notes == p.notes - {k}
  {
    p' := p;
    if p.notes[k].changed {
      p' := p'.(base := p'.base[k := p.notes[k].n]);           // ◀ W1
    }
    p' := p'.(notes := p'.notes - {k});
  }

  // W2 · R4 + R5 + R6: load slot k into a Pad, making room first. When the Pad is full (two
  // notes), pick a victim with :| (R4) and flush it with W1_flush, whose ensures are all that is
  // known afterwards (R6); the sizes then work out with no step (R5). The victim is never k,
  // since k had no note. Then add an unchanged note with the base's value.
  method W2_load(p: Pad, k: Slot) returns (p': Pad, v: int)
    requires AllSlots(p.base) && R2_Inv(p) && k !in p.notes
    ensures AllSlots(p'.base) && R2_Inv(p')
    ensures Seen(p') == Seen(p) && v == Seen(p)[k]
    ensures k in p'.notes
  {
    p' := p;
    if |p'.notes| == 2 {
      var j :| j in p'.notes;
      // ? assert j != k;
      p' := W1_flush(p', j);                                     // ◀ W2
    }
    p' := p'.(notes := p'.notes[k := Tag(p'.base[k], false)]);
    v := p'.notes[k].n;
  }
}

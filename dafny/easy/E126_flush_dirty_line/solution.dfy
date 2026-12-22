// E126 | Flush one dirty line | 1-3 min | map update, map key removal, map comprehension, map equality, subset type, write-back cache, memory hierarchy
// GOAL
//   A small machine has 16 addresses, Addr = 0 .. 15, and word-sized lines (one int per line).
//   Memory mem: map<Addr, int> holds every address (the requires says so). A write-back cache
//   keeps the CPU's newest writes in dirty: map<Addr, int>, the dirty lines: addresses written
//   by the CPU but not yet copied to memory, each with its newest value. Overlay(mem, dirty) is
//   what a CPU load sees: the dirty value where there is one, memory elsewhere. Write
//   Flush(mem, dirty, a), the writeback of dirty line a: it returns the new memory mem' and the
//   new dirty lines dirty' (a prime is an ordinary letter in Dafny names). Only memory line a
//   may change, a becomes clean, every other dirty line stays dirty with its value, and the CPU
//   sees no difference: a writeback is invisible.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Addr = x: int | 0 <= x < 16

ghost function Overlay(mem: map<Addr, int>, dirty: map<Addr, int>): map<Addr, int> {
  map x: Addr | x in mem :: if x in dirty then dirty[x] else mem[x]
}
// END SPEC

/* SKELETON · Flush
  1. Write the line back: mem' is mem with key a set to a new value. Which value? Read the
     Overlay clause at x = a: before the flush the CPU saw dirty[a] there (R3), and after it a
     is no longer dirty.                                                                R1, R3
  2. Mark it clean: dirty' is dirty without the key a. Use the given dirty for step 1's
     value, not dirty': a is not a key of dirty'.                                           R2
  3. Nothing else. The Overlay clause is an equation between two maps, proved key by key
     with no assert.                                                                        R4
  Checkpoints. Without step 1: "a postcondition could not be proved on this return path" three
  times, related locations mem'.Keys == mem.Keys, the forall about mem', and the Overlay
  clause, plus "out-parameter 'mem'' … might be uninitialized". Without step 2: the same error
  twice, for the two dirty' clauses, plus the same for 'dirty''. Step 2 with mem' := mem;
  for step 1 (the line is dropped, never written back): one error, the Overlay clause.
  Taking step 1's value from dirty'[a]: "element might not be in domain".
*/

// BEGIN SPEC
method Flush(mem: map<Addr, int>, dirty: map<Addr, int>, a: Addr)
  returns (mem': map<Addr, int>, dirty': map<Addr, int>)
  requires forall x: Addr :: x in mem
  requires a in dirty
  ensures mem'.Keys == mem.Keys
  ensures forall x :: x in mem && x != a ==> mem'[x] == mem[x]
  ensures dirty'.Keys == dirty.Keys - {a}
  ensures forall x :: x in dirty' ==> dirty'[x] == dirty[x]
  ensures Overlay(mem', dirty') == Overlay(mem, dirty)
// END SPEC
{
  mem' := mem[a := dirty[a]];   // WHY: dirty[a], not dirty'[a]: a is no longer a key of dirty'
  dirty' := dirty - {a};
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two assignments, one per out-parameter: a map update for mem' (R1) and a key removal
    for dirty' (R2). No loop, no assert.
H2. mem' agrees with mem except at a; the Overlay clause at a says which value goes there
    (R3: the CPU saw the dirty value). W2 sets a key with m[k := v]; W1 removes one.
H3. mem' := mem[a := dirty[a]];  dirty' := dirty - {a};
*/

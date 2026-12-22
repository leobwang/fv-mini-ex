// M291 | Store buffer forwarding | 12-18 min | recursive lemma over a front-peeling fold, sequence extensionality, lemma call in a method, for downto with early return, existential postcondition, map update, memory hierarchy [R35]
// GOAL
//   One core with a store buffer: a queue, first in first out, that holds the core's stores until
//   they reach memory. Memory mem is a map that holds all 16 word-sized addresses (Addr: an int in
//   0..15; Full(m) says every address is a key of m). A Core(mem, buf) adds the buffer buf, a
//   sequence of pending stores W(a, v) ("address a gets value v"), OLDEST FIRST, at most CAP = 4 of
//   them (Valid). Apply(m, buf) is the memory after every store of buf has been written to m,
//   oldest first. View(c) = Apply(c.mem, c.buf) is what the core must believe memory holds.
//   Youngest(buf, a, i) says buf[i] is the last (newest) store to address a in buf.
//   Apply, View, Full, Valid and Youngest are ghost: specs, invariants, asserts and lemmas may
//   use them, compiled code may not. No other cores, no timing. Write three methods, each
//   returning a new Core or a value:
//   1. Store(c, a, v): put W(a, v) in the buffer, leaving memory alone. The view gets v at a.
//   2. Drain(c): write the oldest store to memory and remove it from the buffer. The view stays.
//   3. Load(c, a): store-to-load forwarding. Return the value of the youngest buffered store to a,
//      or mem[a] when there is none; prove that this equals View(c)[a].
//   Store and Load need one helper lemma of your own about Apply.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three methods below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N: int := 16
const CAP: int := 4 // entries in the store buffer
type Addr = a: int | 0 <= a < N

ghost predicate Full(m: map<Addr, int>)
{
  forall a: Addr :: a in m
}

// A pending store: address a gets value v.
datatype W = W(a: Addr, v: int)

// buf[0] is the oldest pending store.
datatype Core = Core(mem: map<Addr, int>, buf: seq<W>)

ghost predicate Valid(c: Core)
{
  Full(c.mem) && |c.buf| <= CAP
}

// Memory after all of buf is written to m, oldest store first.
ghost function Apply(m: map<Addr, int>, buf: seq<W>): (r: map<Addr, int>)
  requires Full(m)
  ensures Full(r)
  decreases |buf|
{
  if |buf| == 0 then m else Apply(m[buf[0].a := buf[0].v], buf[1..])
}

// The memory the core sees.
ghost function View(c: Core): map<Addr, int>
  requires Valid(c)
{
  Apply(c.mem, c.buf)
}

// buf[i] is a store to a, and no later entry is.
ghost predicate Youngest(buf: seq<W>, a: Addr, i: int)
{
  0 <= i < |buf| && buf[i].a == a && forall j :: i < j < |buf| ==> buf[j].a != a
}
// END SPEC

/* SKELETON · Store
  1. The code is one line: a new Core with the same memory and W(a, v) at the END of buf.
  2. The new store sits at the end of the buffer, but Apply peels stores off the FRONT, so
     unfolding Apply never reaches it. Write a helper lemma above Store, for ANY full memory m, any
     sequence buf and any store w: applying buf with w on the end is applying buf, then
     writing w. Declare it lemma {:induction false}, with requires Full(m) and
     decreases |buf|.                                                                       W1
     Its body: nothing when buf is empty. Otherwise two lines:
       the recursive call, on exactly the memory and the rest that Apply recurses on;        R1
       an equation between sequences: what is left of buf + [w] once its front is gone.      R2
  3. In Store, call the helper at c.mem, c.buf and the new store.                            R3
  Checkpoints. The stub {}: five errors, all "a postcondition could not be proved on this return
  path". Valid(c') is reported twice, once per conjunct (see the related locations), and the other
  three ensures once each. Dafny shows at most five errors per method, so the sixth, the
  unassigned out-parameter c', stays hidden. Step 1 only: one error, the postcondition
  View(c') == View(c)[a := v]. The helper without the recursive call, or without the sequence
  equation, or with the recursive call on the same m, or on the buffer without its LAST store:
  one postcondition error at its own ensures, reported at its if. The helper without requires
  Full(m): "function precondition could not be proved" at its ensures. A plain lemma, without
  {:induction false} but with decreases |buf|: "Verification out of resource", even with both
  lines there.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// WHY {:induction false}: with Dafny's own induction also on, this same body, with this same
// decreases line, runs out of resource.
lemma {:induction false} ApplySnoc(m: map<Addr, int>, buf: seq<W>, w: W)
  requires Full(m)
  ensures Apply(m, buf + [w]) == Apply(m, buf)[w.a := w.v]
  decreases |buf|
{
  if |buf| > 0 {
    ApplySnoc(m[buf[0].a := buf[0].v], buf[1..], w);
    assert (buf + [w])[1..] == buf[1..] + [w];
  }
}

// BEGIN SPEC
method Store(c: Core, a: Addr, v: int) returns (c': Core)
  requires Valid(c)
  requires |c.buf| < CAP
  ensures Valid(c')
  ensures c'.mem == c.mem
  ensures c'.buf == c.buf + [W(a, v)]
  ensures View(c') == View(c)[a := v]
// END SPEC
{
  ApplySnoc(c.mem, c.buf, W(a, v));
  c' := Core(c.mem, c.buf + [W(a, v)]);
}

/* SKELETON · Drain
  1. One line: the oldest store, buf[0], goes into memory (a map update), and the buffer keeps the
     rest.                                                                                    R6
  2. No proof step: Apply peels off buf[0] itself, so one unfolding of View(c) is already the new
     view. The verifier does that unfolding alone.                                            R1
  Checkpoints. The stub {}: five errors again, but not the same five: "a postcondition could not
  be proved on this return path" for Valid(c') (twice), c'.mem and c'.buf, and "out-parameter 'c'',
  which is subject to definite-assignment rules, might be uninitialized at this return point". Here
  the hidden sixth is the View ensures. Draining the YOUNGEST store instead (the last one, keeping
  the rest): two errors, "a postcondition could not be proved on this return path", at the c'.mem
  and c'.buf ensures.
*/

// BEGIN SPEC
method Drain(c: Core) returns (c': Core)
  requires Valid(c)
  requires |c.buf| > 0
  ensures Valid(c')
  ensures c'.mem == c.mem[c.buf[0].a := c.buf[0].v]
  ensures c'.buf == c.buf[1..]
  ensures View(c') == View(c)
// END SPEC
{
  c' := Core(c.mem[c.buf[0].a := c.buf[0].v], c.buf[1..]);
}

/* SKELETON · Load
  1. Scan from the youngest store to the oldest with for i := |c.buf| downto 0 (the body runs with
     i already lowered). At the first store to a, return its value; after the loop, return
     memory's value at a.                                                                     R4
  2. Two invariants:
       no store scanned so far (from i on) goes to a:   forall j :: i <= j < … ==> …          R4
       the stores NOT scanned yet give the whole view's answer at a: an equation between
         Apply(…, …)[a] and View(c)[a]. State it at the key a only, not for the whole map:
         a skipped store does change the map, at its own address.                         R6, W2
  3. Before the loop: a sequence equation, so that the second invariant holds on entry.       R5
  4. In the body, before the if: split the slice that ends at i + 1 into the slice that ends at i
     and one store (R5), then call your helper lemma on those two parts (R3).             R5, W2
  The existential postcondition needs no step: at the return, the verifier finds i itself.    R4
  Checkpoints. The stub {}: three errors, the out-parameter 'v' and both postconditions.
  Without step 3: "this loop invariant could not be proved on entry". Without either line of
  step 4: two errors, "this invariant could not be proved to be maintained by the loop" on the
  second invariant, and "a postcondition could not be proved on this return path" at
  v == View(c)[a]. The same helper call placed after the if: only that postcondition error.
  Without the first invariant: one postcondition error, at the first ensures (the one with
  exists; the related location is its || line). Without the second: one, at v ==
  View(c)[a]. The second invariant stated for the whole map: not maintained.
  Scanning from the OLDEST store (for i := 0 to |c.buf|, invariants turned round): both
  postconditions fail at the return inside the loop, because a younger store to a may follow.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Load(c: Core, a: Addr) returns (v: int)
  requires Valid(c)
  ensures (exists i :: Youngest(c.buf, a, i) && v == c.buf[i].v)
       || ((forall i :: 0 <= i < |c.buf| ==> c.buf[i].a != a) && v == c.mem[a])
  ensures v == View(c)[a]
// END SPEC
{
  assert c.buf[..|c.buf|] == c.buf;
  for i := |c.buf| downto 0
    invariant forall j :: i <= j < |c.buf| ==> c.buf[j].a != a
    invariant Apply(c.mem, c.buf[..i])[a] == View(c)[a]
  {
    assert c.buf[..i + 1] == c.buf[..i] + [c.buf[i]];
    ApplySnoc(c.mem, c.buf[..i], c.buf[i]);
    if c.buf[i].a == a { return c.buf[i].v; }
  }
  return c.mem[a];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Store and Drain are one line of code each; Drain needs nothing more, because Apply peels off the
    oldest store itself. The new store in Store is at the other end, so prove what a store on the
    END of the buffer does to Apply (W1), and call that lemma in Store (R3). In Load, look at the
    youngest store first: walk the buffer backwards (R4).
H2. The helper is an induction from the front, like W1, with a map in place of the number. Load
    is W2: one invariant says that no store from i on goes to a, the other that the stores not
    scanned yet, applied to memory, give the same value at a as the whole view. In each pass, split
    the slice (R5) and call the helper on it. State the second invariant at the key a only (R6).
H3. lemma {:induction false} ApplySnoc(m: map<Addr, int>, buf: seq<W>, w: W)
      requires Full(m)
      ensures Apply(m, buf + [w]) == Apply(m, buf)[w.a := w.v]
      decreases |buf|
    Load: for i := |c.buf| downto 0
      invariant forall j :: i <= j < |c.buf| ==> c.buf[j].a != a
      invariant Apply(c.mem, c.buf[..i])[a] == View(c)[a]
*/

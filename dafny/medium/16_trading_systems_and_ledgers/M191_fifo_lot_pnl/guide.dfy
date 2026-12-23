/* Guide for M191 (FIFO lots and the PnL identity).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M191_fifo_lot_pnl/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M191` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a print queue, not a position).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
datatypes and field access `j.pages`, sequences and slices `s[1..]`).
*/
module M191Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A print queue, oldest job first. A Job has a number of pages and a rate (price per page, an
  // int). Pages(s) is the number of pages waiting and Fee(s) what printing all of s costs (the
  // sum of rate * pages). Both are HEAD-FIRST: they peel off s[0] and recurse on s[1..]. Both are
  // ghost, like the exercise's sums: specs, invariants and asserts may use them, code may not.
  // Busy(s): every job has at least one page.
  datatype Job = Job(pages: nat, rate: int)

  ghost function Pages(s: seq<Job>): nat {
    if |s| == 0 then 0 else s[0].pages + Pages(s[1..])
  }

  ghost function Fee(s: seq<Job>): int {
    if |s| == 0 then 0 else s[0].rate * s[0].pages + Fee(s[1..])
  }

  predicate Busy(s: seq<Job>) {
    forall k :: 0 <= k < |s| ==> s[k].pages > 0
  }

  // ==== Part R ===============================================================================

  // R1 · a counter's TYPE changes the CONTEXT after the loop. On exit the verifier knows the
  // negated guard, here !(left > 0), that is left <= 0. Only a lower bound turns that into
  // left == 0. An int counter needs the bound as an invariant (the step below). A counter
  // declared `var left: nat := n;` has it for free: a nat is >= 0 at every point, and the step
  // is not needed.
  // (Without a type, Dafny infers one from the uses, and it may pick int.)
  method R1_int(n: nat) returns (c: nat)
    ensures c == n
  {
    c := 0;
    var left: int := n;
    while left > 0
      invariant 0 <= left          // ◀ R1
      invariant c + left == n
    {
      c := c + 1;
      left := left - 1;
    }
    // ? assert left == 0;
  }

  // R2 · a HEAD-FIRST recursive function changes the CONTEXT: the verifier unfolds Pages(s) one
  // element by itself, to s[0].pages + Pages(s[1..]), also on a sequence written [x] + t (whose
  // [1..] it knows is t). The unfolding needs no step (the probes). The step below is the one use
  // that takes a hypothesis: at |s| == 0 the sum unfolds to 0, so a positive total tells it the
  // queue is nonempty, and that is what makes s[0] a legal index.
  lemma R2_unfold(s: seq<Job>, x: Job, t: seq<Job>)
    requires Pages(s) > 0      // ◀ R2
    ensures |s| > 0
  {
    // ? assert Pages(s) == s[0].pages + Pages(s[1..]);
    // ? assert Fee([x] + t) == x.rate * x.pages + Fee(t);
    // ? assert ([x] + t)[1..] == t;
  }

  // R3 · termination changes the GOAL LIST: it adds the proof that the loop terminates. For
  // `while left > 0` Dafny guesses `decreases left` and must prove that every pass makes left
  // smaller (it stays >= 0: it is a nat). A pass that takes off j.pages lowers it only if
  // j.pages > 0: with a 0-page job the loop could run forever.
  // In a loop over a queue, the same fact comes from an invariant such as Busy(r).
  method R3_term(j: Job, n: nat) returns (count: nat)
    requires j.pages > 0      // ◀ R3
  {
    var left: nat := n;
    count := 0;
    while left > 0
    {
      if j.pages <= left {
        left := left - j.pages;
      } else {
        left := 0;
      }
      count := count + 1;
    }
  }

  // R4 · a CONSERVED-QUANTITY invariant changes the GOAL LIST. When a loop moves value from one
  // place to another, state that the total is unchanged: here what is billed plus what is still
  // queued is the bill for the whole queue. It holds at the start (nothing billed, r == s), each
  // pass moves one job's fee across (Fee(r) unfolds by R2), and at the end Fee(r) == 0 leaves the
  // postcondition. The billing is done by code; the ghost Fee appears only in the invariant.
  method R4_bill(s: seq<Job>) returns (billed: int)
    ensures billed == Fee(s)
  {
    billed := 0;
    var r := s;
    while |r| > 0
      invariant billed + Fee(r) == Fee(s)    // ◀ R4
    {
      billed := billed + r[0].rate * r[0].pages;
      r := r[1..];
    }
    // ? assert Fee(r) == 0;
  }

  // R5 · a recursive lemma call whose other argument CHANGES changes the CONTEXT: the call adds
  // its ensures, at the arguments given, to what is known. Here the statement about s[1..] is
  // true at a different accumulator: acc plus the first job's fee. The call with that value is
  // the induction hypothesis; with acc unchanged it states a fact about the wrong total. The
  // lemma is {:induction false}, so Dafny does not look for the induction by itself.
  ghost function BillFrom(s: seq<Job>, acc: int): int {
    if |s| == 0 then acc else BillFrom(s[1..], acc + s[0].rate * s[0].pages)
  }

  lemma {:induction false} R5_acc(s: seq<Job>, acc: int)
    ensures BillFrom(s, acc) == acc + Fee(s)
  {
    if |s| > 0 {
      // ? assert BillFrom(s, acc) == BillFrom(s[1..], acc + s[0].rate * s[0].pages);
      R5_acc(s[1..], acc + s[0].rate * s[0].pages);   // ◀ R5
    }
  }

  // R6 · a SEQUENCE EQUALITY assert changes the CONTEXT. Appending x at the END of a head-first
  // sum needs an induction: the call speaks of s[1..] + [x], while Fee(s + [x]) unfolds to
  // Fee((s + [x])[1..]). The two sequences have the same elements, but the verifier does not try
  // that equality by itself. Asserting it makes the verifier compare them element by element, and
  // then the two Fee terms are the same term.
  lemma {:induction false} R6_append(s: seq<Job>, x: Job)
    ensures Fee(s + [x]) == Fee(s) + x.rate * x.pages
  {
    if |s| > 0 {
      // ? assert Fee(s + [x]) == s[0].rate * s[0].pages + Fee((s + [x])[1..]);
      R6_append(s[1..], x);                   // ◀ R6
      // ? assert Fee(s + [x]) == s[0].rate * s[0].pages + Fee(s[1..] + [x]);
      assert (s + [x])[1..] == s[1..] + [x];  // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4: print whole jobs from the front while the next one fits in a page budget.
  // A nat budget counter (R1), the front job unfolds the sums (R2), and two conserved quantities
  // (R4): pages printed plus pages queued, and fee billed plus fee queued. Busy(r) is an invariant
  // too, for the ensures Busy(r). Whole jobs only, so the budget need not be used up: the probe
  // after the loop fails.
  method W1_print(s: seq<Job>, budget: nat) returns (r: seq<Job>, billed: int, used: nat)
    requires Busy(s)
    ensures Busy(r)
    ensures used + Pages(r) == Pages(s)
    ensures billed + Fee(r) == Fee(s)
    ensures used <= budget
  {
    r := s;
    billed := 0;
    used := 0;
    var left: nat := budget;
    while left > 0 && |r| > 0 && r[0].pages <= left
      invariant Busy(r)                             // ◀ W1
      invariant used + Pages(r) == Pages(s)         // ◀ W1
      invariant billed + Fee(r) == Fee(s)           // ◀ W1
      invariant used + left == budget               // ◀ W1
    {
      billed := billed + r[0].rate * r[0].pages;
      used := used + r[0].pages;
      left := left - r[0].pages;
      r := r[1..];
    }
    // ? assert used == budget;
  }

  // W2 · R5 + a precondition + products: what a queue owes with a surcharge of c per page,
  // Owed(s, c), the sum of (rate + c) * pages. The lemma's extra argument, waiting, is pinned by
  // a precondition: it is the page count Pages(s). For s[1..] that precondition holds at a
  // DIFFERENT waiting, the first job's pages taken off, and the recursive call must pass that
  // value (R5). With waiting unchanged the call's precondition cannot be proved (the probe). The
  // products (rate + c) * pages and c * waiting, with waiting = pages + Pages(s[1..]), need no
  // step here: the verifier multiplies them out by itself.
  ghost function Owed(s: seq<Job>, c: int): int {
    if |s| == 0 then 0 else (s[0].rate + c) * s[0].pages + Owed(s[1..], c)
  }

  lemma {:induction false} W2_surcharge(s: seq<Job>, waiting: int, c: int)
    requires waiting == Pages(s)
    ensures Fee(s) + c * waiting == Owed(s, c)
  {
    if |s| > 0 {
      // ? W2_surcharge(s[1..], waiting, c);
      W2_surcharge(s[1..], waiting - s[0].pages, c);   // ◀ W2
    }
  }
}

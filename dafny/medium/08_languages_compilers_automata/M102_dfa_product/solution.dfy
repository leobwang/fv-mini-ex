// M102 | Product construction: intersection and union | 8-12 min | DFA, product construction, tuples, lambdas, generalized induction, generic lemmas
// GOAL
//   A DFA (deterministic finite automaton) over states S has a total transition function delta
//   (state and character to the next state), a start state and an acceptance test acc. Run(d, q, w)
//   is the state d reaches from q after reading the word w, first character first, and d accepts w,
//   Accepts(d, w), when acc holds of Run(d, d.start, w). Write Product(a, b, both): one DFA whose
//   states are pairs (p, q), p a state of a and q a state of b, that runs a and b side by side. With
//   both = true it accepts exactly the words both a and b accept (intersection); with both = false,
//   the words a or b accepts (union). Prove it in ProductCorrect. DFA is declared DFA<!S> because S
//   appears left of an arrow in delta's type ((S, char) -> S); Dafny rejects a plain <S> there.
//   ProductCorrect carries {:induction false}, which turns off Dafny's automatic induction, as on
//   every automaton lemma of this topic; here that induction would not find the proof anyway. You
//   will need one lemma of your own (the SKELETON says which).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · Product
  1. A state of the product is a pair (p, q) of type (S, T). Build the result with the
     constructor, three fields: DFA(delta, start, acc).                                       R1
  2. delta: a lambda from a pair and a character to a pair. Each component moves with its own
     automaton on the same character. Give the pair parameter its type, (pq: (S, T), c: char),
     and read the components with pq.0 and pq.1.                                              R1, R2
  3. start: the pair of the two start states.                                                 R1
  4. acc: a lambda on a pair: both components accept when both is true, at least one when it
     is false.                                                                                R2
  Checkpoints. The delta lambda written (pq, c) => …, without the type: two errors before
  verification, "type of the receiver is not fully determined at this program point", at
  pq.0 and at pq.1 (the acc lambda without its type: four, one per pq.0 or pq.1 in it). An acc
  that tests a.acc(pq.0) && b.acc(pq.1) whatever both is: one error, "a postcondition could
  not be proved on this return path", at ProductCorrect's opening brace, related location its
  second ensures (the union). A delta that moves only the first component (pq.1 unchanged):
  one error of that kind in your helper lemma (ProductCorrect's SKELETON, step 2), at its
  if |w| > 0 branch.
*/

// BEGIN SPEC
datatype DFA<!S> = DFA(delta: (S, char) -> S, start: S, acc: S -> bool)

function Run<S>(d: DFA<S>, q: S, w: seq<char>): S
  decreases |w|
{
  if |w| == 0 then q else Run(d, d.delta(q, w[0]), w[1..])
}

predicate Accepts<S>(d: DFA<S>, w: seq<char>)
{
  d.acc(Run(d, d.start, w))
}

function Product<S, T>(a: DFA<S>, b: DFA<T>, both: bool): DFA<(S, T)>
// END SPEC
{
  DFA((pq: (S, T), c: char) => (a.delta(pq.0, c), b.delta(pq.1, c)),
      (a.start, b.start),
      (pq: (S, T)) => if both then a.acc(pq.0) && b.acc(pq.1) else a.acc(pq.0) || b.acc(pq.1))
}

// WHY: ProductCorrect only speaks of the start pair; induction needs the run from ANY pair.
lemma {:induction false} ProdRun<S, T>(a: DFA<S>, b: DFA<T>, both: bool, p: S, q: T, w: seq<char>)
  ensures Run(Product(a, b, both), (p, q), w) == (Run(a, p, w), Run(b, q, w))
{
  if |w| > 0 {
    ProdRun(a, b, both, a.delta(p, w[0]), b.delta(q, w[0]), w[1..]);
  }
}

/* SKELETON · ProductCorrect
  1. ProductCorrect is about runs from the start pair (a.start, b.start). An induction on w
     moves the start: for states p: S and q: T, Run(Product(a, b, both), (p, q), w) unfolds to
     a run on w[1..] from the pair after w[0], so a statement about the start pair alone is too
     weak to be its own hypothesis. Generalize: state the fact from ANY pair of states, prove
     that, then use it at the start pair.                                                     R3
  2. The helper lemma, outside the spec regions (after Product's body, before this SKELETON;
     Dafny ignores declaration order). A generic lemma <S, T> over a, b, any both, any p: S and
     q: T, and w: running Product(a, b, both) from (p, q) on w gives the pair of the two runs,
     (Run(a, p, w), Run(b, q, w)). Its proof has RunAppend's shape (E101): if |w| > 0, call it
     on w[1..] from the pair after w[0], each component moved by its own delta.               R3, W1
  3. ProductCorrect: call the helper at the start pair, once with both = true and once with
     both = false. Accepts, Product and the acc lambda then unfold by themselves.             R3, W2
  Checkpoints. An empty body: two errors, "a postcondition could not be proved on this return
  path", at the opening brace, related locations the two ensures. Only the call with true: one
  error there, related location the second ensures. ProductCorrect calling itself on w[1..]
  under if |w| > 0: two errors at that branch. The helper stated only from (a.start, b.start),
  calling itself on w[1..]: one error at its if |w| > 0 branch (the hypothesis is again about
  the start pair). The helper's call from (p, q) instead of the moved pair: the same error. The
  helper with an empty body: one error at its opening brace, with or without
  {:induction false} (Dafny's own induction does not prove it).
*/

// BEGIN SPEC
lemma {:induction false} ProductCorrect<S, T>(a: DFA<S>, b: DFA<T>, w: seq<char>)
  ensures Accepts(Product(a, b, true), w) <==> Accepts(a, w) && Accepts(b, w)
  ensures Accepts(Product(a, b, false), w) <==> Accepts(a, w) || Accepts(b, w)
// END SPEC
{
  ProdRun(a, b, true, a.start, b.start, w);
  ProdRun(a, b, false, a.start, b.start, w);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The product's state is a pair (R1); its delta and acc are lambdas over that pair (R2). The
    lemma needs a stronger statement than itself: from any pair of states, not only the start
    pair (R3).
H2. Helper: a generic lemma about Run(Product(a, b, both), (p, q), w), proved with W1's shape
    (call it from the pair after w[0]); ProductCorrect calls it at the start pair, as R3's and
    W2's last lemmas call their general versions, once per value of both.
H3. delta:  (pq: (S, T), c: char) => (a.delta(pq.0, c), b.delta(pq.1, c))
    helper: lemma {:induction false} ProdRun<S, T>(a: DFA<S>, b: DFA<T>, both: bool, p: S, q: T, w: seq<char>)
              ensures Run(Product(a, b, both), (p, q), w) == (Run(a, p, w), Run(b, q, w))
            { if |w| > 0 { ProdRun(a, b, both, a.delta(p, w[0]), b.delta(q, w[0]), w[1..]); } }
    ProductCorrect: ProdRun(a, b, true, a.start, b.start, w); and the same with false.
*/

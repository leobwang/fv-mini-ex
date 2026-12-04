/* Guide for M137 (Quorum reads see completed writes).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M137_quorum_register_reads_see_writes/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M137` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no replicas, no messages, no
reads or writes).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sets and maps, `exists`/`forall`, `:|`).
*/
module M137Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A week has 7 days, 0 .. 6. temp[d] is day d's temperature. Most(w): the set of days w holds
  // more than half the week (at least 4 days). Two such sets share a day: CommonDay returns one.
  // It is given and proved (SizeMono says a subset is no larger; the verifier never counts).
  type Day = i: int | 0 <= i < 7

  ghost predicate Most(w: set<Day>) { 2 * |w| > 7 }

  lemma SizeMono(u: set<Day>, w: set<Day>)
    requires u <= w
    ensures |u| <= |w|
  {
    if u != {} {
      var d :| d in u;
      SizeMono(u - {d}, w - {d});
    }
  }

  lemma CommonDay(w1: set<Day>, w2: set<Day>) returns (d: Day)
    requires Most(w1) && Most(w2)
    ensures d in w1 && d in w2
  {
    SizeMono(w1 + w2, {0, 1, 2, 3, 4, 5, 6});
    d :| d in w1 && d in w2;
  }

  // A running total: xs is a list of numbers and total should be their sum. Sum peels off the
  // FIRST element, so Sum(xs + [v]) == Sum(xs) + v takes an induction: SumAppend, given and
  // proved. A two-step machine on it: Push(v) appends v and adds it to total; Clear empties both.
  // PushKeeps (given) says a Push keeps Good; the verifier does not see that by itself.
  ghost function Sum(xs: seq<int>): int { if |xs| == 0 then 0 else xs[0] + Sum(xs[1..]) }

  lemma {:induction false} SumAppend(xs: seq<int>, v: int)
    ensures Sum(xs + [v]) == Sum(xs) + v
  {
    if |xs| > 0 {
      assert (xs + [v])[1..] == xs[1..] + [v];
      SumAppend(xs[1..], v);
    }
  }

  datatype Acc = Acc(xs: seq<int>, total: int)

  ghost predicate Good(a: Acc) { a.total == Sum(a.xs) }

  ghost predicate Push(a: Acc, a': Acc, v: int) { a' == Acc(a.xs + [v], a.total + v) }

  ghost predicate Clear(a: Acc, a': Acc) { a' == Acc([], 0) }

  ghost predicate Step(a: Acc, a': Acc)
  {
    || (exists v: int :: Push(a, a', v))
    || Clear(a, a')
  }

  lemma PushKeeps(a: Acc, a': Acc, v: int)
    requires Good(a) && Push(a, a', v)
    ensures Good(a')
  {
    SumAppend(a.xs, v);
  }

  // ==== Part R ===============================================================================

  // R1 · `if k in m { … m[k] … }` changes the CONTEXT inside the branch: k in m is known there.
  // A map lookup m[k] is allowed only where the verifier knows k in m; anywhere else Dafny
  // rejects it ("element might not be in domain", the probe). The case k !in m, after the if,
  // needs its own reason: here the ensures says nothing then.
  lemma R1_lookup(m: map<int, set<Day>>, k: int) returns (w: set<Day>)
    ensures k in m ==> w == m[k]
  {
    w := {};
    // ? w := m[k];
    if k in m {
      w := m[k];   // ◀ R1
    }
  }

  // R2 · `var d := CommonDay(w1, w2);` (a lemma with an out-parameter) changes the CONTEXT:
  // afterwards d in w1 && d in w2 is known. The verifier never invents a day in both sets; with
  // d named, every `forall x :: x in w1 ==> …` it knows fires at d, so the facts about w1 and
  // about w2 meet at d.
  lemma R2_call(temp: seq<int>, w1: set<Day>, w2: set<Day>, lo: int, hi: int)
    requires |temp| == 7 && Most(w1) && Most(w2)
    requires forall x :: x in w1 ==> temp[x] >= lo
    requires forall x :: x in w2 ==> temp[x] <= hi
    ensures lo <= hi
  {
    // ? assert lo <= hi;
    var d := CommonDay(w1, w2);   // ◀ R2
    // ? assert lo <= temp[d] <= hi;
  }

  // R3 (a recap of M127 and M136) · `if exists v: int :: Push(a, a', v) { var v: int :|
  // Push(a, a', v); PushKeeps(a, a', v); }` changes the GOAL LIST: the Push steps become a goal
  // of their own, with the step's parameter named, and a lemma call there adds its ensures
  // (Good(a')). The steps that need no help (Clear) need no branch at all: no else. A `:|` for
  // v before the `if` fails (the first probe), because Step is only a disjunction there.
  lemma R3_split(a: Acc, a': Acc)
    requires Good(a) && Step(a, a')
    ensures Good(a')
  {
    // ? var v0: int :| Push(a, a', v0);
    if exists v: int :: Push(a, a', v) {
      var v: int :| Push(a, a', v);
      // ? assert Good(a');
      PushKeeps(a, a', v);   // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: rec[t] records, for some thresholds t, a week of mostly warm days: Most of the
  // week, each day in it at least t. w is a week of mostly cool days, each at most hi. Then every
  // recorded threshold is at most hi. Look up rec[k] only under `if k in rec` (R1); there, the
  // day the two weeks share (R2) is both >= k and <= hi.
  lemma W1_bound(rec: map<int, set<Day>>, temp: seq<int>, w: set<Day>, hi: int, k: int)
    requires |temp| == 7
    requires forall t :: t in rec ==> Most(rec[t]) && forall x :: x in rec[t] ==> temp[x] >= t
    requires Most(w) && forall x :: x in w ==> temp[x] <= hi
    ensures k in rec ==> k <= hi
  {
    // ? var d0 := CommonDay(w, rec[k]);
    if k in rec {
      var d := CommonDay(w, rec[k]);   // ◀ W1
    }
  }
}

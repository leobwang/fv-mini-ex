/* Guide for E052 (Lexicographic decreases).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E052_lexicographic_decreases/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E052` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no counter with a column and a row).
Assumed: Dafny basics (recursive functions, `requires`/`ensures`, lemmas, sequences and slices).
*/
module E052Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A countdown that refills from a list: count k down to 0; then take the next number s[0] of the
  // list as the new k, and go on with the rest of the list s[1..]. The number of steps is
  // k + Sum(s), where Sum adds up the list from the front.
  function Sum(s: seq<nat>): nat {
    if |s| == 0 then 0 else s[0] + Sum(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases e1, e2` (a lexicographic tuple) changes the GOAL LIST. At every recursive call
  // the verifier must prove that the tuple got smaller in dictionary order: e1 went down, or e1
  // stayed the same and e2 went down. Each component must also stay at least 0 (automatic for
  // `nat` and lengths). Once e1 goes down, e2 may jump up by any amount. Here the refill call makes
  // k jump up to s[0], but the list gets shorter, so |s| goes first.
  function R1_Total(k: nat, s: seq<nat>): nat
    decreases |s|, k                                       // ◀ R1
  {
    if k > 0 then 1 + R1_Total(k - 1, s)
    else if |s| > 0 then R1_Total(s[0], s[1..])
    else 0
  }

  // R2 · no `decreases` clause: for a function or lemma, Dafny uses the parameters IN ORDER as the
  // tuple. Here that is `decreases s, k` (a sequence shrinks when it becomes a part of itself,
  // as s[1..]), which works because the list is the first parameter. Swap the order of the
  // components, or add them into one number, and the refill call fails: s[0] can be any size.
  function R2_Total(s: seq<nat>, k: nat): nat
    // ? decreases s, k
    // ? decreases k, |s|
    // ? decreases |s| + k
  {
    if k > 0 then 1 + R2_Total(s, k - 1)
    else if |s| > 0 then R2_Total(s[1..], s[0])
    else 0
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 for a lemma. A recursive lemma is checked for termination exactly like a
  // function: its calls must make the tuple smaller, and without a clause the parameters in order
  // (here k, s) are the default. The proof follows R1_Total's own calls, so it needs R1_Total's
  // measure. `{:induction false}` stops Dafny from trying an induction of its own, so the
  // recursive calls are needed.
  lemma {:induction false} W1_total(k: nat, s: seq<nat>)
    ensures R1_Total(k, s) == k + Sum(s)
    decreases |s|, k                                       // ◀ W1
  {
    if k > 0 {
      W1_total(k - 1, s);                                  // ◀ W1
      // ? W1_total(k - 1, s + [1]);
    } else if |s| > 0 {
      W1_total(s[0], s[1..]);                              // ◀ W1
      // ? W1_total(k + 100, s[1..]);
    }
  }
}

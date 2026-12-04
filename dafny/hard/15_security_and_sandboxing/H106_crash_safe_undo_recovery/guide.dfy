/* Guide for H106 (Crash-safe patch rollback).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/15_security_and_sandboxing/H106_crash_safe_undo_recovery/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H106` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a set of enabled flags in
place of a file tree, so no map comprehension is needed there).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive ghost functions, sequences and
slices, sets and maps), and M177: map update and removal, a cons lemma that bridges a
front-first log and a back-first rollback, and induction on a front-recursive function that
returns a pair, under `{:induction false}`.
*/
module H106Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The state is a set<int> of enabled flags. A Flip turns flag k on or off; its undo record
  // Was(k, on) is the before-image: was k on? Play(s0, fs) does the flips oldest first and
  // builds its log front-first; Unplay(s, log) undoes the records newest first. Keys(log) is
  // the set of flags log has a record for. UnplayCons is M177's bridge for these objects.
  datatype Flip = On(k: int) | Off(k: int)
  datatype Was = Was(k: int, on: bool)

  ghost function Do(s: set<int>, f: Flip): set<int>
  {
    match f
    case On(k) => s + {k}
    case Off(k) => s - {k}
  }

  ghost function Before(s: set<int>, f: Flip): Was
  {
    Was(f.k, f.k in s)
  }

  ghost function Back(s: set<int>, w: Was): set<int>
  {
    if w.on then s + {w.k} else s - {w.k}
  }

  ghost function Play(s0: set<int>, fs: seq<Flip>): (set<int>, seq<Was>)
    decreases |fs|
  {
    if |fs| == 0 then (s0, [])
    else
      var rest := Play(Do(s0, fs[0]), fs[1..]);
      (rest.0, [Before(s0, fs[0])] + rest.1)
  }

  ghost function Unplay(s: set<int>, log: seq<Was>): set<int>
    decreases |log|
  {
    if |log| == 0 then s else Unplay(Back(s, log[|log| - 1]), log[..|log| - 1])
  }

  ghost function Keys(log: seq<Was>): set<int>
  {
    set w | w in log :: w.k
  }

  lemma {:induction false} UnplayCons(s: set<int>, w: Was, log: seq<Was>)
    ensures Unplay(s, [w] + log) == Back(Unplay(s, log), w)
    decreases |log|
  {
    if |log| > 0 {
      assert ([w] + log)[..|log|] == [w] + log[..|log| - 1];
      UnplayCons(Back(s, log[|log| - 1]), w, log[..|log| - 1]);
    }
  }

  // SameOff(a, b, K): a and b agree on every flag outside K. Its forall ranges over all ints,
  // so it is a ghost predicate.
  ghost predicate SameOff(a: set<int>, b: set<int>, K: set<int>)
  {
    forall k :: k !in K ==> (k in a <==> k in b)
  }

  // ==== Part R ===============================================================================

  // R1 · a map comprehension `map k | k in A :: e` changes the CONTEXT: k is a key of the
  // result exactly when k is in A, and its value is e. Dafny accepts it only when the keys
  // range over a set it can see is finite: build A from sets you have, with + (union),
  // * (intersection) and - (difference) of m.Keys and other finite sets. Map equality is then
  // checked key by key with no step, here: keeping the keys in K changes nothing when every key
  // of m is in K. Drop the requires and the ensures is false.
  ghost function Keep(m: map<int, int>, K: set<int>): map<int, int>
  {
    map k | k in m.Keys * K :: m[k]
  }

  lemma R1_keep_all(m: map<int, int>, K: set<int>)
    requires m.Keys <= K        // ◀ R1
    ensures Keep(m, K) == m
  {
  }

  lemma R1_maps(m: map<int, int>, K: set<int>)
  {
    var r := Keep(m, K);
    // ? assert forall k :: k in r <==> k in m && k in K;
    // ? assert forall k :: k in r ==> r[k] == m[k];
    // ? assert r == m;
  }

  // R2 · a set comprehension over the MEMBERS of a sequence, `set w | w in log :: w.k`,
  // changes the CONTEXT with no step: Dafny knows how `in` behaves on [w] + log, log + [w],
  // log[..n] and log[n..], so the keys of a log with one record added, and the keys of a part of
  // a log, are known. The same set written over INDICES, `set i | 0 <= i < |log| :: log[i].k`
  // (KeysAt), needs a witness index for each member of [w] + log (E121); the probes show it.
  ghost function KeysAt(log: seq<Was>): set<int>
  {
    set i | 0 <= i < |log| :: log[i].k
  }

  lemma R2_keys(w: Was, log: seq<Was>, n: nat)
    requires n <= |log|
  {
    // ? assert Keys([w] + log) == {w.k} + Keys(log);
    // ? assert Keys(log + [w]) == Keys(log) + {w.k};
    // ? assert Keys(log[n..]) <= Keys(log);
    // ? assert Keys(log[..n]) <= Keys(log);
    // ? assert KeysAt([w] + log) == {w.k} + KeysAt(log);
  }

  // R3 · `var n :| P(n);` changes the CONTEXT: it takes a value for which P holds and names it.
  // A predicate in the requires whose body is `exists n :: P(n)` gives nothing until you name
  // its witness: copy the body after `:|`, with the bound check on n first (the slice fs[..n]
  // needs it). Afterwards P(n) is known and a lemma can be called at the named value: the step.
  ghost predicate Logged(fs: seq<Flip>, log: seq<Was>)
  {
    exists n :: 0 <= n <= |fs| && log == Play({}, fs[..n]).1
  }

  lemma {:induction false} PlayLen(s0: set<int>, fs: seq<Flip>)
    ensures |Play(s0, fs).1| == |fs|
    decreases |fs|
  {
    if |fs| > 0 {
      PlayLen(Do(s0, fs[0]), fs[1..]);
    }
  }

  lemma R3_witness(fs: seq<Flip>, log: seq<Was>)
    requires Logged(fs, log)
    ensures |log| <= |fs|
  {
    var n :| 0 <= n <= |fs| && log == Play({}, fs[..n]).1;
    // ? assert log == Play({}, fs[..n]).1;
    // ? assert |log| <= |fs|;
    PlayLen({}, fs[..n]);    // ◀ R3
  }

  // R4 · a record APPENDED at the end is the newest, and a rollback that peels off the last
  // record undoes it first: Unplay(s, log + [w]) unfolds to Unplay(Back(s, w), log) with no step
  // (the CONTEXT already has it). A record put in FRONT is undone last instead (UnplayCons).
  lemma R4_newest(s: set<int>, log: seq<Was>, w: Was)
  {
    // ? assert Unplay(s, log + [w]) == Unplay(Back(s, w), log);
    // ? assert Unplay(s, [w] + log) == Unplay(Back(s, w), log);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + M177: undoing Play's log from ANY set s. Every flag the log touches gets the
  // value it had in s0, and every other flag keeps its value in s. Induction on fs: UnplayCons
  // at the recursive Play result, then the induction hypothesis at the SAME s (only the start
  // s0 moves on, to Do(s0, fs[0])). The keys of [record] + log need no step (R2).
  lemma {:induction false} W1_unplay_any(s0: set<int>, fs: seq<Flip>, s: set<int>)
    ensures Unplay(s, Play(s0, fs).1) == (s - Keys(Play(s0, fs).1)) + (s0 * Keys(Play(s0, fs).1))
    decreases |fs|
  {
    if |fs| > 0 {
      var rest := Play(Do(s0, fs[0]), fs[1..]);
      UnplayCons(s, Before(s0, fs[0]), rest.1);               // ◀ W1
      W1_unplay_any(Do(s0, fs[0]), fs[1..], s);               // ◀ W1
    }
  }

  // W2 · R2 + an induction from the back: an Unplay changes no flag outside the keys of its
  // log. Unplay peels off the last record, so the recursive call is at the state after that
  // record and the log without it.
  lemma {:induction false} W2_unplay_off(s: set<int>, log: seq<Was>)
    ensures SameOff(Unplay(s, log), s, Keys(log))
    decreases |log|
  {
    if |log| > 0 {
      W2_unplay_off(Back(s, log[|log| - 1]), log[..|log| - 1]);   // ◀ W2
    }
  }

  // W3 · W2 + R2: a fold over arbitrary restart points keeps "agrees with s0 outside the keys
  // of log". Retry(s, log, cs) undoes the newest c records of log for each c in cs, one c after
  // another. Induction on cs: W2 at the part of log that was undone, then the induction
  // hypothesis at the state it left. That part's keys are among log's (R2).
  ghost function Retry(s: set<int>, log: seq<Was>, cs: seq<nat>): set<int>
    requires forall t | 0 <= t < |cs| :: cs[t] <= |log|
    decreases |cs|
  {
    if |cs| == 0 then s else Retry(Unplay(s, log[|log| - cs[0]..]), log, cs[1..])
  }

  lemma {:induction false} W3_retry_keeps(s0: set<int>, log: seq<Was>, s: set<int>, cs: seq<nat>)
    requires forall t | 0 <= t < |cs| :: cs[t] <= |log|
    requires SameOff(s, s0, Keys(log))
    ensures SameOff(Retry(s, log, cs), s0, Keys(log))
    decreases |cs|
  {
    if |cs| > 0 {
      W2_unplay_off(s, log[|log| - cs[0]..]);                          // ◀ W3
      W3_retry_keeps(s0, log, Unplay(s, log[|log| - cs[0]..]), cs[1..]);  // ◀ W3
    }
  }
}

// H023 | Editor with an undo log | 45-90 min | Ghost<Seq<Seq<u8>>> field, well_formed over the whole history, Vec<enum> log, match, Vec::pop, =~=, triggers, mod privacy
// GOAL
//   `mod editor` holds a Doc: its text (a Vec<u8> of bytes), an undo log (a Vec of Edit entries)
//   and a ghost history (spec-only state, never compiled). The view d@ is the text. d.history() is
//   the undo stack of versions: the texts undo can still go back to, oldest first, ending with d@
//   (an edit pushes the new version, undo pops the newest; it is not a record of every version
//   ever seen). An Edit stores what undoes one step: Appended (drop the last byte), Deleted(c)
//   (push byte c back), Set(i, c) (put byte c back at index i). undo_step(s, e) is that inverse
//   applied to a version s, and valid_step(s, e) says it can be applied (s is non-empty for
//   Appended, i < s.len() for Set).
//   Write the body of well_formed (stub: false): the invariant that every method requires and
//   gives back (Style W: a plain spec fn, not a type invariant, so methods may call Vec methods on
//   fields). Implement new, append, delete_last, set and undo: each edit appends the new version
//   to history(); undo restores exactly the previous version and drops the newest one. The spec
//   fns and the client below the module are given and frozen; the client verifies from the
//   contracts alone.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   well_formed and each method below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · well_formed
  The invariant ties the three fields together; the methods' contracts speak only of d@ and
  history() (R2). One `&&&` conjunct per role:
    a. the counts line up: one history entry per log entry, plus the first version               R2
    b. the newest version is the text (the link from the ghost history to the exec state)        R2
    c. every log entry k can be applied to version k + 1, so undo's pop and set are in range    R2, R3
    d. undoing log entry k from version k + 1 gives version k, so undo restores the right text  R2, R3
  c and d are each a `forall|k: int| 0 <= k < … ==> …` over the log. Its trigger (R3) decides
  where the verifier uses it. With the history entry `…[k + 1]` marked #[trigger] (as H3 does),
  undo must name the last index in that shape: the milestone lemma_last_entry. With the log
  entry `…[k]` marked instead, log.last() fires it by itself and the lemma can be deleted.
  Writing no #[trigger] at all is that second case: Verus then picks `self.log@[k]` for both
  foralls, silently (pass --triggers to see the choice). Both verify; mark `…[k + 1]` if you want
  to practise R3. Pushing a new version keeps such a forall for the old entries by itself; only
  the new entry needs work (R2, R4).
  Checkpoints (measured with the solution's methods and milestones). With the stub's false:
  "postcondition not satisfied" on new's `d.well_formed()` and nothing else (false makes every
  method's requires false). On the untouched stub ./check shows 3 errors in 2 functions
  ("6 verified, 2 errors" counts functions): new's `d.well_formed()` and `d.history() == …`
  (its stub body still has Ghost(Seq::empty())), and apply_inverse's
  `final(text)@ == undo_step(old(text)@, e)`, since that milestone's body is still empty and its
  requires does not mention well_formed. The tree under new's `d.well_formed()` then marks
  `d.history() =~= …` ✔: a ✔ next to a clause that is reported as a separate error is not
  reliable; trust the error.
  Without a: "postcondition not satisfied" on `final(self).well_formed()`
  in all four editing methods, on undo's `b == (old(self).history().len() > 1)`, on
  lemma_last_entry's second clause, and "assertion failed" in its body. Without b: the same
  postcondition in append, delete_last and set, and the assertion in lemma_last_entry. Without c:
  only lemma_last_entry's `valid_step(…)` clause fails; without d, only its `undo_step(…)` clause.
*/
// BEGIN SPEC
mod editor {
    use vstd::prelude::*;

    enum Edit {
        Appended,
        Deleted(u8),
        Set(usize, u8),
    }

    spec fn valid_step(s: Seq<u8>, e: Edit) -> bool {
        match e {
            Edit::Appended => s.len() > 0,
            Edit::Deleted(_) => true,
            Edit::Set(i, _) => i < s.len(),
        }
    }

    spec fn undo_step(s: Seq<u8>, e: Edit) -> Seq<u8> {
        match e {
            Edit::Appended => s.drop_last(),
            Edit::Deleted(c) => s.push(c),
            Edit::Set(i, c) => s.update(i as int, c),
        }
    }

    pub struct Doc {
        text: Vec<u8>,
        log: Vec<Edit>,
        hist: Ghost<Seq<Seq<u8>>>,
    }

    impl View for Doc {
        type V = Seq<u8>;

        closed spec fn view(&self) -> Seq<u8> {
            self.text@
        }
    }

    impl Doc {
        pub closed spec fn history(self) -> Seq<Seq<u8>> {
            self.hist@
        }

        pub closed spec fn well_formed(self) -> bool
// END SPEC
        {
            &&& self.hist@.len() == self.log@.len() + 1
            &&& self.hist@.last() == self.text@
            &&& forall|k: int| 0 <= k < self.log@.len() ==> valid_step(#[trigger] self.hist@[k + 1], self.log@[k])
            &&& forall|k: int| 0 <= k < self.log@.len() ==> undo_step(#[trigger] self.hist@[k + 1], self.log@[k]) == self.hist@[k]
        }

        /* SKELETON · new
          1. An empty text, an empty log, and a history holding one version, the empty text (R1).
             Build that Seq with Seq::empty().push(Seq::empty()): seq![…] inside Ghost(…) is
             rejected ("unexpected ghost block attribute").
          Checkpoint. With the stub's history Ghost(Seq::empty()): "postcondition not satisfied" on
          `d.well_formed()` (✘ on conjunct a) and on `d.history() == seq![Seq::<u8>::empty()]`.
        */
// BEGIN SPEC
        pub fn new() -> (d: Doc)
            ensures
                d.well_formed(),
                d@ == Seq::<u8>::empty(),
                d.history() == seq![Seq::<u8>::empty()],
// END SPEC
        {
            Doc { text: Vec::new(), log: Vec::new(), hist: Ghost(Seq::empty().push(Seq::empty())) }
        }

        /* SKELETON · append
          1. Push c onto the text, and push the Edit that undoes it onto the log.
          2. Show the verifier that undoing that Edit from the new text gives the old text: the
             equality sits inside well_formed (conjunct d), so state it with =~= (R4). Use
             old(self) for the old text.
          3. Record the new version: assign the ghost field its old value with the text pushed (R1).
          Checkpoints. Without step 2: "postcondition not satisfied" on `final(self).well_formed()`,
          ✘ on conjunct d. Without step 3: the same postcondition (✘ on conjunct a) and
          `final(self).history() == old(self).history().push(final(self)@)`.
        */
// BEGIN SPEC
        pub fn append(&mut self, c: u8)
            requires
                old(self).well_formed(),
            ensures
                final(self).well_formed(),
                final(self)@ == old(self)@.push(c),
                final(self).history() == old(self).history().push(final(self)@),
// END SPEC
        {
            self.text.push(c);
            self.log.push(Edit::Appended);
            proof {
                assert(self.text@.drop_last() =~= old(self).text@);
            }
            self.hist = Ghost(self.hist@.push(self.text@));
        }

        /* SKELETON · delete_last
          1. Pop the text and match the Option it returns (R5). None: the text was empty; return
             None and change nothing else.
          2. Some(c): log the Edit that puts c back, then the =~= step (R4): pushing c back onto
             the new text gives the old text. Then record the new version (R1), and return
             Some(c). W1 is the same order on other objects.
          Checkpoints. Without the =~= step: "postcondition not satisfied" on
          `final(self).well_formed()`, ✘ on conjunct d. Pushing the log entry in the None arm
          too: the same postcondition, ✘ on conjunct a.
        */
// BEGIN SPEC
        pub fn delete_last(&mut self) -> (r: Option<u8>)
            requires
                old(self).well_formed(),
            ensures
                final(self).well_formed(),
                old(self)@.len() == 0 ==> (r is None && final(self)@ == old(self)@
                    && final(self).history() == old(self).history()),
                old(self)@.len() > 0 ==> (r == Some(old(self)@.last()) && final(self)@
                    == old(self)@.drop_last() && final(self).history() == old(self).history().push(
                    final(self)@)),
// END SPEC
        {
            match self.text.pop() {
                None => None,
                Some(c) => {
                    self.log.push(Edit::Deleted(c));
                    proof {
                        assert(self.text@.push(c) =~= old(self).text@);
                    }
                    self.hist = Ghost(self.hist@.push(self.text@));
                    Some(c)
                },
            }
        }

        /* SKELETON · set
          1. Read the byte at i BEFORE you overwrite it: the log entry must put the old byte back.
          2. Write c at i with Vec::set, then log Set(i, old byte).
          3. The =~= step (R4): updating the new text at i with the old byte gives the old text.
          4. Record the new version (R1).
          Checkpoints. Without step 3: "postcondition not satisfied" on `final(self).well_formed()`,
          ✘ on conjunct d. Reading the byte after the write: "assertion failed" on step 3's assert.
        */
// BEGIN SPEC
        pub fn set(&mut self, i: usize, c: u8)
            requires
                old(self).well_formed(),
                i < old(self)@.len(),
            ensures
                final(self).well_formed(),
                final(self)@ == old(self)@.update(i as int, c),
                final(self).history() == old(self).history().push(final(self)@),
// END SPEC
        {
            // WHY: read the old byte before the write; the log entry must put it back.
            let b = self.text[i];
            self.text.set(i, c);
            self.log.push(Edit::Set(i, b));
            proof {
                assert(self.text@.update(i as int, b) =~= old(self).text@);
            }
            self.hist = Ghost(self.hist@.push(self.text@));
        }

        /* SKELETON · undo
          1. Pop the log and match the Option (R5). None: the log was empty, so (conjunct a) the
             history has one version; return false.
          2. Some(e): get the facts about the popped entry from well_formed at the LAST index:
             the milestone lemma_last_entry, called on old(self) (R3).
          3. Apply e's inverse to the text with the milestone apply_inverse (R6): its requires is
             what step 2 gave.
          4. Drop the newest version from the ghost history (R1) and return true. W2 is steps 1
             and 3 on other objects.
          Milestones. lemma_last_entry: one assert that mentions the history entry after the last
          log index, written exactly in the trigger's shape `…[k + 1]` (R3). apply_inverse: a
          match on e with one Vec call per arm (R6); a bare `text.pop();` is fine there (the
          dropped Option raises nothing), as is `let _ = text.pop();`.
          Checkpoints. Without step 2: "precondition not satisfied" on the apply_inverse call
          (✘ `… .len() > 0` and `i < … .len()`, the two cases valid_step rules out). Calling the
          lemma on self instead of old(self): "precondition not satisfied" on the lemma_last_entry
          call (its `self.well_formed()`), ✘ on conjunct a, since self's log is already one
          shorter; apply_inverse then raises nothing. Without step 4: "postcondition not
          satisfied" on `final(self).well_formed()` and on the `b ==> …` clause. In
          lemma_last_entry, without its assert: both of its postconditions fail.
        */
// BEGIN SPEC
        pub fn undo(&mut self) -> (b: bool)
            requires
                old(self).well_formed(),
            ensures
                final(self).well_formed(),
                b == (old(self).history().len() > 1),
                b ==> final(self)@ == old(self).history()[old(self).history().len() - 2]
                    && final(self).history() == old(self).history().drop_last(),
                !b ==> final(self)@ == old(self)@ && final(self).history() == old(self).history(),
// END SPEC
        {
            match self.log.pop() {
                None => false,
                Some(e) => {
                    proof {
                        old(self).lemma_last_entry();
                    }
                    apply_inverse(&mut self.text, e);
                    self.hist = Ghost(self.hist@.drop_last());
                    true
                },
            }
        }

        // MILESTONE (optional: change or delete)
        // What well_formed says about the newest log entry: it applies to the current text, and
        // undoing it gives the previous version.
        proof fn lemma_last_entry(self)
            requires
                self.well_formed(),
                self.log@.len() > 0,
            ensures
                valid_step(self.text@, self.log@.last()),
                undo_step(self.text@, self.log@.last()) == self.hist@[self.hist@.len() - 2],
        {
            let k = self.log@.len() - 1;
            assert(self.hist@[k + 1] == self.text@);
        }
    }

    // MILESTONE (optional: change or delete)
    // Apply an Edit's inverse to a text in place.
    fn apply_inverse(text: &mut Vec<u8>, e: Edit)
        requires
            valid_step(old(text)@, e),
        ensures
            final(text)@ == undo_step(old(text)@, e),
    {
        match e {
            Edit::Appended => {
                let _ = text.pop();
            },
            Edit::Deleted(c) => {
                text.push(c);
            },
            Edit::Set(i, c) => {
                text.set(i, c);
            },
        }
    }
}

// Given: a client outside the module. It cannot see the fields, the log or well_formed's body; it
// verifies from the contracts of new, append, set, delete_last and undo alone.
// BEGIN SPEC
use editor::Doc;

fn client() {
    let mut d = Doc::new();
    d.append(7);
    d.append(8);
    d.set(0, 9);
    let r = d.delete_last();
    assert(r == Some(8u8));
    let u1 = d.undo();
    let u2 = d.undo();
    assert(u1 && u2);
    assert(d@ =~= seq![7u8, 8u8]);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with well_formed: what must undo know to rebuild the previous version from the log
    alone (R2)? Then each edit is the same three moves: change the text, push its inverse onto the
    log, push the new text onto the ghost history (R1), with one =~= so the verifier sees the
    inverse really gives the old text (R4).
H2. well_formed: the history is one longer than the log, its last entry is the text, and for every
    log index k: valid_step(hist[k + 1], log[k]) and undo_step(hist[k + 1], log[k]) == hist[k],
    with hist[k + 1] as the trigger (R3). set reads the old byte first. undo: match the log's pop
    (R5), call old(self).lemma_last_entry() (R3), apply_inverse (R6), then drop the last version.
H3. well_formed:
      &&& self.hist@.len() == self.log@.len() + 1
      &&& self.hist@.last() == self.text@
      &&& forall|k: int| 0 <= k < self.log@.len() ==> valid_step(#[trigger] self.hist@[k + 1], self.log@[k])
      &&& forall|k: int| 0 <= k < self.log@.len() ==> undo_step(#[trigger] self.hist@[k + 1], self.log@[k]) == self.hist@[k]
    append: push c and Edit::Appended, then
      proof { assert(self.text@.drop_last() =~= old(self).text@); }
      self.hist = Ghost(self.hist@.push(self.text@));
    lemma_last_entry: let k = self.log@.len() - 1; assert(self.hist@[k + 1] == self.text@);
*/

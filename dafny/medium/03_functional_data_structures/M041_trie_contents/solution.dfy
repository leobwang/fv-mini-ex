// M041 | Trie with a Contents set | 15-20 min | datatype nested through a map, set comprehension, map update, assign such that, set extensionality, lemma call in a function body
// GOAL
//   A trie stores a set of strings. In Trie(isEnd, kids), isEnd says whether the path to the node
//   spells a stored word, and kids maps a character c to the subtrie of the words that go on with
//   c. Contents(t) is the set of stored words; Empty() stores none. p <= w says p is a prefix of
//   w, and Completions(t, p) is the stored words with prefix p, each minus p (w[|p|..]). Write
//   Member(t, w) (is w stored?), Insert(t, w) (store w too) and Subtrie(t, p), a trie whose
//   Contents is Completions(t, p) (Empty(), for one, when no word has prefix p). Contents and
//   Completions are ghost, so code walks the trie. A frozen Client checks one small trie.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Member
  1. The empty word: the answer is t.isEnd. "" is in Contents(t) exactly when t.isEnd, and the
     verifier sees that by itself (R2_out's probe `"" in Paths(d)`).                          R2
  2. A nonempty w, first the head/tail step: Contents lists its members in the form [c] + v,
     and the verifier relates w to that form only after it is told w == [w[0]] + w[1..].      R2
  3. Then the branch: if the first character w[0] is in t.kids, ask the subtrie t.kids[w[0]]
     about the rest w[1..]; otherwise the answer is false. The lookup needs the guard
     w[0] in t.kids, and the call on w[1..] meets the frozen `decreases w`.                   R1
  Checkpoints. Without the step of 2: "a postcondition could not be proved on this return
  path", pointing at the recursive call, related location the `<==>` of the ensures. With it,
  both directions of the `<==>` and the branch for a missing w[0] need nothing else.
*/

// BEGIN SPEC
datatype Trie = Trie(isEnd: bool, kids: map<char, Trie>)

ghost function Contents(t: Trie): set<string>
{
  (if t.isEnd then {""} else {}) + (set c, v | c in t.kids && v in Contents(t.kids[c]) :: [c] + v)
}

function Empty(): Trie
{
  Trie(false, map[])
}

function Member(t: Trie, w: string): bool
  decreases w
  ensures Member(t, w) <==> w in Contents(t)
// END SPEC
{
  if |w| == 0 then t.isEnd
  else
    // WHY: Contents builds its members as [c] + v; this puts w in that form.
    assert w == [w[0]] + w[1..];
    if w[0] in t.kids then Member(t.kids[w[0]], w[1..]) else false
}

/* SKELETON · Insert
  1. The empty word: the same kids, with isEnd set.
  2. A nonempty w: take the child under w[0], or Empty() when there is none, insert w[1..]
     into it, and put the result back under w[0] with a map update kids[w[0] := …]. Empty()
     is not smaller than t, which is why the spec says `decreases w`.                         R1
  3. The head/tail step of Member, before the result. After it the set equality needs no
     more steps: the verifier compares the two sets member by member by itself.               R2
  Checkpoints. Without the step of 3: "a postcondition could not be proved on this return
  path", pointing at the Trie(…) built in the nonempty branch, related location the `==` of
  the ensures.
*/

// BEGIN SPEC
function Insert(t: Trie, w: string): Trie
  decreases w
  ensures Contents(Insert(t, w)) == Contents(t) + {w}
// END SPEC
{
  if |w| == 0 then Trie(true, t.kids)
  else
    var sub := if w[0] in t.kids then t.kids[w[0]] else Empty();
    // WHY: the new member w must appear as [c] + v, as in Member.
    assert w == [w[0]] + w[1..];
    Trie(t.isEnd, t.kids[w[0] := Insert(sub, w[1..])])
}

/* SKELETON · Subtrie
  1. The body: p empty gives t itself; a first character p[0] missing from t.kids gives
     Empty(); otherwise go down to t.kids[p[0]] with the rest p[1..]. The first two branches
     need no steps.                                                                           R1
  2. The recursive branch knows Contents(Subtrie(t.kids[p[0]], p[1..])) from the call, which
     is the completions of p[1..] in the child. It needs that set to equal Completions(t, p).
     State that as a helper lemma outside the spec regions, with requires |p| > 0 and
     p[0] in t.kids, and call it in the body before the recursive call.                       R5
  3. The helper proves a set equality one inclusion at a time, with one forall statement
     per direction: forall x | x in A ensures x in B { … }.                               R4, W1
     Child to t: x is v[|p| - 1..] for some v in the child's Contents. Name v with :|. The
       witness on t's side is [p[0]] + v: assert that removing |p| characters from it gives
       x. The verifier then finds the rest by itself.                                         R3
     t to child: name the stored word w with :|, then the head/tail step of Member for w.
       Its first character is p[0], which the verifier knows from p <= w.                 R3, R2
  Checkpoints. Without the helper call: "a postcondition could not be proved on this return
  path", pointing at the recursive call. In the helper, without the witness assert: "possible
  violation of postcondition of forall statement" on the first forall's ensures; without
  the head/tail assert: the same on the second forall's ensures. A helper with an empty
  body: "a postcondition could not be proved on this return path" at its opening brace.
*/

// BEGIN SPEC
ghost function Completions(t: Trie, p: string): set<string>
{
  set w | w in Contents(t) && p <= w :: w[|p|..]
}

function Subtrie(t: Trie, p: string): Trie
  decreases p
  ensures Contents(Subtrie(t, p)) == Completions(t, p)
// END SPEC
{
  if |p| == 0 then t
  else if p[0] !in t.kids then Empty()
  else
    CompletionsStep(t, p);
    Subtrie(t.kids[p[0]], p[1..])
}

lemma CompletionsStep(t: Trie, p: string)
  requires |p| > 0 && p[0] in t.kids
  ensures Completions(t.kids[p[0]], p[1..]) == Completions(t, p)
{
  forall x | x in Completions(t.kids[p[0]], p[1..]) ensures x in Completions(t, p) {
    var v :| v in Contents(t.kids[p[0]]) && p[1..] <= v && x == v[|p| - 1..];
    // WHY: the witness [p[0]] + v must be mentioned, with the slice that turns it into x.
    assert ([p[0]] + v)[|p|..] == x;
  }
  forall x | x in Completions(t, p) ensures x in Completions(t.kids[p[0]], p[1..]) {
    var w :| w in Contents(t) && p <= w && x == w[|p|..];
    // WHY: w is a member of Contents(t) only through the form [c] + v.
    assert w == [w[0]] + w[1..];
  }
}

// BEGIN SPEC
method Client()
{
  var t := Insert(Insert(Insert(Empty(), "to"), "tea"), "ten");
  assert Contents(t) == {"to", "tea", "ten"};
  assert !Member(t, "te");
  assert "to"[1] != "te"[1];  // not needed: it only saves the verifier some work
  assert Contents(Subtrie(t, "te")) == {"a", "n"};
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Apart from "", Contents holds a word only as a term [c] + v. Each proof step tells the
    verifier that the word at hand has that form (R2), or names the v behind a member (R3).
H2. Member and Insert: the natural recursion plus one head/tail assert each (R1, R2). Subtrie: the
    natural recursion plus a helper lemma, called in the body (R5), that proves the two sets of
    completions equal with two forall statements (R4), shaped like W1.
H3. lemma CompletionsStep(t: Trie, p: string)
      requires |p| > 0 && p[0] in t.kids
      ensures Completions(t.kids[p[0]], p[1..]) == Completions(t, p)
    first forall:   var v :| v in Contents(t.kids[p[0]]) && p[1..] <= v && x == v[|p| - 1..];
                    assert ([p[0]] + v)[|p|..] == x;
    second forall:  var w :| w in Contents(t) && p <= w && x == w[|p|..];
                    assert w == [w[0]] + w[1..];
*/

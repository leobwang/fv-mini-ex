# M185 · Order lifecycle over any event stream: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, `match`, datatype update `o.(f := v)`, functions and
predicates, lemmas with `requires`/`ensures`, sequences, slices `s[1..]` and concatenation `a + b`.
The order machine of E125 (`Step`) is given, not rewritten. **New here:** a left fold over an
event stream, induction written as a recursive lemma call under `{:induction false}`, the
`decreases` of a lemma whose state argument changes, extensionality steps for a fold over an
append, a stepping stone for a fold over a sequence display, and combining lemma calls about an
arbitrary prefix and suffix.

**The order model** (the conventions of this topic). Quantities are integer lots (`nat`); there
are no floats. One order is `Ord(qty, cum, st)`: its size `qty`, the lots executed so far `cum`
(FIX CumQty; FIX is the message protocol between brokers and exchanges) and its status `st` (FIX
OrdStatus): `PendingNew`, `New`, `PartiallyFilled`, and the terminal `Filled`, `Canceled`,
`Rejected`. `Step(o, e)` is the frozen exchange semantics from E125. An event the exchange would
never send in that status (a fill after a cancel, an overfill, a cancel after the last fill,
"too late to cancel") is a no-op, not a precondition. So every theorem holds for **every** event
stream, however adversarial. `Run(o, es)` applies the events of `es` one after another, from the
front:

| Stream | `Run(o, es)` |
|---|---|
| `[]` | `o` |
| `[e] + rest` | `Run(Step(o, e), rest)`: the first event happens first |

`Good(o)` is the invariant an exchange's books keep: `0 < qty`, `cum <= qty`, and per status
`PendingNew`/`New`/`Rejected` have `cum == 0`, `PartiallyFilled` has `0 < cum < qty`, `Filled` has
`cum == qty`, and `Canceled` has `cum < qty` (the lots canceled, `qty - cum`, are never executed).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M185` checks that. When one `ensures` fails
on two of its conjuncts (or on two conjuncts of a predicate it uses, such as `Good`), Dafny reports
it once per conjunct; a row lists the clause once.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that point of the lemma (an `if` branch's `{`, or the body's `{`) the context does not give that `ensures` | the missing extensionality step, stepping stone or lemma call |
| Related location: this proposition could not be proved (inside `Good`, or `Terminal`) | the failing goal is `Good(…)` (or `Terminal(…)`); the related location is the conjunct or `match` case that is not known | find which state the goal is about, and which lemma call gives its facts |
| a precondition for this call could not be proved (+ related location `requires Good(o)`) | a lemma is called where its `requires` is not known at the arguments | call the lemma that supplies it first (`RunGood(o, p)` gives `Good(Run(o, p))`) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call does not shrink the default measure (the parameters in order) | `decreases \|es\|` (R2); in the exercise it is given |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `RunGood`

Statement: from a `Good` order, every event stream keeps it `Good`, keeps `qty`, never lowers `cum`,
and a terminal order ignores the whole stream (`Run(o, es) == o`). One `Step` does all of that with
no help: `Step` is given, and the verifier unfolds it and `Good` by itself. What it cannot do
alone is go from one event to a whole stream: that is an induction, and `{:induction false}` says
you write it.

### Induction as a call

**R1 · `{:induction false}` plus a recursive lemma call** changes the **context**. Without the
attribute Dafny tries an induction by itself, and `R1_fits` (like the exercise's `RunGood`)
verifies with an empty body. With it, the lemma's own `ensures` at a smaller argument is known only
where the body calls the lemma: the call is the induction hypothesis. For a fold that carries a
state, call it at the **next** state and the rest of the stream, `R1_fits(Apply(c, ts[0]),
ts[1..])`: that is exactly what `Replay(c, ts)` unfolds to. The call's `requires` at the next
state is a goal (one step keeps it, with no help). Placeholders: the guide's ride card
`Card(cap, used, live)`, taps `Ride | Void`, `Apply` (one tap) and `Replay` (the fold).

| Experiment | Verifier |
|---|---|
| off R1 `R1_fits(Apply(c, ts[0]), ts[1..]);` | ✗ postcondition `ensures Replay(c, ts).cap == c.cap && Replay(c, ts).used <= c.cap` · ✗ postcondition `ensures !c.live ==> Replay(c, ts) == c` |
| probe `assert Apply(c, ts[0]).used <= c.cap;` | ✓ known |

The probe is the point of the entry: one step is known with no help, and the call carries it
along the rest of the stream. In the exercise, the call is the whole body of `RunGood`, inside
`if |es| > 0 { … }`. Calling it at the old state, `RunGood(o, es[1..])`, is a hypothesis about the
wrong order: five postcondition errors, as without the call.

**R2 · `decreases |ts|` on a lemma** changes the **goal list**: every recursive call must make the
measure smaller. With no `decreases` the measure is the parameters in order, `c` first, and the
next state `Apply(c, ts[0])` is not smaller than `c` (it is not a part of `c`). The stream gets
shorter at every call, so its length is the measure. The exercise's lemmas have theirs frozen
(`decreases |es|`, `decreases |a|`); a helper lemma of your own that recurses the same way needs
one too. Placeholders: `R1_fits` above.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|ts\|` | ✗ termination `R1_fits(Apply(c, ts[0]), ts[1..]);` |

## Part 2 · `RunSplit`

Statement: running `a + b` is running `a`, then running `b` from where `a` left the order:
`Run(o, a + b) == Run(Run(o, a), b)`. Induction on `a`, as in Part 1, but `Run(o, a + b)` is about
the sequence `a + b`, and the verifier does not see the pieces of `a + b` by itself.

### Extensionality on an append

**R3 · `assert (a + b)[1..] == a[1..] + b;`** changes the **context**. A fold that peels off the
first element unfolds `F(a + b)` to `(a + b)[0]` and `F((a + b)[1..])`. The verifier knows
`(a + b)[0] == a[0]` (for nonempty `a`), but not that the tail `(a + b)[1..]` is `a[1..] + b`. The
assert makes it compare the two sequences element by element (extensionality); afterwards
`F((a + b)[1..])` is `F(a[1..] + b)`, the form the induction hypothesis talks about. Placeholders:
`Total(xs)`, the sum of `xs`, front first; `a b: seq<int>`, `a` nonempty.

| Experiment | Verifier |
|---|---|
| off R3 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `ensures Total(a + b) == a[0] + Total(a[1..] + b)` |
| probe `assert (a + b)[0] == a[0];` | ✓ known |

**R4 · `assert a + b == b;`** (for an empty `a`) changes the **context**. `Total(a) == 0` (in the
exercise `Run(o, a) == o`) is known from `|a| == 0`, but the verifier does not rewrite `a + b` to
`b` by itself. The assert proves it by extensionality, and afterwards `Total(a + b)` is
`Total(b)`. Placeholders: `a b: seq<int>` with `|a| == 0`.

| Experiment | Verifier |
|---|---|
| off R4 `assert a + b == b;` | ✗ postcondition `ensures Total(a + b) == Total(b)` |
| probe `assert Total(a) == 0;` | ✓ known |

### Worked combination

**W1 · R1 + R3 + R4:** `Total(a + b) == Total(a) + Total(b)`, by induction on `a` under
`{:induction false}`. Base case: R4. Otherwise: R3, then the induction hypothesis on `a[1..]` (R1).
`Total` carries no state, so the call keeps `b` and has no "next state".

| Experiment | Verifier |
|---|---|
| off W1 `assert a + b == b;` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| off W1 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| off W1 `W1_split(a[1..], b);` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |

The first error is reported at `if |a| == 0 {`, the other two at `} else {`: the branch tells you
which case lacks its step. `RunSplit` is W1 with `Run` for `Total`, and one change: the call moves
the order on to the next state, `Step(o, a[0])`, as in R1.

## Part 3 · `RaceAnywhere`

Statement: the fill/cancel race. After any history `p` that leaves the order working, a contra
order that trades `q` lots against it (`q <=` the lots left) and a cancel request arrive
together, and the exchange may process them in either order; any events `sfx` may follow.
Fill first: the order ends terminal with `cum == Run(o, p).cum + q` (if the fill completed it,
the cancel is "too late to cancel"; otherwise the cancel takes the rest).
Cancel first: it ends terminal with `cum == Run(o, p).cum` (the late fill is ignored). This is
the race that hard problem H112 replays with reordered reports on the client side. There is no
induction here: `p` and `sfx` are arbitrary, and the lemmas of Parts 1 and 2 handle them. The
state before the race is `m := Run(o, p)`.

### Unfolding the two race events

**R5 · a stepping-stone assert** changes the **context**. On a sequence display whose elements
are not all constants (`[t1, t2]`; in the exercise `[Fill(q), Cancel]`, because `q` is unknown),
the verifier unfolds the fold one level by itself, from `[t1, t2]` to `[t2]` at the next state,
but not the second level. Asserting the shorter run from the middle state gives it the second
level. Placeholders: a card `c` and two taps `t1 t2`.

| Experiment | Verifier |
|---|---|
| off R5 `assert Replay(Apply(c, t1), [t2]) == Apply(Apply(c, t1), t2);` | ✗ postcondition `ensures Replay(c, [t1, t2]) == Apply(Apply(c, t1), t2)` |
| probe `assert Replay(c, [t1, t2]) == Replay(Apply(c, t1), [t2]);` | ✓ known |
| probe `assert Replay(c, [Ride, Void]) == Apply(Apply(c, Ride), Void);` | ✓ known |

The first probe is the one level the verifier does by itself. The second shows why the guide's
taps are symbolic: a display of constants only unfolds further with no step, so `[Ride, Void]`
would not need R5, while `[Fill(q), Cancel]` does.

### Worked combinations

**W2 · W1 used twice:** two values in the middle of any sequence, `Total(p + [x, y] + s)`. `+`
groups to the left, so `p + [x, y] + s` is `(p + [x, y]) + s`. Split it that way: first at `s`
(`W1_split(p + [x, y], s)`), then `p + [x, y]` at `[x, y]` (`W1_split(p, [x, y])`). A lemma's
`ensures` is about the exact terms it is called on. The literal `Total([x, y])` then needs a
stepping stone (R5), here `Total([y]) == y`.

| Experiment | Verifier |
|---|---|
| off W2 `W1_split(p + [x, y], s);` | ✗ postcondition `ensures Total(p + [x, y] + s) == Total(p) + x + y + Total(s)` |
| off W2 `W1_split(p, [x, y]);` | ✗ postcondition `ensures Total(p + [x, y] + s) == Total(p) + x + y + Total(s)` |
| off W2 `assert Total([y]) == y;` | ✗ postcondition `ensures Total(p + [x, y] + s) == Total(p) + x + y + Total(s)` |
| probe `assert p + [x, y] + s == p + ([x, y] + s);` | ✓ known |

The probe shows that the regrouped sequence is provably the same, when you ask. The verifier
never applies that equation by itself to a lemma call's terms (see Traps). In the exercise the
two calls are `RunSplit(o, p + [Fill(q), Cancel], sfx)` and `RunSplit(o, p, [Fill(q), Cancel])`:
then `Run(o, p + [Fill(q), Cancel] + sfx)` is `Run(Run(m, [Fill(q), Cancel]), sfx)`.

**W3 · R5 + R1:** after any tap `t` and a `Void`, later taps change nothing. R5 computes the card
after the two taps. It is voided, and `R1_fits`'s second `ensures`, called **at that card**, says
the rest of the stream leaves it alone. Its `requires` at that card needs no step: one `Apply`
keeps `used <= cap`. W3 carries `{:induction false}` because Dafny would otherwise prove the
suffix part by its own induction on `s`, and the call would teach nothing.

| Experiment | Verifier |
|---|---|
| off W3 `assert Replay(Apply(c, t), [Void]) == Apply(Apply(c, t), Void);` | ✗ postcondition `ensures Replay(Replay(c, [t, Void]), s) == Apply(Apply(c, t), Void)` · ✗ precondition `requires c.used <= c.cap` |
| off W3 `R1_fits(Replay(c, [t, Void]), s);` | ✗ postcondition `ensures Replay(Replay(c, [t, Void]), s) == Apply(Apply(c, t), Void)` |

Without the stepping stone the card after the two taps is unknown, so even `R1_fits`'s
`requires` fails at it. The exercise does the same with `RunGood(Run(m, [Fill(q), Cancel]), sfx)`.
There the `requires Good(…)` at the terminal state needs `Good(m)` as well, so call
`RunGood(o, p)` once, at the top (W3's `used <= cap` at `c` plays that role here).

## Traps

- **`{:induction false}` is why the empty proof fails.** Without it Dafny proves `RunGood` with
  `{}` by its own induction, and `RunSplit` with only its two extensionality asserts. With it the
  recursive call is the only induction hypothesis there is. Leave it out, and the call itself
  is "not needed".
- **Copying a lemma without the attribute defeats the exercise.** A helper lemma with the same
  statement as `RunGood` but no `{:induction false}` (or with `{:induction}` or
  `{:induction o, es}`) verifies with `{}` (Dafny's own induction), and `RunGood` then verifies
  by calling it. The same goes for a copy of `RunSplit` holding only the two extensionality
  asserts. The checker cannot tell: it reports PASS, and you have skipped the one thing the
  problem teaches. Write the recursive call in the frozen lemma itself.
- **The hypothesis is about the next state.** `Run(o, es)` is `Run(Step(o, es[0]), es[1..])`, so
  the call is `RunGood(Step(o, es[0]), es[1..])`. `RunGood(o, es[1..])` is about the wrong order,
  and the verifier reports five postcondition errors, as with no call.
- **`+` groups to the left.** `p + [Fill(q), Cancel] + sfx` is `(p + [Fill(q), Cancel]) + sfx`.
  Splitting it the other way, `RunSplit(o, p, [Fill(q), Cancel] + sfx)` then
  `RunSplit(m, [Fill(q), Cancel], sfx)`, gives "a postcondition could not be proved on this return
  path" on that history's Terminal and cum `ensures`. Split at `sfx` first, or add
  `assert p + [Fill(q), Cancel] + sfx == p + ([Fill(q), Cancel] + sfx);` before those calls.
- **`[Fill(q), Cancel]` is not a constant.** Its element `Fill(q)` holds the unknown `q`, so
  `Run` over it unfolds only one level by itself. Without the stepping stone the first history
  gives five errors: three precondition errors at its `RunGood` call (the state is unknown, so
  `Good` of it is not) and two postcondition errors.
- **`RunGood(o, p)` is needed although nothing mentions `Good(m)`.** The `requires` give only that
  `m` is working, with `q <= m.qty - m.cum`. If `q == 0` the fill is ignored and the cancel leaves
  `m`'s `cum`, and the canceled order is `Good` only if `cum < qty`, which `Good(m)` gives. Without
  the call: "a precondition for this call could not be proved" at the first `RunGood` call, on
  `0 < o.qty` and on `Good`'s Canceled case.
- **A helper lemma of your own that recurses at the next state needs `decreases |es|`** (R2):
  otherwise "cannot prove termination; try supplying a decreases clause" at its recursive call.
- **One missing fact can show as several errors on one line.** Dafny reports a failing `Good(…)`
  once per conjunct or case that is not known. Read the related locations: they name the facts
  that are missing.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fold over a stream, front first | `if \|es\| == 0 then o else Run(Step(o, es[0]), es[1..])` | |
| an induction under `{:induction false}` | `if \|es\| > 0 { L(Step(o, es[0]), es[1..]); }`: the call at the next state | R1 |
| a lemma whose state argument changes | `decreases \|es\|` (the stream's length) | R2 |
| unfold a front fold on `a + b` | `assert (a + b)[1..] == a[1..] + b;` | R3 |
| the empty case of `a + b` | `assert a + b == b;` | R4 |
| split a fold at a join | `L(o, a, b)` gives `Run(o, a + b) == Run(Run(o, a), b)` | W1 |
| `p + [x, y] + s` | it is `(p + [x, y]) + s`: split at `s` first, then at `[x, y]` | W2 |
| a fold over `[e1, e2]` with a symbolic element | `assert Run(Step(m, e1), [e2]) == Step(Step(m, e1), e2);` | R5 |
| a terminal state ignores the rest | call the lemma with the terminal clause **at that state**: `RunGood(t, sfx)` | W3 |
| a lemma's `requires` at a later state | call the lemma that gives it first (`RunGood(o, p)` for `Good(Run(o, p))`) | W3 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

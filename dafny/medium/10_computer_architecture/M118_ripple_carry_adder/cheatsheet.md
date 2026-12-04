# M118 · Ripple-carry adder equals +: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences and slices `s[..k]`, `s[k..]`,
ghost functions (M020). **New here:** induction by a recursive lemma call under
`{:induction false}`, on `s[1..]` and on the prefix `s[..|s| - 1]`; your own helper lemma;
extensionality steps that rewrite an append; functions that return a pair.

**Symbols.** Bits are a `seq<bool>`, least significant bit first: `s[0]` weighs 1, `s[1]` weighs
2, `s[i]` weighs 2^i. `B(x)` is 1 for `true` and 0 for `false`. `Val(s)` is the number `s`
denotes, defined from the front: `Val(s) = B(s[0]) + 2 * Val(s[1..])`. `Pow2(n)` is 2^n. A **full
adder** adds three bits `x`, `y`, `c` and outputs a sum bit and a carry bit with
`x + y + c = sum + 2·carry`:

| Output | Spec function | Formula |
|---|---|---|
| sum | `FASum(x, y, c)` | `(x != y) != c`: `x xor y xor c` (`!=` on `bool` is xor) |
| carry | `FACarry(x, y, c)` | `(x && y) \|\| (c && (x != y))`: at least two of the three are true |

A **w-bit ripple-carry adder** is a chain of w full adders: stage i adds bit i of `a`, bit i of
`b` and the carry out of stage i-1 (stage 0 takes the carry in `c`). The carry "ripples" from
the bottom stage to the top. `Ripple(a, b, c)` builds it the way a hardware description does:
the adder for the low w-1 bits, plus one full adder on top fed by that block's carry out. It
returns the pair (sum bits, carry out). The spec says that the circuit computes `+` at every
width: `Val(sum) + B(carry out) · 2^w == Val(a) + Val(b) + B(c)`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M118` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that branch does not give that `ensures`; in an induction, usually the hypothesis or an unfolding fact is missing | the recursive call (R1, R2), an extensionality step (R3, R4), or a helper lemma call |
| Verification out of resource | the verifier searched and gave up; here, too, usually a missing step | the same as above: supply the missing fact |
| upper bound below lower bound or above length of sequence | a slice `t[..n]` with `n` not known to be at most `\|t\|` (for example the length of a recursive result, before the induction hypothesis) | call the induction hypothesis first, or prove the length |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call on an argument that is not smaller | recurse on `s[1..]` or `s[..\|s\| - 1]`, inside `if \|s\| > 0` |

---

## Part 1 · `RippleCorrect`

Statement: for `|a| == |b|`, `Ripple(a, b, c)` returns `|a|` sum bits, and the sum bits plus the
carry out weighted `Pow2(|a|)` equal `Val(a) + Val(b) + B(c)`. The lemma carries
`{:induction false}`: Dafny's automatic induction is off, so you write the recursive call. You may
add helper lemmas outside the spec.

### Induction by a recursive call

**R1 · a recursive call `L(s[1..]);` inside lemma `L`** changes the **context**: it is the
induction hypothesis, `L`'s ensures for the shorter sequence `s[1..]`. Under `{:induction false}`
the call is the only way to get that fact. The base case `|s| == 0` needs nothing, because the
function unfolds on it by itself. Placeholders: `s: seq<bool>`; `Ones(s)` counts the true entries
of `s` and, like `Val`, peels off the first element.

| Experiment | Verifier |
|---|---|
| probe `assert Ones(s[1..]) <= \|s[1..]\|;` | ✗ unknown |
| off R1 `R1_ones_le(s[1..]);` | ✗ postcondition `ensures Ones(s) <= \|s\|` |

The probe sits before the call: the fact about `s[1..]` appears only with the call.

**R2 · induction on the prefix, `L(s[..|s| - 1]);`** changes the **context** by `L`'s ensures for
`s` without its last element. Use it for a function that peels off the last element, and for a
circuit built by adding a stage on top, like `Ripple`. The verifier unfolds `Exp2(|s|)` to
`2 * Exp2(|s| - 1)` by itself. Placeholders: `Num(s)` reads `s` most significant bit first, so it
peels off the last element; `Exp2(k)` is 2^k.

| Experiment | Verifier |
|---|---|
| probe `assert Num(s[..\|s\| - 1]) < Exp2(\|s\| - 1);` | ✗ unknown |
| off R2 `R2_num_lt(s[..\|s\| - 1]);` | ✗ postcondition `ensures Num(s) < Exp2(\|s\|)` |
| probe `assert Exp2(\|s\|) == 2 * Exp2(\|s\| - 1);` | ✓ known |

### Rewriting an append

**R3 · `assert (s + [x])[1..] == s[1..] + [x];`** changes the **context**. A function that peels
the first element unfolds `Ones(s + [x])` to `Bit(s[0]) + Ones((s + [x])[1..])`, but the verifier
does not see by itself that dropping the first element of `s + [x]` is appending `x` to `s[1..]`.
The assert makes it compare the two sequences element by element (extensionality); afterwards
`Ones` of one is `Ones` of the other. Placeholders: `s: seq<bool>` with `|s| > 0`, `x: bool`.

| Experiment | Verifier |
|---|---|
| probe `assert Ones(s + [x]) == Bit(s[0]) + Ones((s + [x])[1..]);` | ✓ known |
| off R3 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Ones(s + [x]) == Bit(s[0]) + Ones(s[1..] + [x])` |

The probe shows the unfolding *is* known, with the awkward slice `(s + [x])[1..]`; the step
turns that slice into a sequence the next recursive call can be about.

**R4 · `assert s == s[..|s| - 1] + [s[|s| - 1]];`** changes the **context**. Some facts are known
only about a sequence *written* as `u + [x]`: in the guide, that `multiset(u + [x])` is
`multiset(u)` plus `x`; in the exercise, the ensures of your own lemma about `u + [x]`. The assert
says that `s` is such a sequence, so those facts apply to `s` itself. Placeholders:
`s: seq<bool>` with `|s| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(s[..\|s\| - 1] + [s[\|s\| - 1]]) == multiset(s[..\|s\| - 1]) + multiset{s[\|s\| - 1]};` | ✓ known |
| off R4 `assert s == s[..\|s\| - 1] + [s[\|s\| - 1]];` | ✗ postcondition `ensures multiset(s) == multiset(s[..\|s\| - 1]) + multiset{s[\|s\| - 1]}` |

### Functions that return a pair

**R5 · a function with result type `(seq<bool>, bool)`.** `F(x).0` and `F(x).1` select the two
parts, and `var (t, k) := F(x);` names them: it changes the **context** by `t == F(x).0` and
`k == F(x).1`. One unfolding of a recursive function is known; a fact that needs induction, such
as the length of the result, is not, so the step is the recursive call on the named prefix (R2).
Placeholders: the guide's incrementer `Inc(s, c)`, which returns (new bits, carry out);
`n == |s| - 1`; `(t, k)` is the result for the prefix. The lemma `R5_len` proves
`|Inc(s, c).0| == |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Inc(s, c) == (t + [s[n] != c], k);` | ✓ known |
| probe `assert Inc(s, c).1 == k;` | ✓ known |
| probe `assert \|t\| == n;` | ✗ unknown |
| off R5 `R5_len(s[..n], s[n] && c);` | ✗ postcondition `ensures \|Inc(s, c).0\| == \|s\|` |

The probes sit before the call: the length of `t` appears only with it. In the exercise,
`|Ripple(a, b, c).0| == |a|` is the first ensures for that reason: the induction hypothesis gives
it for the low block.

### Worked combinations

**W1 · R2 + R3:** a bit put in *front* of an MSB-first number weighs 2^(length of the rest):
`Num([x] + u) == Bit(x) * Exp2(|u|) + Num(u)`. `Num` peels the end, so a bit at the front is the
hard case: induction on the prefix (R2), and an extensionality step saying what the prefix of
`[x] + u` is (R3 with front and end swapped). The exercise's `Val` is the mirror image: it peels
the front, so a bit at the *end* is the hard case.

| Experiment | Verifier |
|---|---|
| off W1 `assert ([x] + u)[..\|u\|] == [x] + u[..\|u\| - 1];` | ✗ postcondition `ensures Num([x] + u) == Bit(x) * Exp2(\|u\|) + Num(u)` |
| off W1 `W1_cons(x, u[..\|u\| - 1]);` | ✗ postcondition `ensures Num([x] + u) == Bit(x) * Exp2(\|u\|) + Num(u)` |
| probe `assert Exp2(\|u\|) == 2 * Exp2(\|u\| - 1);` | ✓ known |

**W2 · R4 + W1:** read off the top bit of an MSB-first number,
`Num(s) == Bit(s[0]) * Exp2(|s| - 1) + Num(s[1..])`. W1 is about a sequence written `[x] + u`, so
`s` must first be written that way (R4, at the front this time). Here a missing step shows as
"out of resource", not as a failed postcondition.

| Experiment | Verifier |
|---|---|
| off W2 `assert s == [s[0]] + s[1..];` | ✗ out of resource `lemma W2_top(s: seq<bool>)` |
| off W2 `W1_cons(s[0], s[1..]);` | ✗ out of resource `lemma W2_top(s: seq<bool>)` |

**W3 · R2 + R5:** the incrementer `Inc(s, c)` adds the bit `c` to the MSB-first number `s` with a
chain of half adders (sum `p != c`, carry `p && c`), starting at the last bit. Its spec has the
exercise's shape with one operand: `|Inc(s, c).0| == |s|` and
`Num(Inc(s, c).0) + Bit(Inc(s, c).1) * Exp2(|s|) == Num(s) + Bit(c)`. The induction hypothesis on
the prefix (R2) gives the length of `t` and its equation; `NumSnoc`, which needs no proof because
appending at the end is how `Num` is defined, unfolds `Num(t + [bit])`. The probe: a half adder's
sum and carry add up to its inputs, and the verifier checks the four cases of two booleans by
itself. It does the same for the full adder's eight cases in the exercise. The `NumSnoc` line has
no row: with it commented out the verifier searches until "Verification of 'M118Guide.W3_inc'
timed out after 30 seconds", which names no missing fact (uncommenting the probe instead makes
`W3_inc` verify again).

| Experiment | Verifier |
|---|---|
| off W3 `W3_inc(s[..n], s[n] && c);` | ✗ postcondition `ensures \|Inc(s, c).0\| == \|s\|` · ✗ postcondition `ensures Num(Inc(s, c).0) + Bit(Inc(s, c).1) * Exp2(\|s\|) == Num(s) + Bit(c)` |
| probe `assert Bit(s[n] != c) + 2 * Bit(s[n] && c) == Bit(s[n]) + Bit(c);` | ✓ known |

The exercise combines them with the roles of front and end swapped: W3's induction on the prefix
for `Ripple`, and for `Val`, which peels the front, a lemma about a bit at the end, built as W1 is
built, and applied as in W2.

## Traps

- **`{:induction false}` is on `RippleCorrect`.** Without it, Dafny's automatic induction would
  supply the induction hypothesis by itself and you would never write it. With it, the hypothesis
  exists only when you call `RippleCorrect` on the low bits. A helper lemma you write without the attribute still gets no proof for free here:
  Dafny's automatic induction does not prove the fact about `Val(u + [x])` with an empty body.
- **Recurse on the right end.** `Ripple` adds its new stage at the top, so the induction
  hypothesis is `RippleCorrect(a[..n], b[..n], c)`, on the prefixes, with the same carry in.
  `RippleCorrect(a[1..], b[1..], FACarry(a[0], b[0], c))` is a true fact, but no unfolding of
  `Ripple` mentions it: with it in place of the prefix call, both ensures fail. Calling
  `RippleCorrect(a, b, c)` itself gives "cannot prove termination".
- **`Val` peels the front.** After the induction hypothesis the verifier knows `Val(s)`, `Val(a[..n])`
  and `Val(b[..n])`, but the goal mentions `Val(s + [bit])`, `Val(a)` and `Val(b)`. Each needs the
  same fact about a bit appended at the end. Work out its weight from the definition (W1 is the
  mirror image), state it once as a lemma, and prove it by induction on `u[1..]` (R1, R3).
- **`a` is not written `a[..n] + [a[n]]`.** Your lemma about `u + [x]` does not apply to `a`
  until you assert that `a` equals that append (R4). The same for `b`. The output `s + [bit]` is
  already written that way, because `Ripple` unfolds to it.
- **No full-adder lemma is needed.** `B(FASum(x, y, c)) + 2 * B(FACarry(x, y, c)) == B(x) + B(y) + B(c)`
  is eight cases of three booleans, and the verifier checks them by itself (W3's probe does the
  half-adder version). Look for a missing unfolding fact instead.
- **Name the pair once.** `var (s, k) := Ripple(a[..n], b[..n], c);` gives names for the low
  block's sum bits and carry; the top full adder takes `a[n]`, `b[n]` and `k`. Writing
  `Ripple(a[..n], b[..n], c).0` everywhere works too, but is hard to read.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. In an induction, look for the missing hypothesis or unfolding fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction hypothesis, front-peeling function | `if \|s\| > 0 { L(s[1..]); }` in a `{:induction false}` lemma | R1 |
| induction hypothesis, a circuit built stage by stage on top | `L(a[..n], b[..n], c);` with `n == \|a\| - 1` | R2, W3 |
| drop the first element of an append | `assert (s + [x])[1..] == s[1..] + [x];` | R3 |
| write a sequence as prefix + last element | `assert s == s[..n] + [s[n]];` | R4 |
| write a sequence as first element + rest | `assert s == [s[0]] + s[1..];` | W2 |
| the prefix of a cons | `assert ([x] + u)[..\|u\|] == [x] + u[..\|u\| - 1];` | W1 |
| name the parts of a pair result | `var (t, k) := F(x);`, or `F(x).0`, `F(x).1` | R5 |
| a weight 2^k | `Pow2(k)` (here `Exp2`); unfolds to `2 * Pow2(k - 1)` by itself | R2 |
| a helper lemma | a `lemma` outside the spec regions, then call it like a method | W1, W2 |
| test one step | delete it from a copy, check with `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |

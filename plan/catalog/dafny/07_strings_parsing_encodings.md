# Dafny 07 · Strings, parsing, encodings

Catalog section for `dafny/medium|hard/07_strings_parsing_encodings/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1)

- **Shape: no state machine, channel, crash or leakage model.** Each problem is a pure `string`/`seq<char>` statement: spec functions and predicates, then lemmas or one method. ASCII literals only. Chars compare by code (`x < y`, `'0' <= ch <= '9'`). `Std` and `real` are not used.
- **Shared text, copied verbatim into the spec region of every problem that needs it:** `datatype Option<T> = None | Some(value: T)`. Prefix parsers have type `string -> Option<(T, string)>` and use E096's two-clause contract: `P(s).Some? ==> … && s == <printed value> + P(s).value.1` and `P(s).None? ==> !(<prefix> <= s)`. Prefixes are always stated with Dafny's `p <= s` / `p < s`, never a hand-rolled predicate. Orders use M080's `ghost predicate Lt(s: string, t: string) { |t| > 0 && (|s| == 0 || s[0] < t[0] || (s[0] == t[0] && Lt(s[1..], t[1..]))) }`. Round trips cancel the consumed prefix in E097's way: `Cancel(a, x, y)`, with step `assert x == (a + x)[|a|..];`.
- **File layout.** `problem.dfy` and `solution.dfy` have no `module` and no `import`. The order is:
  - header `// ID | Title | time | tags`, then `// GOAL`, then `// GUIDE` (entries R1–Rn, cheatsheet, guide);
  - one `/* SKELETON · <Name> */` directly above each spec item, then `// BEGIN SPEC` … `// END SPEC`, then the body (stub `{ }` or `None // TODO`);
  - the HINTS block H1–H3 at the end, with H3 near-complete code.
  - Cheatsheets link `ANNOTATION_EFFECTS.md` as `../../` from easy problems and `../../../` from medium/hard problems.
- **`{:induction false}`** goes on every frozen lemma that automatic induction would prove. The pilot probed three that it does: StartsWithIsPrefix, Trans, and the guide's AllSame lemma, all with empty bodies. The GOAL says why in one sentence. When a problem lets the learner add lemmas, its GOAL also carries M080's review rule: every added lemma has `{:induction false}`, and no other `{:induction …}` attribute is allowed. Probed loophole: a helper with Trans's statement and an empty body, or a helper marked `{:induction a, b, c}`, verifies under `./check`. Each problem gets a matching Traps bullet.
- **Guide objects (never the exercise's own).** The guide is `module <ID>Guide { … }`. It opens with a "the guide's own objects" block, then Part R (one construct per entry, its step marked `// ◀ Rk`, probes written `// ? `), then Part W. Part W is left out when R already combines the entries, as in E097. Placeholders already in use:
  - E095: `AllSame(s, c)` and `Comparable(p, s)`.
  - E096: `datatype Maybe<T> = Nothing | Just(get: T)`, which stands in for Option in every later guide; also `IsDigit`, `R2_Any`, `R3_Digit` and `W1_AorB`.
  - E097: `NoSpace(s)`, and the common-suffix mirror `s + c == t + c`.
  - M080: `Dom(s, t)`, `Pre(p, s)` (a recursive prefix test) and `Num(s)` (leading spaces, then a digit).
  - Reuse these for constructs that recur. A new problem picks fresh objects for the construct it teaches.
- **SKELETON phrasing.** Number the steps and end each with right-aligned entry refs (`R2, W1`). Then write a `Checkpoints.` paragraph that quotes exact verifier text and the clause or related location it points to. Error texts measured so far:
  - "a postcondition could not be proved on this return path";
  - "lower bound out of range" / "index out of range" / "upper bound below lower bound or above length of sequence";
  - "a precondition for this call could not be proved";
  - "cannot prove termination; try supplying a decreases clause";
  - "assertion might not hold";
  - "wrong number of arguments (got 2, but datatype constructor 'Some' expects 1: (value: T))", from `Some(c, rest)`;
  - "a call to a ghost predicate is allowed only in specification contexts".
  - For `A ==> B && C` Dafny marks the `&&` and does not say which half failed. Say so whenever a checkpoint lands there.
- **Measured facts** (`./check` uses `--resource-limit 10000000 --cores 2` for the learner and 5M for solutions). These need no step:
  - From `p <= s`: `|p| <= |s|`, `s[..|p|] == p`, `s == p + s[|p|..]`, and, for nonempty `p`, `p[0] == s[0] && p[1..] <= s[1..]`.
  - `[c] <= s` is read as `|s| > 0 && s[0] == c`, in both directions.
  - `s == [s[0]] + s[1..]` and `|s[1..]| < |s|`.
  - A recursive ghost predicate unfolds one level, sometimes two, so every case that the first characters decide is free.
  - A loop body `i := i + 1` keeps `P(s, t) <==> P(s[i..], t[i..])`. After the loop, `s[..i] == t[..i]` with `i == |s| == |t|` gives `s == t`.
  - These need a step:
    - `p < s` from `p <= s`;
    - refuting a prefix of fitting length on literals, which needs one `assert x[i] != y[i];`;
    - any fact about `v` derived from a fact about `u + v`, which needs the slice term `(u + v)[|u|..]` to be written down (once written, it is known to equal `v`);
    - `Lt(t, s)`, which needs its own invariant, separate from `Lt(s, t)`'s.
- **Recurring traps.** Put the bound tests first in a `&&` loop guard, and test `i == |s|` before reading `s[i]` after the loop. A recursive call must be guarded on every string it slices: `|p| > 0` alone gives "lower bound out of range", and Trans needs all three first characters equal. A tuple inside Option needs double parentheses. `None` is a promise, not a safe default. Ghost specs plus frozen equivalence lemmas keep the "compilable shortcut" closed (catalog Modeling rules).
- **From the M080 learner (4 runs, about 12 min, no hints):**
  - It "mostly tests transcription": the SKELETON gave two of the four invariants verbatim, plus the role of the other two and the exact if-chain order. W1/W2 had the exercise's shape: Pre-transitivity is Trans, and the is-prefix loop is Compare's loop. In later mediums, the SKELETON names each invariant's role and leaves the formula text to H2/H3. It does not give the case order. No W entry may be the exercise with a renamed predicate.
  - The learner also reported that `tools/check-file` refuses scratch files outside a problem folder ("not a problem file"). Each cheatsheet's "see what the verifier knows" row names the scratch-copy command `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>`.


**Scope:** Strings as seq<char>, prefix parsers and printers with round-trip theorems, text and binary encodings (hex, base64, UTF-8, run-length, LZ77, prefix-free codes, escaping), and string algorithms (palindrome, lexicographic order, borders/KMP, Horspool search, Dyck recognition by a counter). Boundary: regex (derivatives, NFA/DFA constructions), CYK, interpreters, type checkers and compilers belong to 08 Languages, compilers, automata (BUILD_SPEC's topic table lists regex derivatives there). An AST appears here only as a parser target. Number bases other than binary, and bignums, belong to 05. bv8 bit-twiddling stays in 05 (old M30).

**Libraries and features:** Dafny 4.11.0 core only: string = seq<char> (slices, +, |s|, the prefix operators <= and <, in/!in), seq comprehensions, map<char, int> and map<string, nat>, arrays, and user-defined datatypes. Each file declares its own Option/Result, because the checker does not pass --standard-libraries. Bytes use the int-based newtype byte = x: int | 0 <= x < 256. Also used: ghost predicate/function, {:induction false}, opaque/reveal or {:isolate_assertions} (learner-side, against out-of-resource), and spec regions inside method bodies (the checker's SPEC_BEGIN_RE accepts indented markers). No bv types, no reals, no standard library.

**Modeling rules** (every problem in this topic states these):

- Text is Dafny `string` (= seq<char>). Frozen specs use only ASCII char literals and compare chars by code (`<` on char, or `c as int`). There is no Unicode normalisation, locale or case folding.
- Bytes are `newtype byte = x: int | 0 <= x < 256`, declared in each spec, with linear integer arithmetic (/ and % by literal constants only), never bv8. Code points are `int`, and `IsScalar(cp)` means 0 <= cp <= 0x10FFFF and cp not in 0xD800..0xDFFF. Nested / and % need quotient-uniqueness helper lemmas with LITERAL divisors (Q64, Q256, Q4096, Q65536, Q262144). A generic lemma with a symbolic divisor runs out of resource.
- Each file declares its own `datatype Option<T> = None | Some(value: T)` (or `Result`) inside the spec. There is no standard library.
- Encoders and printers are always frozen spec functions. When the learner writes a decoder or parser (hex, quoted literal), both directions are frozen: completeness (decode(encode(x)) == Some(x)) and soundness (decode(s) == Some(x) ==> encode(x) == s, or s == print(x) + rest). A decoder that validates by re-encoding is legitimate and leaves completeness as the real work. When soundness or canonicity is the lesson (UTF-8 shortest form, base64 pad bits, the parenthesised parser), the decoder or parser itself is frozen and the learner proves the theorems.
- No compilable shortcut. Dafny compiles bounded forall/exists, map comprehensions and recursive functions, so an ensures clause that only restates a compilable definition is solved by one assignment (probed: `b := Dyck(s)`, M40's `m := map w | w in words :: Count(words, w)`). So: an existential or grammar spec is a `ghost predicate`; an equivalence the problem is about is a frozen lemma; and when the problem is a specific algorithm (KMP, Horspool, the DFA validator), its executable statements are frozen in spec regions inside the method body. The learner then fills only the loop-header slots (invariants, decreases) and the statements and proofs of lemmas that the frozen code calls by name.
- A prefix parser has type string -> Option<(T, string)> and returns the unconsumed rest. Round-trip theorems quantify over an arbitrary trailing rest. Parser termination comes from a function postcondition `ensures P(s).Some? ==> |P(s).value.1| < |s|`, plus `decreases |s|, k` for mutual recursion.
- Standards are reduced to named, frozen subsets. UTF-8 = RFC 3629 sections 3-4: scalar values, shortest form only, 1-4 bytes, the section 4 table of well-formed byte sequences. Base64 = RFC 4648 section 4: standard alphabet, '=' padding, no line breaks or whitespace, canonical, with pad bits zero (section 3.5). Hex = RFC 4648 section 8 base16, lowercase only. LZ77 = the frozen token format Lit(c) | Copy(dist, len): overlapping copies allowed, Window = 8, MinMatch = 3, greedy longest match, smallest distance wins ties. Horspool = the bad-character shift of the window's last character only (no good-suffix rule), with the window compared by slice equality. KMP = the 0-indexed prefix function (pi[i] = length of the longest proper border of s[..i+1]).
- A spec lemma that Dafny's automatic induction would prove carries {:induction false}. The reason goes into one GOAL clause and a Traps bullet in cheatsheet.md: there is no REFERENCE card or NOTE line (BUILD_SPEC 3.9).
- Every quantifier in a frozen spec gets a trigger that Dafny accepts without warnings, since warnings are errors. Quantify over positions (`forall p :: i <= p < j ==> s[p - d] == s[p]`), not over offsets inside index arithmetic. Put nested maximality inside a named predicate (LongestProperBorder).
- Safety and functional correctness only. There are no complexity claims (KMP's O(n), Horspool's sublinearity, LZ77's compression ratio). Where the algorithm matters, frozen code forces it instead of a cost bound. No floats anywhere.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E095 | Starts with | easy | 1-3 min |  |
| E096 | Parse one character | easy | 1-3 min |  |
| E097 | Cancel a common prefix | easy | 1-2 min |  |
| M079 | Palindrome check | medium | 5-10 min | M12 |
| M080 | Lexicographic order on strings | medium | 15-20 min |  |
| M081 | Split on a separator | medium | 15-20 min |  |
| M082 | Word frequency | medium | 12-15 min | M40 |
| M083 | Run-length encoding | medium | 15-20 min | M35 |
| M084 | Binary round trip | medium | 15-20 min | M42 |
| M085 | Hex encoding round trip | medium | 10-15 min |  |
| M086 | UTF-8: the decoder accepts only shortest forms | medium | 15-20 min |  |
| M087 | Prefix-free codes decode uniquely | medium | 15-20 min |  |
| M088 | Quoted string literals | medium | 15-20 min |  |
| M089 | Parse what you print | medium | 15-20 min |  |
| M090 | Borders of a string | medium | 12-18 min |  |
| M287 | LEB128 varint round trip | medium | 15-20 min |  |
| M288 | One BPE merge pass | medium | 15-20 min |  |
| H047 | Balanced parentheses: counter = grammar | hard | 60-90 min |  |
| H048 | Precedence parser and minimal-parenthesis printer | hard | 60-90 min |  |
| H049 | LZ77: decompress inverts compress | hard | 45-90 min |  |
| H050 | Base64 with padding | hard | 60-120 min |  |
| H051 | UTF-8 validation by automaton | hard | 45-90 min |  |
| H052 | Horspool string search | hard | 45-90 min |  |
| H053 | KMP prefix function | hard | 60-120 min |  |

#### E095 · Starts with

`starts_with_prefix` · easy · 1-3 min

- **Spec:** Write the body of `function StartsWith(p: string, s: string): bool` with the frozen `ensures StartsWith(p, s) <==> p <= s` (Dafny's sequence-prefix operator), using lengths and slices. Also prove the frozen test lemma `NotPrefix() ensures !("ba" <= "bca")`.
- **Constructs:** seq prefix operators `<=` / `<`, refuting a prefix with a differing index
- **Notes:** Probed (r01): the body `|p| <= |s| && s[..|p|] == p` verifies. NotPrefix fails with an empty body and closes with one `assert "ba"[1] != "bca"[1];`. The stub body `false` fails the ensures. The operator is reused in the prefix-free, parser and border problems.

#### E096 · Parse one character

`parse_one_char` · easy · 1-3 min

- **Spec:** Given the frozen `datatype Option<T> = None | Some(value: T)`, write `function ParseChar(c: char, s: string): Option<(char, string)>`. Its frozen ensures are `ParseChar(c, s).Some? ==> ParseChar(c, s).value.0 == c && s == [c] + ParseChar(c, s).value.1` and `ParseChar(c, s).None? ==> !([c] <= s)`. This fixes the prefix-parser contract (result plus unconsumed rest) that every later parser follows.
- **Constructs:** Option of a tuple, `.value.0`/`.value.1` projections, the parser contract s == consumed + rest
- **Notes:** Probed (draft p01): verifies with `if |s| > 0 && s[0] == c then Some((c, s[1..])) else None`. The stub `None` fails the None clause. The GOAL explains the `(T, string)` tuple and that None must mean 'cannot start here'.

#### E097 · Cancel a common prefix

`cancel_common_prefix` · easy · 1-2 min

- **Spec:** Prove the frozen lemma `Cancel(a: string, x: string, y: string) requires a + x == a + y ensures x == y`: what follows a known prefix is determined. Every round-trip proof in the topic uses this step (prefix-free codes, quoted literals, parsers, LZ77).
- **Constructs:** slice of a concatenation `(a + x)[|a|..] == x` as an extensionality hint
- **Notes:** Probed (r16): fails with an empty body, and verifies with `assert x == (a + x)[|a|..]; assert y == (a + y)[|a|..];`. Unlike E040 (slice of a slice), the hint here is on a concatenation and is used to cancel. Replaces the draft's Caesar shift (see changes).

#### M079 · Palindrome check

`palindrome` · medium · 5-10 min, was M12

- **Spec:** `method IsPalindrome(s: string) returns (b: bool)` with ensures `b <==> forall i :: 0 <= i < |s| ==> s[i] == s[|s| - 1 - i]`, comparing from both ends with two pointers.
- **Constructs:** two pointers on a string, mirror-index invariant j == |s| - 1 - i
- **Notes:** Existing problem [R17], spec unchanged. It moves into the topic folder and is converted to the folder format. Known escape (probed, r04): `b := forall i :: 0 <= i < |s| ==> s[i] == s[|s| - 1 - i];` verifies, because Dafny compiles bounded quantifiers. The spec is frozen by the migration, so the SKELETON asks for the two-pointer loop; see open questions.

#### M080 · Lexicographic order on strings

`lexicographic_order` · medium · 15-20 min

- **Spec:** Frozen `ghost predicate Lt(s: string, t: string)`: empty is less than nonempty; otherwise s[0] < t[0], or s[0] == t[0] and Lt(s[1..], t[1..]). Prove the {:induction false} lemma Trans: `Lt(a, b) && Lt(b, c) ==> Lt(a, c)`. Implement `method Compare(s: string, t: string) returns (r: int)` with the frozen ensures `r < 0 <==> Lt(s, t)`, `r == 0 <==> s == t` and `r > 0 <==> Lt(t, s)`, using one loop over the common prefix. Since r is negative, zero or positive, verifying Compare also proves that Lt is total and asymmetric.
- **Constructs:** char `<`, induction over three strings at once, a common-prefix loop invariant s[..i] == t[..i], a 'drop the common prefix' helper lemma
- **Notes:** Probed (r11, 5M): Trans takes 1 line; the helper `Drop(s, t, i) requires s[..i] == t[..i] ensures (Lt(s, t) <==> Lt(s[i..], t[i..])) && (s == t <==> s[i..] == t[i..])` takes about 10 lines; Compare takes about 10 lines. Lt is ghost, so `r := if Lt(s, t) ...` does not compile. A compiled copy of Lt would still need the asymmetry and totality proofs, so it is no shortcut. The draft's separate Trichotomy lemmas are dropped: Compare's ensures already imply them.

#### M081 · Split on a separator

`split_join_round_trip` · medium · 15-20 min

- **Spec:** Frozen `function Join(parts: seq<string>, sep: char): string` (requires |parts| > 0; Join([p]) == p; Join(ps + [p]) == Join(ps) + [sep] + p, so recursion is from the back). Implement `method Split(s: string, sep: char) returns (parts: seq<string>)` with the frozen ensures `|parts| > 0 && Join(parts, sep) == s` and `forall i :: 0 <= i < |parts| ==> sep !in parts[i]`. Together these make the split unique, and empty fields between adjacent separators are kept.
- **Constructs:** seq<string>, `!in` on a string, the invariant 'closed fields + current field' (Join(parts + [cur], sep) == s[..i])
- **Notes:** Probed (draft p10): the spec resolves without warnings, and the trivial `parts := [s]` fails the no-separator clause. Under this spec Split("") == [""] and Split(",") == ["", ""]: a CSV-style split without quoting. No compiled shortcut exists, because parts must be computed.

#### M082 · Word frequency

`word_frequency` · medium · 12-15 min, was M40

- **Spec:** Frozen `Count(s: seq<string>, w: string): nat` (recursion from the back). Implement `method Frequencies(words: seq<string>) returns (m: map<string, nat>)` with ensures `forall w :: w in m <==> w in words` and `forall w :: w in m ==> m[w] == Count(words, w)`.
- **Constructs:** map<string, nat> update and membership, a spec count, the 'absent keys have count 0' invariant
- **Notes:** Existing problem, spec unchanged, absorbed as assigned. It moves into the topic folder and is converted to the folder format. Known escape (probed, r10): `m := map w | w in words :: Count(words, w);` meets the spec in one line, because Count is a compiled function. See open questions.

#### M083 · Run-length encoding

`run_length_encoding` · medium · 15-20 min, was M35

- **Spec:** Frozen `Repeat(x, n) = seq(n, _ => x)` and `Decode(runs: seq<(int, nat)>)` (recursion from the front). Implement `method Encode(s: seq<int>) returns (runs: seq<(int, nat)>)` with ensures Decode(runs) == s, every count > 0, and adjacent runs have different values (maximal runs).
- **Constructs:** tuples, a decode spec, an append-at-the-back helper lemma for Decode
- **Notes:** Existing problem, spec unchanged (it stays on seq<int>, per the migration rule). It moves into the topic folder and is converted to the folder format.

#### M084 · Binary round trip

`binary_round_trip` · medium · 15-20 min, was M42

- **Spec:** Frozen `FromBin(b: seq<bool>): nat` (LSB first) and `Canonical(b)` (empty or last bit true). Write `function ToBin(n: nat): seq<bool>` with the frozen ensures Canonical(ToBin(n)). Prove the {:induction false} lemmas `FromBin(ToBin(n)) == n` and `Canonical(b) ==> ToBin(FromBin(b)) == b`.
- **Constructs:** seq<bool>, div/mod induction, canonical forms
- **Notes:** Existing problem, spec unchanged. It moves into the topic folder and is converted to the folder format. It is the topic's variable-length canonical-form round trip; hex and base64 are fixed-width.

#### M085 · Hex encoding round trip

`hex_round_trip` · medium · 10-15 min

- **Spec:** Frozen: `newtype byte = x: int | 0 <= x < 256`; the lowercase alphabet `IsHex(c)` and `HexDigit(v)` for 0 <= v < 16; and `HexEncode(bs: seq<byte>): string` (two chars per byte, high nibble first). Write `HexVal(c)` and `HexDecode(s: string): Option<seq<byte>>`. Prove the {:induction false} lemmas Complete `HexDecode(HexEncode(bs)) == Some(bs)` and Sound `HexDecode(s) == Some(bs) ==> HexEncode(bs) == s`. Sound forces rejection of odd length, uppercase and non-hex chars.
- **Constructs:** byte newtype and the `as byte` range obligation, nibble arithmetic (/ 16 and % 16), a two-direction round trip by induction in steps of 2 chars
- **Notes:** RFC 4648 section 8 base16, restricted to lowercase so that decoding is canonical. Probed (draft p14): without {:induction false}, automatic induction proves Sound alone, so both lemmas carry the attribute. A decoder that validates by re-encoding makes Sound free, but Complete still needs the 2-char induction and `(16h + l) / 16 == h`, so the problem stays medium. This is the topic's one 'write the decoder' problem, and the fixed-width warm-up for base64.

#### M086 · UTF-8: the decoder accepts only shortest forms

`utf8_decode_canonical` · medium · 15-20 min

- **Spec:** Frozen RFC 3629 subset: the byte newtype; `IsScalar(cp)`; `Cont(b)` (0x80 <= b <= 0xBF); the shortest-form encoder `EncodeCp(cp): seq<byte>` (1, 2, 3 or 4 bytes at the thresholds 0x80, 0x800, 0x10000, with / 64, / 4096, / 262144 and % 64); and the range-test decoder `DecodeOne(b: seq<byte>): Option<(int, nat)>` (scalar, bytes consumed), which follows the section 4 table (C2..DF; E0 then A0..BF; ED then 80..9F; F0 then 90..BF; F4 then 80..8F; C0, C1 and F5..FF rejected). Prove Canonical: `DecodeOne(b) == Some((cp, n)) ==> IsScalar(cp) && 1 <= n <= |b| && b[..n] == EncodeCp(cp)`. That is, the byte table alone rules out overlong forms, surrogates, values above U+10FFFF and bad continuation bytes. The converse, `DecodeOne(EncodeCp(cp) + rest) == Some((cp, |EncodeCp(cp)|))`, is frozen with its (empty) body as a check, not an exercise.
- **Constructs:** RFC 3629 byte table as range tests, a per-length case split, a quotient helper lemma with a literal divisor, `cp / 4096 == cp / 64 / 64` steps, a slice-to-literal assert
- **Notes:** Reshaped: the decoder is frozen. With a learner-written decoder, validating by re-encoding makes Canonical free, and Complete is automatic (probed, r06), so nothing would be left. Probed: Canonical is out of resource at 10M with an empty body (r06). It verifies at 5M in about 25 lines (r06b) with `lemma DM(h, l) requires h >= 0 && 0 <= l < 64 ensures (h * 64 + l) / 64 == h && (h * 64 + l) % 64 == l`, a split on n, and `assert b[..3] == [b[0], b[1], b[2]]`. Because the decoder is frozen, the UTF-8 hard can reuse it with no spoiler.

#### M087 · Prefix-free codes decode uniquely

`prefix_free_code_injective` · medium · 15-20 min

- **Spec:** Frozen: a code `code: seq<seq<bool>>` (code[i] is the codeword of symbol i); `PrefixFree(code)`, meaning every codeword is nonempty and `forall i, j :: 0 <= i < |code| && 0 <= j < |code| && i != j ==> !(code[i] <= code[j])`; `InRange(code, m)` (every symbol < |code|); and `Enc(code, m)`, which concatenates the codewords of a message m: seq<nat> from the front. Prove the {:induction false} lemma Unique: `PrefixFree(code) && InRange(code, m1) && InRange(code, m2) && Enc(code, m1) == Enc(code, m2) ==> m1 == m2`.
- **Constructs:** the prefix operator on seq<bool>, 'two prefixes of one sequence are comparable', cancelling a common prefix, induction on a message
- **Notes:** The nonempty-codeword clause matters: with code == [[]], every message encodes to []. Distinct indices (not distinct values) are compared, so duplicate codewords are excluded. Probed (r12): the solution is about 15 lines, and the lemma is not automatic even without the attribute. This is Huffman-style unique decodability without the tree.

#### M088 · Quoted string literals

`quoted_string_literal` · medium · 15-20 min

- **Spec:** Frozen `Escape(s)` (a backslash before each '"' and '\\', other chars unchanged) and `Quote(s) = "\"" + Escape(s) + "\""`. Write `function Unquote(t: string): Option<(string, string)>`, which reads one quoted literal at the front of t and returns (contents, rest). Prove the {:induction false} lemmas Complete, `Unquote(Quote(s) + rest) == Some((s, rest))` for every rest (including one that starts with '"'), and Sound, `Unquote(t) == Some((s, rest)) ==> t == Quote(s) + rest`.
- **Constructs:** escaping, a scanner with an escape state, a completeness + soundness pair for a prefix parser, generalising over the rest
- **Notes:** Sound rules out accepting unterminated or badly escaped input ("\"ab", "\"a\\"). Probed (r13, 5M, 7 verified, about 50 lines in all): a helper scanner Body(t) after the opening quote; BodyComplete `Body(Escape(s) + "\"" + rest) == Some((s, rest))` by induction on s; BodySound by induction on |t|. This is the upper end of medium. Validating by re-encoding makes Sound free but leaves BodyComplete.

#### M089 · Parse what you print

`parenthesized_expr_parser` · medium · 15-20 min

- **Spec:** Frozen: `datatype Expr = Lit(d: nat) | Add(l: Expr, r: Expr) | Mul(l: Expr, r: Expr)`; `WF(e)` (every digit < 10); the fully parenthesised printer (Print(Lit(d)) is the digit; Print(Add(l, r)) == "(" + Print(l) + "+" + Print(r) + ")"; likewise '*' for Mul); and the recursive-descent `function Parse(s: string): Option<(Expr, string)>`. Parse is frozen in two spec regions: the signature, then an editable line, then the body. On the editable line the learner writes the termination clause (`ensures Parse(s).Some? ==> |Parse(s).value.1| < |s|` and `decreases |s|`). Prove the {:induction false} lemma Complete: `WF(e) ==> Parse(Print(e) + rest) == Some((e, rest))` for every rest.
- **Constructs:** a function postcondition used for termination, structural induction on an AST with the rest generalised, seq associativity asserts (x + y)[1..] == ...
- **Notes:** Reshaped from the draft, where the learner also wrote Parse and proved Sound (30-45 min, over budget, and overlapping quoted_string_literal). Probed (draft p04): with Parse frozen, Complete takes about 20 lines of `(x + y)[1..]` asserts at 5M, and without the length ensures the nested call Parse(t[1..]) fails termination. The termination trick also appears in 01's McCarthy 91; the new point here is the arbitrary-rest induction. Warm-up for the precedence hard.

#### M090 · Borders of a string

`longest_border_brute_force` · medium · 12-18 min

- **Spec:** Frozen `predicate IsBorder(t: string, k: nat) { k <= |t| && t[..k] == t[|t| - k..] }`. Implement `method LongestBorder(s: string) returns (k: nat)` (requires |s| > 0) with ensures `k < |s| && IsBorder(s, k)` and `forall j :: k < j < |s| ==> !IsBorder(s, j)`, trying lengths downward. Prove the lemma BorderOfBorder: `IsBorder(t, j) && k <= j ==> (IsBorder(t, k) <==> IsBorder(t[..j], k))`.
- **Constructs:** prefix/suffix slice equalities, a downward search with a 'nothing longer works' invariant, termination at the trivial border 0, slice-of-slice extensionality
- **Notes:** Probed (draft p08; BorderOfBorder re-proved inside r07e): LongestBorder verifies with the invariant plus `assert s[..0] == s[|s|..]`. BorderOfBorder needs `t[..j][..k] == t[..k]` and `t[|t| - j..][j - k..] == t[|t| - k..]`. This is the fallback fact behind KMP, and the KMP hard restates it as a milestone.

#### M287 · LEB128 varint round trip

`leb128_round_trip` · medium · 15-20 min

- **Spec:** `[R31]`. Frozen: `Option<T>`; `newtype byte = x: int | 0 <= x < 256`; `newtype u64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000`; and the canonical unsigned LEB128 encoder `ghost function Encode(x: nat): seq<byte>` = `if x < 128 then [x as byte] else [(x % 128 + 128) as byte] + Encode(x / 128)` (7 data bits per byte, least significant group first, continuation bit 0x80 on every byte but the last). A frozen check lemma `EncodeCheck` with body `{}` ensures `Encode(0) == [0]`, `Encode(300) == [0xAC, 0x02]` and `|Encode(0xFFFF_FFFF_FFFF_FFFF)| == 10`. Three holes. (1) The body of `function Decode(s: seq<byte>): Option<(u64, nat)>`, which returns the value and the number of bytes consumed. (2) `lemma {:induction false} Complete(x: u64, rest: seq<byte>)` ensures `Decode(Encode(x as nat) + rest) == Some((x, |Encode(x as nat)|))`. (3) `lemma {:induction false} Sound(s: seq<byte>, x: u64, n: nat)` requires `Decode(s) == Some((x, n))` and ensures `n <= |s| && s[..n] == Encode(x as nat)`. Complete rules out a decoder that always answers None. Sound forces None on truncated input, on a trailing zero group (`[0x80, 0x00]`) and on an encoding of a value above 2^64 - 1.
- **Constructs:** recursive decoder over a variable-length prefix, nested Option/tuple match, checked narrowing from int to a u64 newtype, induction on x / 128 with an arbitrary rest, induction on s[1..], one extensionality step per direction
- **Notes:** What is new next to its neighbours: M085 is fixed-width and has no trailing rest; M084 is variable-length but over whole sequences of bool; M086 freezes the decoder. Here the learner writes a self-delimiting decoder whose canonicity test (reject when the value of the remaining groups is 0) and range test come from the proofs. Probed in full (`lebd_full.dfy`, 10 verified at 5M; Sound costs 117k): Decode recurses directly on u64 and computes `y as int * 128 + (s[0] as int - 128)` before the range test. Complete needs the recursive call and `assert (Encode(x as nat) + rest)[1..] == Encode(x as nat / 128) + rest;`. Sound needs the recursive call and `assert s[..n] == [s[0]] + s[1..][..k];`. Removing any one of the four fails. Each hole left as its stub, with the others solved, fails: with Decode as `None` only Complete fails, since Sound is then vacuous. `{:induction false}` is kept to match M085, but automatic induction does NOT prove these lemmas: with this Decode and both bodies empty there are 3 errors with or without the attribute, and without it both recursive calls are still needed. So the GOAL must not copy M085's sentence that Dafny would prove Sound by itself. A second route also verifies: a helper decoder over nat with its own pair of lemmas, and Decode as a range test on top. Checkpoints measured: without the `y == 0` test, Sound fails on `s[..n] == Encode(x as nat)`; without the range test, 'result of operation might violate newtype constraint for 'u64''. Carry over M085's review rule (no function the learner adds or fills has an ensures, nothing is written between END SPEC and the body): probed, an ensures on Decode that states soundness makes Sound pass with an empty body. Loophole, probed: Encode is ghost, but a compiled copy of it plus an equality lemma gives a decoder that validates by re-encoding; Sound is then one lemma call and the canonicity test never appears (Complete still needs its induction). The topic's modeling rules allow such a decoder in general, so this GOAL's review rule excludes it explicitly: no added function restates Encode. The GOAL says that n is a byte count, unlike the topic's usual prefix parsers that return the rest: this follows R31 and M086's DecodeOne.

#### M288 · One BPE merge pass

`bpe_merge_pass` · medium · 15-20 min

- **Spec:** `[R32]`. Token ids are `nat`, and `vocab: seq<seq<byte>>` gives the bytes of each id. Frozen: the byte newtype; `ghost function ApplyMerge(ids, a, b, m): seq<nat>` (if ids starts with a, b then `[m] + ApplyMerge(ids[2..], a, b, m)`; else if nonempty `[ids[0]] + ApplyMerge(ids[1..], a, b, m)`; else `[]`), i.e. left to right without overlaps; `ghost predicate InVocab(vocab, ids)` (every id is < |vocab|); and `ghost function Decode(vocab, ids): seq<byte>` requires InVocab, defined from the LAST id: `[]` for no ids, else `Decode(vocab, ids[..|ids| - 1]) + vocab[ids[|ids| - 1]]`, as a detokenizer appends to its output buffer. A frozen check lemma `ApplyMergeCheck` with body `{}` ensures `ApplyMerge([1, 1, 1], 1, 1, 9) == [9, 1]` and `ApplyMerge([1, 2, 3, 1, 2], 1, 2, 9) == [9, 3, 9]`. Two holes. (1) `method MergePass(ids: seq<nat>, a: nat, b: nat, m: nat) returns (r: seq<nat>)` ensures `r == ApplyMerge(ids, a, b, m)`, as one loop. (2) `lemma {:induction false} MergePreservesDecode(vocab, ids, a, b, m)` requires `InVocab(vocab, ids)`, a, b, m < |vocab| and `vocab[m] == vocab[a] + vocab[b]`, and ensures first `InVocab(vocab, ApplyMerge(ids, a, b, m))`, then `Decode(vocab, ApplyMerge(ids, a, b, m)) == Decode(vocab, ids)`. The equation in (1) fixes the output, so returning ids unchanged fails.
- **Constructs:** remaining-work loop invariant (`r + ApplyMerge(ids[i..], …) == ApplyMerge(ids, …)`), a loop that steps by 1 or 2, an append lemma for a fold that peels the back, induction that follows a two-element-pattern recursion
- **Notes:** The lesson is the invariant. The prefix form `r == ApplyMerge(ids[..i], a, b, m)` is not maintained (probed: 'this invariant could not be proved to be maintained by the loop'), because a pair can straddle position i. The second lesson is that ApplyMerge peels the front while Decode peels the back, so the learner states and proves `DecodeAppend(vocab, u, v)`: `Decode(vocab, u + v) == Decode(vocab, u) + Decode(vocab, v)`. Probed in full, 11 verified at 5M. In the minimal solution MergePreservesDecode costs 967k and MergePass 91k. MergePass needs only the bound and the remaining-work invariant, no assert. (`bpes_full.dfy` also carries two loop asserts and an `assert Decode(vocab, [a, b]) == … by`; all three are redundant, and the loop asserts raise MergePass to 614k. Leave them out.) MergePreservesDecode needs, per case, the recursive call, two DecodeAppend calls (on `[m]` and the merged rest, and on `[a, b]` and `ids[2..]`; likewise for `[ids[0]]`) and `assert ids == [a, b] + ids[2..];` or `assert ids == [ids[0]] + ids[1..];`. DecodeAppend needs its recursive call, `assert u + v == u;` in the base case and `assert (u + v)[..|u + v| - 1] == u + v[..|v| - 1];`. Each of these was removed on its own and the proof failed (the recursive call: the pair case only). Why Decode peels the back: with the front-peeling definition the lemma passes with an EMPTY body under automatic induction, and with `{:induction false}` two bare recursive calls suffice (both probed), which is too little for a medium. With the back-peeling one, an empty body fails even with automatic induction and even with DecodeAppend proved; DecodeAppend itself fails with an empty body under automatic induction. Two loopholes for MergePass, both probed: a recursive MergePass that follows ApplyMerge's three cases verifies with no invariant and no lemma at all; and a compiled copy of ApplyMerge plus an equality lemma that automatic induction proves with `{}` solves it without a loop. So the GOAL carries a review rule (./check does not test it): MergePass is one loop and calls no method or function that recurses over ids, no added function restates ApplyMerge, and every added lemma has `{:induction false}`. Checkpoints measured: without the `i + 1 < |ids|` test first, 'index out of range'; without `invariant i <= |ids|`, 'lower bound out of range'. The Verus sibling M196 uses the same ApplyMerge, with u32 ids and decode as map + flatten.

#### H047 · Balanced parentheses: counter = grammar

`dyck_counter_equals_grammar` · hard · 60-90 min

- **Spec:** Frozen: the grammar `ghost predicate Dyck(s)` (S -> epsilon | ( S ) S): s == [], or s[0] == '(' and some i with 1 <= i < |s| has s[i] == ')' && Dyck(s[1..i]) && Dyck(s[i + 1..]) (decreases |s|); `ghost function Depth(s)` (+1 per '(', -1 per ')', recursion from the back); and `ghost predicate Ok(s)`: every char is '(' or ')', `forall k :: 0 <= k <= |s| ==> Depth(s[..k]) >= 0`, and Depth(s) == 0. Prove the {:induction false} lemma CounterIsGrammar: `Ok(s) <==> Dyck(s)`. Then implement `method IsDyck(s: string) returns (b: bool)` with ensures `b <==> Dyck(s)` by one left-to-right depth counter.
- **Constructs:** a ghost existential grammar predicate, depth additivity, strong induction on |s|, a ghost 'first return to zero' search, opaque/reveal or {:isolate_assertions} against out-of-resource
- **Milestones:**
  1. lemma DepthApp(a: string, b: string) ensures Depth(a + b) == Depth(a) + Depth(b)
  2. lemma WrapOk(a: string, b: string) requires Ok(a) && Ok(b) ensures Ok("(" + a + ")" + b); with it, Dyck(s) ==> Ok(s) by induction on |s|
  3. lemma FirstReturn(s: string) requires Ok(s) && |s| > 0 ensures exists i :: 1 <= i < |s| && Depth(s[..i + 1]) == 0 && forall k :: 1 <= k <= i ==> Depth(s[..k]) >= 1
  4. lemma OkDyck(s: string) requires Ok(s) ensures Dyck(s), by strong induction, splitting at the first return
  5. IsDyck loop invariant: d == Depth(s[..i]), every prefix depth so far >= 0, every char so far is a parenthesis
- **Notes:** Reshaped: in the draft, Dyck was a compiled predicate and Ok was the learner's own, so `b := Dyck(s)` solved the problem in one line (probed, r04). Now Dyck is ghost (r05: the direct call is rejected) and Ok plus the equivalence are frozen (r08: the spec resolves without warnings, and the lemma fails with an empty body). Solution path, from draft p12g at 5M (about 90 lines): DepthApp, WrapOk, then OkDyck with a ghost while loop that finds the first return. Ok is frozen non-opaque, so the learner proves against an opaque copy or puts {:isolate_assertions} on the lemma (both measured against out-of-resource in p12f/p12g). This is a recogniser for one fixed language; general grammars and CYK belong to 08.

#### H048 · Precedence parser and minimal-parenthesis printer

`precedence_parser_round_trip` · hard · 60-90 min

- **Spec:** Frozen: Expr (Lit digit | Add | Mul) and WF; the grammar E ::= T ('+' T)*, T ::= F ('*' F)*, F ::= digit | '(' E ')', given as the mutually recursive, left-associative prefix parsers ParseE/ETail/ParseT/TTail/ParseF of type Option<(Expr, string)> with their termination ensures; and the minimal-parenthesis printer. PrintE(Add(l, r)) == PrintE(l) + "+" + PrintT(r) and PrintE(other) == PrintT(other); PrintT(Mul(l, r)) == PrintT(l) + "*" + PrintF(r) and PrintT(other) == PrintF(other); PrintF(Lit(d)) is the digit and PrintF(other) == "(" + PrintE(other) + ")" (decreases e, RankE/RankT/RankF(e), frozen). Prove `WF(e) ==> ParseE(PrintE(e)) == Some((e, ""))`. So 1+2*3 prints without parentheses, while (1+2)*3 and 1+(2+3) keep theirs.
- **Constructs:** mutually recursive lemmas on the same value with lexicographic decreases e, rank; a generalised induction hypothesis ('continue as if e had just been parsed'); left-associativity through tail functions
- **Milestones:**
  1. lemma LF(e: Expr, rest: string) requires WF(e) ensures ParseF(PrintF(e) + rest) == Some((e, rest))
  2. lemma LT(e: Expr, rest: string) requires WF(e) ensures ParseT(PrintT(e) + rest) == TTail(e, rest)
  3. lemma LE(e: Expr, rest: string) requires WF(e) && !(|rest| > 0 && rest[0] == '*') ensures ParseE(PrintE(e) + rest) == ETail(e, rest)
  4. the three lemmas recurse into each other on the same e: give them decreases e, RankE(e) / RankT(e) / RankF(e), like the printers
- **Notes:** Probed (draft p11, 5M, about 50 proof lines; not re-run). Key insight: the naive IH `ParseT(PrintT(e) + rest) == Some((e, rest))` is false when rest starts with '*', and the provable form returns TTail(e, rest). Without the frozen per-constructor rank functions, Dafny rejects termination of the printers and lemmas. The main claim is a lemma about frozen code, so there is no shortcut. Builds on parenthesized_expr_parser.

#### H049 · LZ77: decompress inverts compress

`lz77_greedy_round_trip` · hard · 45-90 min

- **Spec:** Frozen token format `Token = Lit(c: char) | Copy(dist: nat, len: nat)`. `CopyOut(out, dist, len)` appends len chars one at a time, each copied from dist positions back, so a copy with len > dist repeats a pattern. `Decode(ts, out): Option<string>` is None when a Copy has dist == 0 or dist > |out|. Constants: Window = 8 and MinMatch = 3. `MatchLen(s, j, i)` is the length of the common run of s[j..] and s[i..] (j < i). `Best(s, i, d)` is the longest match over distances 1..d, with the smallest distance winning ties. The greedy `Compress(s, i)` uses Best(s, i, min(i, Window)): it emits Copy when the match has len >= MinMatch, and Lit(s[i]) otherwise. Prove `Decode(Compress(s, 0), "") == Some(s)`, and that every Copy(d, l) in Compress(s, 0) has 1 <= d <= Window and l >= MinMatch.
- **Constructs:** overlapping copy semantics, a trigger-friendly position quantifier, induction on |s| - i with a growing output prefix, Option-valued decoding
- **Milestones:**
  1. lemma MatchLenOk(s: string, j: nat, i: nat, k: nat) requires j < i <= |s| && k < MatchLen(s, j, i) ensures s[j + k] == s[i + k]
  2. lemma BestOk(s: string, i: nat, d: nat) requires i <= |s| && d <= i ensures var (bd, bl) := Best(s, i, d); bl > 0 ==> 1 <= bd <= d && bl == MatchLen(s, i - bd, i)
  3. lemma CopyOutOk(s: string, i: nat, d: nat, l: nat) requires 1 <= d <= i && i + l <= |s| && forall p :: i <= p < i + l ==> s[p - d] == s[p] ensures CopyOut(s[..i], d, l) == s[..i + l]
  4. lemma RoundTrip(s: string, i: nat) requires i <= |s| ensures Decode(Compress(s, i), s[..i]) == Some(s), by induction on |s| - i
- **Notes:** Probed (draft p07c, 5M, about 45 proof lines). Trap re-verified (r02): `forall k :: 0 <= k < l ==> s[i - d + k] == s[i + k]` gets a no-trigger warning, which is an error. Quantify over positions p instead; then the overlap case needs no special treatment. The compressor is frozen, so an all-literals compressor is no escape. A parametric window is left for a later variant.

#### H050 · Base64 with padding

`base64_round_trip` · hard · 60-120 min

- **Spec:** Frozen RFC 4648 section 4 subset: standard alphabet A-Z a-z 0-9 + /, '=' padding, no whitespace, canonical with pad bits zero (section 3.5). It consists of the byte newtype; `Sym(v)` for 0 <= v < 64; `Val(c): Option<int>`, its inverse on the alphabet; and `Encode(bs)`. In Encode, each 3-byte group with n = b0*65536 + b1*256 + b2 becomes the symbols of n/262144, n/4096%64, n/64%64 and n%64; a final single byte becomes 2 symbols + "=="; a final 2 bytes become 3 symbols + "=". Also frozen is the strict `Decode(s): Option<seq<byte>>`: |s| % 4 == 0, groups of 4 from the front, '=' only as "xx==" (second sextet % 16 == 0) or "xxx=" (third sextet % 4 == 0) in the last group, anything else None. Prove the {:induction false} lemmas Complete `Decode(Encode(bs)) == Some(bs)` and Sound `Decode(s) == Some(bs) ==> Encode(bs) == s`.
- **Constructs:** bit regrouping 3x8 = 4x6 in integer arithmetic, quotient-uniqueness lemmas with literal divisors, padding tails, a canonicity proof, induction in 4-char / 3-byte steps
- **Milestones:**
  1. lemma SymVal(v: int, c: char) ensures 0 <= v < 64 ==> Val(Sym(v)) == Some(v); and Val(c) == Some(v) ==> 0 <= v < 64 && Sym(v) == c
  2. lemma Q64(n: int, q: int, r: int) requires n == q * 64 + r && 0 <= r < 64 ensures n / 64 == q && n % 64 == r (and the same for 256, 4096, 65536, 262144)
  3. lemma Group3 / Ungroup: the 4 sextets of a 3-byte group recombine to the 3 bytes, and the 3 bytes decoded from any 4 sextets re-encode to those sextets
  4. tail lemmas for 1 and 2 trailing bytes, including the pad-bit condition (second sextet % 16 == 0, resp. third sextet % 4 == 0)
  5. induction over the input in groups: Complete on bs, Sound on s
- **Notes:** Reshaped: the decoder is frozen. With a learner-written decoder, validating by re-encoding makes Sound (the pad-bit lesson) free. The draft's length lemma is dropped, because it is proved automatically. Re-verified: the nested / and % are out of resource on their own (r03), and a generic symbolic-divisor lemma is out of resource too (r14). Both directions of the regrouping verify at 5M with the five empty-bodied literal-divisor lemmas (forward: draft p06c; reverse: r14, 8 calls). Solution path: SymVal, Q lemmas, Group3/Ungroup, two tail lemmas, then two inductions. hex_round_trip is the fixed-width warm-up. The strict pad-bit choice is RFC 4648 section 3.5's MAY-reject option, stated in the GOAL.

#### H051 · UTF-8 validation by automaton

`utf8_dfa_validator` · hard · 45-90 min

- **Spec:** Frozen RFC 3629 subset: the byte newtype, IsScalar, Cont, EncodeCp and DecodeOne exactly as in utf8_decode_canonical. Also frozen: `DecodeAll(bs): Option<seq<int>>` (repeated DecodeOne, decreases |bs|); a 9-state automaton `State = Accept | Tail1 | Tail2 | Tail3 | AfterE0 | AfterED | AfterF0 | AfterF4 | Reject` with `Step(st, b)` encoding the section 4 table (00..7F stays in Accept; C2..DF goes to Tail1; E0 to AfterE0, which needs A0..BF; ED to AfterED, which needs 80..9F; E1..EC and EE..EF to Tail2; F0 to AfterF0, which needs 90..BF; F1..F3 to Tail3; F4 to AfterF4, which needs 80..8F; C0, C1 and F5..FF reject; Reject absorbs); and `Run(st, bs)` from the front. Prove the {:induction false} lemma DfaAgrees: `Run(Accept, bs) == Accept <==> DecodeAll(bs).Some?`. `method Validate(a: array<byte>) returns (ok: bool)` with ensures `ok <==> DecodeAll(a[..]).Some?` has a frozen body: one pass that steps the automaton, then a call to DfaAgrees. The learner writes only its loop invariant.
- **Constructs:** a byte-level state machine as a spec function, relating automaton states to the decoder's arithmetic range tests, explicit unfolding of a recursive function over a short prefix, strong induction on the buffer, a suffix-form loop invariant
- **Milestones:**
  1. lemma RunReject(bs: seq<byte>) ensures Run(Reject, bs) == Reject; and RunApp(st, x, y) ensures Run(st, x + y) == Run(Run(st, x), y)
  2. lemma Unit(bs: seq<byte>) requires |bs| > 0 ensures DecodeOne(bs).Some? ==> 1 <= DecodeOne(bs).value.1 <= |bs| && Run(Accept, bs) == Run(Accept, bs[DecodeOne(bs).value.1..]); and DecodeOne(bs).None? ==> Run(Accept, bs) != Accept
  3. DfaAgrees by strong induction on |bs|, using Unit
  4. Validate invariant: Run(st, a[i..]) == Run(Accept, a[..])
- **Notes:** Reshaped: in the draft, Validate's spec was met by `ok := DecodeAll(a[..]).Some?` (DecodeAll is compiled), so the theorem is now a frozen lemma and Validate's body is frozen. Freezing DecodeOne in both UTF-8 problems also removes the draft's spoiler. Probed, full solution (r15c, 5M, 13 verified, about 45 lines): Unit needs the explicit `Run(st, u) == Run(Step(st, u[0]), u[1..])` unfold asserts up to depth 4 plus RunReject on the tails, and r15d without them fails. RunApp's base case needs `assert x + y == y`. Retiered from 75-120 to 45-90 min, since SMT does the 9-state case analysis once the unfolding is given. The design is Hoehrmann-style, with the states named after the RFC table.

#### H052 · Horspool string search

`horspool_search` · hard · 45-90 min

- **Spec:** Frozen: `MatchAt(p, t, i)` = 0 <= i && i + |p| <= |t| && t[i..i + |p|] == p; `LastBefore(p, c, k)`, the largest j < k with p[j] == c, or -1 (recursion on k); and the bad-character shift `Shift(p, c) = |p| - 1 - LastBefore(p, c, |p| - 1)`. `method Horspool(p: string, t: string) returns (r: int)` requires |p| > 0, and ensures `r == -1 ==> forall k :: 0 <= k ==> !MatchAt(p, t, k)` and `r != -1 ==> MatchAt(p, t, r) && forall k :: 0 <= k < r ==> !MatchAt(p, t, k)` (first occurrence). Its body is frozen. It builds a `map<char, int>` table (tbl[p[j]] := |p| - 1 - j for j < |p| - 1). Then, while i <= |t| - |p|, it returns i if the window matches; otherwise it takes sh := tbl[c] (or |p| if c is absent) for the window's last char c, calls the learner's lemma `Skip(p, t, i, sh)`, and does i := i + sh. The learner writes both loops' invariants and the statement and proof of Skip.
- **Constructs:** skip soundness (no match in the skipped window), a 'last occurrence' recursive spec with an induction lemma, a map-valued loop invariant (last write wins), frozen code with invariant slots and a lemma hook
- **Milestones:**
  1. lemma LastBeforeOk(p: string, c: char, k: int) requires 0 <= k <= |p| ensures -1 <= LastBefore(p, c, k) < k && (LastBefore(p, c, k) >= 0 ==> p[LastBefore(p, c, k)] == c) && forall j :: LastBefore(p, c, k) < j < k ==> p[j] != c
  2. table-loop invariants: forall d :: d in tbl ==> tbl[d] == |p| - 1 - LastBefore(p, d, j), and forall d :: d !in tbl ==> LastBefore(p, d, j) == -1
  3. lemma Skip(p: string, t: string, i: int, sh: int) requires |p| > 0 && 0 <= i && i + |p| <= |t| && !MatchAt(p, t, i) && sh == Shift(p, t[i + |p| - 1]) ensures 1 <= sh && forall k :: i <= k < i + sh ==> !MatchAt(p, t, k)
  4. search-loop invariants: forall k :: 0 <= k < i ==> !MatchAt(p, t, k), and the table equals Shift (forall d :: d in tbl ==> tbl[d] == Shift(p, d); d !in tbl ==> Shift(p, d) == |p|)
- **Notes:** New (it replaces the regex hard, which moves to 08). The code is frozen because, without it, a naive search over every i meets the spec (an old M01-sized problem). Probed, full solution (r09b, 5M, 8 verified, about 35 lines): Skip derives a contradiction from p[i + |p| - 1 - k] == t[i + |p| - 1] with `assert t[k..k + |p|][j] == t[i + |p| - 1];`. Without the LastBeforeOk call: 4 errors (r09c). The table invariant is maintained automatically, so no table hook is needed (a hook with map-update quantifiers warned about triggers). Named subset: Horspool's bad-character rule only, without the good-suffix rule; the window is compared by slice equality.

#### H053 · KMP prefix function

`kmp_prefix_function` · hard · 60-120 min

- **Spec:** Frozen: `IsBorder(t, k)` and `predicate LongestProperBorder(t: string, v: nat) { v < |t| && IsBorder(t, v) && forall k :: v < k < |t| ==> !IsBorder(t, k) }`. `method PrefixFunction(s: string) returns (pi: array<nat>)` ensures `pi.Length == |s|` and `forall i :: 0 <= i < |s| ==> LongestProperBorder(s[..i + 1], pi[i])`. Its body is the frozen Knuth-Morris-Pratt code. It sets pi[0] := 0 and calls `Init(s)`. Then, for i from 1: `var j: nat := pi[i - 1]`; `while j > 0 && s[j] != s[i] { Fallback(s, i, j, pi[j - 1]); j := pi[j - 1]; }`; `var r := if s[j] == s[i] then j + 1 else 0`; `Final(s, i, j, r)`; `pi[i] := r`. The learner writes the two loops' invariants and the statements and proofs of the hook lemmas Init, Fallback and Final.
- **Constructs:** border algebra (a border of a border), an inner fallback loop with decreases j, a maximality invariant over skipped candidates, array writes with a 'prefix of pi correct' invariant that the inner loop must restate, frozen code with lemma hooks
- **Milestones:**
  1. lemma BorderOfBorder(t: string, j: nat, k: nat) requires IsBorder(t, j) && k <= j ensures IsBorder(t, k) <==> IsBorder(t[..j], k)
  2. lemma Extend(s: string, i: nat, k: nat) requires 0 < k <= i < |s| ensures IsBorder(s[..i + 1], k) <==> IsBorder(s[..i], k - 1) && s[k - 1] == s[i]
  3. lemma Fallback(s: string, i: nat, j: nat, j2: nat) requires 0 < j < i < |s| && IsBorder(s[..i], j) && LongestProperBorder(s[..j], j2) && s[j] != s[i] && forall k :: j < k < i && IsBorder(s[..i], k) ==> s[k] != s[i] ensures IsBorder(s[..i], j2) && j2 < j && forall k :: j2 < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
  4. lemma Final(s: string, i: nat, j: nat, r: nat) requires 0 <= j < i < |s| && IsBorder(s[..i], j) && (j == 0 || s[j] == s[i]) && r == (if s[j] == s[i] then j + 1 else 0) && forall k :: j < k < i && IsBorder(s[..i], k) ==> s[k] != s[i] ensures LongestProperBorder(s[..i + 1], r)
  5. loop invariants: outer forall q :: 0 <= q < i ==> LongestProperBorder(s[..q + 1], pi[q]); inner j < i && IsBorder(s[..i], j), the no-candidate-above-j clause, and the outer pi clause restated
- **Notes:** Reshaped: the code is frozen because, without it, calling the brute-force LongestBorder (the medium's solution) for each prefix meets the spec in about 15 min. Probed, full solution (r07e, 5M, 14 verified, about 60 learner lines). Traps measured: the frozen code must declare `var j: nat`; the inner loop must restate the pi invariant (r07b fails without it); a forall statement over IsBorder needs `{:trigger IsBorder(s[..i + 1], k)}`. The frozen calls fix the hook lemmas' names and arities, so these milestones can be restated but not deleted (see open questions). Builds on longest_border_brute_force.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Sequence prefix operators <= and < on strings (re-verified) | yes | r01_prefix.dfy: `"ab" <= "abc" && "ab" < "abc" && !("abc" < "abc")` verifies with an empty body; `!("b" <= "abc")` fails with an empty body; `!("ba" <= "bca")` verifies with `assert "ba"[1] != "bca"[1];` (2 verified, 1 error, as expected) |
| StartsWith via slices equals prefix operator | yes | draft p01: `function StartsWith(p: string, s: string): bool ensures StartsWith(p, s) <==> p <= s { \|p\| <= \|s\| && s[..\|p\|] == p }` verifies (not re-run) |
| User-defined Option of a tuple, .value.1 projection, parser contract | yes | draft p01: ParseChar with `ensures ParseChar(c, s).Some? ==> s == [c] + ParseChar(c, s).value.1` verifies with `if \|s\| > 0 && s[0] == c then Some((c, s[1..])) else None` |
| Cancelling a common prefix needs explicit slice-of-concatenation asserts | yes | r16_cancel.dfy: `lemma CancelEmpty(a, x, y: string) requires a + x == a + y ensures x == y {}` FAILS; with `assert x == (a + x)[\|a\|..]; assert y == (a + y)[\|a\|..];` it verifies. `(x + y)[1..] == x[1..] + y` alone is automatic |
| Compiled bounded quantifiers / recursive predicates give one-line escapes | yes | r04_dyck_escape.dfy: `method IsDyck(s) returns (b) ensures b <==> Dyck(s) { b := Dyck(s); }` (Dyck with a bounded `exists i :: 1 <= i < \|s\| && ...`) and M12's `b := forall i :: 0 <= i < \|s\| ==> s[i] == s[\|s\| - 1 - i];` both verify (4 verified). r10_m40_escape.dfy: M40's spec is met by `m := map w \| w in words :: Count(words, w);` (3 verified) |
| ghost predicate blocks the direct-call escape | yes | r05_ghost.dfy: with `ghost predicate Dyck`, `b := Dyck(s);` gives 'Error: a call to a ghost predicate is allowed only in specification contexts' |
| Spec regions inside a method body (frozen code with invariant slots) | yes | tools/check.py line 57: `SPEC_BEGIN_RE = re.compile(r"^\s*(?:--\|//)\s*BEGIN SPEC\s*$")` accepts indented markers. r07e_kmp.dfy / r09b_horspool.dfy / r15c_dfa.dfy split `while guard` // END SPEC / invariants / // BEGIN SPEC `{ ... }`, and Dafny verifies them (not run through ./check, since the repo must stay untouched) |
| KMP prefix function: full solution with frozen body and lemma hooks | yes | r07e_kmp.dfy: 14 verified at 5M. Frozen code calls Init(s), Fallback(s, i, j, pi[j - 1]), Final(s, i, j, r); learner lemmas BorderOfBorder, Extend, Fallback, Final, Init, about 60 lines. Traps measured: `var j := pi[i - 1]` infers int, so IsBorder(s[..i], j) fails a nat subset check (the frozen code must say `var j: nat`); without restating `forall q :: 0 <= q < i ==> LongestProperBorder(s[..q + 1], pi[q])` as an inner-loop invariant, the Fallback precondition fails (r07b: 4 errors); a `forall k \| ... ensures !IsBorder(...)` statement warned 'Could not find a trigger' until given `{:trigger IsBorder(s[..i + 1], k)}` |
| KMP spec via LongestProperBorder predicate (no trigger warning) | yes | r07e_kmp.dfy: `predicate LongestProperBorder(t: string, v: nat) { v < \|t\| && IsBorder(t, v) && forall k :: v < k < \|t\| ==> !IsBorder(t, k) }` plus `ensures forall i :: 0 <= i < \|s\| ==> LongestProperBorder(s[..i + 1], pi[i])`: no warnings |
| Horspool search: full solution with frozen body and one Skip hook | yes | r09b_horspool.dfy: 8 verified at 5M (LastBeforeOk by {:induction false} recursion, Skip with a forall statement plus `assert t[k..k + \|p\|][j] == t[i + \|p\| - 1];`, five loop invariants including the map table `forall d :: d in tbl ==> tbl[d] == \|p\| - 1 - LastBefore(p, d, j)`). r09c (no LastBeforeOk call): 4 errors. r09d (empty Skip): 2 errors. A helper lemma whose ensures quantifies over `tbl[p[j] := ...][d]` warned 'Could not find a trigger', and is unnecessary: the table invariant is maintained automatically |
| UTF-8: frozen RFC 3629 decoder, Complete automatic, Canonical needs work | yes | r06_utf8.dfy (frozen EncodeCp + range-test DecodeOne): `Complete(cp, rest) requires IsScalar(cp) ensures DecodeOne(EncodeCp(cp) + rest) == Some((cp, \|EncodeCp(cp)\|)) {}` verifies EMPTY; Canonical (`IsScalar(cp) && 1 <= n <= \|b\| && b[..n] == EncodeCp(cp)`) is out of resource at 10M. r06b_utf8.dfy: Canonical verifies at 5M (10 verified) with `lemma DM(h, l) requires h >= 0 && 0 <= l < 64 ensures (h * 64 + l) / 64 == h && (h * 64 + l) % 64 == l {}`, a split on n, `assert cp / 4096 == cp / 64 / 64;` and `assert b[..3] == [b[0], b[1], b[2]];`, about 25 lines |
| UTF-8 DFA agrees with the decoder: full solution | yes | r15c_dfa.dfy: 13 verified at 5M (9-state Step from the RFC 3629 table, Run from the front, DecodeAll; RunReject, RunApp, Unit, DfaAgrees by strong induction, Validate with the invariant `Run(st, a[i..]) == Run(Accept, a[..])`), about 45 lines. r15d (Unit without the explicit `Run(st, u) == Run(Step(st, u[0]), u[1..])` unfold asserts): 2 errors. RunApp needs `else { assert x + y == y; }` in the base case |
| Nested division by literal constants (base64 sextets), re-verified | **no** | r03_group.dfy: `(n / 262144) * 4 + (n / 4096 % 64) / 16 == b0` for n = b0*65536 + b1*256 + b2 with an empty body: '1 out of resource' at 10M. r14: generic `lemma Q(n, d, q, r) requires d > 0 && n == q * d + r && 0 <= r < d ensures n / d == q && n % d == r {}` is out of resource |
| Workaround: literal-divisor quotient lemmas (both base64 directions) | yes | r14_b64rev.dfy: Q64/Q256/Q4096/Q65536/Q262144 (empty bodies) verify. Rev (4 sextets -> n -> 3 bytes -> re-encoded sextets equal the originals) verifies at 5M with 8 Q-lemma calls (13 verified). Draft p06c: the forward Group3 verifies at 5M with the same lemmas |
| Trigger warning for offset arithmetic in LZ77 copy precondition (re-verified) | **no** | r02_lz_trig.dfy: `forall k :: 0 <= k < l ==> s[i - d + k] == s[i + k]` gives 'Could not find a trigger' and 'Compilation failed because warnings were found'. r02b with `forall p :: i <= p < i + l ==> s[p - d] == s[p]`: 1 verified, no warning |
| LZ77 greedy round trip with position-indexed quantifier | yes | draft p07c_lz77.dfy: MatchLenOk, BestOk, CopyOutOk, RoundTrip(s, i): `Decode(Compress(s, i), s[..i]) == Some(s)` verify at 5M (15 verified) (not re-run) |
| Dyck: reshaped spec (ghost Dyck, frozen ghost Depth/Ok, frozen equivalence lemma) | yes | r08_dyck_spec.dfy: ghost Dyck with existential split, ghost Depth (from the back), ghost Ok (all parens, every prefix Depth >= 0, total 0) resolve with no trigger warnings; `CounterIsGrammar(s) ensures Ok(s) <==> Dyck(s)` fails with an empty body both with and without {:induction false}. Draft p12g: the proof route (DepthApp, WrapOk, first-return ghost loop) verifies at 5M once Ok is opaque or the lemma has {:isolate_assertions} |
| Lexicographic order: ghost Lt, Trans by recursion, Compare by one loop | yes | r11_lex.dfy: 5 verified at 5M. `{:induction false} Trans` with body `if \|a\| > 0 && a[0] == b[0] && b[0] == c[0] { Trans(a[1..], b[1..], c[1..]); }`; helper Drop(s, t, i) (s[..i] == t[..i] ==> (Lt(s, t) <==> Lt(s[i..], t[i..])) && (s == t <==> s[i..] == t[i..])); Compare's three ensures (which imply trichotomy) verify after Drop(s, t, i); Drop(t, s, i) |
| Prefix-free codes decode uniquely | yes | r12_pfx.dfy: the PrefixFree/InRange/Enc spec resolves without warnings; `{:induction false} Unique` verifies with about 15 lines (comparable prefixes via `if \|a\| <= \|b\| { assert a <= b; }`, cancel via `assert x == (a + x)[\|a\|..]`, a recursive call). The same lemma WITHOUT {:induction false} and with an empty body fails, so it is not automatic |
| Quoted string literal: learner scanner, Complete and Sound | yes | r13_quote.dfy: 7 verified at 5M. The learner's Unquote/Body (escape state), BodyComplete (induction on s with `assert t == e + (Escape(s[1..]) + "\"" + rest)`), BodySound (induction on \|t\|), and the frozen Complete/Sound lemmas, about 50 lines in all |
| Prefix-parser termination by function postcondition, incl. mutual recursion | yes | draft p04/p11: `function Parse(s: string): Option<(Expr, string)> ensures Parse(s).Some? ==> \|Parse(s).value.1\| < \|s\| decreases \|s\|` verifies; ParseE/ETail/ParseT/TTail/ParseF with `decreases \|s\|, 3/2/1/0/0` verify (not re-run) |
| Per-constructor rank in lexicographic decreases (precedence printers and lemmas) | yes | draft p11_prec.dfy: printers fail 'cannot prove termination' without the rank; with `decreases e, RankE(e)` etc., LE/LT/LF + RoundTrip verify at 5M (20 verified) (not re-run) |
| {:induction false} needed to stop automatic induction (hex) | yes | draft p14_easy.dfy: without the attribute, `HexDecode(s) == Some(bs) ==> HexEncode(bs) == s` verifies with an empty body; with `{:induction false}` it fails (not re-run) |
| Recursive predicate with existential split points, no trigger warnings | yes | r04/r08: `exists i :: 1 <= i < \|s\| && s[i] == ')' && Dyck(s[1..i]) && Dyck(s[i + 1..])` with `decreases \|s\|` resolves without warnings. Draft p02/p03: the regex Matches/Brzozowski proofs also verify, which is handed over to topic 08 |

**Open questions for the topic pilot:**

- M12 (palindrome) and M40 (word frequency) have probed one-line escapes: `b := forall i :: ...` and `m := map w | w in words :: Count(words, w)`. The migration keeps specs unchanged. Should they get a spec change and refreeze when they move here (e.g. a frozen two-pointer loop body for M12, or a ghost Count for M40, though a compiled copy of a ghost Count still escapes), or are they accepted as known and noted in Traps?
- Frozen-code problems (horspool_search, kmp_prefix_function, the Validate method of utf8_dfa_validator) put spec regions inside method bodies and call learner lemmas by name. Dafny accepts the layout, and the checker's regex allows indented markers, but this was not run through ./check --freeze/--stubs or guide_sync.py, because the repo must stay untouched. The topic pilot should confirm both tools handle it. Should it also confirm that hook lemmas, whose names are fixed by frozen calls, are acceptable as milestones that can be restated but not deleted (DESIGN 9 calls milestones optional)?
- With regex derivatives moved to 08 (per BUILD_SPEC's topic table), the draft's probes p02/p03 (existential Matches semantics without trigger warnings; NullableCorrect + DerivCorrect at 5M, about 55 lines) should be handed to the 08 pilot, whose catalog run failed. Who carries them over?
- dyck_counter_equals_grammar: Ok is frozen and non-opaque, and the measured out-of-resource fix was to make Ok opaque or isolate assertions. Is it acceptable that the learner proves against an opaque copy of Ok, or should the frozen Ok itself be `opaque`, which would add reveal to the lesson?
- quoted_string_literal is measured at about 50 lines (r13), the upper end of medium. Keep both directions at 15-20 min, or drop Sound and keep it as an optional milestone?

<details><summary>Reviewer's changes to the draft</summary>

- Dropped regex_brzozowski_derivatives: BUILD_SPEC's topic table assigns 'regex derivatives' to 08 Languages, compilers, automata, so keeping it here would duplicate that topic. Scope and modeling rules updated (regex removed from the named subsets).
- Added hard horspool_search (bad-character skip soundness plus a map table), fully probed (r09b), to keep 7 hards. It teaches skip-window soundness, which no other entry covers.
- Reshaped dyck_counter_equals_grammar: in the draft, `b := Dyck(s)` solved it in one line (probed, r04). Dyck is now a ghost predicate, and the counter characterisation Ok plus the equivalence lemma CounterIsGrammar are frozen, so the learner can no longer define Ok := Dyck.
- Reshaped kmp_prefix_function: the brute-force-per-prefix escape (the medium's solution in a loop) met the spec. The KMP body is now frozen, with invariant slots and three lemma hooks. Probed end to end (r07e). Recorded the traps: `var j: nat`, restating the pi invariant in the inner loop, and a forall-statement trigger.
- Reshaped utf8_dfa_validator: `ok := DecodeAll(a[..]).Some?` met the spec. The theorem DfaAgrees is now a frozen lemma and Validate's body is frozen. Probed end to end (r15c), so time is retiered from 75-120 to 45-90 min. The DecodeOne spoiler is resolved by freezing DecodeOne in the medium too.
- Reshaped the UTF-8 medium into utf8_decode_canonical, with the decoder frozen. With a learner decoder, validation by re-encoding makes Canonical free and Complete is automatic (probed, r06), which left nothing to do. Canonical on the frozen decoder is out of resource empty and verifies in about 25 lines (r06b). Complete is kept only as a frozen check.
- Reshaped base64_round_trip: Decode is frozen, so the pad-bit soundness milestone cannot be skipped by re-encoding. Dropped the automatic length lemma. Verified the reverse regrouping arithmetic (r14) to back up the Sound direction.
- Reshaped parenthesized_expr_parser: Parse's body is frozen, the termination clause is the editable line, and only Complete is proved. This cuts it from about 30-45 min to an honest 15-20, and removes the overlap with quoted_string_literal (which keeps the 'write the scanner and prove both directions' lesson).
- Reshaped lexicographic_order: Lt is ghost, so `if Lt(s, t) ...` does not compile. Dropped the separate Trichotomy lemmas, because Compare's three ensures already imply totality and asymmetry. Probed end to end (r11).
- Dropped parse_decimal_int: with frozen compilable WellFormed and Value, `r := if WellFormed(s) then Ok(...) else Err` solved it in one line, and making them ghost only adds a trivial compiled copy. What remains overlaps E044 (Horner) and 05 (number bases).
- Replaced the easy caesar_shift_round_trip with cancel_common_prefix (probed, r16). Caesar duplicated E027's char-cast construct, and its frozen round-trip lemma passed with an empty body, against DESIGN 4. The new warm-up is the concatenation-cancel step that the prefix-free, quoted, parser and LZ77 proofs all use.
- Probed the previously unprobed mediums end to end: prefix_free_code_injective (r12; not automatic even without the attribute) and quoted_string_literal (r13, 7 verified).
- Added modeling rules: 'no compilable shortcut' (ghost predicates, frozen theorem lemmas, frozen algorithm bodies with invariant slots and hooks); when the decoder is learner-written vs frozen; Horspool and KMP as named subsets; and {:induction false} explanations go into GOAL + Traps rather than a card (BUILD_SPEC 3.9).
- Re-verified the riskiest feature claims myself: prefix operators (r01), the LZ77 trigger warning and its fix (r02/r02b), nested base64 division out of resource (r03) and the symbolic-divisor lemma out of resource (r14). All matched the draft except the coverage gaps above. Added evidence rows for the escapes (r04, r10), the ghost block (r05), and the full KMP/Horspool/DFA/UTF-8 Canonical/quoted/prefix-free/lex solutions.
- Flagged known one-line escapes in the absorbed M12 and M40 (probed); their specs stay unchanged under the migration rule. Confirmed all four absorbed problems are present with the correct existing_id and current titles: M12 Palindrome check, M35 Run-length encoding, M40 Word frequency, M42 Binary round trip.
- Final count: 3 easy, 12 medium (4 absorbed), 7 hard. Teaching order puts the UTF-8 medium before the DFA hard, borders before KMP, and parenthesized before precedence.

</details>

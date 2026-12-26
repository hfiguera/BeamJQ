# Testing and verification

The [compatibility suite](compatibility.md#run-locally) compares BeamJQ with jq.
ExUnit tests exercise the Elixir API, including stream cleanup and error
handling. Lynx translates selected Elixir functions into Lean so that
individual properties can be proved over a specified range of inputs.

For a summary of what each proof covers, start with the
[verification checklist](verification-checklist.md). The
[translation limits](#lynx-translation-limit) explain why the proofs do
not yet cover the full path from filter source to public results.

## Quality checks

CI runs the Elixir tests, doctests and jq comparisons on Elixir 1.18 with
OTP 27, 1.19 with OTP 28, and 1.20 with OTP 29. The Lean proofs, static
checks and performance comparisons run on the pinned toolchain. To run
the Elixir tests without the proofs, use `mix test --exclude laws`.

Use the versions in [.tool-versions](../.tool-versions) and install
[Elan](https://github.com/leanprover/elan). From the repository root, run
`lean --version` to select the version in [lean-toolchain](../lean-toolchain).
The following commands match the checks in [CI](../.github/workflows/ci.yml).

```sh
export MIX_ENV=test
mix deps.get --check-locked
mix format --check-formatted
mix test --warnings-as-errors --exclude laws
LEAN_NUM_THREADS=2 mix test --warnings-as-errors --only laws --max-cases 4 --timeout 300000
mix credo --strict
mix ex_dna lib compat --max-clones 0
mix run --no-start compat/check_credence.exs
mix dialyzer
```

The second test command runs only the proofs. Each proof group starts a Lean
process, so CI runs up to four groups at once with two Lean threads each.
With an empty cache, a group can take longer than ExUnit's default minute.
The five-minute timeout applies only to proof groups. Set `LYNX_CACHE=0`
to recheck every proof.

Each nonconcurrent law ranges over inputs. Check the `requires` clause
for its domain. For example, the [URI laws](../test/uri_format_laws_test.exs)
verify encoding for arbitrary binaries and round trips for valid UTF-8.
The [trim law](../test/value_laws_test.exs) checks all three directions
on the empty string, combining the former leading and trailing trim checks.
The [cyclic sort law](../test/ieee_path_order_laws_test.exs) verifies both
the strict comparison cycle and its effect on sorting arbitrary payloads.
The [stream counter law](../test/counter_laws_test.exs) uses Lynx’s bounded
concurrency checker on a fixed sequence of atomic operations.

Lynx checks that a function called from another module is exported.
The [`defverified` macro](../lib/beam_jq/internal.ex) compiles the same
function body as `def` under `MIX_ENV=test` and `defp` in other builds.
This lets the laws call internal helpers directly while keeping them
private in the published library.

Several proofs need the abstract code for OTP’s `:lists`. If that module
is stripped, `mix test` recompiles the installed `stdlib/src/lists.erl`
with debug information. It checks the BEAM module checksum against the
running `:lists` before starting a separate test VM with the rebuilt file.
If the source is installed elsewhere, set `BEAMJQ_OTP_LISTS_SOURCE` to
the path of the matching `lists.erl`. Missing or mismatched source fails
the proof run. `mix test --exclude laws` works without this source.

For repeated local duplication checks, run
`mix ex_dna lib compat --max-clones 0 --cache`. ExDNA reuses the result
when the sources are unchanged. CI runs the full scan. An analyzer crash
fails the check so a skipped file cannot hide clones.

## Documentation and packaging

CI builds the API docs on the pinned toolchain and treats ExDoc warnings
as errors. It also unpacks the Hex package and compiles it in production
mode to catch files missing from the package. Run both checks from the
repository root.

```sh
export MIX_ENV=dev
mix deps.get --only dev --check-locked
mix docs --warnings-as-errors
package_dir=$(mktemp -d)
mix hex.build --unpack --output "$package_dir/beamjq"
(cd "$package_dir/beamjq" && MIX_ENV=prod mix compile --warnings-as-errors)
```

Open `doc/index.html` to review the API and changelog. The unpacked files
remain in `$package_dir/beamjq` for inspection. These commands publish nothing.

## Performance

Performance tests run separately in production mode.
See the [benchmark guide](../bench/README.md),
[performance audit](../bench/audit/README.md) and
[maintainability review](performance-review.md).

## Bugs found during verification

Pinned jq 1.8.2 supplied these counterexamples while the Lynx laws were being developed.

- **Equal values in different slots.** With `{"row":[[1,2],[1,2],[3]]}`, `path(.row[0.3] as $v | .row[1.8] | $v)` used to return `["row",1.8]`. Pinned jq raised `Invalid path expression with result [1,2]` because the fractional selectors address slots `0` and `1`. The Lynx laws verify index normalization for decimal selectors with up to 17 coefficient digits and a finite cached value. Within that domain, aliases that normalize to the same index compare identically. The location proof distinguishes different nonnegative indices after a common path prefix. Pinned jq checks that a valid `path` result still returns the original selector, such as `0.8`. [jq fixture](../compat/supplemental.ex#L4898) · [Selector proof](../test/decimal_selector_laws/Selector.lean) · [Location proof](../test/core_evaluator_laws/Navigation.lean)
- **Embedded NUL in escaped output.** `@html`, `@tsv`, `@csv`, and `@sh` used to emit a literal NUL byte. Pinned jq emitted the two characters `\0`. The Lynx proofs verify that the shared scanner applies each byte’s substitution once in input order, including the NUL rule. They also verify the delimiter and quote rules for CSV and shell fields. [HTML and TSV fixture](../compat/supplemental.ex#L813) · [CSV and shell fixture](../compat/supplemental.ex#L819) · [Byte substitution proof](../test/format_escape_laws/ByteEscapes.lean) · [Quoting proof](../test/format_escape_laws/Quotes.lean)
- **Arrays supplied as Elixir lists.** Pinned jq formatted the input array and the array rebuilt by `[.[]]` the same way. BeamJQ’s `@csv` and `@tsv` rejected an input passed as a plain Elixir list, and `@sh` treated it as a single field. Lynx checks concrete formatter calls for the two array representations. The general row laws verify that successful fields keep their order, retain empty fields, and have one separator between adjacent fields. The first field error stops the scan. [Raw and rebuilt array fixture](../compat/supplemental.ex#L825) · [Shell fixture](../compat/supplemental.ex#L819) · [Row proofs](../test/format_escape_laws/Rows.lean)
- **Input filename after an empty read.** With synthetic null input, `input_filename` starts as null. Once `inputs` tries to read an empty source, pinned jq reports `<stdin>` and line `0`. BeamJQ kept returning null because it relied on the number of successful reads. The Lynx laws now verify metadata projection for unopened, suspended, and exhausted input sources. [EOF fixture](../compat/supplemental.ex#L94) · [Input metadata proofs](../test/input_effect_laws_test.exs)

## What the laws cover

### Builtins, captures and special functions

The builtin registry laws check the date aliases and both `paths` signatures. They verify that source lookup selects the declared date definition by name and arity and rejects an undeclared arity. Pinned jq checks the full ordered signature list and the behavior of the date aliases.

The pattern capture law checks any capture map and name. It lowers a present capture to the variable for its slot and an absent capture to a null literal. Pinned jq checks destructuring alternatives that fill absent variables with null. The full pattern compiler still reaches the `Enum.reduce/3` translation cycle in Lynx 0.2.0.

The [UTF-8 offset proof](../test/boundary_laws/RegexEngine.lean) checks every in-range byte read. Starting anywhere in a binary, the scanner skips exactly the consecutive bytes in `0x80..0xBF` and stops at the first other byte or the end. This also covers malformed UTF-8.

The regex laws verify that a global match advances by its byte length or by one byte for an empty match. A single match advances past the end of the subject. A separate law checks the rewrites for `\p{Word}` and `\P{Word}`. Pinned jq checks these rules with actual matches. The complete matcher depends on OTP's native regex engine and its diagnostic paths.

The Bessel endpoint laws verify the `J` and `Y` branches at zero and positive infinity. At zero, `J` returns one for order zero and zero for every other integer order, and `Y` returns negative infinity. Both return zero at positive infinity. Pinned jq exercises the public Bessel filters at those endpoints. The general approximation reaches OTP's unsupported native math functions.

The gamma pole law verifies that the zero handler returns infinity with the same sign as either binary64 zero. Pinned jq checks `tgamma` with zeros produced by `copysign`. The full gamma dispatch probe reaches the unsupported `:erlang.system_info/1` through `:os.type/0`, and general gamma evaluation uses native logarithm, sine, and exponentiation.

### Values and strings

The boolean conversion laws verify that the string helper recognizes exactly `"true"` and `"false"` and sends each other value to the invalid-type diagnostic. Pinned jq also checks boolean passthrough in the evaluator and the diagnostic text. The presence laws verify that `has` on null returns false for every key.

The value laws verify `type` for supported representations and count the elements of any finite array. For valid UTF-8, `length` counts the same Unicode scalars as `explode`. Plain and insertion-ordered objects count distinct binary keys, including fields with null values. Overwriting a field preserves the count. The proof cuts off the `invalid_length` diagnostic, whose translation reaches a cycle through `RuntimeError` and `Value.type/1` in Lynx 0.2.0.

The value helper laws verify byte counts for arbitrary binaries, string-key presence in plain and insertion-ordered objects, and numeric magnitude for native and wrapped numbers. The decimal magnitude law verifies the stored sign for binary coefficients with finite approximations. The byte count proof cuts off non-binary error formatting.

The [array presence proof](../test/value_laws/NumericPresence.lean) covers raw lists and tagged arrays of any finite length. It follows native and wrapped integers and floats through conversion, and connects every accepted decimal spelling to its modeled binary64 value, including high-precision rounding. Conversion errors propagate. For example, an oversized wrapped integer can fail in Erlang’s float conversion. On success, `has` checks the open interval from `-1` to `2_147_483_648` before truncating toward zero. The resulting position must be below the array length. Thus `[null] | has(-0.5)` is true and `[null] | has(-1)` is false. NaN and both infinities return false. Invalid-type diagnostics remain outside this proof.

The `explode` proof verifies the translated decoder on the UTF-8 encoding of any finite sequence of Unicode scalars. It returns one numeric code point per scalar in the original order. Pinned jq checks cover all four encoding widths, the boundaries around surrogate code points, and the largest Unicode scalar. The proof uses a cutoff for non-string error formatting.

The `implode` proof verifies scalar normalization for wrapped finite binary64 values and both infinities, including truncation toward zero and substitution of U+FFFD for out-of-range values and surrogates. It verifies the ordered UTF-8 chunks for any finite sequence in that domain and proves that an invalid value stops the walk before later entries. Lynx's iodata lemmas connect the chunk sequence to the returned UTF-8 binary, including for empty input. The composition with `explode` proves that any finite UTF-8 sequence of Unicode scalars round-trips byte for byte. Valid wrapped integer code points pass directly to the UTF-8 encoder. Pinned jq also checks error formatting.

The `startswith` and `endswith` proof covers arbitrary binary inputs and patterns. A match requires the pattern to fit and equal the byte slice at the requested edge. This includes empty patterns, whole-string matches, and patterns longer than the input. The proof covers the binary branches of Elixir's string helpers and cuts off non-binary diagnostics and other pattern types. Pinned jq checks include multibyte UTF-8 and embedded null bytes.

The string `contains` proof verifies that any literal binary pattern matches exactly when it occurs as consecutive bytes in the subject. It connects the production string branch to Lynx's byte matching model and verifies that the empty pattern always matches. The [recursive containment proof](#recursive-containment) reuses the byte matching lemmas for strings at any nesting level.

The literal `split` proof covers arbitrary binary subjects and nonempty separators. Each cut takes the leftmost match in the remaining bytes, consumes the full separator, and retains the field before it even when empty. The last field is always retained after a cut. For one-byte separators, the proof also shows that joining the fields reconstructs the subject and that splitting joined separator-free fields recovers them in order. An empty subject returns `[]`. For an empty separator, the proof verifies that the UTF-8 encoding of any finite sequence of Unicode scalars splits into the separate encoding of each scalar in order. Pinned jq checks combining marks, embedded nulls, and encoding boundary values.

### Escaping and encoding

The HTML, TSV, CSV, and shell escaping laws connect their production replacement tables to a byte-by-byte substitution. Each input byte contributes its replacement or is copied as-is. The result preserves order and leaves replacement text intact, including ampersands and backslashes introduced by escaping. Embedded NUL produces a literal backslash and zero, as in jq. The CSV and shell proofs also verify the surrounding delimiters and each format’s rule for quoting its delimiter inside a field. The row laws preserve field order and insert one separator between adjacent fields, including empty fields. The first field error stops the scan. Pinned jq checks raw and constructed array inputs.

The URI encoding proof connects the production formatter and its OTP callback to the unreserved ASCII set. For any binary, it copies unreserved bytes and converts each other byte to a percent sign and two uppercase hexadecimal digits. This includes NUL and each byte of a multibyte UTF-8 character. The URI decoder syntax law checks that every percent sign is followed by two ASCII hexadecimal digits. The round-trip proof connects both formatters and verifies that decoding the encoder's output recovers the exact original bytes for any input that passes Elixir's UTF-8 validity check.

### Evaluation order and control flow

The core evaluator transition proof covers identity, literals, `empty`, comma, pipes, `inputs`, truthiness, logical negation, and conditionals. Each scheduler step preserves the specified order of values and input requests, including reads through pipes and predicates. Conditional branches use the original value for each result produced by the predicate. For a resolved core filter, a current value, and a finite input list, the complete-run law proves that the scheduler model terminates with the specified ordered outputs and unread input. The proof boundary is the resolved-filter scheduler and its finite input model.

The finite control laws verify that `input` requests one value and produces a catchable `"break"` error at EOF. `halt` discards pending work and retains the unread source for cleanup. The [input cursor laws](../test/input_cursor_laws_test.exs) verify that a list read preserves its tail and an in-bounds integer range read advances by its signed step. [Stream tests](../test/evaluator_stream_test.exs) compare list and range projections with suspended enumerables. They cover skipping, suspension before the first read, resumption after emitted errors, early termination, input metadata and resource cleanup.

The resolved control model composes the finite scheduler with `input`, raised errors, `try`/`catch`, pipes, comma, and `halt`. The protected-run theorem preserves the ordered outputs, terminal outcome, and unread input of the corresponding trace. Only a body error enters its handler. An error or halt in the downstream continuation bypasses that handler, and a halt leaves the pending work unrun. This proof starts from resolved filters and models source reads with a finite list.

The compiler's `and` and `or` lowering is also verified. Each left-hand result determines whether the right-hand filter runs, and short-circuiting skips its input requests.

The binary operator frame and finite trace laws verify right-first evaluation. Each right result runs the left filter on the original input, and all of its left results pair with that right value before the next right result. Both filters share the same source cursor. The operator's arithmetic or comparison runs after the pairs are formed.

### Arithmetic and numeric predicates

The [string repetition proof](../test/repetition_laws/Operators.lean) verifies the exact output bytes for any binary and any repeat count from zero through 2,147,483,647 when the product is below 2,147,483,639 bytes. It starts after numeric conversion and clamping.

The [hypotenuse proof](../test/hypot_laws/Hypot.lean) checks the scale factor used by `hypot`. It follows the rounded square and addition into the binary64 square root. If the rounded sum is the square of a representable nonnegative value, the root has that value. This leaves ratio selection and final scaling outside the proof.

The arithmetic laws check division by either signed zero, the signs of selected infinite and zero results, and NaN from indeterminate operations. For any finite binary64 operands, remainder truncates toward zero, saturates both operands to signed 64-bit integers, and rejects a divisor that becomes zero. It evaluates the signed integer remainder and uses Lynx's model of Erlang's float conversion for the result. Additional cases check saturation of both infinities and NaN propagation through remainder. The proof cuts off high-precision decimal rounding.

For arbitrary finite binary64 operands, addition, subtraction, multiplication, and division return the rounded result from Lynx's Erlang arithmetic model. Subtraction flips the second operand's sign and uses addition. When rounding overflows, addition and subtraction return the first operand's sign, and multiplication and division return a negative infinity exactly when the operand sign bits differ. This proof starts from wrapped binary64 operands and uses the separate zero-divisor law.

The numeric predicate laws verify that `isnormal` is true for a wrapped finite binary64 value exactly when its encoded exponent is nonzero, regardless of sign. All wrapped finite values return false for `isinfinite` and `isnan`. Both infinities satisfy only `isinfinite`, and NaN satisfies only `isnan` among these three predicates. The proof starts from the wrapped value. Pinned jq checks also exercise conversion of decimal literals around the normal boundary.

The operator laws verify that adding any value to null returns that value, adding binary strings concatenates their bytes, and adding two tagged arrays concatenates their elements in order. They also cover mixed raw and tagged array examples. Negation changes only the sign bit of a wrapped finite binary64 value, including either signed zero. It exchanges the two infinities and preserves NaN.

### Collections and error handling

The object proofs follow `Operators.binary/3` for plain maps and insertion-ordered objects on either side. [Addition](../test/object_transform_laws/Writes.lean) replaces a colliding field with the entire right value. [Multiplication](../test/object_transform_laws/Merge.lean) merges two colliding objects recursively. In every other case it takes the right value, including arrays and null. Both operators keep existing keys in place and append new keys in the order first encountered on the right. The [key order proof](../test/object_transform_laws/Properties.lean) derives that sequence independently of the merged values.

The [merge traversal](../test/object_transform_laws/MergeSteps.lean) starts at depth zero. Only a collision between two objects can trigger the depth guard. At depth 10,000 a scalar replacement or insertion still succeeds, while descending into another object pair produces the exact `Object merge too deep` runtime error and catch payload. A deeply nested value copied intact consumes no extra depth. [Evaluator tests](../test/object_transform_test.exs) exercise this boundary, key order and nested comparisons.

The [array subtraction proof](../test/array_difference_laws/Operator.lean) follows `Operators.binary/3` for arbitrary mixtures of nulls, booleans, integers and binaries. Each operand may be a raw list or a tagged array. The result retains every occurrence on the left whose value is absent on the right, in input order. Repeating or reordering exclusions leaves the result unchanged, even when adding a duplicate changes which algorithm runs.

The [pairwise path](../test/array_difference_laws/Pairwise.lean) checks jq equality directly when either side has fewer than two elements. On this domain, bounded equality agrees with exact map key equality. The [index proof](../test/array_difference_laws/Index.lean) follows `:maps.from_keys/2` through the rejection loop. The [range proof](../test/array_difference_laws/Separation.lean) shows that the early return can succeed only when both lists contain direct keys and every key on one side precedes every key on the other. The separate index for mixed numeric representations and containers remains outside this proof.

The array collector proof covers any finite sequence of events returned by its evaluator callback. On success it returns every value in order, including an empty array when the body emits nothing. On an error it discards the partial array and returns the error with the callback's final state.

The error routing proof verifies that `try` uses the first active handler in the failing continuation. It restores that handler's saved context and discards pending work up to its boundary. A suspended handler outside the failing continuation cannot catch the error. The production router passes an explicit error payload through unchanged, including null, false, arrays, and objects. Errors with only a diagnostic supply the message to the catch handler.

The optional-access dispatch law preserves successful lookups, skips optional lookup errors, and forwards invalid-path errors. The constructor key check runs when a value is emitted. In the finite value trace model, an invalid key fails at the first output, with the source left at that point. An earlier value error retains its payload, and an empty value trace produces no member or key error.

The `//` proof covers scheduling the fallback and processing any finite sequence of left-hand results. It preserves truthy results in order, cancels only the matching fallback after a truthy result, and retains that fallback when the left side emits only falsey values or emits nothing.

### Bindings, calls and modules

The resolved variable-binding laws verify that writes retain the value and its origin, subsequent reads at other slots are preserved, and ordinary binding bodies receive their original input. A nested tail scope preserves the continuation's existing restoration to the caller's scope.

The function-call laws verify that a body keeps the definition's fields and stores each filter argument with the caller's scope. Destructuring retries preserve the original item and remaining alternatives. The handler installation and routing laws verify that a retry resumes with the context saved before the failed attempt.

The module laws verify that signatures keep the declaration order and parameter counts for any finite declaration chain. Appending exports preserves the existing declarations and their bodies. The `include` branch preserves the export names, and the namespace callback prefixes each name while keeping its arity and binding. These laws start with compiled declarations and export entries.

### Iteration and projection

The array iteration cursor proof covers finite arrays of any length. It yields each element at its original index, resumes with the same continuation and context, and preserves the caller's pending work.

The constructed-object cursor visits the stored insertion-order keys and reads each corresponding field exactly once. The `map` lowering and finite trace proof connect ordered iteration to per-element filter results. Every result is kept in order, and the next element receives the input cursor left by the preceding element.

The [projection laws](../test/array_collector_laws/Collection.lean) prove that the direct array collector preserves the order of retained results for any finite sequence of successful projections and skipped items. A separate law shows that a failure after one success discards the partial array without visiting the remaining items. [Differential tests](../test/projection_test.exs) compare the supported filter shapes with the general collector.

The [entry traversal proof](../test/collection_traversal_laws/Traversal.lean) covers both forms of `to_entries` for finite arrays. Each value keeps its original zero-based index. A standalone `to_entries` filter can return Elixir maps directly. Internal events and intermediate results retain ordered objects and jq numeric indices.

For objects, the [entry conversion proof](../test/object_transform_laws/Entries.lean) follows both `Entries.public/1` and `Entries.run/1` through their production list reductions. A plain map follows Lynx’s native map enumeration order. An ordered object follows its stored key sequence. Public map rows and internal ordered rows preserve the same key and value at each position, including null. Internal rows put `key` before `value`. The [coverage theorem](../test/object_transform_laws/Properties.lean) proves that every visible binding appears exactly once for plain maps and for stored key sequences that are permutations of the visible keys. These proofs use the pinned OTP implementation. The separate large-map iterator branch on older OTP releases is outside this translation.

The ordered enumeration laws connect `Object.entries` and `keys_unsorted` to the stored insertion order. For any finite list of stored keys whose fields are present, they verify that production enumeration returns the matching key-value pairs, then projects the keys in the same order.

The object constructor frame laws keep the original input for both computed keys and values. For finite key and value traces that complete successfully, the constructor model finishes each value branch and its remaining members before backtracking. This gives the ordered cross product and threads a single input cursor through all branches. The ordered object write laws cover repeated keys. A pinned jq case exercises both properties together with computed keys and values that call `input`.

### Recursion and generators

The recursion scheduling proof verifies that a node is emitted before the step filter runs. Given a finite model of the step filter's ordered children, the traversal visits each subtree before the next sibling and preserves the caller's pending work.

The `range` proof covers any finite sequence described by a step function and bound decision. The scheduler emits each unfinished value, saves exactly one continuation with the original range mode and context, and resumes the caller's queue when the bound is reached. For unit-step ranges with wrapped binary64 values, the proof connects the production comparison to that scheduler. It orders finite values by their exact rational values, treats signed zeros as equal, orders both infinities, and continues if either operand is NaN. The finite trace model takes the step as an input. A separate production law verifies unit and explicit addition for wrapped binary64 inputs with a finite result. The directional stop proof verifies that an ascending range stops at or above the bound and a descending range stops at or below it when both values are wrapped finite numbers. Pinned jq checks shared input reads and computed fractional steps.

The `any` and `all` laws verify the decision over a finite trace of predicate results and errors. Each quantifier returns on its first decisive value or error, leaving later events unexamined. With no decisive event, `any` returns false and `all` returns true.

The `select` proof connects the resolver's conditional lowering to the finite-source scheduler. It emits the original input once for each truthy predicate result and keeps the predicate's input requests in order.

The `first(generator)` proof verifies that the selector calls the generator's advance function once and returns that observation with its state. A first value, an error, or exhaustion ends the search without requesting another observation.

The `nth(index; generator)` proof verifies that the search skips the requested number of values when the counter implements a zero-based countdown. It returns the selected value with its generator state, or returns exhaustion or the first error if either arrives before selection. A separate law verifies the production countdown for wrapped binary64 indices when subtracting one yields a finite value. It continues with the rounded difference when that value is nonnegative, and selects the current result when it is negative. Pinned jq checks exercise the full filter with literal and computed fractional indices and shared inputs.

The `last` proof covers finite generator traces. At exhaustion the search returns the final value, or emits nothing for an empty generator, while keeping the generator's final state with the selected path restored. An earlier value is discarded if the generator raises an error, and the search returns the state at that first error.

### Ordering and comparison

The `min`, `max`, `min_by`, and `max_by` selection proof connects the production comparator to a left-to-right scan for arbitrary finite batches in the bounded comparator domain below. A depth error stops the scan. When the key comparisons agree with a single ordering, the proof returns the original value at the first minimum or last maximum, and returns null on empty input. Mixed integer and computed float keys can produce rounding ties that depend on the pair being compared. In those batches the scan still follows jq's pairwise selection rules. Pinned jq checks also cover NaN keys.

The grouping and uniqueness laws cover the maximal equal-key runs produced after sorting. Each group retains its input order, and `unique` and `unique_by` keep the first entry of each run. The run collector is verified with the production equality callback for bare integers and wrapped binary64 keys. It compares each candidate with the first key in its run, including when rounding creates ties. For a transitive order and a consistent comparator that accepts ties in both directions, Lean verifies that every successful run of the translated OTP sorter returns an ordered permutation and preserves the input order within every tied key class. This covers arbitrary finite inputs and all run-splitting and merge passes. Pinned jq checks exercise the production comparator, sorter, grouping, and deduplication together, including arrays of keys emitted by `group_by` and `unique_by`.

The bounded comparator agrees with recursive lexicographic comparison for finite nested arrays containing nulls, booleans, binary strings, bare integers, wrapped binary64 numbers, infinities, and NaN. It compares two bare integers exactly. When a bare integer meets a wrapped number, it uses Lynx's integer-to-binary64 conversion within the finite range and the corresponding signed infinity beyond that range. Finite binary64 values compare by their exact rational values, with both signed zeros equal. Subsequent elements break ties from rounding or equal infinities. A left-hand NaN compares as less even against another NaN, so the extrema proof uses the pairwise scan rule at that position. These array proofs cover raw lists and tagged arrays, including their depth limit. They use Lynx’s binary comparison model.

The [object comparison proof](../test/object_comparison_laws/Preparation.lean) follows key extraction and sorting for plain maps and ordered objects with binary field names. It proves that the sorted lists tie exactly when the two objects have the same visible names, regardless of insertion order or values. Within the key comparison budget, a difference in names determines the result before any values are read. When names match, the [field scan](../test/object_comparison_laws/Objects.lean) uses the first decisive child comparison, including a depth error. The [recursive ordering proof](../test/object_comparison_laws/Deep.lean) now derives those outcomes from the children themselves, for any finite mixture of objects and arrays. Both the [field and array scans](../test/object_comparison_laws/Ordered.lean) stop at the first difference or depth error. A later subtree can exceed the depth limit without affecting the result.

The [tree model](../test/object_comparison_laws/Tree.lean) supports null, booleans and arbitrary binary strings alongside a common numeric comparison rule for both trees. The checked choices include arbitrary bare integers, [wrapped binary64 values mixed with integers](../test/ieee_path_order_laws/MixedOrder.lean) with a modeled conversion, and [stored decimal coefficients](../test/decimal_comparison_laws/DecimalOrdering.lean) with arbitrary caches. Mixing stored decimals with the other numeric representations remains open. The theorem concerns `Comparison.compare_bounded/2`. It makes no transitivity assumption and leaves recursive equality separate.

At object depth 9,999, comparing two nonempty key lists requires reading a key at depth 10,001 and returns `:too_deep`. If either list is empty, the comparison finishes without reading an individual key. At object depth 10,000, even the key lists exceed the budget. Deeper objects fail the initial depth check. Shared-container equality still depends on the opaque `:erts_debug.same/2` operation.

The sorted object `keys` laws connect production key extraction to the Lynx model of `:lists.sort/1`. The [sort tests](../test/object_laws_test.exs) also translate the installed OTP `:lists` code under a separate module name so the implementation proofs continue to check its splitters and merges. Every successful native sort of a finite key list returns a proper list ordered by the modeled Erlang comparator. The result is a permutation of the enumerated field names, including for arbitrarily many keys. The proofs cover both directions of the run splitters and every two-way and three-way merge pass. For binary names, the comparator uses UTF-8 byte order. The insertion-order law covers `keys_unsorted`.

For any finite array, `keys` and `keys_unsorted` return each zero-based index in order, independently of the elements. The proof covers both raw lists and tagged arrays, including an empty array.

### Decimal conversion and sorting

The [literal parser proof](../test/decimal_input_laws/Literal.lean) checks that `Decimal.parse_literal/1`, used by the JSON reader, agrees with `Decimal.parse/1` for every binary. A nonempty digit sequence after the optional sign has no decimal point or exponent marker. The general parser therefore builds the same normalized coefficient, zero exponent and sign as the shortcut. Both paths store the same value and cache, including for negative zero. All other inputs go through the general parser.

The decimal comparison laws cover any pair of stored binary coefficients with integer scales and boolean signs. The production comparator orders by sign, then by adjusted scale and the bytes after removing trailing ASCII zeros. Magnitude ordering reverses for two negative values. The coefficient `"0"` compares the same at every sign and scale, and cached approximations have no effect. Pinned jq checks include distinct decimals whose approximations tie or underflow.

The arithmetic coefficient proof verifies the production half-even step for any retained integer coefficient and discarded digit sequence. A first discarded digit above five rounds up. With five, an odd retained coefficient or a later nonzero digit rounds up. A separate law follows a 20-digit coefficient through rounding and its adjusted exponent for arbitrary exponents outside the binary64 range. Overflow produces the signed infinity and underflow produces the signed zero, independently of the cached value. Pinned jq checks both shortcuts and binary64 results around exact ties and nearby values.

For a nonempty stored decimal coefficient, the conversion proof verifies the signed scientific text sent to Erlang, the modeled binary64 rounding for any integer exponent, and the signed infinity fallback. A composition law follows a rounded 20-digit coefficient to the binary64 encoding for either sign, independently of its cache. Pinned jq checks finite values, overflow near the largest finite value, and subnormal values.

The keyed ordering laws cover the shared lowering for `sort_by`, `group_by`, `unique_by`, `min_by`, and `max_by`. On finite successful traces, each item contributes one array of all its key results, including an empty array for a key filter that emits nothing. The next item receives the cursor left by the previous key filter. The positional pairing proof covers the zip used by sorting, grouping, and deduplication. A `sort_by` law for the general ordering path verifies the actual zip, comparison callback, OTP sorter, and value projection for any successful finite sort whose key comparisons agree with a transitive total order. The result is an ordered permutation of the paired entries and preserves the input order of ties. The binary-key law verifies this order for arbitrary finite batches in which each item contributes one binary key, using the production UTF-8 byte comparison. The production ordering fixtures cover binary prefixes, ties, and nested keys. The numeric cycle law verifies all three strict comparisons in the cyclic sort example and the order emitted by the production sorter. Pinned jq agrees on the comparisons and can produce a different permutation for the same cycle.

The general sorter preserves each paired value and its multiplicity for any successful `sort_by` run, including batches with cyclic comparisons. For identity and single-field selectors, the evaluator can read one key per item directly. If every key is an integer or binary, the [direct key law](../test/ieee_path_order_laws/DirectKeys.lean) proves that BEAM ordering agrees with jq comparison of the corresponding singleton key arrays.

The [direct ordering proof](../test/direct_order_laws/Direct.lean) follows `Ordering.order/2` through the production key predicate and Lynx’s models of `:lists.sort/1` and `:lists.usort/1`. For any finite mixture of integers and binaries, `sort` returns an ascending permutation. The output of `unique` is strictly increasing and contains a key exactly when the input contains it. Both statements cover raw lists and tagged arrays, including empty inputs.

The [field ordering proof](../test/field_order_laws/Field.lean) follows `Ordering.project/3` for any binary field name and any number of rows. The field may hold null, a boolean, an integer or a binary. Missing fields and null rows supply null keys. The proof tracks the key encoding through Lynx’s model of `:lists.keysort/2`. Every original row survives with its multiplicity, and rows tied on the same field retain their relative order. Grouping collects maximal runs of exactly equal encoded keys. Flattening those groups gives the sorted rows. [Ordering tests](../test/ordering_test.exs) also exercise deduplication and extrema.

The [extrema proof](../test/ieee_path_order_laws/FieldExtrema.lean) follows direct `min` and `max`, identity projections and static field reads over the same scalar domain. It checks raw lists and tagged arrays, including plain and ordered object rows. The [tie rule](../test/ieee_path_order_laws/ScalarExtrema.lean) refers to the original input. No earlier row can tie the minimum, and no later row can tie the maximum. Empty inputs return null. The [projection proof](../test/ieee_path_order_laws/ProjectedExtrema.lean) verifies both direct comparisons and the singleton key arrays restored for other scalar keys. For mixed numeric comparisons that can form cycles, the separate [scan proof](../test/ieee_path_order_laws/ExtremaComparison.lean) describes the pairwise decisions.

The [optimized `unique_by` proof](../test/field_order_laws/Unique.lean) covers the same field domain and the identity selector on any mixture of integers and binaries. For raw lists and tagged arrays of any finite length, the result contains exactly the first input row for every distinct key, in strictly increasing key order. The proof checks the original keys after decoding. A missing field, an explicit null and a null row compete for one place. The first of those rows wins, while `false`, `true` and integer keys such as `0`, `1` and `2` stay distinct.

Lynx translates the pinned OTP implementation of [`:lists.ukeysort/2`](../test/field_order_laws/Split.lean). Lean proves that it returns successfully on these inputs. The [two-way](../test/field_order_laws/Merge.lean) and [three-way](../test/field_order_laws/Forward.lean) merges preserve the first row found for each key, including when [merging backwards](../test/field_order_laws/Backward.lean). The [pass proof](../test/field_order_laws/Passes.lean) tracks which run came first as the sort changes direction. The proof starts at `Ordering.project/3`. Arbitrary key filters and the general comparison path for computed numbers or nested keys remain outside its scope.

### Folds and limits

The `reduce` and `foreach` proofs cover accumulator updates and their pending continuations. Starting an update moves the prior value into the update and clears the accumulator to null. Given a finite trace of update values, the last becomes the accumulator, and `foreach` schedules extraction for each value in order. Updates preserve the surrounding pending work. A separate law verifies that a `reduce` generator takes the original input from its frame and clears it for the next generator run.

The `add` and `join` lowering laws verify their null-seeded folds. The finite `add` model combines results in order and stops reading at the first failed addition. The `join` model inserts the separator between successive text values, including empty values, and returns an empty string for no values. The models take addition and text conversion as inputs. Separate production conversion laws verify that `join` preserves binary strings, converts null to empty text, and passes tagged arrays through to addition. Pinned jq also checks rendering numbers and booleans, which goes through the JSON encoder.

The `limit` proof verifies the pending queue once the count comparison is available. A positive remaining count updates only the matching frame. At exhaustion the search discards the generator's pending work through that frame and retains the caller's suffix, including enclosing limits. The evaluator scans its pending list directly. A production law connects subtraction and comparison to replacement or removal of a head limit frame for wrapped binary64 counts with a finite decremented value. Pinned jq checks count arithmetic and nested input reads.

The `flatten` proof verifies the worklist's depth-first traversal. It collects the leaves of each opened array in order before moving to the next sibling, skips opened empty arrays, and keeps a nested array intact when the depth policy says to stop. The first error aborts the traversal and discards partial output. Unbounded traversal opens arrays directly. The bounded proof covers arbitrary finite array forests and well-formed ordered objects. It applies the exact zero check and the modeled binary64 decrement at each nested array, and restores the original depth for later siblings. It covers bare and wrapped floats, bare and wrapped integers with a modeled conversion, and parsed decimal depths, including positive values whose conversion underflows to zero or overflows to infinity. The evaluator’s decision laws verify when a classified depth produces the negative-depth error and when a path is accepted, cleared, or rejected. The diagnostic proofs verify message assembly from rendered bytes and UTF-8 truncation at complete scalar boundaries. The complete value-to-message proof still depends on JSON rendering. Pinned jq checks those messages and the precedence of depth validation over path validation.

### Assignments

The general update assignment proof covers the per-path step used by `|=` and `map_values`. It calls the update once, writes its first value through the path writer, or queues the original path for deletion if the update emits nothing. The assignment loop processes finite path traces in order, threads each changed root, deferred deletion list, and source state into the next step, and stops at the first path or edit error. These proofs use callbacks for path generation and editing, alongside the path laws for the supported read and write cases. The [direct field update proof](../test/path_laws/PathLaws.lean) shows that a successful projection on a valid single-field path in the read-back domain writes the same result as `Path.set/3`. The law exercises a projection that wraps the old value in an array. A separate [public output law](../test/path_laws_test.exs) checks the two-field case with arbitrary values. The updated field contains the converted list and the sibling retains its original value.

A scoped composition law passes the real `Path.set` to the assignment update and reads its result with `Path.get`. For every valid path in the read-back domain and one observed update value, it preserves that value, the deferred deletions, and the source state. Pinned jq checks a mixed-path update that leaves the next input unread. A separate multi-target law connects the plain assignment loop to its production `Path.set` writer for any finite target trace. Each successful edit passes the changed root to the next target, and a write error retains the unread suffix. The array fixture revisits a slot through a signed alias and verifies that sibling values and the source are preserved. These laws start with resolved target paths. Translating the full evaluator callbacks for target generation and update-filter execution still reaches the streaming and atomics limits.

The multi-target update law connects the production loop to `Path.get` and `Path.set` for finite traces of resolved targets and observed update outcomes. An empty update queues the path and leaves the root in place. A later update reads the changed root, including through a signed array alias. Read, write, and update errors stop the pass and leave its unread suffix intact. The proof ends with the updated root and pending deletions. Pinned jq checks the subsequent deletion and the shared input cursor as part of the full filter run.

The compound assignment laws verify that each right-hand result starts a path pass from the saved root. The update filter uses the path's current value and a literal right operand. The `//=` model keeps truthy values and otherwise uses that literal. A pinned jq case exercises shared input reads, multiple right-hand results, and repeated targets in the same pass.

The `map_values` lowering uses update assignment over the iteration cursor. Across any finite run of empty updates, queued deletions leave the original root available to the next path and are retained in reverse visit order. A cursor law checks the next element and index after an empty array update, and the deletion laws verify removal by original indices when the batch is applied.

## Lynx translation limit

The `Program` laws verify that compiler packaging preserves the exact resolved filter, evaluator extraction reads it back unchanged, and failed resolution preserves the original error. A composition law checks the resolved identity, `empty`, and literal transitions after packaging. Pinned jq checks their observable output across multiple inputs. These laws start at the resolver's return value. Establishing that arbitrary source text resolves to a well-formed filter still requires translating the parser and resolver.

The [resolver laws](../test/resolver_scope_laws_test.exs) verify that an empty environment map with empty initial globals produces an empty object for both readers for every filter and source. The [module laws](../test/module_laws_test.exs) verify rejection of every import declaration in the tested disabled context. [Host access tests](../test/host_access_test.exs) exercise nesting, configuration errors, and runtime behavior. An OTP trace checks that the restricted example with UTC skips host lookups.

The public option laws verify omitted compile and stream defaults, explicit environment and import settings, named and positional arguments, and stream overrides for the ambient time zone, `null_input`, and `on_error`. The mode laws cover every input value. A non-boolean `null_input` takes precedence over an invalid error mode, and the accepted error modes are `:raise` and `:emit`. The normalization proofs cover the direct return of defaults for an empty list and `Keyword.validate/2` for the other successful layouts. Lynx still encounters the `Enum.reduce/3` cycle in `Keyword.validate!/2` while translating rejected-key diagnostics. ExUnit checks those diagnostics at the public API, and pinned jq checks the observable equivalents of named arguments and synthetic-null input.

The identity filter `.` still encounters translation limits on Lynx 0.4.0. Translating `BeamJQ.compile/2` and `BeamJQ.Evaluator.events/4` reaches dependency cycles through `Enum.reduce/3`. Restricting enumerable implementations to lists and functions changes the cycle but does not resolve it. For `BeamJQ.stream/3`, the time-zone lookup reaches `:unicode.characters_to_list/2` even with a pre-resolved program. The cursor laws exclude the generic input reader.

When testing a future Lynx release, retry these entry points with the identity filter in Lean-backed ExUnit laws.

1. Compile `"."` with `BeamJQ.compile/2` and check that it resolves to the identity filter.
2. Pass `%BeamJQ.Program{filter: :identity}` directly to `BeamJQ.Evaluator.events/4` with one input and check for the corresponding value event.
3. Pass the pre-resolved program and one input to `BeamJQ.stream/3` and check that it emits the input once. Repeat with the compiled program once compilation is translatable.

These checks establish whether Lynx can translate each entry point. The full filter-language correctness proof requires composing the parser, resolver, evaluator, and stream semantics. That proof can claim agreement for the supported behavior described in the [filter guide](filters.md). The [known compatibility limits](compatibility.md#known-compatibility-limits) include concrete differences from jq, so exact equivalence over all filters is outside that claim. The resolved-filter component laws and pinned jq checks can run while the end-to-end proof is pending.

### Dates and time zones

The time-zone laws verify that fixed UTC zones return a zero offset for every timestamp and that the transition scan selects the last reached record index for a decoded sequence of ordered transitions. At an exact transition timestamp, the scan selects the new period. The TZif header proof verifies that the production decoder reads all six unsigned counts in big-endian order and returns the untouched payload. The block selection law accounts for every section in the legacy byte count. It returns the four-byte transition block for legacy files and skips to the eight-byte transition block for versions 2, 3, and 4. The block reader proof verifies that the decoder splits the transition times, indices, records, and abbreviations at the declared sizes and reads the selected record. The record law decodes the signed offset and reads the abbreviation up to its first NUL. The raw data law connects these steps after file loading. It follows the decoded transition table to the record it selects for any integer timestamp. A legacy block with zero transitions reads its first record for every timestamp. Pinned jq checks the conversion at daylight-saving boundaries and with historical timestamps.

The calendar field law proves that the `mktime` field helper truncates any finite binary64 value toward zero and clamps it to the signed 32-bit range. It also verifies the clamp for bare integers and both infinities. Pinned jq checks the complete `mktime` filter on fractional fields and both bounds. The earlier live clock probe reached an `Enum.reduce/3` translation cycle through `System`. Lynx 0.4.0 models the `:erlang.atom_to_list/1` call that blocked the previous `DateTime` probe. Full calendar extraction remains unproved.

The time-format laws verify the century cutoff at `68` and `69` and conversion of every valid 12-hour clock value for `AM` and `PM`, including midnight and noon. Pinned jq checks these through `strptime`. Translation of the complete parsing and formatting paths still reaches OTP's native regex functions.

### String and codec boundaries

The `ltrim`, `rtrim`, and `trim` proofs follow the production UTF-8 scanners for any finite sequence of Unicode scalars. They remove the maximal runs at the requested ends using jq's whitespace set. The trailing scan finds the boundary immediately after the last non-whitespace scalar, and the binary slice preserves the original bytes before that boundary. Pinned jq checks include combining marks, zero-width characters, and all-whitespace strings.

These component proofs include observations from the original Lynx 0.2.0 probes.
- Decimal normalization preserves the significant coefficient bytes, including trailing zeros, and represents an all-zero coefficient as `"0"`. The exponent proof removes leading zeros before checking its length. It proves the signed saturation shortcut for any exponent longer than ten significant digits and the clamp after integer decoding for shorter exponents. The finite decimal syntax proof covers optional ASCII signs, leading or trailing decimal points with at least one mantissa digit, and complete exponents across arbitrary binary inputs. The special-value proof verifies case-insensitive infinity and NaN recognition, preserves the infinity sign, and accepts only zero digits in a NaN payload. The component proof verifies that the native byte split chooses the first exponent marker, then combines the whole and fractional digits and adjusts the decoded exponent by the fractional byte count. The storage proof verifies zero exponent clamping and sign preservation. At the minimum exponent, the parser rounds up at a first discarded digit of five or higher when no digit is retained. The comparison and arithmetic proofs start from stored coefficients.
- The JSON Unicode laws verify that the decoder removes a leading BOM without changing the payload. They cover four-byte hexadecimal escapes, including mixed case and invalid digits, and verify the arithmetic for a valid surrogate pair over the full supplementary Unicode range. An unpaired low surrogate yields U+FFFD and leaves the suffix intact. The full JSON parser probe reaches the `Enum.reduce/3` cycle through diagnostic formatting. Lynx 0.4.0 models the `:erlang.atom_to_list/1` call seen in the earlier diagnostic probe. The full encoder still depends on native string escaping and recursive formatting.
- The JSON encoder depth law proves that every value at a depth above 10,000 returns the depth marker before any encoding branch runs. Pinned jq checks `tojson` on both sides of that boundary. The public encoder and decoder probes both reach the `Enum.reduce/3` translation cycle. The depth proof cuts off the rendering branches that are unreachable past the bound.
- The Base64 input law verifies that the decoder considers only the bytes before the first `=`, rejects any byte outside the standard alphabet, and reports a trailing byte when the valid prefix length is one modulo four. It checks all 256 entries of the alphabet lookup table and proves that the eight-byte scan and short tail accept exactly the same alphabet. The Base64 encoder probe exceeds Lean's recursion limit when compiling the generated encoding table, even at a recursion depth of 12,000. Elixir's `Base.decode64!/2` reaches the `Enum.reduce/3` translation cycle through `Access` and exception formatting. Pinned jq checks exercise both formatters.

## Object and path laws

The evaluator's path result law accepts any result when tracking is off. Under active tracking, it checks exact term equality between the result and the expected value, independent of the path keys and mode. Pinned jq checks identity, a changed result, and a missing field through `path`. The law covers the local check in the evaluator. A separate [counter law](../test/counter_laws_test.exs) uses the atomics model to check a sequence of two label allocations and two input reads, including the initial count and isolation from a second stream. This checks the counter operations independently of the event loop.

The evaluator navigation laws verify that selectors record each step and that `getpath` appends its path to the tracked location. Computed keys and predicates run with a separate path and restore the saved path when they return. The provenance law compares locations after their common prefix. Distinct object keys or nonnegative array indices distinguish equal values reached from the same root. The evaluator uses normalized indices for that comparison and preserves the original selectors in `path` output.

The index proof verifies that BeamJQ truncates the cached binary64 value toward zero and clamps it to the signed 32-bit range for decimal selectors with at most 17 coefficient digits and a finite cache. Aliases that yield the same index normalize identically in the same location, including `.row[0.3]` and `.row[0.8]`. The pinned jq check verifies that `path` still emits the original selector. The Lynx proof starts from the cached value and cuts off high-precision decimal rounding.

For repeated array reads, the [block lookup proof](../test/array_index_laws/Address.lean) verifies that the block number and offset recover any nonnegative position. Reading that offset from the corresponding list tail gives the same element or out-of-bounds result as indexing the original list. [Differential tests](../test/array_index_test.exs) cover building and reusing the index, switching arrays and streaming full forward scans.

The test suite includes Lynx proofs for ordered object writes and for `getpath` and `setpath` on paths through objects and arrays. The read and write laws cover mixed paths, creation from missing or null values, negative indices, and array growth with null padding. Sibling preservation compares distinct slots and covers negative sibling indices when the array length stays fixed.

The `delpaths` laws verify removal of requested object fields and preservation of unrelated values along mixed paths. The sorter proofs establish ordering, preservation of every path, and stability for a total preorder. The integer-path laws verify the actual comparator and follow an unsorted alias batch through grouping, recursive writes, and deferred terminal removal.

Direct `ObjectDeletion` laws verify that each successful `prepare/2` plan at the production depth limit classifies a queried path by its relation to the normalized requests. A removal covers every descendant, edits below the query mark it as affected, and an unrelated path stays untouched. For successful `delete/2` traversals, the laws verify field removal and preservation, read-back at remapped surviving paths through mixed containers, and survivor order using original array indices. Separate laws verify fallback for a one-step path with a zero depth budget and for conflicting signed selectors of a one-element array. Pinned jq checks a batch with overlapping parent and child requests, a duplicate removal, and signed array indices in forward and reverse order. The separate `delpaths` laws cover the sorted traversal after fallback.

The IEEE-wrapper fallback proof covers every successful sort of a signed-alias batch, in any input order. It covers both path lists and the tagged arrays produced by the evaluator. The translated OTP sorter preserves each path's multiplicity and emits one contiguous group per signed selector in ascending order. The group order holds regardless of how descendants compare within a group. A separate law proves the exact order of a batch mixing NaN, both infinities, and finite numbers, with arbitrary trailing keys on the NaN paths.

The end-to-end IEEE deletion laws start at the same path deletion entry point as `delpaths`. They verify full-range deletion with a negative-infinite start and NaN end, and a nested NaN-to-positive-infinity slice edit that writes back before terminal selectors are applied. Both slice laws cover empty arrays and arrays of arbitrary length. The fractional alias law covers fractional and integer selectors that both address the first slot.

The signed alias traversal proof covers any number of writable slots at signed 32-bit offsets from the end. Each alias can have any number of nested paths within the implementation's depth limit. Each negative selector edits its child first, the corresponding nonnegative selector sees that intermediate value, and every unselected slot keeps its original value and index.

For integer-only paths, the sort-and-traverse proof accepts any permutation of the batch. It verifies that sorting gathers each selector's paths in lexicographic order and visits the negative groups before the nonnegative groups. For the IEEE fallback, when each selector has one descendant path, the group order fixes the entire sorted batch and the proof carries that result through deletion. The end-to-end IEEE law exercises this with all 24 permutations of a four-path, two-slot batch. Pinned jq also checks rotated and reversed ten-path batches with three aliased slots, repeated paths, NaN, and both infinities.

The array laws verify clipping, fractional rounding, removal of the union of spans, and preservation of survivor order. They also verify that negative fractional bounds add the current array length before clipping and rounding. A proof computes the binary64 shifts for `-2.5` and `-1.5` and traces the resulting edit through slice read, recursive deletion, and write-back. Pinned jq checks cover other numeric inputs, including tiny negative bounds and null endpoints. High-precision decimal rounding remains outside the proofs.

For any finite prefix, selected span, and suffix, the slice laws verify that the production reader returns the span and the splice helper replaces it while preserving both surrounding lists in order. This includes empty spans and replacements of any length. The proof uses normalized bounds. Pinned jq checks the full `getpath` and `setpath` calls.

### Array search

The `bsearch` proof connects the production bounded comparator to the binary-search loop for arbitrary finite tuples of supported keys when their comparisons agree with a common ranking. A hit is an in-bounds matching index. A miss encodes the insertion point as `-1 - index`, with all smaller keys before the point and all larger keys after it. A separate law verifies both cases for any bare integer target and single bare integer key.

The [list search proof](../test/list_search_laws/Ordering.lean) connects this result to `Ordering.search/2` for raw and tagged lists below 2²⁴ entries. For any sorted list of bare integers and any integer target, the proof derives the ranking from the actual elements. More generally, it suffices for the production comparator to place all smaller elements before a contiguous range of matches, followed by the larger elements. A hit can be anywhere in that range. If the range is empty, its start is the exact insertion point. The proof requires no comparisons between elements on the same side of the target.

If any midpoint on the actual search path reports `:too_deep`, the wrapper returns the full `BeamJQ.RuntimeError` with message `Comparison too deep`. This propagation holds regardless of input order and imposes no condition on unvisited keys. At or above 2²⁴ entries, the Lynx model of `:erlang.list_to_tuple/1` raises `:badarg` before the first comparison. Additional laws exercise empty lists for any target, boolean hits, and a miss after null. The pinned jq checks exercise the full filter, including duplicate keys and nested keys.

Array search verifies each candidate offset, including overlapping windows, and connects the production equality callback to that scan for finite lists of bare integers and wrapped binary64 values, including infinities and NaN. Bare integers compare exactly with each other. Mixed representations follow the numeric comparison rules above, and scalar NaN never matches. Nested element identity and decimal literals remain outside this proof. The `index` and `rindex` resolver laws select the first position or the first entry of the final one-position slice.

### Recursive containment

The [recursive proof](../test/containment_laws/Recursive.lean) derives the result of each production `nested_contains/3` call by induction on the remaining depth. For roots of the same kind, [`Containment.check/2`](../test/containment_laws/Result.lean) agrees with a [recursive model](../test/containment_laws/Model.lean) on finite mixtures of raw and tagged arrays, plain maps, ordered objects and supported scalars. The proof places no bound on the number of siblings.

[Array containment](../test/containment_laws/Semantics.lean) succeeds exactly when every request finds a matching element after zero or more misses. Each search starts at the beginning, so duplicate requests can reuse one element. Object containment requires a present, recursively matching value for every requested field. Missing and explicit null differ. Ordered objects visit pattern keys in insertion order. Plain maps follow Lynx’s map enumeration order.

A nested kind mismatch returns false, including a comparison of `true` with `false`. A call at depth 10,001 returns `:too_deep` even for a missing key. The [scans](../test/containment_laws/Scans.lean) propagate the first error they reach. An earlier match can end an element search, and a failed request can end the entire scan. The root proof checks the exact `Containment check too deep` runtime error and payload.

[Scalar leaves](../test/containment_laws/Leaves.lean) include null, booleans and arbitrary byte strings. Both trees share a [numeric domain](../test/containment_laws/Numeric.lean). The choices are arbitrary bare integers, stored decimals, or wrapped binary64 values mixed with integers whose modeled conversion succeeds. Two bare integers compare exactly. Mixed integer and binary64 comparisons use the rounded integer, including signed overflow to infinity. NaN never matches. Mixing stored decimals with other numeric representations remains open.

For one emitted container, the [`inside` proof](../test/containment_laws/Inside.lean) composes the resolver’s lowering, variable store and fetch, and the containment check. It recovers the original pattern even when the slot shadows an existing binding. The [public evaluator tests](../test/containment_test.exs) exercise multiple outputs, operand order in root type errors and short-circuiting around the depth limit. Arbitrary argument evaluation, stream scheduling and root type-error rendering remain outside the proof.

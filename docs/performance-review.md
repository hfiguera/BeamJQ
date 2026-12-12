# M22 maintainability review

The [M19 audit](../bench/audit/README.md) found that the largest gains
came from changing how often the library traverses collections. The
main maintenance risk is deciding when those shortcuts preserve jq
semantics. This review concentrated on shared decisions that can drift
when adding new filters.

## Changes

- [Output](../lib/beam_jq/evaluator/output.ex) now owns public stream
  reduction, value conversion, error payload conversion and propagation
  of source failures. The [evaluator](../lib/beam_jq/evaluator.ex)
  still chooses the execution path and manages pending work. Public array
  projections and callbacks use the same conversion function. Internal
  events keep ordered objects and exact decimals. A [boundary test](../test/evaluator_stream_test.exs)
  exercises lists, ranges and suspended enumerables.
- [Ordering](../lib/beam_jq/ordering.ex) recognizes the static field
  selector in one place. A single direct-key predicate covers projected
  and unprojected keys. Classification can widen from direct to scalar
  to general as values arrive. The general case keeps jq comparisons
  even if later keys are simple. [Ordering tests](../test/ordering_test.exs)
  compare each shortcut with a general selector, including ties and errors.

## Decisions retained

| Area | Why the paths remain distinct | Regression coverage |
| --- | --- | --- |
| [Input](../lib/beam_jq/evaluator/input.ex) | Lists and ranges support direct reduction. A suspended resource needs a continuation and cleanup on halt, error and resume. | [Stream lifecycle](../test/evaluator_stream_test.exs), [stress suite](../bench/stress/suite.exs) |
| [Array updates](../lib/beam_jq/evaluator/array_update.ex) | A missing update deletes an element. Skipping a row is valid for a projection. Eligibility must be settled before a callback or cursor read. | [Updates](../test/array_update_test.exs), [projections](../test/projection_test.exs) |
| [Subtraction](../lib/beam_jq/array_difference.ex) | Map membership needs exact scalar keys. Mixed numeric representations need jq comparison, and containers can encounter a depth error before a later match. | [Collections](../test/collection_fast_paths_test.exs) |
| [Regex](../lib/beam_jq/regex_engine.ex) | Boolean shortcuts follow successful compilation. Captures, flags and newline-sensitive subjects still need the general matcher. | [Regex preparation](../test/regex_preparation_test.exs) |
| [JSON](../lib/beam_jq/json.ex) | Integer normalization, byte positions, signed zero, escape spelling and insertion order are observable through filters. | [Codec](../test/json_codec_test.exs), [compatibility](verification-checklist.md) |

## Remaining risks

The evaluator still combines scheduling, error recovery and path
tracking. Splitting those together would make it harder to verify which
cursor a handler resumes. Keep changes to these concerns independently
testable. The specialized JSON and regex paths depend on particular
input shapes. Include fallback cases and mixed data when assessing a
new shortcut.

The [CI comparison](../bench/README.md#m20-performance-checks-in-ci)
protects against repeatable large regressions at two input sizes.
For smaller changes, compare full reports and inspect allocation, peak
heap and [post-collection retention](../bench/README.md#m21-stress-and-retained-memory)
separately. The [verification checklist](verification-checklist.md)
identifies the remaining gaps in formal coverage.

## Validation against M18

All 66 cases passed the two-order CI comparison locally. The short runs
showed slower compilation and several size-1,000 timings. We repeated
those cases alongside sorting and streaming with 151 trials per version
in each order. The slowdowns did not repeat in both orders. At 8,000,
integer-key sorting was within 1.4% of M18 and string-key sorting took
about 2% less time. Full ID streaming ranged from 10.5% faster to 1.3%
slower. The three stress workers again showed zero median growth in
process and referenced binary bytes.

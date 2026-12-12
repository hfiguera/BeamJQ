defmodule BeamJQ.Compatibility.Supplemental do
  @moduledoc false

  alias BeamJQ.{Builtins, RuntimeError}

  def cases do
    Enum.map(
      evaluator_cases() ++
        navigation_cases() ++
        collection_cases() ++
        constructor_cases() ++
        arithmetic_cases() ++
        numeric_cases() ++
        comparison_cases() ++
        boolean_cases() ++
        conditional_cases() ++
        label_cases() ++
        alternative_cases() ++
        error_cases() ++
        binding_cases() ++
        destructuring_cases() ++
        definition_cases() ++
        reduce_cases() ++
        foreach_cases() ++
        assignment_cases() ++
        update_assignment_cases() ++
        compound_assignment_cases() ++
        path_cases() ++
        getpath_cases() ++
        setpath_cases() ++
        delpaths_cases() ++
        recursion_cases() ++
        select_cases() ++
        map_cases() ++
        map_values_cases() ++
        length_cases() ++
        type_cases() ++
        keys_cases() ++
        has_cases() ++
        sort_cases() ++
        sort_by_cases() ++
        group_by_cases() ++
        unique_cases() ++
        extrema_cases() ++
        extrema_by_cases() ++
        add_cases() ++
        quantifier_cases() ++
        flatten_cases() ++
        range_cases() ++
        limit_cases() ++
        position_cases() ++
        search_cases() ++
        containment_cases() ++
        string_predicate_cases() ++
        string_trim_cases() ++
        trim_cases() ++
        codepoint_cases() ++
        split_cases() ++
        regex_cases() ++
        join_cases() ++
        ascii_case_cases() ++
        conversion_cases() ++
        json_cases() ++
        formats_cases() ++
        escaping_cases() ++
        library_cases() ++
        module_cases() ++
        time_cases() ++
        runtime_cases(),
      &%{&1 | evaluator?: true}
    ) ++
      shell_cases()
  end

  defp runtime_cases do
    [
      test(
        "lexical bindings shadow named constants only inside their scope",
        ~S'[$x, (2 as $x | $x), $x]',
        [[1, 2, 1]],
        bindings: %{"x" => 1}
      ),
      test("builtin introspection matches the pinned signature order", "builtins", [
        Builtins.signatures()
      ]),
      test(
        "input metadata follows the shared input cursor",
        "[input_filename,input_line_number], input, [input_filename,input_line_number], [inputs], [input_filename,input_line_number]",
        [[nil, 0], 1, ["<stdin>", 1], [2], ["<stdin>", 2]],
        null_input: true,
        inputs: [1, 2]
      ),
      test(
        "input filename becomes available when a read reaches EOF on an empty input",
        "[input_filename,input_line_number], [inputs], [input_filename,input_line_number]",
        [[nil, 0], [], ["<stdin>", 0]],
        null_input: true,
        inputs: []
      ),
      test(
        "source locations report the line for each token",
        "[\n $__loc__,\n $__loc__\n]",
        [[%{"file" => "<top-level>", "line" => 2}, %{"file" => "<top-level>", "line" => 3}]]
      ),
      test(
        "halt stops collectors and all remaining input values",
        ~S'1,[2,try halt catch "caught"],3',
        [1],
        inputs: [nil, 2]
      ),
      test(
        "bsearch returns the found index or encodes the insertion position",
        "[bsearch(1,2,3,4,5,6)]",
        [[-1, 0, -2, 1, -3, 2]],
        inputs: [[2, 4, 6]]
      ),
      test(
        "bsearch handles duplicate keys and insertions at both ends",
        "[bsearch(-6,-5,-1,0,4,5,8,9)]",
        [[-1, 0, 2, -4, 3, -5, 4, -6]],
        inputs: [[-5, -1, -1, 4, 8]]
      ),
      test(
        "bsearch uses lexicographic comparison for nested keys and gaps",
        ~S'[[null,[0]],[null,[2]],[false],["é"]] | [bsearch([]), bsearch([null,[2]]), bsearch([null,[1]]), bsearch([true]), bsearch(["λ"])]',
        [[-1, 1, -2, -4, -5]]
      )
    ]
  end

  defp time_cases do
    [
      test(
        "local time switches offsets at the daylight-saving boundary",
        ~S'[1710053999,1710054000,1710054001] | map(strflocaltime("%z %Z"))',
        [["-0500 EST", "-0400 EDT", "-0400 EDT"]],
        env: [{"TZ", "America/New_York"}]
      ),
      test(
        "local time reads historical timestamps from a TZif wide data block",
        ~S'[-2208988800,-1633280401,-1633280400] | map(strflocaltime("%F %T %z %Z"))',
        [
          [
            "1899-12-31 19:00:00 -0500 EST",
            "1918-03-31 01:59:59 -0500 EST",
            "1918-03-31 03:00:00 -0400 EDT"
          ]
        ],
        env: [{"TZ", "America/New_York"}]
      ),
      test(
        "local time reads numeric abbreviations across an offset change",
        ~S'[504901799,504901800] | map(strflocaltime("%F %T %Z"))',
        [["1985-12-31 23:59:59 +0530", "1986-01-01 00:15:00 +0545"]],
        env: [{"TZ", "Asia/Kathmandu"}]
      ),
      test(
        "date parsing and formatting round trip UTC timestamps",
        ~S'[fromdate, (fromdate | todate), (fromdate | gmtime)]',
        [[1_425_599_507, "2015-03-05T23:51:47Z", [2015, 2, 5, 23, 51, 47, 4, 63]]],
        inputs: ["2015-03-05T23:51:47Z"]
      ),
      test(
        "calendar formats use a selected time zone and report its offset",
        ~S'[localtime, strflocaltime("%F %T %z %Z"), strftime("%F %T %z")]',
        [
          [
            [2024, 10, 15, 8, 35, 41, 5, 319],
            "2024-11-15 08:35:41 +0900 JST",
            "2024-11-14 23:35:41 +0000"
          ]
        ],
        inputs: [1_731_627_341],
        env: [{"TZ", "Asia/Tokyo"}]
      ),
      test(
        "parse formats accept names and preserve trailing whitespace",
        ~S'strptime("%b %d %Y %H:%M:%S")',
        [[2024, 1, 29, 13, 5, 2, 4, 59, " trailing"]],
        inputs: ["Feb 29 2024 13:05:02 trailing"]
      ),
      test(
        "strptime applies the two-digit year cutoff and handles noon and midnight",
        ~S'map(strptime("%m/%d/%y %I:%M:%S %p"))',
        [
          [
            [2068, 0, 1, 0, 0, 0, 0, 0],
            [1969, 0, 1, 12, 0, 0, 3, 0],
            [2015, 2, 5, 13, 23, 45, 4, 63]
          ]
        ],
        inputs: [["01/01/68 12:00:00 AM", "01/01/69 12:00:00 PM", "03/05/15 01:23:45 PM"]]
      ),
      test(
        "strptime counts weeks from the first Monday or Sunday",
        ~S'[strptime("%Y %W %w"), strptime("%Y %U %w")]',
        [[[2024, 0, 8, 0, 0, 0, 1, 7], [2024, 0, 15, 0, 0, 0, 1, 14]]],
        inputs: ["2024 02 1"]
      ),
      test(
        "week zero precedes the first week start and week 53 can end the year",
        ~S'map(strptime("%Y %W %w") | mktime | todate)',
        [["2023-01-01T00:00:00Z", "2024-12-31T00:00:00Z"]],
        inputs: [["2023 00 0", "2024 53 2"]]
      ),
      test(
        "week dates outside the year preserve the host's raw fields before mktime",
        ~S'try (strptime("%Y %W %w") | [., (mktime | todate)]) catch "invalid"',
        week_boundary_results(),
        inputs: ["2024 00 1", "2023 00 1", "2024 53 0", "2025 52 0", "2099 52 5"]
      ),
      test(
        "week dates accept weekday names and preserve the time and remainder",
        ~S'strptime("%Y %U %a %T")',
        [[2024, 1, 29, 13, 5, 2, 4, 59, " trailing"]],
        inputs: ["2024 08 Thu 13:05:02 trailing"]
      ),
      test(
        "week dates accept Sunday as ISO weekday seven",
        ~S'strptime("%Y %W %u")',
        [[2024, 0, 14, 0, 0, 0, 0, 13]],
        inputs: ["2024 02 7"]
      ),
      test(
        "mktime truncates fractional fields and saturates at signed 32-bit bounds",
        "map(mktime)",
        [[2, -3, 2_147_483_647, -2_147_483_648]],
        inputs: [
          [
            [1970.9, 0.8, 1.9, 0.9, 0.9, 2.9, 4.9, 0.9],
            [1970, 0, 1, 0, 0, -3.9, 4, 0],
            [1970, 0, 1, 0, 0, 2_147_483_648.75, 4, 0],
            [1970, 0, 1, 0, 0, -2_147_483_649.75, 4, 0]
          ]
        ]
      ),
      test(
        "gmtime keeps the reference's fractional seconds around epoch zero",
        "[gmtime]",
        [[[1970, 0, 1, 0, 0, 0.75, 4, 0]], [[1970, 0, 1, 0, 0, 1.25, 4, 0]]],
        inputs: [-0.25, 1.25]
      )
    ]
  end

  defp week_boundary_results do
    case :os.type() do
      {:unix, :linux} ->
        [
          [[2024, -1, -371, 0, 0, 0, 1, -7], "2022-11-24T00:00:00Z"],
          [[2023, -1, -260, 0, 0, 0, 1, -6], "2022-03-15T00:00:00Z"],
          [[2024, 11, 36, 0, 0, 0, 0, 370], "2025-01-05T00:00:00Z"],
          [[2025, 11, 35, 0, 0, 0, 0, 368], "2026-01-04T00:00:00Z"],
          [[2099, 11, 32, 0, 0, 0, 5, 365], "2100-01-01T00:00:00Z"]
        ]

      _ ->
        [
          "invalid",
          "invalid",
          [[2025, 0, 5, 0, 0, 0, 0, 4], "2025-01-05T00:00:00Z"],
          [[2026, 0, 4, 0, 0, 0, 0, 3], "2026-01-04T00:00:00Z"],
          [[2100, 0, 1, 0, 0, 0, 4, 0], "2100-01-01T00:00:00Z"]
        ]
    end
  end

  defp module_cases do
    [
      test(
        "module metadata preserves declaration order and include keeps exported names",
        ~S'include "test_bind_order0"; [sym0,sym1,("test_bind_order0"|modulemeta|.defs)]',
        [[0, 0, ["sym0/0", "sym1/0"]]]
      ),
      test(
        "a module resolves its dependencies in its own namespace and exposes metadata",
        ~S'import "c" as m; [m::a,m::c,("c"|modulemeta|.defs)]',
        [[0, "acmehbah", ["a/0", "c/0"]]]
      ),
      test(
        "included functions honor import order and data imports bind both variable forms",
        ~S'include "shadow1"; include "shadow2"; import "data" as $d; [e,$d[0].this,$d::d[0].that]',
        [[3, "is a test", "is too"]]
      ),
      test(
        "named arguments are available through both the binding and the args object",
        ~S'[$limit,$ARGS.named.limit,($ENV|type),(env|type)]',
        [[3, 3, "object", "object"]],
        bindings: %{"limit" => 3}
      ),
      test(
        "location literals preserve their line and source name",
        "[\n  \$__loc__,\n  {\$__loc__}\n]",
        [
          [
            %{"file" => "<top-level>", "line" => 2},
            %{"__loc__" => %{"file" => "<top-level>", "line" => 3}}
          ]
        ]
      ),
      test(
        "import metadata supports raw files, optional imports and constant expressions",
        ~S'module {build:(1+2), tags:[(1+2)]}; include "__beamjq_missing__" {optional:true}; import "data" as $raw {raw:true}; $raw | fromjson | [.this, .that]',
        [["is a test", "is too"]]
      )
    ]
  end

  defp numeric_cases do
    [
      test(
        "math functions classify nonfinite values and report invalid argument types",
        ~S'[(infinite|[isfinite,isnormal,isinfinite]), (nan|[isnan,isfinite]), ("a"|try floor catch .)]',
        [[[false, false, true], [true, true], ~s|string ("a") number required|]]
      ),
      test(
        "numeric predicates distinguish signed zeros, subnormals, normals, infinities, and NaN",
        "[0, -0.0, ldexp(1;-1074), -2.225073858507201e-308, 2.2250738585072014e-308, -2.2250738585072014e-308, infinite, -infinite, nan] | map([isnormal, isinfinite, isnan])",
        [
          List.duplicate([false, false, false], 4) ++
            List.duplicate([true, false, false], 2) ++
            [[false, true, false], [false, true, false], [false, false, true]]
        ]
      ),
      test(
        "numeric functions distinguish ties to even, ties away and truncation",
        "[(-2.5,2.5) | [rint,round,trunc]]",
        [[[-2, -3, -2], [2, 3, 2]]]
      ),
      test(
        "fused multiply-add and scaling round once and preserve subnormal values",
        "[fma(1.0000000000000002;1.0000000000000002;-1.0000000000000004),ldexp(1;-1074),nextafter(0;-1)]",
        [[4.930380657631324e-32, 5.0e-324, -5.0e-324]]
      ),
      test(
        "arithmetic converts exact literals to binary64 while formatting preserves them",
        "[1e1000 | tostring, (isinfinite), (1e-324 | isnormal)]",
        [["1E+1000", true, false]]
      ),
      test(
        "gamma and Bessel functions agree at representative finite inputs",
        "[(5|tgamma), (-0.5|lgamma_r|[(.[0]*1e12|round),.[1]]), (jn(2;1)*1e12|round), (yn(2;1)*1e12|round), (30|j0*1e12|round)]",
        [[24, [1_265_512_123_485, -1], 114_903_484_932, -1_650_682_606_816, -86_367_983_581]]
      ),
      test(
        "Bessel functions agree at zero and positive infinity",
        "[(0|[j0,j1,jn(5;.),(y0|[isinfinite,.<0]),(yn(5;.)|[isinfinite,.<0])]),(infinite|[j0,j1,y0,y1])]",
        [[[1, 0, 0, [true, true], [true, true]], [0, 0, 0, 0]]]
      ),
      test(
        "tgamma preserves the sign of each computed zero at its pole",
        "[copysign(0;-1), copysign(0;1)] | map(tgamma | [isinfinite,.<0])",
        [[[true, true], [true, false]]]
      )
    ]
  end

  defp regex_cases do
    [
      test(
        "regex word properties and global match advancement match pinned jq",
        ~S'[(["_","é","-"] | map([test("\\p{Word}"),test("\\P{Word}")])),(["ab" | match("(?=.)";"g") | .offset]),(["ab" | match("..|.";"g") | .offset]),(["ab" | match(".") | .offset])]',
        [[[[true, false], [true, false], [false, true]], [0, 1], [0], [0]]]
      ),
      test(
        "regex positions are codepoint offsets and absent captures retain their names",
        ~S'[match("(?<head>[a-z]+)(?<last>[0-9])?";"ig") | [.offset,.length,.string,.captures | if type=="array" then map([.name,.offset,.string]) else . end]]',
        [
          [
            [1, 3, "Ab2", [["head", 1, "Ab"], ["last", 3, "2"]]],
            [6, 1, "c", [["head", 6, "c"], ["last", -1, nil]]]
          ]
        ],
        inputs: ["💡Ab2 3c"]
      ),
      test(
        "substitutions and regex splits use the shared matching rules",
        ~S'[[splits("[0-9]")], [scan("[0-9]")], gsub("(?<d>[0-9])"; "[\(.d)]"), sub("[0-9]"; "-")]',
        [[["Ab", " ", "c"], ["2", "3"], "Ab[2] [3]c", "Ab- 3c"]],
        inputs: ["Ab2 3c"]
      ),
      test(
        "match evaluates modifiers before the pattern and preserves remaining inputs",
        ~S'("aa" | match(input;input) | .string), [inputs]',
        ["a", [7]],
        inputs: ["i", "A", 7],
        null_input: true
      ),
      test(
        "regex diagnostics distinguish invalid subjects, patterns and modifiers",
        ~S'[try (1|test("a")) catch .,try ("a"|match("[")) catch .,try ("a"|test("a";"z")) catch .]',
        [
          [
            "number (1) cannot be matched, as it is not a string",
            "Regex failure: premature end of char-class",
            "z is not a valid modifier string"
          ]
        ]
      ),
      test(
        "literal regex errors respect branches, subject validation and modifier precedence",
        ~S'[if false then test("[") else 7 end, try (1 | match("[";"z")) catch ., try ("foo"|test("[";"z")) catch .]',
        [
          [
            7,
            "number (1) cannot be matched, as it is not a string",
            "z is not a valid modifier string"
          ]
        ]
      ),
      test(
        "dynamic regex calls distinguish both pattern and flags across subjects",
        ~S'map(. as [$p,$f,$s] | $s | test($p;$f))',
        [[true, false, false, true, false]],
        inputs: [
          [["a", "i", "A"], ["a", "i", "b"], ["a", "", "A"], ["b", "", "b"], ["b", "", "a"]]
        ]
      ),
      test(
        "longest global matches recompute candidate ends for each subject",
        ~S'map([match("(?<part>a|ab)"; "lg") | [.offset,.string,.captures[0].name]])',
        [[[[0, "a", "part"]], [[0, "ab", "part"], [2, "a", "part"]], [[0, "ab", "part"]], []]],
        inputs: [["a", "aba", "ab", "x"]]
      ),
      test(
        "zero-width matches resume at continuation bytes within Unicode input",
        ~S'[[match("(?=.)";"g") | .offset], [splits("\\b")], [match("a*";"g") | .offset]]',
        [
          [[0, 1, 1, 1], ["💡"], [0, 1, 1, 1, 1]],
          [[0, 1], ["", "é", "", ""], [0, 1, 1]],
          [[0, 1], ["", "µ", ""], [0, 1, 1]]
        ],
        inputs: ["💡", "é", "µ"]
      ),
      test(
        "word character properties use jq spelling for positive and negative forms",
        ~S'[[scan("\\p{Word}+")],[scan("\\P{Word}+")]]',
        [[["hé", "42"], [" 💡 ", "!"]]],
        inputs: ["hé 💡 42!"]
      ),
      test(
        "lookbehind captures retain the whole preceding Unicode character",
        ~S'[match("(?<=(.))";"g") | [.offset,.length,.string,.captures[0].string]]',
        [[[1, 0, "", ""], [0, 2, "�", "é"], [2, 0, "", ""]]],
        inputs: ["aé"]
      ),
      test(
        "absent repeaters stop before a match of their nested pattern",
        ~S'[match("(?~(c))";"g") | [.offset,.length,.string,[.captures[].string]]]',
        [[[0, 3, "ab-", [nil]], [3, 0, "", [nil]], [4, 2, "ab", [nil]], [6, 0, "", [nil]]]],
        inputs: ["ab-cab"]
      )
    ]
  end

  defp destructuring_cases do
    [
      test(
        "object patterns accept computed keys and bind a field and its nested components",
        ~S'"items" as $key | {items:[8], nested:{pair:[3,4]}} as {$nested: {$pair: [$a,$b]}, ($key): $items} | [$a,$b,$pair,$items,$nested]',
        [[3, 4, [3, 4], [8], %{"pair" => [3, 4]}]]
      ),
      test(
        "destructuring alternatives try a different shape and fill missing variables",
        ~S'.[] as [$a,$b] ?// {$c} | [$a,$b,$c]',
        [[1, nil, nil], [nil, nil, 2], [3, 4, nil]],
        inputs: [[[1], %{"c" => 2}, [3, 4]]]
      ),
      test(
        "a failed alternative keeps earlier results and retries with the same input",
        ~S'42 | [3] as [$a] ?// [$b] | if $a != null then ., error("reuse") else [.,$a,$b] end',
        [42, [42, nil, 3]]
      ),
      test(
        "reduce and foreach unpack every generated value",
        ~S'[(reduce .[] as [$a,$b] (0; .+$a+$b)), [foreach .[] as [$a,$b] (0; .+$a; [.,$b])]]',
        [[10, [[1, 2], [4, 4]]]],
        inputs: [[[1, 2], [3, 4]]]
      ),
      test(
        "foreach exposes the selected alternative to update and extraction",
        ~S'foreach ([1,4],{b:2},[3,5]) as [$a,$c] ?// {$b} (0; . + ($a // $b); [.,$a,$b,$c])',
        [[1, 1, nil, 4], [3, nil, 2, nil], [6, 3, nil, 5]]
      )
    ]
  end

  defp label_cases do
    [
      test(
        "break stops a labeled generator and leaves the outer generator running",
        ~S'(label $end | .[] | if . > 1 then break $end else . end), "done"',
        [0, 1, "done", 0, "done"],
        inputs: [[0, 1, 2, 3], [0, 2, 1]]
      ),
      test(
        "nested labels with the same name bind lexically",
        ~S'[label $out | 1, (label $out | 2, break $out, 3), 4]',
        [[1, 2, 4]]
      ),
      test(
        "an inner label rethrows a break targeting an outer label",
        ~S'[label $outer | 1, (label $inner | 2, break $outer, 3), 4], 5',
        [[1, 2], 5]
      ),
      test(
        "halt_error with a nonnumeric status produces a catchable error",
        ~S'try ("payload" | halt_error("x")) catch .',
        [~S'string ("payload") halt_error/1: number required']
      ),
      test(
        "break can cross a local filter call and a result collector",
        ~S'label $out | def stop: break $out; 1, [2, stop], 3',
        [1]
      ),
      test(
        "a catch inside a label receives the label's generated value",
        ~S'label $out | try break $out catch .',
        [%{"__jq" => 0}, %{"__jq" => 1}],
        inputs: [nil, nil]
      ),
      test(
        "a label propagates unrelated errors",
        ~S'try (label $out | error({"failure": true})) catch .',
        [%{"failure" => true}]
      )
    ]
  end

  defp library_cases do
    [
      test(
        "caught input EOF preserves earlier output before resuming at halt",
        "0, (try (input, input) catch .), 9, halt, input",
        [0, 3, "break", 9],
        inputs: [3],
        null_input: true
      ),
      test(
        "a handler resumes outside its failed body and halt skips the enclosing suffix",
        "0, (try ((input | error), input) catch (., input)), halt, input",
        [0, 3, 4],
        inputs: [3, 4, 5, 6],
        null_input: true
      ),
      test("input consumes a single value from the shared source", "., input", [3, 1, 2, 4],
        inputs: [3, 1, 2, 4]
      ),
      test("input exhaustion can be caught", "try input catch .", ["break"], inputs: [1]),
      test(
        "catching input exhaustion resumes pending work",
        "input, (try input catch .), 9",
        [
          1,
          "break",
          9
        ],
        inputs: [1],
        null_input: true
      ),
      test(
        "halt skips the catch and any pending reads",
        ~s'(try (input, halt, input) catch "caught"), input',
        [1],
        inputs: [1, 2, 3],
        null_input: true
      ),
      test(
        "input and inputs consume the same source from null input",
        "input, [inputs]",
        [1, [2, 3]],
        inputs: [1, 2, 3],
        null_input: true
      ),
      test(
        "entry conversion preserves object order and supports filtering and rebuilding",
        ~S'{z:2,a:1} | [keys_unsorted,to_entries,with_entries(.value *= 2),del(.z),pick(.z,.missing)]',
        [
          [
            ["z", "a"],
            [%{"key" => "z", "value" => 2}, %{"key" => "a", "value" => 1}],
            %{"z" => 4, "a" => 2},
            %{"a" => 1},
            %{"z" => 2, "missing" => nil}
          ]
        ]
      ),
      test(
        "from_entries honors alias priority and the presence of an explicitly null value",
        ~S'[[{key:"a",Key:"ignored",value:null,Value:1},{Name:"b",Value:2},{name:"a",value:3}] | from_entries, ([{Key:"x",value:null,Value:2}] | from_entries)]',
        [[%{"a" => 3, "b" => 2}, %{"x" => nil}]]
      ),
      test(
        "iterable and scalar selectors partition each supported type",
        ~S'[([.[] | iterables]), ([.[] | scalars])]',
        [[[[], %{}], [nil, false, 0, ""]]],
        inputs: [[nil, false, 0, "", [], %{}]]
      ),
      test(
        "collection filters select paths and skip elements",
        "[reverse,[.[] | numbers],[paths(numbers)],[skip(2;.[])],isempty(.[]),isempty(empty)]",
        [[[3, 2, 1, 0], [0, 1, 2, 3], [[0], [1], [2], [3]], [2, 3], false, true]],
        inputs: [[0, 1, 2, 3]]
      ),
      test(
        "generator wrappers preserve first errors, fractional counts, and original types",
        ~S'[isempty((null,error("unread"))),isempty(empty),(try isempty(error("early")) catch .),(try skip(-1;error("unread")) catch .),[skip(1.5;range(5))], [null,false,0,[],{}, "" | arrays,objects,booleans,numbers,strings]]',
        [
          [
            false,
            true,
            "early",
            "skip doesn't support negative count",
            [1, 2, 3, 4],
            [false, 0, [], %{}, ""]
          ]
        ]
      ),
      test(
        "isempty reads one value and a zero skip count forwards the remaining generator",
        "[isempty(inputs),input], [skip(0;inputs)]",
        [[false, 20], [30]],
        null_input: true,
        inputs: [10, 20, 30]
      ),
      test(
        "reverse handles nested and empty arrays and preserves fallback behavior",
        ~S'[([{"x":1},null,[3],"z"] | reverse), ([] | reverse), (null | reverse), ("text" | try reverse catch .)]',
        [[["z", [3], nil, %{"x" => 1}], [], [], "Cannot index string with number (3)"]]
      ),
      test(
        "to_entries preserves array indices and null values and rejects null input",
        ~S'[([null,{"nested":true}] | to_entries), ({} | to_entries), (null | try to_entries catch .)]',
        [
          [
            [%{"key" => 0, "value" => nil}, %{"key" => 1, "value" => %{"nested" => true}}],
            [],
            "null (null) has no keys"
          ]
        ]
      ),
      test(
        "recursive library generators work with closures and bounded consumers",
        ~S'[([while(.<8;.*2)]), until(.>=8;.*2), [limit(3;repeat("r"))]]',
        [[[1, 2, 4], 8, ["r", "r", "r"]]],
        inputs: [1]
      ),
      test(
        "standard library calls keep their own definitions when a caller shadows names",
        ~S'def to_entries: 3; def map(f): 4; {a: 1} | [to_entries,with_entries(.value += 2)]',
        [[3, %{"a" => 3}]]
      ),
      test(
        "streaming path entries round trip and walk is bottom up",
        ~S'{z:[0,{a:1}],e:{}} | [[tostream], fromstream(tostream), walk(if type=="number" then .+1 else . end)]',
        [
          [
            [
              [["z", 0], 0],
              [["z", 1, "a"], 1],
              [["z", 1, "a"]],
              [["z", 1]],
              [["e"], %{}],
              [["e"]]
            ],
            %{"z" => [0, %{"a" => 1}], "e" => %{}},
            %{"z" => [1, %{"a" => 2}], "e" => %{}}
          ]
        ]
      ),
      test(
        "truncate_stream drops short paths and retains closing and empty-container events",
        ~S'1 | [truncate_stream(([[],0],[["a"]],[["a",0],[]],[["a",1]],[["a",2],{}]))]',
        [[[[0], []], [[1]], [[2], %{}]]]
      ),
      test(
        "truncate_stream propagates invalid path shape errors",
        ~S'1 | try [truncate_stream(([[1,2],0], [true,0]))] catch .',
        ["boolean (true) has no length"]
      ),
      test(
        "root leaves, incomplete paths, and null generator input follow stream conventions",
        ~S'[[null|tostream], [[]|tostream], [{}|tostream], [fromstream([["a"],1])], (0 | [truncate_stream([[0],.])])]',
        [[[[[], nil]], [[[], []]], [[[], %{}]], [], [[[0], nil]]]]
      ),
      test(
        "SQL-style filters index rows and join generators on their keys",
        ~S'[{id:1,x:"a"},{id:2,x:"b"}] | INDEX(.id) as $index | [JOIN($index; (2,3); tostring), IN(.[]; {id:2,x:"b"})]',
        [[[2, %{"id" => 2, "x" => "b"}], [3, nil], true]]
      ),
      test(
        "INDEX keeps all generated keys and overwrites a duplicate with the later row",
        ~S'[{id:1,v:"old"},{id:1,v:"new"},{v:"missing"}] | INDEX(.[]; (.id, .v))',
        [
          %{
            "1" => %{"id" => 1, "v" => "new"},
            "old" => %{"id" => 1, "v" => "old"},
            "new" => %{"id" => 1, "v" => "new"},
            "null" => %{"v" => "missing"},
            "missing" => %{"v" => "missing"}
          }
        ]
      ),
      test(
        "JOIN preserves missing rows and IN stops at the first match or error",
        ~S'[JOIN({a:10}; ("a","missing"); .), JOIN({a:10}; ("a","missing"); .; .[1]), (["a","missing"] | JOIN({a:10}; .)), ("a" | IN("x","a",error("late"))), ("a" | try IN("x",error("early"),"a") catch .), IN(empty; .)]',
        [
          [
            ["a", 10],
            ["missing", nil],
            10,
            nil,
            [["a", 10], ["missing", nil]],
            true,
            "early",
            false
          ]
        ]
      )
    ]
  end

  defp formats_cases do
    [
      test(
        "standalone @text passes strings through while @json quotes and escapes them",
        "[@text, @json]",
        [["abc\n\0", ~S'"abc\n\u0000"'], ["é💡", ~S'"é💡"'], ["", ~S'""']],
        inputs: ["abc\n\0", "é💡", ""]
      ),
      test(
        "standalone formatters produce compact JSON for nonstrings",
        "[@text, @json]",
        [["12", "12"], ["true", "true"], ["null", "null"], [~S'[1,"é"]', ~S'[1,"é"]']],
        inputs: [12, true, nil, [1, "é"]]
      ),
      test(
        "both formatters preserve exact decimals and key order",
        ~S'{z:1.250,a:9007199254740993} | [@text,@json]',
        [List.duplicate(~S'{"z":1.250,"a":9007199254740993}', 2)]
      ),
      test(
        "formatters on literal templates preserve the surrounding text",
        ~S'[@text "literal", @json "literal", @json "", @text "a\"b"]',
        [["literal", "literal", "", "a\"b"]],
        inputs: ["unused"]
      ),
      test(
        "text and JSON templates format their individual interpolations",
        ~S'[@text "name=\(.name)", @json "name=\(.name), active=\(.active)", "ordinary=\(.name)"]',
        [["name=Ana", ~S'name="Ana", active=true', "ordinary=Ana"]],
        inputs: [%{"name" => "Ana", "active" => true}]
      ),
      test(
        "nested quoted and formatted strings work inside interpolations",
        ~S'@json "top: \(@text "nested=\(.x)")"',
        [~S'top: "nested={\"z\":1}"'],
        inputs: [%{"x" => %{"z" => 1}}]
      ),
      test(
        "interpolation supports expressions, generators, and object constructors",
        ~S'@text "x\(.items[] | {k: .})y"',
        [~S'x{"k":1}y', ~S'x{"k":2}y'],
        inputs: [%{"items" => [1, 2]}]
      ),
      test(
        "multiple interpolations emit Cartesian products in jq's order",
        ~S'[@text "\((1,2))-\((3,4))", @json "\((1,2))-\((3,4))"]',
        [List.duplicate(["1-3", "2-3", "1-4", "2-4"], 2) |> List.flatten()]
      ),
      test(
        "text interpolation evaluates the right-hand interpolation first",
        ~S'(@text "\(first(inputs)) / \(first(inputs))"), [inputs]',
        ["2 / 1", [3]],
        inputs: [0, 1, 2, 3]
      ),
      test(
        "empty and failing interpolations use normal filter behavior",
        ~S'[@text "a\(empty)b", @json "c\(empty)d", try @text "\(error("broken"))" catch ., @json "\(.x)"]',
        [["broken", "null"]],
        inputs: [%{}]
      ),
      test(
        "templates decode escapes without interpreting a doubled backslash as interpolation",
        ~S'[@text "a\u00E9\uD83D\uDCA1:\(.x)", @json "\(.x)\uDC00", @json "literal \\(.)", @json "literal\t\n"]',
        [["aé💡:é", "\"é\"�", "literal \\(.)", "literal\t\n"]],
        inputs: [%{"x" => "é"}]
      ),
      test(
        "comments can separate a formatter from its template and occur inside an interpolation",
        "@json # literal tag \\\r\n skipped\r\n \"key=\\(.a # ignore closing )\n | . )\"",
        [~S'key="x"'],
        inputs: [%{"a" => "x"}]
      ),
      test(
        "formatted strings can be used as field selectors and object keys",
        ~S'[.@text "key-\(.n)", .@json "\(.n)", .["key-\(.n)"], {@text "key-\(.n)"}, {@json "out\(.n)": .n}]',
        [["text", "json", "text", %{"key-2" => "text"}, %{"out2" => 2}]],
        inputs: [%{"n" => 2, "key-2" => "text", "2" => "json"}]
      ),
      test(
        "a formatted shorthand object member evaluates its key once",
        ~S'({@text "\(first(inputs))"}), [inputs]',
        [%{"a" => 1}, ["later"]],
        inputs: [%{"a" => 1}, "a", "later"]
      ),
      test(
        "formatters use the caller's format definition when it is in scope",
        ~S'def format(x): "custom-" + x; [@text, @json, @json "x\(.)", "x\(.)"]',
        [["custom-text", "custom-json", "xcustom-json", "xcustom-text"]],
        inputs: ["a"]
      ),
      test(
        "tostring and tojson definitions do not shadow the built-in formatters",
        ~S'def tostring: "shadow"; def tojson: "shadow"; [@text, @json, @json "x\(.)"]',
        [["a", ~S'"a"', ~S'x"a"']],
        inputs: ["a"]
      ),
      test(
        "standalone text formatting can keep a string path while interpolation creates a new string",
        ~S'[path(@text), try path(@text "\(.)") catch ., try path(@json) catch .]',
        [
          [
            [],
            ~S'Invalid path expression with result "abc"',
            ~S'Invalid path expression with result "\"abc\""'
          ]
        ],
        inputs: ["abc"]
      )
    ]
  end

  defp escaping_cases do
    [
      test(
        "table formatters quote strings and preserve numbers and booleans",
        ~S'[null,true,1.00,"a\"b","c\td\r\n\\"] | [@csv,@tsv,@sh]',
        [
          [
            ",true,1.00,\"a\"\"b\",\"c\td\r\n\\\"",
            "\ttrue\t1.00\ta\"b\tc\\td\\r\\n\\\\",
            "null true 1.00 'a\"b' 'c\td\r\n\\'"
          ]
        ]
      ),
      test(
        "table and shell formatters report the invalid value and row type",
        "[try ({}|@csv) catch ., try ([{}]|@tsv) catch ., try ({}|@sh) catch .]",
        [
          [
            "object ({}) cannot be csv-formatted, only array",
            "object ({}) is not valid in a csv row",
            "object ({}) can not be escaped for shell"
          ]
        ]
      ),
      test(
        "HTML and shell escaping apply to interpolated text",
        ~S'[@html "<b>\(.html)</b>", @sh "touch \(.shell)"]',
        [["<b>&lt;&gt;&amp;&apos;&quot;</b>", "touch 'a'\\''b'"]],
        inputs: [%{"html" => "<>&'\"", "shell" => "a'b"}]
      ),
      test(
        "HTML and TSV substitute input bytes once and preserve other UTF-8 bytes",
        "[.[0] | @html] + [.[1:] | @tsv]",
        [["é&lt;&amp;&gt;&quot;&apos;&amp;amp;\\0", "😀\\t\\n\\r\\\\x\\0"]],
        inputs: [["é<&>\"'&amp;\0", "😀\t\n\r\\x\0"]]
      ),
      test(
        "CSV and shell quote their delimiters and spell embedded NUL as backslash zero",
        "[@csv, @sh]",
        [["\"é\\0\"\"'\"", "'é\\0\"'\\'''"]],
        inputs: [["é\0\"'"]]
      ),
      test(
        "table formats retain leading and trailing empty fields for raw and constructed arrays",
        "[@csv, @tsv, ([.[]] | @csv), ([.[]] | @tsv)]",
        [[",\"é\\0\",", "\té\\0\t", ",\"é\\0\",", "\té\\0\t"]],
        inputs: [[nil, "é\0", nil]]
      ),
      test(
        "URI and base64 encoding round trip UTF-8 text",
        "[@uri,(@uri|@urid),@base64,(@base64|@base64d)]",
        [["a%20b%2F%26%C3%A9%F0%9F%92%A1", "a b/&é💡", "YSBiLybDqfCfkqE=", "a b/&é💡"]],
        inputs: ["a b/&é💡"]
      ),
      test(
        "URI formats preserve unreserved characters and encode other UTF-8 bytes",
        "@uri",
        ["aZ0~-_.%20%2B%2F%C3%A9%00"],
        inputs: ["aZ0~-_. +/é\0"]
      ),
      test(
        "decoding URI format output recovers multibyte UTF-8 and embedded NUL",
        "@uri | @urid",
        ["é+/\0"],
        inputs: ["é+/\0"]
      ),
      test(
        "URI decoding rejects incomplete escapes, non-ASCII digits, and invalid UTF-8",
        "map([try @urid])",
        [[["é /"], ["plain"], [], [], [], [], []]],
        inputs: [["é%20%2f", "plain", "a%20b%", "%0", "%Ｇf", "%%20", "%FF"]]
      ),
      test(
        "decoders handle invalid UTF-8, bad digits and unpadded base64",
        ~S'[("%FF"|try @urid catch .), ("/w=="|@base64d), ("Zh"|@base64d), ("Z"|try @base64d catch .)]',
        [
          [
            ~s|string ("%FF") is not a valid uri encoding|,
            "�",
            "f",
            ~s|string ("Z") trailing base64 byte found|
          ]
        ]
      ),
      test(
        "base64 decoding validates the prefix before the first padding character",
        "map(try @base64d catch .)",
        [
          [
            "",
            "",
            "foo",
            "��",
            ~s|string (\"Z\") trailing base64 byte found|,
            ~s|string (\"???==\") is not valid base64 data|,
            ~s|string (\"é=\") is not valid base64 data|,
            "\0"
          ]
        ],
        inputs: [["", "=", "Zm9v===junk?", "+/8=", "Z", "???==", "é=", "AA==later"]]
      ),
      test(
        "base64 decoding validates every byte across complete blocks and a short tail",
        ~S'map(try @base64d catch endswith("is not valid base64 data"))',
        [["foobarfoo", "foobar", "fooba", "foob", true, true, true, true]],
        inputs: [
          [
            "Zm9vYmFyZm9v",
            "Zm9vYmFy",
            "Zm9vYmE",
            "Zm9vYg",
            "?m9vYmFy",
            "Zm9vYmF?",
            "Zm9vYmFy?m9v",
            "Zm9vYmFy?g"
          ]
        ]
      ),
      test(
        "formatter names can come from a filter and unknown names raise at runtime",
        ~S'[try @abc catch ., @abc "text", format(("text","json")), try format(10) catch .]',
        [
          [
            "abc is not a valid format",
            "text",
            "null",
            "null",
            "number (10) is not a valid format"
          ]
        ]
      )
    ]
  end

  defp json_cases do
    [
      test(
        "tojson emits its depth marker only beyond ten thousand levels",
        ~S'[10000,10001] | map(. as $depth | reduce range($depth) as $i (null; [.]) | tojson | contains("<skipped: too deep>"))',
        [[false, true]]
      ),
      test(
        "tojson quotes and escapes strings while tostring passes strings through",
        "[tojson, tostring]",
        [[~S'"quote:\"\n\u0000é💡"', "quote:\"\n\0é💡"], [~S'""', ""]],
        inputs: ["quote:\"\n\0é💡", ""]
      ),
      test(
        "tojson emits compact text for every JSON value type",
        "[.[] | tojson]",
        [["null", "true", "false", "1", "1.25", "[]", "{}", ~S'{"a":2,"z":[null,"é"]}']],
        inputs: [[nil, true, false, 1, 1.250, [], %{}, %{"z" => [nil, "é"], "a" => 2}]]
      ),
      test(
        "tojson preserves decimal scale and object insertion order",
        ~S'{z: 1.250, a: [9007199254740993, 1e-7, null]} | tojson',
        [~S'{"z":1.250,"a":[9007199254740993,1E-7,null]}']
      ),
      test(
        "fromjson parses one value with leading and trailing JSON whitespace",
        "fromjson",
        [nil, false, true, "💡", 1.25, [1, nil], %{"a" => [true, ""]}],
        inputs: [
          " \tnull\n",
          "false",
          "true ",
          ~S'"\uD83D\uDCA1"',
          "1.25",
          "[1,null]",
          ~S'{"a":[true,""]}'
        ]
      ),
      test(
        "fromjson preserves exact decimal digits, scale, and exponents after round trips",
        "fromjson | tojson",
        [~S'{"a":9007199254740993,"b":1.250,"c":1E+1000,"d":1.0E-7}'],
        inputs: [~S'{"a":9007199254740993,"b":1.250,"c":1E+1000,"d":0.00000010}']
      ),
      test(
        "fromjson retains ordering and uses the last value for a duplicate object key",
        "[fromjson | tojson, [.[]]]",
        [[~S'{"b":3,"a":2,"c":{"z":0,"e":1}}', [3, 2, %{"z" => 0, "e" => 1}]]],
        inputs: [~S'{"b":1,"a":2,"b":3,"c":{"z":0,"e":1}}']
      ),
      test(
        "the JSON filters round-trip ordinary values and escape characters",
        "tojson | fromjson",
        [nil, true, 2, "", "👩‍💻 e\u0301\n\0", %{"x" => [1, false, [nil]], "👋" => %{"n" => 3}}],
        inputs: [
          nil,
          true,
          2,
          "",
          "👩‍💻 e\u0301\n\0",
          %{"x" => [1, false, [nil]], "👋" => %{"n" => 3}}
        ]
      ),
      test(
        "fromjson accepts the reference's decimal extensions and leading BOM",
        "fromjson | tojson",
        ["2", "0.5", "1", "1", "[1,2]", "null", "1.7976931348623157e+308"],
        inputs: ["+2", ".5", "1.", "01", "\uFEFF[1,2]", "NaN", "Inf"]
      ),
      test(
        "tojson uses the reference representation for native nonfinite numbers",
        "[(0*(1e308*1e308)), (1e308*1e308), (-1e308*1e308)] | tojson",
        ["[null,1.7976931348623157e+308,-1.7976931348623157e+308]"]
      ),
      test(
        "fromjson decodes escapes and replaces an unpaired low surrogate",
        "fromjson | explode",
        [[34, 92, 47, 8, 12, 9, 10, 13, 0, 128_161, 65_533]],
        inputs: [~S'"\"\\\/\b\f\t\n\r\u0000\uD83D\uDCA1\uDC00"']
      ),
      test(
        "fromjson reads both ends of the surrogate range and mixed-case hexadecimal",
        "fromjson | explode",
        [[65_536], [1_114_111], [65_533, 65], [43_981]],
        inputs: [~S'"\uD800\udc00"', ~S'"\uDBFF\uDffF"', ~S'"\uDc00A"', ~S'"\uAbCd"']
      ),
      test(
        "fromjson rejects inputs that are already nonstring values",
        "try fromjson catch .",
        [
          "null (null) only strings can be parsed",
          "boolean (false) only strings can be parsed",
          "number (1) only strings can be parsed",
          "object ({}) only strings can be parsed",
          "array ([]) only strings can be parsed"
        ],
        inputs: [nil, false, 1, %{}, []]
      ),
      test(
        "fromjson distinguishes an empty document, extra values, and invalid trailing data",
        "try fromjson catch .",
        [
          "Expected JSON value (while parsing '')",
          "Expected JSON value (while parsing ' \t ')",
          "Unexpected extra JSON values (while parsing '1 2')",
          "Unmatched ']' at line 1, column 4 (while parsing '1 2]')",
          "Invalid numeric literal at EOF at line 1, column 4 (while parsing '[1]x')"
        ],
        inputs: ["", " \t ", "1 2", "1 2]", "[1]x"]
      ),
      test(
        "fromjson reports array separators and object key errors with their positions",
        "try fromjson catch .",
        [
          "Expected another array element at line 2, column 1 (while parsing '[1,\n]')",
          "Expected separator between values at line 1, column 5 (while parsing '[1 2]')",
          "Object keys must be strings at line 1, column 3 (while parsing '{1:2}')",
          ~S|Expected another key-value pair at line 1, column 8 (while parsing '{"a":1,}')|
        ],
        inputs: ["[1,\n]", "[1 2]", "{1:2}", ~S'{"a":1,}']
      ),
      test(
        "fromjson reports invalid escapes, surrogates, and unclosed strings",
        "try fromjson catch .",
        [
          ~S|Invalid escape at line 1, column 4 (while parsing '"\x"')|,
          ~S|Invalid \uXXXX\uXXXX surrogate pair escape at line 1, column 8 (while parsing '"\uD800"')|,
          ~S|Unfinished string at EOF at line 1, column 4 (while parsing '"abc')|
        ],
        inputs: [~S'"\x"', ~S'"\uD800"', ~S'"abc']
      ),
      test(
        "fromjson distinguishes incomplete containers from invalid tokens at EOF",
        "try fromjson catch .",
        [
          "Unfinished JSON term at EOF at line 1, column 4 (while parsing '[1,2')",
          "Invalid literal at EOF at line 1, column 3 (while parsing 'tru')",
          "Invalid numeric literal at EOF at line 1, column 2 (while parsing '1e')"
        ],
        inputs: ["[1,2", "tru", "1e"]
      ),
      test(
        "fromjson accepts the pinned array nesting limit",
        "reduce range(9999) as $i ([]; [.]) | tojson | fromjson | flatten",
        [[]]
      ),
      test(
        "fromjson enforces the nesting limit before decoding a deeper collection",
        ~S'reduce range(10000) as $i ([]; [.]) | tojson | try fromjson catch startswith("Exceeds depth limit for parsing at line 1, column 10001")',
        [true]
      ),
      test(
        "fromjson counts pending keys toward the object nesting limit",
        ~S'reduce range(.) as $i (null; {a:.}) | tojson | try (fromjson | type) catch startswith("Exceeds depth limit for parsing")',
        ["object", true],
        inputs: [5000, 5001]
      ),
      test(
        "JSON conversion produces new strings and containers in path expressions",
        "[try path(tojson | fromjson) catch ., try path(tojson) catch .]",
        [
          [
            ~S'Invalid path expression with result "abc"',
            ~S'Invalid path expression with result "\"abc\""'
          ],
          [
            "Invalid path expression with result [1]",
            ~S'Invalid path expression with result "[1]"'
          ]
        ],
        inputs: ["abc", [1]]
      ),
      test(
        "fromjson supports optional parsing and shared inputs",
        "[inputs | fromjson? | tojson]",
        [["1.0", ~S'{"b":2,"a":1}']],
        inputs: ["1.0", "invalid", ~S'{"b":2,"a":1}'],
        null_input: true
      ),
      test(
        "caller-defined tostring has no effect on tojson",
        ~S'def tostring: "local"; [tostring, tojson, (tojson | fromjson)]',
        [["local", ~S'"abc"', "abc"]],
        inputs: ["abc"]
      )
    ]
  end

  defp conversion_cases do
    [
      test(
        "toboolean accepts exact boolean strings and reports invalid input",
        ~S'["true","false",true,"True"," true",null] | map(try toboolean catch .)',
        [
          [
            true,
            false,
            true,
            ~s/string ("True") cannot be parsed as a boolean/,
            ~s/string (" true") cannot be parsed as a boolean/,
            "null (null) cannot be parsed as a boolean"
          ]
        ]
      ),
      test(
        "tonumber accepts decimal text and leaves numbers alone",
        "[.[] | tonumber]",
        [[42, 3.15, -1, 0.5, -0.5, 12, 1200, 0.125, 9_007_199_254_740_993]],
        inputs: [[42, 3.15, "-001", "+.5", "-.5", "12.", "12.e+2", "1.25E-1", "9007199254740993"]]
      ),
      test(
        "tonumber requires ASCII mantissa digits and a complete exponent",
        "map([tonumber?])",
        [[[0.05], [1200], [], [], [], [], [], [0], [2]]],
        inputs: [["+.5E-01", "12.e+2", "1e+", ".e2", "01\n", "١", "--2", "0.e0", "2.E-00"]]
      ),
      test(
        "tonumber normalizes exponent padding before applying decimal limits",
        "[.[] | tonumber | tostring]",
        [["-123450.0", "1.7976931348623157e+308", "0E-1147483646", "-0.00"]],
        inputs: [
          ["-000123.4500E+00000000000003", "1e+000000001999999999", "0e-10000000000", "-00.00E0"]
        ]
      ),
      test(
        "decimal components preserve fractional scale after splitting the exponent",
        "map(tonumber | tostring)",
        [["-0.12300", "1E+2", "0.00", "0E+2", "0.1000", "12.00"]],
        inputs: [["-001.2300E-01", "+001e02", "0.00", "0.e+0002", "+.01000e+1", "12.00e-0"]]
      ),
      test(
        "tonumber preserves significant digits, decimal scale, and signed zero for tostring",
        "[.[] | tonumber | tostring]",
        [
          [
            "123456789012345678901234567890",
            "0.12300",
            "1.0E-7",
            "1.2E+3",
            "1E+2",
            "-0",
            "-0.00",
            "0.50"
          ]
        ],
        inputs: [
          [
            "123456789012345678901234567890",
            "+001.2300e-01",
            "0.00000010",
            "12.e2",
            "01e02",
            "-0",
            "-00.00",
            "+000.50"
          ]
        ]
      ),
      test(
        "parsed decimals compare exactly before arithmetic converts them to binary64",
        ~S'("9007199254740993" | tonumber) as $x | [$x > 9007199254740992, ($x + 0 | tostring), ($x | tostring)]',
        [[true, "9007199254740992", "9007199254740993"]]
      ),
      test(
        "parsed decimal exponents beyond binary64 remain exact until used in arithmetic",
        ~S'[.[] | tonumber | [tostring, (. + 0 | tostring)]]',
        [[["1E+309", "1.7976931348623157e+308"], ["1E-400", "0"], ["5E-324", "5e-324"]]],
        inputs: [["1e309", "1e-400", "5e-324"]]
      ),
      test(
        "decimal source normalization constructs caches across exponent limits",
        "map(tonumber | [tostring, (. + 0 | tostring)])",
        [
          [
            ["0.5", "0.5"],
            ["-0.00", "0"],
            ["1.0E+309", "1.7976931348623157e+308"],
            ["1E-1000", "0"],
            ["1.7976931348623157e+308", "1.7976931348623157e+308"],
            ["1E-1147483646", "0"],
            ["0E-1147483646", "0"]
          ]
        ],
        inputs: [
          ["0.5", "-0.00", "1.0e309", "1e-1000", "1e1000000000", "5e-1147483647", "4e-1147483647"]
        ]
      ),
      test(
        "decimal spellings split signs, fractions, and padded exponents",
        ~S'map(try (tonumber | [tostring, (. + 0 | tostring)]) catch "invalid")',
        [
          [
            ["-0.05", "-0.05"],
            ["1.2E+3", "1200"],
            ["0E-39", "0"],
            ["1E+1", "10"],
            ["0.2", "0.2"],
            "invalid",
            "invalid",
            "invalid",
            "invalid"
          ]
        ],
        inputs: [
          [
            "-.5E-00001",
            "+12.e+0002",
            ".0e-00038",
            "1e+000000000000000001",
            "2e-000000000000000000000001",
            "1e+",
            "1.2.3",
            ".E2",
            "١"
          ]
        ]
      ),
      test(
        "arithmetic rounds parsed decimal coefficients the same way as jq",
        "[.[] | tonumber | [tostring, (. + 0 | tostring)]]",
        [
          [
            ["1.23456789012345678901234567890E+44", "1.2345678901234569e+44"],
            ["-1.23456789012345678901234567890E-279", "-1.2345678901234569e-279"]
          ]
        ],
        inputs: [["123456789012345678901234567890e15", "-123456789012345678901234567890e-308"]]
      ),
      test(
        "decimal arithmetic distinguishes even ties, odd ties, and discarded nonzero digits",
        "[.[] | tonumber + 0 | tostring]",
        [
          [
            "1",
            "1.0000000000000002",
            "1.000000000000001",
            "1.0000000000000013",
            "1.0000000000000013"
          ]
        ],
        inputs: [
          [
            "1.0000000000000001499",
            "1.0000000000000001500",
            "1.0000000000000012500",
            "1.0000000000000012501",
            "1.0000000000000012600"
          ]
        ]
      ),
      test(
        "rounded long decimals preserve their signs when they overflow or underflow",
        "[.[] | tonumber * 1 | tostring]",
        [["1.7976931348623157e+308", "-1.7976931348623157e+308", "0", "-0"]],
        inputs: [
          [
            "10000000000000012501e290",
            "-10000000000000012501e290",
            "10000000000000012501e-344",
            "-10000000000000012501e-344"
          ]
        ]
      ),
      test(
        "decimal conversion distinguishes finite values from a signed overflow near binary64's maximum",
        "[.[] | tonumber | [isinfinite, (. * 1 | tostring)]]",
        [
          [
            [false, "1.7976931348623157e+308"],
            [true, "1.7976931348623157e+308"],
            [true, "-1.7976931348623157e+308"],
            [false, "-1e-323"],
            [false, "5e-324"]
          ]
        ],
        inputs: [
          [
            "17976931348623157e292",
            "17976931348623159e292",
            "-17976931348623159e292",
            "-123e-325",
            "5e-324"
          ]
        ]
      ),
      test(
        "tonumber accepts case-insensitive infinities and NaN without a nonzero payload",
        "[.[] | tonumber | [type, tostring]]",
        [
          [
            ["number", "1.7976931348623157e+308"],
            ["number", "-1.7976931348623157e+308"],
            ["number", "null"],
            ["number", "null"]
          ]
        ],
        inputs: [["+InF", "-infinity", "sNaN000", "-NaN"]]
      ),
      test(
        "tonumber accepts only complete infinity and NaN spellings",
        "map([tonumber? | tostring])",
        [[["-1.7976931348623157e+308"], ["null"], [], [], [], []]],
        inputs: [["-iNfInItY", "-sNaN000", "sNaN001", "infinite", "inf\n", "NaN0x"]]
      ),
      test(
        "extreme exponents use jq's decimal limits and rounding",
        "[.[] | tonumber | tostring]",
        [
          [
            "1E+999999999",
            "1.7976931348623157e+308",
            "-0E+999999999",
            "0E-1147483646",
            "2E-1147483646"
          ]
        ],
        inputs: [
          ["1e999999999", "1e1000000000", "-0e1000000000", "1e-1147483647", "15e-1147483647"]
        ]
      ),
      test(
        "the decimal storage limit rounds up exactly at the first discarded five",
        "map(tonumber | tostring)",
        [
          [
            "-0E+999999999",
            "1.7976931348623157e+308",
            "-0E-1147483646",
            "1E-1147483646",
            "0E-1147483646"
          ]
        ],
        inputs: [
          ["-0e1000000000", "1e1000000000", "-4e-1147483647", "5e-1147483647", "999e-1147483650"]
        ]
      ),
      test(
        "tonumber distinguishes literal infinity from finite decimals beyond binary64",
        ~S'("Inf" | tonumber) as $inf | ("1e800" | tonumber) as $big | [$big < $inf, $big == $inf, $inf == (1e308*1e308)]',
        [[true, false, true]]
      ),
      test(
        "tonumber rejects whitespace, embedded nulls, and other numeric syntaxes",
        "try tonumber catch .",
        [
          ~S'string (" 2 ") cannot be parsed as a number',
          ~S'string ("1\u0000") cannot be parsed as a number',
          ~S'string ("") cannot be parsed as a number',
          ~S'string ("0x10") cannot be parsed as a number',
          ~S'string ("1_000") cannot be parsed as a number',
          ~S'string ("1e-") cannot be parsed as a number',
          ~S'string ("nan42") cannot be parsed as a number',
          ~S'string ("１２") cannot be parsed as a number'
        ],
        inputs: [" 2 ", "1\0", "", "0x10", "1_000", "1e-", "nan42", "１２"]
      ),
      test(
        "tonumber reports the type and value of unsupported inputs",
        "try tonumber catch .",
        [
          "null (null) cannot be parsed as a number",
          "boolean (true) cannot be parsed as a number",
          "object ({}) cannot be parsed as a number",
          "array ([1,2]) cannot be parsed as a number"
        ],
        inputs: [nil, true, %{}, [1, 2]]
      ),
      test(
        "optional tonumber drops invalid results while retaining numeric zero",
        "[.[] | tonumber?]",
        [[0, -2, 3]],
        inputs: [["0", "invalid", -2, "3", false, %{}]]
      ),
      test(
        "tostring passes through existing strings and encodes other scalar types",
        "[.[] | tostring]",
        [["1", "1.0", "true", "false", "null", "a\nb", "a\0b", "", "é💡"]],
        inputs: [[1, 1.0, true, false, nil, "a\nb", "a\0b", "", "é💡"]]
      ),
      test(
        "tostring encodes nested data compactly and preserves constructed key order",
        ~S'{z: 1.0, a: [true, null, {b: "💡", a: "line\nend"}]} | tostring',
        [~S'{"z":1.0,"a":[true,null,{"b":"💡","a":"line\nend"}]}']
      ),
      test(
        "tostring uses jq escaping for nested quotes, control characters, and Unicode",
        "tostring",
        [~S'["\"\\\r\n\t\u0000\u001f\u007fé💡/"]'],
        inputs: [["\"\\\r\n\t\0\u001F\u007Fé💡/"]]
      ),
      test(
        "tostring formats computed large numbers and nonfinite values as jq does",
        "[1.2345678901234568e17 + 0, 1e16 + 0, 0 * (-1e308), 1e308*1e308, 0*(1e308*1e308)] | tostring",
        ["[123456789012345680,1e+16,-0,1.7976931348623157e+308,null]"]
      ),
      test(
        "tostring applies jq's nesting limit when printing",
        "reduce range(10001) as $i ([]; [.]) | tostring | [length, .[9995:10027]]",
        [[20_021, "[[[[[[<skipped: too deep>]]]]]]]"]]
      ),
      test(
        "path keeps numbers passed through tonumber and strings passed through tostring",
        "[try path(tonumber) catch ., try path(tostring) catch .]",
        [
          [[], ~S'Invalid path expression with result "1"'],
          ["Invalid path expression with result 1", []]
        ],
        inputs: [1, "1"]
      ),
      test(
        "conversion round trips produce new values even when their contents match",
        "[try path(tostring | tonumber) catch ., try path(tonumber | tostring) catch .]",
        List.duplicate(
          ["Invalid path expression with result 1", ~S'Invalid path expression with result "1"'],
          2
        ),
        inputs: [1, "1"]
      ),
      test(
        "the conversions work on values drawn from the shared input cursor",
        "(first(inputs) | tonumber), (first(inputs) | tostring), .",
        [2, "true", 0],
        inputs: [0, "2", true]
      ),
      test(
        "a caller definition can shadow tostring independently of join and tonumber",
        ~S'def tostring: "local"; [tostring, ([1,true] | join("|")), ("3" | tonumber)]',
        [["local", "1|true", 3]]
      )
    ]
  end

  defp ascii_case_cases do
    [
      test(
        "ASCII case filters convert only the corresponding letter range",
        "[ascii_downcase, ascii_upcase]",
        [
          ["abcdefghijklmnopqrstuvwxyz", "ABCDEFGHIJKLMNOPQRSTUVWXYZ"],
          ["abcdefghijklmnopqrstuvwxyz", "ABCDEFGHIJKLMNOPQRSTUVWXYZ"],
          ["", ""]
        ],
        inputs: ["ABCDEFGHIJKLMNOPQRSTUVWXYZ", "abcdefghijklmnopqrstuvwxyz", ""]
      ),
      test(
        "punctuation, digits, and controls on either side of the ASCII ranges are preserved",
        "[ascii_downcase, ascii_upcase]",
        [["\0\t0@az[`az{\n", "\0\t0@AZ[`AZ{\n"]],
        inputs: ["\0\t0@AZ[`az{\n"]
      ),
      test(
        "ASCII case conversion preserves accented letters and non-ASCII case equivalents",
        "[ascii_downcase, ascii_upcase]",
        [["abéÉßİıKſ", "ABéÉßİıKſ"], ["useful but not for é", "USEFUL BUT NOT FOR é"]],
        inputs: ["aBéÉßİıKſ", "useful but not for é"]
      ),
      test(
        "combining marks and supplementary codepoints are preserved",
        "[ascii_downcase, ascii_upcase]",
        [["e\u0301e\u0301👩‍💻𐐀𐐨", "E\u0301E\u0301👩‍💻𐐀𐐨"]],
        inputs: ["e\u0301E\u0301👩‍💻𐐀𐐨"]
      ),
      test(
        "both ASCII case filters report jq's explode error for nonstrings",
        "[try ascii_downcase catch ., try ascii_upcase catch .]",
        List.duplicate(["explode input must be a string", "explode input must be a string"], 5),
        inputs: [nil, false, 3, [], %{}]
      ),
      test(
        "ASCII case conversion can be used in filters that skip invalid inputs",
        "[map(ascii_downcase?), map(ascii_upcase?)]",
        [[["aé", "bÉ"], ["Aé", "BÉ"]]],
        inputs: [[3, "Aé", nil, "bÉ", %{}]]
      ),
      test(
        "ASCII case conversion composes with prior string filters",
        ~S'trim | split(",") | map(ascii_downcase) | join("/") | ascii_upcase',
        ["Aé/BÉ/Cß"],
        inputs: ["  aé,bÉ,Cß  "]
      ),
      test(
        "ASCII case filters use the built-in definitions even when their components are shadowed",
        ~S'def explode: []; def map(f): "mapped"; def implode: "override"; [ascii_downcase,ascii_upcase,explode,map(.),implode]',
        [["abé", "ABé", [], "mapped", "override"]],
        inputs: ["aBé"]
      ),
      test(
        "a caller may shadow one ASCII case filter by name",
        ~S'def ascii_upcase: "override"; [ascii_downcase,ascii_upcase]',
        [["hello", "override"]],
        inputs: ["Hello"]
      ),
      test(
        "path iteration inside the ASCII case filters raises for transformed arrays",
        "[try path(ascii_downcase) catch ., try path(ascii_upcase) catch .]",
        [
          List.duplicate("Invalid path expression near attempt to iterate through [97,98,99]", 2),
          List.duplicate("Invalid path expression near attempt to iterate through [233]", 2),
          List.duplicate("Invalid path expression near attempt to iterate through []", 2)
        ],
        inputs: ["abc", "é", ""]
      ),
      test(
        "ASCII case conversion preserves jq's path error when used as an assignment target",
        ~S'try (ascii_upcase = "changed") catch .',
        ["Invalid path expression near attempt to iterate through [120]"],
        inputs: ["x"]
      )
    ]
  end

  defp split_cases do
    scalars = Enum.map([0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0x10FFFF], &<<&1::utf8>>)

    [
      test("empty-separator split keeps UTF-8 scalar boundary values", ~S'split("")', [scalars],
        inputs: [Enum.join(scalars)]
      ),
      test(
        "literal split preserves empty fields at both ends and between separators",
        ~S'split(",")',
        [[], ["abc"], ["", "a", "", "b", ""], ["", ""], ["a", "", ""]],
        inputs: ["", "abc", ",a,,b,", ",", "a,,"]
      ),
      test(
        "literal split preserves empty fields around a one-byte null separator",
        ~S'map(split("\u0000"))',
        [[[], ["", ""], ["", "é", "", ""]]],
        inputs: [["", "\0", "\0é\0\0"]]
      ),
      test(
        "literal split consumes each separator once without overlap",
        ~S'[split("aa"), split(".")]',
        [[["", "", "a"], ["aaaaa"]], [["x.y.z"], ["x", "y", "z"]]],
        inputs: ["aaaaa", "x.y.z"]
      ),
      test(
        "literal split takes the leftmost multibyte cut and keeps empty fields",
        ~S'[("ababaaba" | split("aba")), ("éaéé" | split("é")), ("" | split("é"))]',
        [[["", "ba", ""], ["", "a", "", ""], []]]
      ),
      test(
        "an empty separator splits a string into codepoints and agrees with division",
        ~S'[split(""), . / ""]',
        [
          [["e", "\u0301", "é", "👩", "\u200D", "💻"], ["e", "\u0301", "é", "👩", "\u200D", "💻"]],
          [[], []]
        ],
        inputs: ["e\u0301é👩‍💻", ""]
      ),
      test(
        "literal split handles multibyte separators and embedded nulls",
        ~S'[split("💡"), split("\u0000")]',
        [[["é", "\0a\0", ""], ["é💡", "a", "💡"]]],
        inputs: ["é💡\0a\0💡"]
      ),
      test(
        "every split argument result searches the original string",
        ~S'[split((.[0:1], "|", empty))]',
        [[["", ",b|c"], ["a,b", "c"]]],
        inputs: ["a,b|c"]
      ),
      test(
        "literal split checks both operands after evaluating the separator",
        ~S'[try split(",") catch ., try split(0) catch ., split(empty), try split(error("argument")) catch .]',
        [
          [["abc"], "split input and separator must be strings", "argument"],
          [
            "split input and separator must be strings",
            "split input and separator must be strings",
            "argument"
          ]
        ],
        inputs: ["abc", false]
      ),
      test(
        "the result of literal split is a new array in path expressions",
        ~S'[try path(split(",")) catch ., try path(split(",") | .[0]) catch .]',
        [
          [
            ~S'Invalid path expression with result ["a","b"]',
            ~S'Invalid path expression near attempt to access element 0 of ["a","b"]'
          ]
        ],
        inputs: ["a,b"]
      ),
      test(
        "regex split uses global matches and ignores capture groups",
        ~S'[split("(,+)";null), split(",+";""), split(",";"")]',
        [[["a", "b", ""], ["a", "b", ""], ["a", "", "b", ""]], [[""], [""], [""]]],
        inputs: ["a,,b,", ""]
      ),
      test(
        "regex split accepts case-insensitive, extended, and dot-all flags",
        ~S'[split("x";"i"), split(" x + ";"ix"), split(".";"m")]',
        [[["a", "", "\nb"], ["a", "\nb"], ["", "", "", "", "", ""]]],
        inputs: ["aXx\nb"]
      ),
      test(
        "regex split handles nonempty and longest matching modes",
        ~S'[split("a*";"n"), split("a|b{3}";"l"), split("a|ab";"l")]',
        [[["", "bbb"], ["a", ""], ["", "bb"]], [["b", ""], ["b", "", ""], ["b", "", ""]]],
        inputs: ["abbb", "baa"]
      ),
      test(
        "regex split preserves zero-width fields and byte advancement for an empty pattern",
        ~S'[split("";""),split("";"n"),split("^|$";"")]',
        [
          [["", "é", "", "💡", "", "", "", ""], ["é💡"], ["", "é💡", ""]],
          [["", ""], [""], ["", ""]]
        ],
        inputs: ["é💡", ""]
      ),
      test(
        "regex split matches Unicode classes and multibyte separators",
        ~S'[split("\\d+";""),split("💡+";"")]',
        [[["é", "💡💡x", ""], ["é12", "x3"]]],
        inputs: ["é12💡💡x3"]
      ),
      test(
        "regex split evaluates pattern and flags in their argument order",
        "split(first(inputs); first(inputs)), [inputs]",
        [["a", "b", ""], ["later"]],
        inputs: ["aXbX", "x", "i", "later"]
      ),
      test(
        "regex split reports pattern, type, and flag errors",
        ~S'[try split("[";"") catch ., try split(1;"") catch ., try split("x";false) catch ., try split("x";"z") catch .]',
        [
          [
            "Regex failure: premature end of char-class",
            "number (1) is not a string",
            ~S'boolean (false) and string ("g") cannot be added',
            "zg is not a valid modifier string"
          ]
        ],
        inputs: ["abc"]
      ),
      test(
        "regex split reports a nonstring subject before compiling the regex",
        ~S'try split("[";"") catch .',
        ["number (7) cannot be matched, as it is not a string"],
        inputs: [7]
      ),
      test(
        "regex split retains the path error from slicing the generated subject",
        ~S'try path("a,b" | split(",";"")) catch .',
        [
          ~S'Invalid path expression near attempt to access element {"start":null,"end":1,"ne...} of "a,b"'
        ],
        inputs: ["root"]
      )
    ]
  end

  defp join_cases do
    [
      test(
        "join preserves UTF-8 text, renders null empty, and passes arrays to addition",
        ~S'[(["a",null,"β",""] | join("|")), (try ([["a"], "b"] | join("|")) catch .)]',
        [["a||β|", ~S'string ("") and array (["a"]) cannot be added']]
      ),
      test(
        "join and add preserve empty text and resume with the shared unread input",
        "input | (join(input, input), add(input, input), [inputs])",
        ["a//b", "a::b", 9, [6]],
        inputs: [["a", "", "b"], "/", ":", 4, 5, 6],
        null_input: true
      ),
      test(
        "join combines arrays or object values in iteration order",
        ~S'(["a","b"] | join(",")), ({z:"first",a:"second",b:"third"} | join("/"))',
        ["a,b", "first/second/third"]
      ),
      test(
        "join preserves empty values and emits an empty string for empty containers",
        ~S'join(",")',
        ["", "", "", ",", "a,", ",a"],
        inputs: [[], %{}, [nil], [nil, nil], ["a", nil], [nil, "a"]]
      ),
      test(
        "join stringifies booleans and numbers while keeping exact decimal literals",
        ~S'[1.0,1E+7,9007199254740993,true,false,null,3.4] | join(",")',
        ["1.0,1E+7,9007199254740993,true,false,,3.4"]
      ),
      test(
        "join uses jq text representations for computed numeric values",
        ~S'[(1e308*1e308),(0*(1e308*1e308)),(0.1+0.2),(3/2)] | join("|")',
        ["1.7976931348623157e+308|null|0.30000000000000004|1.5"]
      ),
      test(
        "join supports empty, null, Unicode, and embedded null separators",
        ~S'[join(""), join(null), join("💡"), join("\u0000")]',
        [["ab", "ab", "a💡b", "a\0b"]],
        inputs: [["a", "b"]]
      ),
      test(
        "join evaluates each separator result on the original input",
        ~S'[join((",", "/", empty)), join(.[0])]',
        [["a,b,c", "a/b/c", "aabac"]],
        inputs: [["a", "b", "c"]]
      ),
      test(
        "join consumes a separator from the input cursor only once",
        ~S'join(first(inputs)), [inputs]',
        ["a/b/c", ["later"]],
        inputs: [["a", "b", "c"], "/", "later"]
      ),
      test(
        "join uses jq addition for separators only when another element needs joining",
        ~S'[try join(1) catch ., try join(false) catch ., join(null)]',
        [
          ["", "", ""],
          ["1", "1", "1"],
          [
            ~S'string ("1") and number (1) cannot be added',
            ~S'string ("1") and boolean (false) cannot be added',
            "12"
          ]
        ],
        inputs: [[], [1], [1, 2]]
      ),
      test(
        "join reports the accumulated text when it reaches a nested value",
        ~S'try join(",") catch .',
        [
          ~S'string ("1,2,") and object ({"a":{"b":{"c":33}}}) cannot be added',
          ~S'string ("1,2,") and array ([3,4,5]) cannot be added'
        ],
        inputs: [["1", "2", %{"a" => %{"b" => %{"c" => 33}}}], ["1", "2", [3, 4, 5]]]
      ),
      test(
        "join reports scalar iteration errors and skips iteration for empty arguments",
        ~S'[try join(",") catch ., join(empty)]',
        [[~S'Cannot iterate over string ("abc")'], ["Cannot iterate over null (null)"]],
        inputs: ["abc", nil]
      ),
      test(
        "splitting and joining with the same literal separator round-trips strings",
        ~S'split(",") | join(",")',
        ["", "abc", "a,,b,", ","],
        inputs: ["", "abc", "a,,b,", ","]
      )
    ]
  end

  defp codepoint_cases do
    valid_boundaries = [
      0,
      127,
      128,
      2047,
      2048,
      55_295,
      57_344,
      65_534,
      65_535,
      65_536,
      1_114_110,
      1_114_111
    ]

    replacement = 65_533

    [
      test(
        "explode decodes UTF-8 width boundaries and Unicode noncharacters",
        "explode",
        [valid_boundaries],
        inputs: [List.to_string(valid_boundaries)]
      ),
      test(
        "explode returns an array of codepoints for each input string",
        "explode",
        [[102, 111, 111, 98, 97, 114], [233, 128_161], []],
        inputs: ["foobar", "é💡", ""]
      ),
      test(
        "explode separates combining marks, joiners, and flag codepoints",
        "explode",
        [[101, 769, 128_105, 8205, 128_187, 127_468, 127_463]],
        inputs: ["e\u0301👩‍💻🇬🇧"]
      ),
      test(
        "explode preserves null bytes and other control codepoints",
        "explode",
        [[97, 0, 98, 9, 10, 13, 127]],
        inputs: ["a\0b\t\n\r\u007F"]
      ),
      test(
        "explode emits jq numbers rather than exact decimal literals",
        ~S'["A" | explode | (.[0] == 65.000000000000001), (.[0] == 65.01)]',
        [[true, false]]
      ),
      test(
        "implode combines valid codepoints from arrays and emits an empty string for an empty array",
        "implode",
        ["foobar", "é💡", "a\0b\n", ""],
        inputs: [[102, 111, 111, 98, 97, 114], [233, 128_161], [97, 0, 98, 10], []]
      ),
      test(
        "implode accepts codepoints at UTF-8 width boundaries and Unicode noncharacters",
        "implode | explode",
        [valid_boundaries],
        inputs: [valid_boundaries]
      ),
      test(
        "implode preserves chunk order and reports the first invalid codepoint",
        ~S'[([65,233.9,55296,infinite,-0.5,128512] | implode), (try ([65,nan,"later"] | implode) catch .), ([] | implode)]',
        [
          [
            "Aé��\0😀",
            "number (null) can't be imploded, unicode codepoint needs to be numeric",
            ""
          ]
        ]
      ),
      test(
        "implode truncates toward zero before checking the codepoint range",
        "implode | explode",
        [
          [
            replacement,
            0,
            1,
            1,
            65,
            55_295,
            replacement,
            replacement,
            57_344,
            1_114_111,
            replacement
          ]
        ],
        inputs: [
          [
            -1.1,
            -0.99,
            1.1,
            1.9,
            65.99,
            55_295.9,
            55_296,
            57_343.99,
            57_344,
            1_114_111.99,
            1_114_112
          ]
        ]
      ),
      test(
        "implode replaces negative, surrogate, and oversized codepoints",
        "implode | explode",
        [
          [
            replacement,
            0,
            1,
            2,
            3,
            1_114_111,
            replacement,
            55_295,
            replacement,
            replacement,
            57_344,
            1,
            1
          ]
        ],
        inputs: [[-1, 0, 1, 2, 3, 1_114_111, 1_114_112, 55_295, 55_296, 57_343, 57_344, 1.1, 1.9]]
      ),
      test(
        "implode replaces infinite and very large numeric values",
        "[-1e308*1e308,1e308*1e308,1e300,4294967296,-2147483649] | implode | explode",
        [List.duplicate(replacement, 5)]
      ),
      test(
        "explode and implode round-trip valid strings without changing their Unicode sequence",
        "explode | implode",
        ["", "abc", "e\u0301é", "👩‍💻🇬🇧", "\0a\n\0"],
        inputs: ["", "abc", "e\u0301é", "👩‍💻🇬🇧", "\0a\n\0"]
      ),
      test(
        "implode joins numbers at each UTF-8 width boundary into a single binary",
        "implode",
        [
          <<0, 0x7F, 0x80::utf8, 0x7FF::utf8, 0x800::utf8, 0xFFFF::utf8, 0x10000::utf8,
            0x10FFFF::utf8>>
        ],
        inputs: [[0, 0x7F, 0x80, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF]]
      ),
      test(
        "explode followed by implode preserves scalar boundaries and repeated bytes",
        "explode | implode",
        ["\0éé\uD7FF\uE000𐀀\0", "\u200B𐀀\u200B"],
        inputs: ["\0éé\uD7FF\uE000𐀀\0", "\u200B𐀀\u200B"]
      ),
      test(
        "nonstring explode and nonarray implode inputs raise the pinned errors",
        "[try explode catch ., try implode catch .]",
        [
          ["explode input must be a string", "implode input must be an array"],
          ["explode input must be a string", "implode input must be an array"],
          ["explode input must be a string", "implode input must be an array"],
          ["explode input must be a string", "implode input must be an array"],
          ["explode input must be a string", ""],
          [[97], "implode input must be an array"]
        ],
        inputs: [nil, false, 1, %{}, [], "a"]
      ),
      test(
        "implode reports the first nonnumeric element with its type and value",
        "try implode catch .",
        [
          ~S|string ("bad") can't be imploded, unicode codepoint needs to be numeric|,
          "null (null) can't be imploded, unicode codepoint needs to be numeric",
          "boolean (true) can't be imploded, unicode codepoint needs to be numeric",
          "array ([]) can't be imploded, unicode codepoint needs to be numeric",
          "object ({}) can't be imploded, unicode codepoint needs to be numeric"
        ],
        inputs: [[65, "bad", false], [nil], [true], [[]], [%{}]]
      ),
      test(
        "implode rejects NaN instead of treating it as an out-of-range number",
        "try ([65,0*(1e308*1e308),66] | implode) catch .",
        ["number (null) can't be imploded, unicode codepoint needs to be numeric"]
      ),
      test(
        "constructed arrays and arithmetic results can be imploded",
        ~S'[("abz" | explode | map(. - 32) | implode), ([range(65;68)] | implode)]',
        [["ABZ", "ABC"]]
      ),
      test(
        "both conversions can be used with the shared input cursor",
        "(first(inputs) | explode), (first(inputs) | implode), .",
        [[233], "A💡", 0],
        inputs: [0, "é", [65, 128_161]]
      ),
      test(
        "caller definitions shadow only the matching codepoint filter",
        ~S'def explode: "local"; [explode, ([65] | implode)]',
        [["local", "A"]]
      ),
      test(
        "round trips create a new value in path expressions even when it compares equal",
        ~S'[try path(.a | explode | implode) catch ., try path(.b | implode | explode) catch .]',
        [
          [
            ~S'Invalid path expression with result "é"',
            "Invalid path expression with result [233]"
          ]
        ],
        inputs: [%{"a" => "é", "b" => [233]}]
      ),
      test(
        "path navigation through conversion results reports the generated value",
        "[try path(.text | explode | .[0]) catch ., try path(.codepoints | implode | .[0:1]) catch .]",
        [
          [
            "Invalid path expression near attempt to access element 0 of [65]",
            ~S'Invalid path expression near attempt to access element {"start":0,"end":1} of "A"'
          ]
        ],
        inputs: [%{"text" => "A", "codepoints" => [65]}]
      ),
      test(
        "array construction checks paths while collecting codepoints",
        "try path(explode | [.[]] | implode) catch .",
        [
          "Invalid path expression near attempt to iterate through [97,98,99]",
          "Invalid path expression near attempt to iterate through []"
        ],
        inputs: ["abc", ""]
      )
    ]
  end

  defp trim_cases do
    whitespace =
      Enum.to_list(0x09..0x0D) ++
        [0x20, 0x85, 0xA0, 0x1680] ++
        Enum.to_list(0x2000..0x200A) ++ [0x2028, 0x2029, 0x202F, 0x205F, 0x3000]

    whitespace = List.to_string(whitespace)
    retained = "\u0000\u001C\u001D\u001E\u001F\u180E\u200B\uFEFF"

    [
      test(
        "trimstr removes a matching prefix and suffix independently",
        ~S'[.[] | trimstr("foo")]',
        [["fo", "", "bar", "bar", "bar", "bar", ""]],
        inputs: [["fo", "foo", "barfoo", "foobar", "foobarfoo", "bar", ""]]
      ),
      test(
        "trimstr removes the prefix first and at most one copy from each end",
        ~S'[trimstr("aa"), trimstr("a"), trimstr("")]',
        [
          ["a", "a", "aaa"],
          ["a", "", "a"],
          ["aa", "aaaa", "aaaaaa"],
          ["aza", "z", "aza"],
          ["", "", ""]
        ],
        inputs: ["aaa", "a", "aaaaaa", "aza", ""]
      ),
      test(
        "trimstr matches exact Unicode strings and embedded nulls",
        ~S'[trimstr("é"), trimstr("\u0000"), trimstr("👩‍💻")]',
        [[" / ", "é / é", "é / é"], ["\0a\0", "a", "\0a\0"], ["👩‍💻", "👩‍💻", ""]],
        inputs: ["é / é", "\0a\0", "👩‍💻"]
      ),
      test(
        "trimstr binds each generated pattern once and reuses it on both sides",
        "trimstr(first(inputs)), trimstr(first(inputs)), [inputs]",
        ["bc", "ca", ["rest"]],
        inputs: ["abca", "a", "ab", "rest"]
      ),
      test(
        "each trimstr pattern result starts from the original input",
        ~S'[trimstr((.[0:1], "no match", "")), trimstr(empty)]',
        [["bc", "abca", "abca"]],
        inputs: ["abca"]
      ),
      test(
        "trimstr keeps the built-in trimmers when callers redefine them",
        ~S'def ltrimstr(x): "left"; def rtrimstr(x): "right"; [trimstr("a"),ltrimstr("a"),rtrimstr("a")]',
        [["b", "left", "right"]],
        inputs: ["aba"]
      ),
      test(
        "trimstr propagates argument errors and checks string types with startswith",
        ~S'[try trimstr(1) catch ., try trimstr(error("pattern")) catch ., trimstr(empty)]',
        List.duplicate(["startswith() requires string inputs", "pattern"], 2),
        inputs: ["abc", 1]
      ),
      test(
        "trimstr records each matching slice using its current string",
        ~S'[path(trimstr("a")), path(trimstr(""))]',
        [
          [
            [%{"start" => 1, "end" => nil}, %{"start" => nil, "end" => 1}],
            [%{"start" => 0, "end" => nil}, %{"start" => nil, "end" => 3}]
          ],
          [
            [%{"start" => 1, "end" => nil}],
            [%{"start" => 0, "end" => nil}, %{"start" => nil, "end" => 1}]
          ],
          [[], [%{"start" => 0, "end" => nil}, %{"start" => nil, "end" => 0}]]
        ],
        inputs: ["aba", "a", ""]
      ),
      test(
        "trim, ltrim, and rtrim remove whitespace on their respective sides",
        "[trim, ltrim, rtrim]",
        [["a  b", "a  b \r\n", "\t a  b"], ["abc", "abc", "abc"], ["", "", ""], ["", "", ""]],
        inputs: ["\t a  b \r\n", "abc", " \v\f", ""]
      ),
      test(
        "whitespace trimmers cover jq's full Unicode White_Space set",
        "[trim, ltrim, rtrim]",
        [["abc", "abc" <> whitespace, whitespace <> "abc"], ["", "", ""]],
        inputs: [whitespace <> "abc" <> whitespace, whitespace]
      ),
      test(
        "whitespace trimmers preserve non-whitespace controls and zero-width characters",
        "[trim, ltrim, rtrim]",
        [[retained, retained <> " ", " " <> retained], [retained, retained, retained]],
        inputs: [" " <> retained <> " ", retained]
      ),
      test(
        "internal whitespace and non-ASCII text are preserved",
        "[trim, ltrim, rtrim]",
        [["👩‍💻\u00A0\t café", "👩‍💻\u00A0\t café\u2029", "\u2028👩‍💻\u00A0\t café"]],
        inputs: ["\u2028👩‍💻\u00A0\t café\u2029"]
      ),
      test(
        "ltrim stops at the first non-whitespace scalar",
        "ltrim",
        ["é\u3000", "\u200B ", ""],
        inputs: ["\u0085\u2009é\u3000", "\u200B ", "\u00A0\t"]
      ),
      test(
        "rtrim and trim preserve every scalar before the final whitespace run",
        "[rtrim, trim]",
        [["\u0085é \u200B", "é \u200B"], ["\u3000a\u2009\u0301", "a\u2009\u0301"], ["", ""]],
        inputs: ["\u0085é \u200B\u2009\r", "\u3000a\u2009\u0301\u2029", "\u1680\u200A"]
      ),
      test(
        "all whitespace trimmers reject nonstring inputs with the same error",
        "[try trim catch ., try ltrim catch ., try rtrim catch .]",
        List.duplicate(List.duplicate("trim input must be a string", 3), 5),
        inputs: [nil, false, 1, [], %{}]
      ),
      test(
        "whitespace trim paths are valid when the input needs no change",
        "[try path(.a | trim) catch ., try path(.a | ltrim) catch ., try path(.a | rtrim) catch .]",
        [
          [["a"], ["a"], ["a"]],
          [
            ~S'Invalid path expression with result "a"',
            ~S'Invalid path expression with result "a"',
            ["a"]
          ],
          [
            ~S'Invalid path expression with result "a"',
            ["a"],
            ~S'Invalid path expression with result "a"'
          ]
        ],
        inputs: [%{"a" => "abc"}, %{"a" => " a"}, %{"a" => "a "}]
      ),
      test(
        "trimming a different value to the original text does not restore its path",
        ~S'[try path(" abc" | trim) catch ., try path("abc " | rtrim) catch ., try path(" abc" | ltrim) catch .]',
        [List.duplicate(~S'Invalid path expression with result "abc"', 3)],
        inputs: ["abc"]
      ),
      test(
        "caller definitions shadow only the matching whitespace filter",
        ~S'def trim: "local"; [trim, ltrim, rtrim]',
        [["local", "text ", " text"]],
        inputs: [" text "]
      )
    ]
  end

  defp string_trim_cases do
    [
      test(
        "two-sided trim and ASCII casing preserve their distinct Unicode behavior",
        ~S'[trimstr("É"), ascii_upcase, try trimstr(0) catch .]',
        [
          ["aba", "ÉABAÉ", "startswith() requires string inputs"],
          ["", "ÉÉ", "startswith() requires string inputs"],
          ["", "", "startswith() requires string inputs"]
        ],
        inputs: ["ÉabaÉ", "ÉÉ", ""]
      ),
      test(
        "formatted interpolation preserves text order while consuming its inputs right first",
        ~S'[(@json "x=\(input); y=\(input)"), input]',
        [["x=2; y=1", 3]],
        null_input: true,
        inputs: [1, 2, 3]
      ),
      test(
        "ltrimstr and rtrimstr remove a match only at the requested end",
        ~S'[.[] | ltrimstr("foo")], [.[] | rtrimstr("foo")]',
        [["fo", "", "barfoo", "bar", "afoo"], ["fo", "", "bar", "foobar", "a"]],
        inputs: [["fo", "foo", "barfoo", "foobar", "afoo"]]
      ),
      test(
        "both trimmers remove just one copy of a repeated match",
        ~S'[ltrimstr("foo"), rtrimstr("foo"), (ltrimstr("foo") | rtrimstr("foo"))]',
        [["foofoo", "foofoo", "foo"], ["foo", "foo", ""]],
        inputs: ["foofoofoo", "foofoo"]
      ),
      test(
        "empty or longer affixes preserve the input",
        ~S'[ltrimstr(""), rtrimstr(""), ltrimstr("abc"), rtrimstr("abc")]',
        [["a", "a", "a", "a"], ["", "", "", ""], ["abc", "abc", "", ""]],
        inputs: ["a", "", "abc"]
      ),
      test(
        "string trimming compares exact case and Unicode sequences",
        ~S'[ltrimstr("é"), rtrimstr("💻"), ltrimstr("é"), rtrimstr("👩‍💻"), ltrimstr("É")]',
        [
          ["/👩‍💻", "é/👩‍", "é/👩‍💻", "é/", "é/👩‍💻"],
          ["e\u0301/é", "e\u0301/é", "/é", "e\u0301/é", "e\u0301/é"],
          ["👩‍💻", "👩‍", "👩‍💻", "", "👩‍💻"]
        ],
        inputs: ["é/👩‍💻", "e\u0301/é", "👩‍💻"]
      ),
      test(
        "trimmers match and preserve embedded null bytes",
        ~S'[ltrimstr("a\u0000"), rtrimstr("\u0000a"), ltrimstr("a\u0000b"), rtrimstr("a\u0000b")]',
        [
          ["ba\0a", "a\0ba", "a\0a", "a\0ba\0a"],
          ["b", "a\0b", "", ""],
          ["ab\0", "ab\0", "ab\0", "ab\0"]
        ],
        inputs: ["a\0ba\0a", "a\0b", "ab\0"]
      ),
      test(
        "each trimming argument result receives the original string",
        ~S'[ltrimstr((.[0:1], "z", "")), rtrimstr((.[-1:], "z", ""))]',
        [["bc", "abc", "abc", "ab", "abc", "abc"]],
        inputs: ["abc"]
      ),
      test(
        "trimming arguments are evaluated once and share the input cursor",
        "ltrimstr(first(inputs)), rtrimstr(first(inputs)), [inputs]",
        ["bc", "ab", ["rest"]],
        inputs: ["abc", "a", "c", "rest"]
      ),
      test(
        "trimmers work with caller variables and filter arguments",
        "def name(p; s): ltrimstr(p) | rtrimstr(s); .prefix as $p | .suffix as $s | .file | name($p; $s)",
        ["weekly"],
        inputs: [%{"prefix" => "report-", "suffix" => ".json", "file" => "report-weekly.json"}]
      ),
      test(
        "user-defined predicates and length leave the built-in trimmers intact",
        ~S'def startswith(p): false; def endswith(s): false; def length: 99; [ltrimstr("a"), rtrimstr("c")]',
        [["bc", "ab"]],
        inputs: ["abc"]
      ),
      test(
        "top-level trimming rejects nonstring inputs even for an empty affix",
        ~S'[try ltrimstr("") catch ., try rtrimstr("") catch .]',
        List.duplicate(
          ["startswith() requires string inputs", "endswith() requires string inputs"],
          5
        ),
        inputs: [nil, false, 2, [], %{}]
      ),
      test(
        "invalid affix values preserve preceding results and use jq's predicate errors",
        ~S'[try ltrimstr(("a",1,"b")) catch ., try rtrimstr(("c",null,"b")) catch .]',
        [
          ["bc", "startswith() requires string inputs", "ab", "endswith() requires string inputs"]
        ],
        inputs: ["abc"]
      ),
      test(
        "an empty trimming argument skips validation and errors from argument filters propagate",
        ~S'[ltrimstr(empty), rtrimstr(empty), try ltrimstr(error("prefix")) catch ., try rtrimstr(error("suffix")) catch .]',
        [["prefix", "suffix"]],
        inputs: [nil]
      ),
      test(
        "matching trimmers record codepoint slice bounds in path expressions",
        ~S'[path(.a | ltrimstr(.[0:1])), path(.a | rtrimstr(.[-1:]))]',
        [[["a", %{"start" => 1, "end" => nil}], ["a", %{"start" => nil, "end" => 2}]]],
        inputs: [%{"a" => "é💡é"}]
      ),
      test(
        "unmatched trimmers preserve the path and empty matches still record a slice",
        ~S'[path(ltrimstr("z")), path(rtrimstr("z")), path(ltrimstr("")), path(rtrimstr(""))]',
        [
          [[], [], [%{"start" => 0, "end" => nil}], [%{"start" => nil, "end" => 2}]],
          [[], [], [%{"start" => 0, "end" => nil}], [%{"start" => nil, "end" => 0}]]
        ],
        inputs: ["é💡", ""]
      ),
      test(
        "trim paths have the same assignment behavior as their slices",
        ~S'[try (ltrimstr("a") = "z") catch ., try (rtrimstr("c") = "z") catch ., (ltrimstr("z") = "new")]',
        [["Cannot update string slices", "Cannot update string slices", "new"]],
        inputs: ["abc"]
      )
    ]
  end

  defp string_predicate_cases do
    [
      test(
        "startswith and endswith only match at the requested end",
        ~S'[.[] | startswith("foo")], [.[] | endswith("foo")]',
        [[false, true, false, true, false], [false, true, true, false, false]],
        inputs: [["fo", "foo", "barfoo", "foobar", "barfoob"]]
      ),
      test(
        "empty prefixes and suffixes match every string including the empty string",
        ~S'[startswith(""), endswith(""), startswith("aba"), endswith("aba")]',
        [
          [true, true, false, false],
          [true, true, true, true],
          [true, true, false, false],
          [true, true, true, true],
          [true, true, true, false],
          [true, true, false, true]
        ],
        inputs: ["", "aba", "ab", "ababa", "ababc", "caba"]
      ),
      test(
        "prefix and suffix matching is case-sensitive",
        ~S'[startswith("FOO"), startswith("foo"), endswith("bar"), endswith("BAR")]',
        [[true, false, false, true], [false, true, true, false]],
        inputs: ["FOOBAR", "foobar"]
      ),
      test(
        "multibyte patterns must fit at the requested edge",
        ~S'[startswith("é"), endswith("λ"), startswith("λ"), endswith("éλx"), startswith("éλ"), endswith("éλ")]',
        [[true, true, false, false, true, true]],
        inputs: ["éλ"]
      ),
      test(
        "string end checks match exact Unicode sequences including parts of a grapheme",
        ~S'[startswith("é"), endswith("é"), startswith("é"), endswith("é"), startswith("👩"), endswith("💻")]',
        [
          [true, false, false, true, false, false],
          [false, true, true, false, false, false],
          [false, false, false, false, true, true]
        ],
        inputs: ["é/e\u0301", "e\u0301/é", "👩‍💻"]
      ),
      test(
        "string end checks compare bytes past embedded null characters",
        ~S'[startswith("a\u0000b"), endswith("a\u0000b"), startswith("a\u0000x"), endswith("x\u0000b"), endswith("\u0000b")]',
        [[true, true, false, false, true], [true, false, false, false, true]],
        inputs: ["a\0ba\0b", "a\0b\0b"]
      ),
      test(
        "each emitted pattern is compared with the original string",
        ~S'[startswith((.[0:1],"y")), endswith((.[-1:],"y"))]',
        [[true, false, true, false]],
        inputs: ["abc"]
      ),
      test(
        "string end checks consume argument inputs and leave later values available",
        "startswith(first(inputs)), endswith(first(inputs)), [inputs]",
        [true, true, ["rest"]],
        inputs: ["abc", "ab", "bc", "rest"]
      ),
      test(
        "an empty argument filter skips string validation and argument errors propagate",
        ~S'[startswith(empty), endswith(empty), try startswith(error("prefix")) catch ., try endswith(error("suffix")) catch .]',
        [["prefix", "suffix"]],
        inputs: [nil]
      ),
      test(
        "both string end checks reject nonstring inputs even with empty patterns",
        ~S'[try startswith("") catch ., try endswith("") catch .]',
        List.duplicate(
          ["startswith() requires string inputs", "endswith() requires string inputs"],
          5
        ),
        inputs: [nil, false, 2, [], %{}]
      ),
      test(
        "both string end checks reject every nonstring pattern kind",
        ~S'[(null,false,2,[],{}) as $p | (try startswith($p) catch .), (try endswith($p) catch .)]',
        [
          List.duplicate(
            ["startswith() requires string inputs", "endswith() requires string inputs"],
            5
          )
          |> List.flatten()
        ],
        inputs: ["abc"]
      ),
      test(
        "a later invalid pattern preserves earlier boolean results",
        ~S'[try startswith(("a",1,"b")) catch ., try endswith(("x",null,"c")) catch .]',
        [
          [
            true,
            "startswith() requires string inputs",
            false,
            "endswith() requires string inputs"
          ]
        ],
        inputs: ["abc"]
      ),
      test(
        "string end checks compose with select and caller-defined filters",
        ~S'.prefix as $prefix | def matches(s): startswith($prefix) and endswith(s); [.names[] | select(matches(".json"))]',
        [["report-weekly.json"]],
        inputs: [
          %{
            "prefix" => "report-",
            "names" => ["report-weekly.json", "notes.json", "report-monthly.csv"]
          }
        ]
      ),
      test(
        "a caller definition shadows the matching string predicate",
        ~S'def startswith(p): p; [startswith("user"), endswith("c")]',
        [["user", true]],
        inputs: ["abc"]
      ),
      test(
        "computed booleans from string end checks are invalid path results",
        "[try path(.a | startswith(.[0:1])) catch ., try path(.a | endswith(.[-1:])) catch .]",
        [List.duplicate("Invalid path expression with result true", 2)],
        inputs: [%{"a" => "a"}]
      )
    ]
  end

  defp containment_cases do
    [
      test(
        "overlapping search windows and nested containment agree on repeated elements",
        "[([1,1,1] | [indices([1,1]), index([1,1]), rindex([1,1]), contains([1,1,1,1])]), ({a:{b:[1]}} | inside({a:{b:[2,1]},x:true}))]",
        [[[[0, 1], 0, 1, true], true]]
      ),
      test(
        "contains and inside check substrings in opposite directions",
        ~S'[contains("bar"), inside("bar"), contains(""), inside("")]',
        [[true, false, true, false], [false, true, true, true], [true, true, true, false]],
        inputs: ["foobar", "", "bar"]
      ),
      test(
        "literal containment requires contiguous bytes across multibyte characters",
        ~S'[contains("aé"), contains("éé"), contains(""), inside("λéaéλ"), inside("éa")]',
        [[true, false, true, true, false]],
        inputs: ["éaé"]
      ),
      test(
        "string containment uses exact UTF-8 matches and supports embedded null characters",
        ~S'[contains("é"), contains("é"), contains("💡"), contains("\u0000💡"), contains("É")]',
        [[true, true, true, true, false], [false, true, false, false, false]],
        inputs: ["e\u0301é\0💡", "e\u0301"]
      ),
      test(
        "inside matches a substring after an embedded null",
        ~S'inside("ab\u0000cd")',
        [true, true, true, false],
        inputs: ["cd", "b\0c", "", "\0x"]
      ),
      test(
        "array containment ignores order and can reuse one element for several matches",
        "[contains([2,1]), contains([1,1,1]), contains([3]), contains([])]",
        [[true, true, false, true], [false, true, false, true], [false, false, false, true]],
        inputs: [[1, 2], [1], []]
      ),
      test(
        "array containment matches recursively, including substrings inside array elements",
        ~S'[contains(["foo","bar"]), contains([["bar"]]), contains(["FOO"])]',
        [[true, false, false], [false, true, false]],
        inputs: [["foobar"], [["foobar"]]]
      ),
      test(
        "inside checks array elements against each containing array",
        ~S'[inside(["foobar"]), inside(["foobaz","barn"]), inside(["baz"]), inside([])]',
        [[true, true, false, false], [true, true, true, true]],
        inputs: [["foo", "bar"], []]
      ),
      test(
        "object containment checks the requested fields recursively",
        ~S'[contains({foo:12,bar:[{tag:"blue"}]}), contains({foo:12,bar:[{tag:"red"}]}), contains({bar:[]}), contains({})]',
        [[true, false, true, true], [false, false, true, true]],
        inputs: [
          %{"foo" => 12, "bar" => [%{"tag" => "dark blue", "active" => true}], "other" => false},
          %{"foo" => "12", "bar" => []}
        ]
      ),
      test(
        "object containment distinguishes an absent field from a null value",
        "[contains({x:null}), contains({x:false}), contains({x:[]}), contains({x:{}})]",
        [[false, false, false, false], [true, false, false, false], [false, true, false, false]],
        inputs: [%{}, %{"x" => nil}, %{"x" => false}]
      ),
      test(
        "inside accepts nested objects with additional keys in the container",
        ~S'[inside({x:{name:"long name",extra:false},added:true}), inside({x:{name:7}}), inside({})]',
        [[true, false, false], [true, true, true]],
        inputs: [%{"x" => %{"name" => "name"}}, %{}]
      ),
      test(
        "nested type mismatches return false and allow other candidates",
        ~S'[contains([1]), contains(["1"]), contains([true]), contains([false]), contains([null])]',
        [[true, true, true, true, true], [false, true, false, true, false]],
        inputs: [[%{}, "1", false, nil, true, 1], ["1", false]]
      ),
      test(
        "top-level type errors identify the operands in containment order",
        ~S'[try contains(1) catch ., try inside(1) catch ., try contains([]) catch ., try inside([]) catch .]',
        [
          [
            ~S'string ("str") and number (1) cannot have their containment checked',
            ~S'number (1) and string ("str") cannot have their containment checked',
            ~S'string ("str") and array ([]) cannot have their containment checked',
            ~S'array ([]) and string ("str") cannot have their containment checked'
          ]
        ],
        inputs: ["str"]
      ),
      test(
        "equal booleans and null contain themselves and unequal boolean kinds raise",
        "[(true | contains(true)), (false | inside(false)), (null | contains(null)), try (false | contains(true)) catch ., try (true | inside(false)) catch .]",
        [
          [
            true,
            true,
            true,
            "boolean (false) and boolean (true) cannot have their containment checked",
            "boolean (false) and boolean (true) cannot have their containment checked"
          ]
        ]
      ),
      test(
        "numeric containment uses jq equality for literals, computed doubles, and NaN",
        "(0*(1e308*1e308)) as $nan | [(9007199254740993 | contains(9007199254740992)), (9007199254740993 | inside(9007199254740992+0)), ($nan | contains($nan)), (1 | inside(1.0))]",
        [[false, true, false, true]]
      ),
      test(
        "each containment argument result compares with the same original input",
        "[contains((. - 1, ., empty)), inside((., . + 1, . - 1))]",
        [[false, true, true, false, false]],
        inputs: [5]
      ),
      test(
        "empty arguments emit no output and argument errors propagate",
        ~S'[contains(empty), inside(empty), try contains(error("pattern")) catch ., try inside(error("container")) catch .]',
        [["pattern", "container"]]
      ),
      test(
        "containment uses caller variables and filter parameters",
        ~S'.needle as $needle | def test(f): contains(f); [(.text | test($needle)), ($needle | inside("dark blue"))]',
        [[true, true]],
        inputs: [%{"text" => "light blue", "needle" => "blue"}]
      ),
      test(
        "both forms share the input cursor with later filters",
        "contains(first(inputs)), inside(first(inputs)), [inputs]",
        [true, false, ["rest"]],
        inputs: ["foobar", "bar", "foo", "rest"]
      ),
      test(
        "inside keeps using the original input as each new container is generated",
        "inside(inputs), .",
        [false, true, true, "foo"],
        inputs: ["foo", "bar", "foobar", "foods"]
      ),
      test(
        "user definitions can shadow contains without changing the built-in inside",
        "def contains(f): false; [contains(.), inside(.)]",
        [[false, true]],
        inputs: [%{"x" => [1, 2]}]
      ),
      test(
        "containment keeps jq path context for identity booleans and computed results",
        "[path(.flag | contains(.)), path(.flag | inside(.)), try path(contains({})) catch ., try path(inside(.)) catch .]",
        [
          [
            ["flag"],
            ["flag"],
            "Invalid path expression with result true",
            "Invalid path expression with result true"
          ]
        ],
        inputs: [%{"flag" => true}]
      ),
      test(
        "inside evaluates its argument along the enclosing path",
        "[try path(inside([.] | .[0])) catch ., try path(contains([.] | .[0])) catch .]",
        [["Invalid path expression near attempt to access element 0 of [true]", []]],
        inputs: [true]
      ),
      test(
        "containment stops at an unmatched element or field without traversing a deeper branch",
        "reduce range(10001) as $i ([]; [.]) as $deep | [([0,$deep] | contains([1,$deep])), ({a:0,z:$deep} | contains({a:1,z:$deep}))]",
        [[false, false]]
      ),
      test(
        "containment enforces the reference depth limit for arrays",
        "(reduce range(10000) as $i ([]; [.])) as $at_limit | ($at_limit | contains($at_limit)), ([$at_limit] as $deep | $deep | [try contains($deep) catch ., try inside($deep) catch .])",
        [true, List.duplicate("Containment check too deep", 2)]
      ),
      test(
        "containment enforces the reference depth limit for missing object fields",
        "reduce range(10000) as $i ([{}, {missing:1}]; [{a:.[0]}, {a:.[1]}]) | .[1] as $pattern | .[0] | try contains($pattern) catch .",
        ["Containment check too deep"]
      )
    ]
  end

  defp search_cases do
    [
      test(
        "index, rindex, and indices report the first, last, and all string matches",
        ~S'[index(","), rindex(","), indices(",")]',
        [[1, 13, [1, 4, 8, 13]], [nil, nil, []]],
        inputs: ["a,bc,def,ghij,klmno", "none"]
      ),
      test(
        "string search includes overlapping substrings",
        ~S'[index("aba"), rindex("aba"), indices("aba")]',
        [[1, 7, [1, 3, 5, 7]], [0, 0, [0]], [nil, nil, []]],
        inputs: ["xababababax", "aba", "ab"]
      ),
      test(
        "string search counts codepoints including flag characters and combining marks",
        ~S'[index("é"), rindex("é"), indices("é"), indices("💡"), indices("o")]',
        [[3, 5, [3, 5], [2, 4], [6, 7]], [2, 2, [2], [], []]],
        inputs: ["🇬🇧💡é💡éoo", "e\u0301é"]
      ),
      test(
        "string search supports embedded null characters",
        ~S'[index("\u0000"), rindex("\u0000"), indices("\u0000"), indices("b")]',
        [[1, 3, [1, 3], [2, 4, 5]], [0, 0, [0], [1]]],
        inputs: ["a\0b\0bb", "\0b"]
      ),
      test(
        "an empty string pattern has no matches even in an empty input",
        ~S'[index(""), rindex(""), indices("")]',
        List.duplicate([nil, nil, []], 3),
        inputs: ["", "a", "é"]
      ),
      test(
        "array search can match a single array element by jq equality",
        "[index(1), rindex(1), indices(1), indices(null), indices({b:2,a:1})]",
        [[1, 3, [1, 3], [2], [4]]],
        inputs: [[0, 1, nil, 1, %{"a" => 1, "b" => 2}]]
      ),
      test(
        "array search matches overlapping contiguous patterns and agrees with bracket indexing",
        "[index([1,1]), rindex([1,1]), indices([1,1]), .[[1,1]]]",
        [[0, 3, [0, 1, 2, 3], [0, 1, 2, 3]], [nil, nil, [], []]],
        inputs: [[1, 1, 1, 1, 1], [1]]
      ),
      test(
        "nested arrays can be searched as elements and empty array patterns never match",
        "[index([[1]]), rindex([[1]]), indices([[1]]), index([]), rindex([]), indices([])]",
        [[1, 3, [1, 3], nil, nil, []], [nil, nil, [], nil, nil, []]],
        inputs: [[[2], [1], 1, [1], []], []]
      ),
      test(
        "a null pattern element only matches an existing array element",
        "[indices([2,null]), indices(null), indices([null,null]), indices([2,null,null,null])]",
        [[[0], [1, 2], [1], []]],
        inputs: [[2, nil, nil, 2]]
      ),
      test(
        "array search distinguishes exact decimals and compares computed doubles",
        "[indices([9007199254740993]), indices([9007199254740992]), indices([9007199254740992+0])]",
        [[[0], [1], [0, 1]]],
        inputs: [[9_007_199_254_740_993, 9_007_199_254_740_992]]
      ),
      test(
        "array search keeps numeric overlaps across representations and skips NaN",
        "[1,1,(0.5+0.5),nan] | [indices([(0.5+0.5),1]), indices([nan]), index([(0.5+0.5),1]), rindex([(0.5+0.5),1])]",
        [[[0, 1], [], 0, 1]]
      ),
      test(
        "array search recognizes a shared array containing NaN",
        "(0*(1e308*1e308)) as $nan | [$nan, [$nan], [$nan]] as $v | [$v | indices($nan), indices([[$nan]]), indices([$v[1]])]",
        [[[], [], [1]]]
      ),
      test(
        "array search can encounter an equality depth error after a mismatch",
        "reduce range(10001) as $i ([0,0]; [[.[0]], [.[1]]]) | . as $pair | try ([1,$pair[0]] | indices([2,$pair[1]])) catch .",
        ["Equality check too deep"]
      ),
      test(
        "each pattern filter result searches the original input independently",
        "[indices((1,2,empty)), index((2,1)), rindex((2,1))]",
        [[[0, 2], [1], 1, 0, 1, 2]],
        inputs: [[1, 2, 1]]
      ),
      test(
        "search patterns can use the original input, variables, and filter parameters",
        ~S'def locate(p): indices(p); . + "!" as $s | [$s | locate(.[0:1])]',
        [[[0, 2]]],
        inputs: ["aba"]
      ),
      test(
        "search builtins share the input cursor with their arguments and siblings",
        "indices(first(inputs)), index(first(inputs)), rindex(first(inputs)), [inputs]",
        [[0, 2], 1, 2, ["z"]],
        inputs: [["x", "y", "x", "y"], "x", "y", "x", "z"]
      ),
      test(
        "an empty pattern filter emits no results while an error propagates",
        ~S'[indices(empty), index(empty), rindex(empty), try indices(error("pattern")) catch .]',
        [["pattern"]],
        inputs: ["x"]
      ),
      test(
        "a user-defined indices leaves the built-in index and rindex definitions intact",
        "def indices(x): 99; [indices(1), index(1), rindex(1)]",
        [[99, 0, 2]],
        inputs: [[1, 0, 1]]
      ),
      test(
        "search falls back to regular indexing for objects and null",
        ~S'[indices("k"), index("k"), rindex("k"), indices("missing")]',
        [[[5, 6, 7], 5, 7, nil], [nil, nil, nil, nil]],
        inputs: [%{"k" => [5, 6, 7]}, nil]
      ),
      test(
        "search falls back to regular indexing for a non-string pattern on a string",
        "[indices({start:0,end:1}), try index(1) catch ., try rindex([]) catch .]",
        [["a", "Cannot index string with number (1)", "Cannot index string with array ([])"]],
        inputs: ["abc"]
      ),
      test(
        "search reports regular indexing errors for unsupported input and key pairs",
        "[try indices(1) catch ., try index(1) catch ., try rindex(1) catch .]",
        [
          List.duplicate("Cannot index object with number (1)", 3),
          List.duplicate("Cannot index boolean with number (1)", 3),
          List.duplicate("Cannot index number with number (1)", 3)
        ],
        inputs: [%{}, false, 2]
      ),
      test(
        "array search records the matched pattern and the selector in path expressions",
        "[path(indices(1)), path(index(1)), path(rindex([1]))]",
        [[[[1]], [[1], 0], [[1], %{"start" => -1, "end" => nil}, 0]]],
        inputs: [[1, 2, 1]]
      ),
      test(
        "string searches inside a path report which expression lost the input path",
        ~S'[try path(indices("a")) catch ., try path(index("a")) catch ., try path(rindex("a")) catch .]',
        [
          [
            "Invalid path expression with result [0,2]",
            "Invalid path expression near attempt to access element 0 of [0,2]",
            ~S'Invalid path expression near attempt to access element {"start":-1,"end":null} of [0,2]'
          ]
        ],
        inputs: ["aba"]
      )
    ]
  end

  defp position_cases do
    [
      test(
        "first, last, and nth use array indexing for their array forms",
        "[first, last, nth(-2), nth(4), nth(1.8), nth(-1.8)]",
        [[7, 9, 8, nil, 8, 9], List.duplicate(nil, 6), List.duplicate(nil, 6)],
        inputs: [[7, 8, 9], [], nil]
      ),
      test(
        "array nth can produce multiple index results or none",
        "[nth((0, -1, 9)), nth(empty)]",
        [[7, 9, nil]],
        inputs: [[7, 8, 9]]
      ),
      test(
        "array nth shares dynamic indexing with other key types",
        ~S'[nth("present"),nth("missing")]',
        [[7, nil]],
        inputs: [%{"present" => 7}]
      ),
      test(
        "first and last report indexing errors for a scalar",
        "[try first catch ., try last catch .]",
        [["Cannot index number with number (0)", "Cannot index number with number (-1)"]],
        inputs: [3]
      ),
      test(
        "first, last, and nth select generator results",
        "[first(range(.)), last(range(.)), nth(5; range(.))]",
        [[0, 9, 5], []],
        inputs: [10, 0]
      ),
      test(
        "all generator selectors distinguish no output from false and null",
        "[first(empty), last(empty), nth(2; empty), first((null,false)), last((null,false)), nth(1; (false,null))]",
        [[nil, false, nil]]
      ),
      test(
        "first and nth stop before another generator result or error",
        ~S'[first((1,error("late"))), nth(1; (0,1,error("late")))]',
        [[1, 1]]
      ),
      test(
        "first keeps a false result and leaves later inputs unread",
        ~S'first(input, error("skipped")), ., [inputs]',
        [false, "root", [8, 9]],
        inputs: ["root", false, 8, 9]
      ),
      test(
        "first and nth propagate errors encountered before the selected result",
        ~S'[try first((error("early"),1)) catch ., try nth(2; (1,error("early"),3)) catch .]',
        [["early", "early"]]
      ),
      test(
        "last discards earlier results when the generator fails and handles an inner catch",
        ~S'[try last((1,error("late"))) catch ., last(try (1,error("caught")) catch .)]',
        [["late", "caught"]]
      ),
      test(
        "a late last error discards earlier outputs and leaves later inputs unread",
        ~S'(try last(inputs | if . == "stop" then error("stop") else . end) catch .), [inputs]',
        ["stop", [7]],
        inputs: [0, 1, false, "stop", 7]
      ),
      test(
        "each nth index result selects independently and fractional indices round down",
        ~S'[nth((0,0.9,1,1.9,2,10); ("a","b","c","d")), nth(empty; error("unused"))]',
        [["a", "a", "b", "b", "c"]]
      ),
      test(
        "nth stops at the selected result just below an integer boundary",
        ~S'nth(1.9999999999999998; input, input, input, error("skipped")), [inputs]',
        [20, [30, 40]],
        inputs: [0, 10, 20, 30, 40]
      ),
      test(
        "nth uses computed fractional counters without consuming the next result",
        "nth((0.75+0); inputs), nth((1.5+0); inputs), [inputs]",
        [10, 30, [40, 50]],
        null_input: true,
        inputs: [10, 20, 30, 40, 50]
      ),
      test(
        "nth stops at a generator error before reaching its index",
        ~S'(try nth(2; inputs | if . == "stop" then error("stop") else . end) catch .), [inputs]',
        ["stop", [2]],
        inputs: [0, 1, "stop", 2]
      ),
      test(
        "negative generator indices fail before evaluating the generator",
        ~S'[try nth(-1; error("unused")) catch ., try nth(null; error("unused")) catch .]',
        [List.duplicate("nth doesn't support negative indices", 2)]
      ),
      test(
        "nonnumeric positive generator indices fail only when a result requires subtraction",
        ~S'[nth("x"; empty), try nth("x"; 0) catch .]',
        [[~S'string ("x") and number (1) cannot be subtracted']]
      ),
      test(
        "first and nth leave unread inputs available to later filters",
        "first(inputs), nth(1; inputs), [inputs]",
        [1, 3, [4, 5]],
        inputs: [1, 2, 3, 4, 5],
        null_input: true
      ),
      test(
        "nth reads its index from the shared cursor before running the generator",
        "nth(first(inputs); inputs), [inputs]",
        [8, [9]],
        inputs: [1, 7, 8, 9],
        null_input: true
      ),
      test(
        "last exhausts its generator but preserves the surrounding input",
        "last(inputs), ., [inputs]",
        [3, 0, []],
        inputs: [0, 1, 2, 3]
      ),
      test(
        "nested selections support caller variables, filter arguments, and later outputs",
        "2 as $i | def pick(f): nth($i; f); [pick(range(10)), first(last(.[]),9), 12]",
        [[2, 3, 12]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "only a matching signature shadows a selector",
        "def first: 99; def last(f): f | .+10; def nth(i): i+20; [first, first(.[]), last, last(first(.[])), nth(1), nth(1; .[])]",
        [[99, 3, 5, 13, 21, 4]],
        inputs: [[3, 4, 5]]
      ),
      test(
        "array forms keep the original jq index in path results",
        "[path(first), path(last), path(nth(1.9))]",
        List.duplicate([[0], [-1], [1.9]], 2),
        inputs: [[0, 1, 2], []]
      ),
      test(
        "first and nth preserve the selected generator path for assignment",
        "first(.[]) = 7 | nth(1; .[]) |= .+10",
        [[7, 12, 3]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "last restores the surrounding path when the generator finishes",
        "[path(.a | last((.[], .))), try path(last(.a[])) catch .]",
        [[["a"], "Invalid path expression with result 3"]],
        inputs: [%{"a" => [1, 2, 3]}]
      ),
      test(
        "last does not treat a newly created equal value as the original path",
        "try path(last((., 1))) catch .",
        ["Invalid path expression with result 1"],
        inputs: [1]
      ),
      test(
        "first and nth preserve path context without including the index filter's path",
        "[path(first(.a[])), path(nth(.i; .a[]))]",
        [[["a", 0], ["a", 1]]],
        inputs: [%{"a" => [1, 2, 3], "i" => 1}]
      )
    ]
  end

  defp flatten_cases do
    [
      test(
        "flatten collapses arrays through the requested depth and keeps objects intact",
        "[flatten, flatten(0), flatten(1), flatten(2)]",
        [
          [
            [1, 2, 3, %{"x" => [4]}],
            [1, [2, [3]], [], %{"x" => [4]}],
            [1, 2, [3], %{"x" => [4]}],
            [1, 2, 3, %{"x" => [4]}]
          ]
        ],
        inputs: [[1, [2, [3]], [], %{"x" => [4]}]]
      ),
      test(
        "finite flatten depth counts separately for each sibling",
        "[flatten(-0.0), flatten(1), flatten(0.5+0.5), flatten(2)]",
        [[[[[1]], [[2]]], [[1], [2]], [[1], [2]], [1, 2]]],
        inputs: [[[[1]], [[2]]]]
      ),
      test(
        "bounded flatten keeps leaves and shares the parent depth across a mixed forest",
        ~S'[flatten(2+0), flatten(0.5+0), flatten(("1e-1000"|tonumber)), flatten(("4e-1147483647"|tonumber))]',
        [
          [
            [nil, [1], 2, [], 3, %{"keep" => [4]}, true],
            [nil, 1, 2, 3, %{"keep" => [4]}, true],
            [nil, 1, 2, 3, %{"keep" => [4]}, true],
            [nil, [[[1]], []], [[2, []], [3]], %{"keep" => [4]}, [], true]
          ]
        ],
        inputs: [[nil, [[[1]], []], [[2, []], [3]], %{"keep" => [4]}, [], true]]
      ),
      test(
        "flatten walks an object's values in insertion order",
        "{z:[1,[2]],a:{b:[3]},y:4} | flatten",
        [[1, 2, %{"b" => [3]}, 4]]
      ),
      test(
        "flatten retains the insertion position of overwritten object fields",
        "{z:[[1]],a:{keep:[2]},y:[],b:[3,[4]],z:[[5]]} | [flatten, flatten(0), flatten(1)]",
        [
          [
            [5, %{"keep" => [2]}, 3, 4],
            [[[5]], %{"keep" => [2]}, [], [3, [4]]],
            [[5], %{"keep" => [2]}, 3, [4]]
          ]
        ]
      ),
      test(
        "flatten preserves object values across mixed depths and empty arrays",
        "{z:[[[1]],[]],a:{keep:[2]},y:[3,[]]} | [flatten,flatten(1),flatten(2)]",
        [
          [
            [1, %{"keep" => [2]}, 3],
            [[[1]], [], %{"keep" => [2]}, 3, []],
            [[1], %{"keep" => [2]}, 3]
          ]
        ]
      ),
      test(
        "bounded flatten traverses ordered object values after overwriting a key",
        ~S'{z:[[[1]],[]],a:{keep:[2]},y:[3,[]],z:[[[5]],[]],last:[[[6]],[[7]]]} | [flatten(0.0+0.0),flatten(2+0),flatten(0.5+0),flatten(("1e-1000"|tonumber)),flatten(("1e1000000000"|tonumber))]',
        [
          [
            [[[[5]], []], %{"keep" => [2]}, [3, []], [[[6]], [[7]]]],
            [[5], %{"keep" => [2]}, 3, [6], [7]],
            [5, %{"keep" => [2]}, 3, 6, 7],
            [5, %{"keep" => [2]}, 3, 6, 7],
            [5, %{"keep" => [2]}, 3, 6, 7]
          ]
        ]
      ),
      test("flatten yields an empty array for empty containers", "flatten", [[], []],
        inputs: [[], %{}]
      ),
      test(
        "each depth result flattens the original input independently",
        "(.depths) as $d | .items | flatten($d[])",
        [[[1, [2]]], [1, [2]], [1, 2]],
        inputs: [%{"depths" => [0, 1, 0.5], "items" => [[1, [2]]]}]
      ),
      test("flatten skips the input when the depth emits no results", "flatten(empty)", []),
      test(
        "flatten orders IEEE specials and exact decimals against zero",
        ~S'[flatten(infinite), flatten(1e-1000), flatten(-0.0), (try flatten(nan) catch .), (try flatten(-infinite) catch .), (try flatten(true) catch .), (try flatten(null) catch .), (try flatten(-1e-1000) catch .)]',
        [
          [
            [1, 2],
            [1, 2],
            [[1, [2]]],
            "flatten depth must not be negative",
            "flatten depth must not be negative",
            "flatten depth must not be negative",
            "flatten depth must not be negative",
            "flatten depth must not be negative"
          ]
        ],
        inputs: [[[1, [2]]]]
      ),
      test(
        "flatten compares exact decimals before rounding the decrement",
        "[flatten(-0.00000000000000000000), flatten(1.23456789123456789e-1000), flatten(0.999999999999999995), flatten(1.00000000000000015), flatten(1.23456789123456789e1000), (try flatten(-1.23456789123456789e-1000) catch .)]",
        [
          [
            [[[1], [2]]],
            [1, 2],
            [[1], [2]],
            [1, 2],
            [1, 2],
            "flatten depth must not be negative"
          ]
        ],
        inputs: [[[[1], [2]]]]
      ),
      test(
        "flatten reads the exact sign of parsed decimals that underflow",
        ~S'("1e-1000"|tonumber) as $positive | ("-1e-1000"|tonumber) as $negative | ("4e-1147483647"|tonumber) as $zero | [flatten($positive), (try flatten($negative) catch .), flatten($zero)]',
        [[[1, 2], "flatten depth must not be negative", [[[1], [2]]]]],
        inputs: [[[[1], [2]]]]
      ),
      test(
        "flatten classifies depth spellings with padded exponents",
        ~S'(["+.0E+0000","+.5E+0000","+1.e+0000","+1e-0000000001000","-.1E-0000999","+1e+0001000000000"] | map(tonumber)) as $depths | [$depths[] as $depth | try flatten($depth) catch .]',
        [
          [[[[1], [2]]], [1, 2], [[1], [2]], [1, 2], "flatten depth must not be negative", [1, 2]]
        ],
        inputs: [[[[1], [2]]]]
      ),
      test(
        "flatten counts down native numbers and wrapped integer depths",
        ~S'.depths as $d | .items | [($d[], ([]|length), ([0,0]|length), infinite, ("1.23456789123456789e1000"|tonumber), ("1e1000000000"|tonumber), nan, -infinite) as $depth | try flatten($depth) catch .]',
        [
          [
            [[[[1]], []], %{"keep" => [2]}, [[3]]],
            [[[[1]], []], %{"keep" => [2]}, [[3]]],
            [1, %{"keep" => [2]}, 3],
            [[[1]], [], %{"keep" => [2]}, [3]],
            [[1], %{"keep" => [2]}, 3],
            [1, %{"keep" => [2]}, 3],
            [1, %{"keep" => [2]}, 3],
            "flatten depth must not be negative",
            [[[[1]], []], %{"keep" => [2]}, [[3]]],
            [[1], %{"keep" => [2]}, 3],
            [1, %{"keep" => [2]}, 3],
            [1, %{"keep" => [2]}, 3],
            [1, %{"keep" => [2]}, 3],
            "flatten depth must not be negative",
            "flatten depth must not be negative"
          ]
        ],
        inputs: [
          %{
            "depths" => [0.0, -0.0, 0.5, 1.0, 2.0, 3, 9_007_199_254_740_993, -0.5],
            "items" => [[[[1]], []], %{"keep" => [2]}, [[3]]]
          }
        ]
      ),
      test(
        "flatten rejects negative depths and fails subtraction only at a nested array",
        ~S'[try ([[1]] | flatten(-1)) catch ., try ([[1]] | flatten(false)) catch ., try ([[1]] | flatten("x")) catch ., ([1] | flatten("x"))]',
        [
          [
            "flatten depth must not be negative",
            "flatten depth must not be negative",
            ~S'string ("x") and number (1) cannot be subtracted',
            [1]
          ]
        ]
      ),
      test(
        "flatten subtracts array and object depths only when descending",
        ~S'[([1] | flatten([])), ([2] | flatten({})), (try ([[3]] | flatten([])) catch .), (try ([[4]] | flatten({})) catch .)]',
        [
          [
            [1],
            [2],
            "array ([]) and number (1) cannot be subtracted",
            "object ({}) and number (1) cannot be subtracted"
          ]
        ]
      ),
      test(
        "flatten catch receives the negative depth message before the scalar input error",
        "[try flatten(-1) catch {message:.}, try flatten(0) catch {message:.}]",
        [
          [
            %{"message" => "flatten depth must not be negative"},
            %{"message" => "Cannot iterate over null (null)"}
          ]
        ],
        inputs: [nil]
      ),
      test(
        "uncaught negative flatten depth emits its diagnostic",
        "flatten(-1)",
        [],
        inputs: [[1]],
        status: 5,
        stderr: "jq: error (at <stdin>:1): flatten depth must not be negative\n"
      ),
      test(
        "flatten assembles iteration, subtraction, and path diagnostics",
        ~S'[ (false | try flatten catch .), (true | try flatten catch .), ("é" | try flatten catch .), ([[]] | try flatten("é") catch .), (try path(["é"] | flatten(0)) catch .), (["é"] | try path(flatten(0)) catch .)]',
        [
          [
            "Cannot iterate over boolean (false)",
            "Cannot iterate over boolean (true)",
            ~s'Cannot iterate over string ("é")',
            ~s'string ("é") and number (1) cannot be subtracted',
            ~s'Invalid path expression near attempt to iterate through ["é"]',
            ~s'Invalid path expression with result ["é"]'
          ]
        ]
      ),
      test(
        "flatten diagnostic previews truncate on UTF-8 scalar boundaries",
        ~S'[(("a"*23 + "é🙂tail") | try flatten catch .), (("a"*22 + "é🙂tail") | try flatten catch .), ([[]] | try flatten([("a"*22 + "é🙂tail")]) catch .), ([[]] | try flatten({key: ("a"*16 + "🙂étail")}) catch .), (try path([("a"*22 + "é🙂tail")]|flatten(0)) catch .), (12345678901234567890123456789012345 | try flatten catch .)]',
        [
          [
            ~s'Cannot iterate over string ("aaaaaaaaaaaaaaaaaaaaaaa...")',
            ~s'Cannot iterate over string ("aaaaaaaaaaaaaaaaaaaaaaé...")',
            ~s'array (["aaaaaaaaaaaaaaaaaaaaaa...]) and number (1) cannot be subtracted',
            ~s'object ({"key":"aaaaaaaaaaaaaaaa...}) and number (1) cannot be subtracted',
            ~s'Invalid path expression near attempt to iterate through ["aaaaaaaaaaaaaaaaaaaaaa...]',
            "Cannot iterate over number (12345678901234567890123456...)"
          ]
        ]
      ),
      test(
        "flatten rejects scalar inputs with the iteration error",
        "try flatten catch .",
        ["Cannot iterate over number (3)", "Cannot iterate over null (null)"],
        inputs: [3, nil]
      ),
      test(
        "flatten validates depth before path and clears a stale binding path",
        ~S'[try path([1]|flatten(-1)) catch .,try path([1]|flatten(0)) catch .,try path(.a|flatten(0)) catch .,try path(([1]|flatten(0)) as $v | .) catch .]',
        [
          [
            "flatten depth must not be negative",
            "Invalid path expression near attempt to iterate through [1]",
            "Invalid path expression with result [1]",
            []
          ]
        ],
        inputs: [%{"a" => [1]}]
      ),
      test(
        "flatten participates in path validation",
        "[try path(flatten(0)) catch ., try path([1] | flatten) catch .]",
        [
          [
            "Invalid path expression with result [1]",
            "Invalid path expression near attempt to iterate through [1]"
          ]
        ],
        inputs: [[1]]
      )
    ]
  end

  defp range_cases do
    [
      test(
        "unit and directional ranges add their binary64 step until the bound",
        "[[range((2.5+0);-1;(-1.25+0))], [range((0.25+0);2)], [range((0.25+0);2;0.5)]]",
        [[[2.5, 1.25, 0], [0.25, 1.25], [0.25, 0.75, 1.25, 1.75]]]
      ),
      test(
        "range visits its pipeline before resuming and preserves the caller's inputs",
        "limit(3; range(input; input; input) | input), [inputs]",
        [11, 12, 13, [14]],
        inputs: [2, 10, 2, 11, 12, 13, 14],
        null_input: true
      ),
      test("range starts at zero and excludes its end", "[range(.)]", [[0, 1, 2], [], []],
        inputs: [3, 0, -1]
      ),
      test(
        "range supports fractional bounds and positive, negative, and zero steps",
        "[range(1.5;4.1),range(6;0;-2),range(0;4;0),range(5;1),range(0;3;0.75),range(0;4;-1)]",
        [[1.5, 2.5, 3.5, 6, 4, 2, 0, 0.75, 1.5, 2.25]]
      ),
      test(
        "two-argument range evaluates the end filter for each start result",
        "[range((1,2); (3,4))]",
        [[1, 2, 1, 2, 3, 2, 2, 3]]
      ),
      test(
        "three-argument range evaluates start, stop, and step filters in order",
        "[range((1,2); (3,4); (1,2))]",
        [[1, 2, 1, 1, 2, 3, 1, 3, 2, 2, 2, 3, 2]]
      ),
      test(
        "range arguments receive the original input",
        "[range(.start; .stop), range(.start; .stop; .step)]",
        [[1, 2, 3, 4, 1, 3]],
        inputs: [%{"start" => 1, "stop" => 5, "step" => 2}]
      ),
      test(
        "all range arguments can consume the shared input cursor",
        "range(limit(1;inputs); limit(1;inputs); limit(1;inputs)), [inputs]",
        [1, 3, 5, [8]],
        inputs: [1, 6, 2, 8],
        null_input: true
      ),
      test(
        "empty range argument filters emit nothing",
        "[range(empty), range(1;empty), range(1;4;empty)]",
        [[]]
      ),
      test(
        "native range bounds must be numeric",
        ~S'[try range(null) catch ., try range("x"; 2) catch ., try range(0; []) catch .]',
        [List.duplicate("Range bounds must be numeric", 3)]
      ),
      test(
        "stepped range uses jq comparison and addition even with mixed types",
        ~S'[range(null;3;1), limit(2;range("a";"b";"z"))]',
        [[nil, 1, 2, "a", "az"]]
      ),
      test(
        "a failed range increment preserves the previously emitted value",
        ~S'try range("a"; "d"; 1) catch .',
        ["a", ~S'string ("a") and number (1) cannot be added']
      ),
      test(
        "native range preserves the first exact literal and compares subsequent doubles",
        "[limit(2;range(9007199254740993;9007199254740994))]",
        [[9_007_199_254_740_993, 9_007_199_254_740_992]]
      ),
      test(
        "NaN does not stop a native range",
        "(0*(1e308*1e308)) as $nan | [[limit(2; range($nan; 3))], [limit(2; range(1; $nan))]]",
        [[[nil, nil], [1, 2]]]
      ),
      test(
        "unit range stops at equal signed zeros and respects infinite bounds",
        "[[range(-0.0;0.0)], [range(2;-infinite)], [limit(3;range(2;infinite))], [range(1.5;3.5)], [limit(1;range(infinite;infinite))]]",
        [[[], [], [2, 3, 4], [1.5, 2.5], []]]
      ),
      test(
        "native range starts at a selected path before computing the next value",
        "try path(range(.a; 3)) catch .",
        [["a"], "Invalid path expression with result 2"],
        inputs: [%{"a" => 1}]
      ),
      test(
        "native range passes the original input to the end filter even after creating zero",
        "[try path(range(.a)) catch ., try path(range(0; .a)) catch ., try path(range(2)) catch .]",
        [
          [
            ~S'Cannot index number with string ("a")',
            ~S'Cannot index number with string ("a")',
            "Invalid path expression with result 0"
          ]
        ],
        inputs: [0]
      ),
      test(
        "user definitions shadow matching arities of the new builtins",
        ~S'def range(a;b): 99; def flatten: "shadowed"; def limit(a;b): "shadowed"; [range(3),range(1;3),range(1;3;1),flatten,flatten(1),limit(1;range(3))]',
        [[0, 1, 2, 99, 1, 2, "shadowed", [1, 2], "shadowed"]],
        inputs: [[[1], [2]]]
      )
    ]
  end

  defp limit_cases do
    [
      test(
        "limit handles an exhausted generator, an empty generator, and a shorter count",
        "[limit(6; .[]), limit(2; .[]), limit(3; empty)]",
        [[1, 2, 3, 1, 2]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "limit skips its generator on an empty or zero count",
        ~S'[limit(empty; error("unused")), limit(0; error("unused"))]',
        [[]]
      ),
      test(
        "limit stops before a later generator error, including with a fractional count",
        ~S'[limit(2.2; (1,2,3,error("late"))), limit(1; range("a";"d";1))]',
        [[1, 2, 3, "a"]]
      ),
      test(
        "limit treats each result of the count filter as a new limit",
        "[limit((0,1,2); .[])]",
        [[1, 1, 2]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "limit leaves the rest of a shared input stream for later filters",
        "limit(2; inputs), [inputs]",
        [1, 2, [3, 4]],
        inputs: [1, 2, 3, 4],
        null_input: true
      ),
      test(
        "nested limits stop only their own generator",
        "[limit(1; limit(3; range(99))), limit(3; (limit(1; range(99)),range(10;15)))]",
        [[0, 0, 10, 11]]
      ),
      test(
        "nested limits preserve downstream reads and the caller's unread input",
        "(limit(2; limit(1; inputs), inputs) | [., input]), [inputs]",
        [[1, 2], [3, 4], [5]],
        inputs: [0, 1, 2, 3, 4, 5]
      ),
      test(
        "limit's final item can still emit each downstream result",
        "[limit(1; 1) | (., .+1), 3]",
        [[1, 2, 3]]
      ),
      test(
        "limit preserves a generator's own error handling until it stops",
        ~S'[limit(1; try (1, error("late")) catch .), limit(2; try (1, error("seen")) catch .)]',
        [[1, 1, "seen"]]
      ),
      test(
        "limit reports generator errors before the count is reached",
        ~S'try limit(3; (1, error("seen"), 3)) catch .',
        [1, "seen"]
      ),
      test(
        "limit checks negative counts before evaluating the generator",
        ~S'[try limit(-1; error("unused")) catch ., try limit(null; .) catch .]',
        [List.duplicate("limit doesn't support negative count", 2)]
      ),
      test(
        "positive nonnumeric counts fail subtraction only when the generator emits a result",
        ~S'[limit("x"; empty), try limit("x"; 1) catch .]',
        [[~S'string ("x") and number (1) cannot be subtracted']]
      ),
      test(
        "limit preserves emitted paths without including the count filter's path",
        "[path(limit(2;.[])), path(limit(.n;.a[]))]",
        [[["a"], ["b"], ["a", 0], ["a", 1]]],
        inputs: [%{"a" => [1, 2, 3], "b" => 4, "n" => 2}]
      )
    ]
  end

  defp add_cases do
    [
      test("add sums the members of an array", "add", [6], inputs: [[1, 2, 3]]),
      test(
        "add combines values through the existing addition operator",
        "add",
        [3, "ab", [1, 2]],
        inputs: [[nil, 1, nil, 2], [nil, "a", nil, "b"], [[1], nil, [2]]]
      ),
      test(
        "add merges objects in input order with the right-hand object winning collisions",
        "add",
        [%{"y" => 1, "a" => 3, "nested" => %{"b" => 2}}],
        inputs: [
          [%{"a" => 1, "y" => 1, "nested" => %{"a" => 1}}, %{"a" => 3, "nested" => %{"b" => 2}}]
        ]
      ),
      test("add folds object values in insertion order", ~S'{z:"z",a:"a"}|add', ["za"]),
      test("add returns null when there are no terms", "add", [nil, nil, nil],
        inputs: [[], %{}, [nil, nil]]
      ),
      test(
        "add(generator) sums all results and returns null for an empty generator",
        "add(.[] | .n), add(empty)",
        [7, nil],
        inputs: [[%{"n" => 3}, %{}, %{"n" => 4}]]
      ),
      test("add(generator) can generate terms from scalar input", "add((., .+1))", [7],
        inputs: [3]
      ),
      test(
        "add preserves an exact numeric literal when it is the only term",
        "[9007199254740993] | add",
        [9_007_199_254_740_993]
      ),
      test(
        "add evaluates its generator with the caller's variables and filter arguments",
        "2 as $offset | def sum(f): add(f); sum(.[] | .+$offset)",
        [8],
        inputs: [[1, 3]]
      ),
      test("add consumes its generator from the shared input cursor", "add(inputs), .", [12, 0],
        inputs: [0, 2, 4, 6]
      ),
      test(
        "add leaves subsequent inputs available after an addition error",
        "((try add(inputs) catch .), [inputs])",
        [~S'number (1) and string ("x") cannot be added', [3]],
        inputs: [1, "x", 3],
        null_input: true
      ),
      test(
        "add reports generator errors following earlier terms",
        ~S'try add((1,2,error("terms"))) catch .',
        ["terms"]
      ),
      test(
        "add reports the iteration error for a scalar input",
        "add",
        [],
        inputs: [nil],
        status: 5,
        stderr: "jq: error (at <stdin>:1): Cannot iterate over null (null)\n"
      ),
      test(
        "a user definition can shadow add(generator) independently of add",
        "def add(f): f; [([1,2]|add), add(1,2)]",
        [[3, 1, 2]]
      )
    ]
  end

  defp quantifier_cases do
    [
      test(
        "any and all return their defaults on empty arrays and objects",
        "[any,all]",
        [[false, true], [false, true]],
        inputs: [[], %{}]
      ),
      test(
        "any and all use jq truthiness for array values",
        "[any,all]",
        [[true, true], [false, false], [true, false]],
        inputs: [[0, "", [], %{}], [nil, false], [0, false]]
      ),
      test("any and all iterate over object values", "[any,all]", [[true, false], [true, true]],
        inputs: [%{"a" => nil, "b" => true}, %{"a" => [], "b" => 0}]
      ),
      test(
        "the one-argument forms apply a predicate to each value",
        "[any(. > 2), all(. > 0), all(. > 2)]",
        [[true, true, false]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "quantifiers ignore predicates that produce no results",
        "[any(empty), all(empty), all(if . == 0 then empty else . > 0 end)]",
        [[false, true, true]],
        inputs: [[0, 1]]
      ),
      test(
        "quantifiers consider each result of a multi-result predicate",
        "[any(false,true), all(true,false), any(false,null), all(true,0)]",
        [[true, false, false, true]],
        inputs: [[0]]
      ),
      test(
        "explicit generators apply predicates to their outputs on scalar inputs",
        "[any((., .+1); . == 4), all((., .+1); . < 5)]",
        [[true, true]],
        inputs: [3]
      ),
      test(
        "an empty generator skips the predicate",
        ~S'[any(empty; error("predicate")), all(empty; error("predicate"))]',
        [[false, true]]
      ),
      test(
        "any and all stop before later generator errors when the result is decided",
        ~S'[any((1,error("later")); true), all((1,error("later")); false)]',
        [[true, false]]
      ),
      test(
        "any and all stop before later predicate branches when the result is decided",
        ~S'[any((true,error("later"))), all((null,error("later")))]',
        [[true, false]],
        inputs: [[1, 2]]
      ),
      test(
        "generator errors propagate before a decisive result",
        ~S'[try any((1,error("any source")); false) catch ., try all((1,error("all source")); true) catch .]',
        [["any source", "all source"]]
      ),
      test(
        "predicate errors propagate before a decisive result",
        ~S'[try any((false,error("any predicate"))) catch ., try all((true,error("all predicate"))) catch .]',
        [["any predicate", "all predicate"]],
        inputs: [[1]]
      ),
      test(
        "any stops its generator and keeps surrounding output branches",
        ~S'any((true,error("later")); .), .',
        [true, 7],
        inputs: [7]
      ),
      test(
        "any leaves inputs after a truthy match on the shared cursor",
        "[any(inputs; . >= 3), [inputs]]",
        [[true, [4, 5]]],
        inputs: [1, 2, 3, 4, 5],
        null_input: true
      ),
      test(
        "all leaves inputs after a falsy predicate result on the shared cursor",
        "[all(inputs; . < 3), [inputs]]",
        [[false, [4, 5]]],
        inputs: [1, 2, 3, 4, 5],
        null_input: true
      ),
      test(
        "a condition can consume from the same cursor as its generator",
        "[any(inputs; . == inputs), [inputs]]",
        [[true, [8, 9]]],
        inputs: [1, 2, 1, 8, 9],
        null_input: true
      ),
      test(
        "a truthy predicate skips both remaining predicate results and generator branches",
        ~S'any((1, input, error("later source")); if . == 2 then false, "", error("later predicate") else false end), [inputs]',
        [true, [3, 4]],
        inputs: [0, 2, 3, 4]
      ),
      test(
        "quantifiers work with caller variables and filter arguments",
        "2 as $limit | def matches(f): any(.[];f); matches(.>$limit)",
        [true],
        inputs: [[0, 1, 3]]
      ),
      test(
        "a decisive boolean keeps the generator and predicate path",
        "[path(any(.a; .b)), path(all(.c; .d))]",
        [[["a", "b"], ["c", "d"]]],
        inputs: [%{"a" => %{"b" => true}, "c" => %{"d" => false}}]
      ),
      test(
        "an exhausted quantifier restores the root path",
        "(true | path(all(empty; .))), (try path(all(.a; .)) catch .)",
        [[], "Invalid path expression with result true"],
        inputs: [%{"a" => true}]
      ),
      test(
        "invalid generator paths raise inside both quantifiers",
        "[try path(any(true | .a?; .)) catch ., try path(all(true | .a?; .)) catch .]",
        [
          [
            ~S'Invalid path expression near attempt to access element "a" of true',
            ~S'Invalid path expression near attempt to access element "a" of true'
          ]
        ],
        inputs: [false]
      ),
      test(
        "the default quantifiers report jq's scalar iteration error",
        "[try any catch ., try all(.) catch .]",
        [["Cannot iterate over null (null)", "Cannot iterate over null (null)"]]
      ),
      test(
        "a user definition of any(condition) leaves the other arities available",
        ~S'def any(f): "custom"; [([true]|any), any(empty), any(true;.)]',
        [[true, "custom", true]]
      ),
      test(
        "nested quantifiers check each generated collection",
        "[all(.[]; any), any(.[]; all)]",
        [[true, true], [false, false]],
        inputs: [[[true, false], [true]], [[false], [false, true]]]
      )
    ]
  end

  defp extrema_cases do
    [
      test("min and max select the extremes of an unsorted array", "[min,max]", [[-2, 8]],
        inputs: [[3, 8, 0, -2, 4]]
      ),
      test(
        "min and max follow jq's order across JSON types",
        "[min,max]",
        [[nil, %{"a" => 1}]],
        inputs: [[%{"a" => 1}, "a", [1], true, 0, nil, false]]
      ),
      test("min and max return null on an empty array", "[min,max]", [[nil, nil]], inputs: [[]]),
      test("min and max both return the sole element", "[min,max]", [[%{"a" => 1}, %{"a" => 1}]],
        inputs: [[%{"a" => 1}]]
      ),
      test(
        "min and max compare strings by Unicode codepoint order",
        "[min,max]",
        [["A", "💡"]],
        inputs: [["𐀀", "é", "A", "e\u0301", "💡"]]
      ),
      test(
        "min and max compare nested array values lexicographically",
        "[min,max]",
        [[[], [1, 2]]],
        inputs: [[[1], [1, nil], [], [1, 2], [0, 3]]]
      ),
      test(
        "min and max compare object key sets before their values",
        "[min,max]",
        [[%{"a" => 9}, %{"b" => 0}]],
        inputs: [[%{"b" => 0}, %{"a" => 1, "b" => 3}, %{"a" => 9}]]
      ),
      test(
        "min keeps the first tied value and max keeps the last",
        "[{b:2,a:1},{a:1,b:2}] | [(min | [.[]]), (max | [.[]])]",
        [[[2, 1], [1, 2]]]
      ),
      test(
        "min and max preserve the exact values of large literal integers",
        "[9007199254740993, 9007199254740992] | [min,max]",
        [[9_007_199_254_740_992, 9_007_199_254_740_993]]
      ),
      test(
        "min and max select negative and positive infinities",
        "[1e308*1e308, -1e308*1e308, 0] | [(min < -1e308), (max > 1e308)]",
        [[true, true]]
      ),
      test(
        "min considers NaN smaller than other numbers and max chooses a finite number",
        "[1, (0*(1e308*1e308)), -1] | [(min | type), min, max]",
        [["number", nil, 1]]
      ),
      test(
        "min reports the pinned error for scalar inputs",
        "min",
        [],
        inputs: [2],
        status: 5,
        stderr: "jq: error (at <stdin>:1): number (2) and number (2) cannot be iterated over\n"
      ),
      test(
        "max rejects objects even when their values can be compared",
        ~S'try max catch .',
        [~S'object ({"a":1}) and object ({"a":1}) cannot be iterated over'],
        inputs: [%{"a" => 1}]
      ),
      test(
        "min preserves the path of a selected input reference",
        "path([.] | min)",
        [[]],
        inputs: [%{"a" => 1}]
      ),
      test(
        "min rejects an independent integer literal as the input path",
        "try path([2] | min) catch .",
        ["Invalid path expression with result 2"],
        inputs: [2]
      ),
      test(
        "max rejects an independently constructed object as the input path",
        "{a:1} | try path([{a:1}] | max) catch .",
        [~S'Invalid path expression with result {"a":1}']
      ),
      test(
        "a user-defined min shadows the builtin without changing min_by",
        "def min: 42; [min, min_by(.)]",
        [[42, 1]],
        inputs: [[3, 1, 2]]
      )
    ]
  end

  defp extrema_by_cases do
    [
      test(
        "min_by and max_by return entire elements selected by their keys",
        "[(min_by(.rank)), (max_by(.rank))]",
        [[%{"id" => "low", "rank" => 1}, %{"id" => "high", "rank" => 9}]],
        inputs: [
          [
            %{"id" => "high", "rank" => 9},
            %{"id" => "low", "rank" => 1},
            %{"id" => "mid", "rank" => 2}
          ]
        ]
      ),
      test(
        "min_by keeps the first tied element and max_by keeps the last",
        "[(min_by(.rank) | .id), (max_by(.rank) | .id)]",
        [["first", "last"]],
        inputs: [[%{"id" => "first", "rank" => 2}, %{"id" => "last", "rank" => 2}]]
      ),
      test(
        "keyed extrema preserve tie order across intervening ranks",
        "[(min_by(.rank) | .id), (max_by(.rank) | .id)]",
        [["first low", "last high"]],
        inputs: [
          [
            %{"id" => "first high", "rank" => 9},
            %{"id" => "first low", "rank" => -2},
            %{"id" => "last high", "rank" => 9},
            %{"id" => "middle", "rank" => 4},
            %{"id" => "last low", "rank" => -2}
          ]
        ]
      ),
      test(
        "keyed extrema scan mixed nested numeric keys in input order when rounding creates ties",
        ~S'[{id:"higher",k:[9007199254740993]}, {id:"computed",k:[(9007199254740992+0)]}, {id:"lower",k:[9007199254740992]}] | [(min_by(.k)|.id), (max_by(.k)|.id)]',
        [["lower", "lower"]]
      ),
      test(
        "nested NaN keys select the later minimum while equal infinities compare trailing keys",
        ~S'[{id:"first NaN",k:[null,[nan,false]]}, {id:"low",k:[null,[-infinite,false]]}, {id:"first high",k:[null,[infinite,false]]}, {id:"finite",k:[null,[0,false]]}, {id:"last NaN",k:[null,[nan,true]]}, {id:"last high",k:[null,[infinite,true]]}] | [(min_by(.k)|.id), (max_by(.k)|.id)]',
        [["last NaN", "last high"]]
      ),
      test(
        "min_by and max_by use subsequent results to break key ties",
        "[(min_by(.rank,.score) | .id), (max_by(.rank,.score) | .id)]",
        [["low", "high"]],
        inputs: [
          [
            %{"id" => "mid", "rank" => 1, "score" => 3},
            %{"id" => "high", "rank" => 1, "score" => 8},
            %{"id" => "low", "rank" => 1, "score" => 2}
          ]
        ]
      ),
      test(
        "min_by and max_by distinguish empty keys from keys containing null",
        "[(min_by(if . == 2 then empty else null end)), (max_by(if . == 2 then empty else null end))]",
        [[2, 3]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "all-empty key results still select the first and last elements",
        "[min_by(empty),max_by(empty)]",
        [[3, 2]],
        inputs: [[3, 1, 2]]
      ),
      test(
        "keyed extrema return null without evaluating callbacks on empty arrays",
        ~S'[min_by(error("key")), max_by(error("key"))]',
        [[nil, nil]],
        inputs: [[]]
      ),
      test(
        "keyed extrema support filter arguments and caller variables",
        "-1 as $sign | def choose(f): [min_by(f),max_by(f)]; choose(. * $sign)",
        [[4, 1]],
        inputs: [[4, 1, 2]]
      ),
      test(
        "min_by evaluates key filters once per element in input order",
        "([30,20,10] | min_by(inputs)), [inputs]",
        [20, []],
        inputs: [3, 1, 2, 9],
        null_input: true
      ),
      test(
        "max_by evaluates key filters on the shared cursor",
        "([30,20,10] | max_by(inputs)), [inputs]",
        [30, []],
        inputs: [3, 1, 2, 9],
        null_input: true
      ),
      test(
        "min_by and max_by still evaluate a later key that raises an error",
        ~S'[try min_by(if . == 3 then error("min key") else . end) catch ., try max_by(if . == 3 then error("max key") else . end) catch .]',
        [["min key", "max key"]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "max_by reports a scalar iteration error before evaluating the callback",
        ~S'try max_by(error("key")) catch .',
        ["Cannot iterate over null (null)"]
      ),
      test(
        "keyed extrema collect object keys before rejecting a non-array input",
        "{z:2,a:1} | [try min_by(.) catch ., try max_by(empty) catch .]",
        [
          [
            ~S'object ({"z":2,"a":1}) and array ([[2],[1]]) cannot be iterated over',
            ~S'object ({"z":2,"a":1}) and array ([[],[]]) cannot be iterated over'
          ]
        ]
      ),
      test(
        "keyed extrema compare consecutive NaN keys like jq's linear selection",
        "(0*(1e308*1e308)) as $n | [{k:$n,id:1},{k:$n,id:2}] | [(min_by(.k) | .id),(max_by(.k) | .id)]",
        [[2, 1]]
      ),
      test(
        "max_by preserves the identity of a borrowed container",
        "path([.] | max_by(.rank))",
        [[]],
        inputs: [%{"rank" => 1}]
      ),
      test(
        "a user-defined map leaves the builtin extrema key projection unchanged",
        ~S'def map(f): error("custom"); [min_by(.),max_by(.)]',
        [[1, 3]],
        inputs: [[3, 1, 2]]
      )
    ]
  end

  defp sort_cases do
    [
      test(
        "sort uses jq's total order across JSON types",
        "sort",
        [[nil, false, true, -1, 8, "a", "b", [], [0], %{}, %{"a" => 1}]],
        inputs: [[%{"a" => 1}, "b", false, [], 8, true, -1, %{}, nil, "a", [0]]]
      ),
      test(
        "sort compares arrays lexicographically and puts a prefix before its extensions",
        "sort",
        [[[], [0, 1], [1], [1, nil], [1, 2], [2]]],
        inputs: [[[1, 2], [], [1, nil], [2], [1], [0, 1]]]
      ),
      test(
        "sort compares object key sets before comparing their values",
        "sort",
        [[%{"a" => 8}, %{"a" => 1, "b" => 9}, %{"a" => 2, "b" => 0}, %{"b" => 0}]],
        inputs: [[%{"b" => 0}, %{"a" => 2, "b" => 0}, %{"a" => 8}, %{"a" => 1, "b" => 9}]]
      ),
      test(
        "sort compares strings in codepoint order",
        "sort",
        [["A", "e\u0301", "z", "é", "𐀀", "💡"]],
        inputs: [["💡", "z", "é", "e\u0301", "A", "𐀀"]]
      ),
      test(
        "sort preserves precision of numeric literals",
        "[9007199254740993, 9007199254740992, -0.0001] | sort",
        [[-0.0001, 9_007_199_254_740_992, 9_007_199_254_740_993]]
      ),
      test(
        "sort orders NaN before other numbers and after booleans",
        "[1, (0*(1e308*1e308)), false, null, -1] | sort | map(type)",
        [["null", "boolean", "number", "number", "number"]]
      ),
      test("sort returns an empty array for an empty input array", "sort", [[]], inputs: [[]]),
      test(
        "sort rejects a non-array input",
        "sort",
        [],
        status: 5,
        stderr: "jq: error (at <stdin>:1): null (null) cannot be sorted, as it is not an array\n"
      ),
      test(
        "sort reports the pinned comparison depth limit",
        "reduce inputs as $ignored ([]; [.]) as $nested | try ([$nested,$nested] | sort) catch .",
        ["Comparison too deep"],
        inputs: List.duplicate(0, 10_001),
        null_input: true
      ),
      test(
        "sort produces a new value even when the input is already sorted",
        "try path(sort) catch .",
        ["Invalid path expression with result [1,2]"],
        inputs: [[1, 2]]
      )
    ]
  end

  defp sort_by_cases do
    [
      test(
        "keyed ordering keeps ties stable across integer and string keys",
        "[(sort_by(.k) | map(.id)), (group_by(.k) | map(map(.id))), (unique_by(.k) | map(.id))]",
        [[[1, 3, 0, 2], [[1, 3], [0, 2]], [1, 0]]],
        inputs: [
          [
            %{"id" => 0, "k" => "1"},
            %{"id" => 1, "k" => 1},
            %{"id" => 2, "k" => "1"},
            %{"id" => 3, "k" => 1}
          ]
        ]
      ),
      test(
        "keyed ordering groups missing fields with null before boolean and integer keys",
        "group_by(.k) | map(map(.id))",
        [[[1, 3], [2], [0]]],
        inputs: [
          [
            %{"id" => 0, "k" => 0},
            %{"id" => 1},
            %{"id" => 2, "k" => false},
            %{"id" => 3, "k" => nil}
          ]
        ]
      ),
      test(
        "sort_by preserves all values and repeated entries in a cyclic batch",
        ~S'[{id:"rounded",k:(9007199254740992+0),t:1},{id:"higher",k:9007199254740993,t:0},{id:"lower",k:9007199254740992,t:2},{id:"rounded",k:(9007199254740992+0),t:1}] | sort_by(.k,.t) | map(.id) | sort',
        [["higher", "lower", "rounded", "rounded"]]
      ),
      test(
        "mixed integer and binary64 sort keys can form a strict comparison cycle",
        "[[9007199254740992,2], [9007199254740993,0], [(9007199254740992+0),1]] as [$lower,$higher,$rounded] | [$lower < $higher, $higher < $rounded, $rounded < $lower]",
        [[true, true, true]]
      ),
      test(
        "sort_by orders binary keys with a shared prefix and preserves ties",
        ~S'[{id:"first",k:"é"},{id:"second",k:""},{id:"third",k:"é\u0000"},{id:"fourth",k:"é"}] | sort_by(.k) | map(.id)',
        [["second", "first", "fourth", "third"]]
      ),
      test(
        "sort_by preserves original order when nested keys tie",
        ~S'[{id:"first",k:2},{id:"second",k:1},{id:"third",k:1}] | sort_by([null,.k]) | map(.id)',
        [["second", "third", "first"]]
      ),
      test(
        "keyed ordering collects all key results for each entry before reading the next key",
        "input | (sort_by(input, input), [inputs])",
        [["c", "b", "a"], [17]],
        inputs: [["a", "b", "c"], 2, 0, 1, 9, 1, 8, 17],
        null_input: true
      ),
      test(
        "sort_by preserves input order for tied keys",
        "[sort_by(.rank)[] | .id]",
        [["low", "first", "second"]],
        inputs: [
          [
            %{"id" => "first", "rank" => 2},
            %{"id" => "low", "rank" => 1},
            %{"id" => "second", "rank" => 2}
          ]
        ]
      ),
      test(
        "sort_by uses subsequent key results to break ties",
        "[sort_by(.rank, -.score)[] | .id]",
        [["high", "low", "last"]],
        inputs: [
          [
            %{"id" => "low", "rank" => 1, "score" => 2},
            %{"id" => "last", "rank" => 2, "score" => 9},
            %{"id" => "high", "rank" => 1, "score" => 7}
          ]
        ]
      ),
      test(
        "sort_by compares keys with different numbers of results lexicographically",
        "sort_by(if . == 3 then empty elif . == 2 then 1 else 1, 0 end)",
        [[3, 2, 1]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "sort_by keeps original values when a key filter emits nothing",
        "sort_by(empty)",
        [[3, 1, 2]],
        inputs: [[3, 1, 2]]
      ),
      test(
        "sort_by evaluates keys through caller filters and variables",
        "-1 as $sign | def sorted(f): sort_by(f); sorted(. * $sign)",
        [[4, 2, 1]],
        inputs: [[4, 1, 2]]
      ),
      test(
        "sort_by evaluates keys in input order using the shared cursor",
        "([30,20,10] | sort_by(inputs)), [inputs]",
        [[20, 10, 30], []],
        inputs: [3, 1, 2, 9],
        null_input: true
      ),
      test(
        "a sort_by callback error discards all partial keys",
        ~S'try sort_by(if . == 2 then error("key") else . end) catch .',
        ["key"],
        inputs: [[1, 2, 3]]
      ),
      test(
        "sort_by does not run its callback on an empty array",
        ~S'sort_by(error("key"))',
        [[]],
        inputs: [[]]
      ),
      test(
        "keyed sort evaluates object value keys before rejecting the non-array input",
        ~S'{z:2,a:1} | try sort_by(.) catch .',
        [
          ~S'object ({"z":2,"a":1}) and array ([[2],[1]]) cannot be sorted, as they are not both arrays'
        ]
      ),
      test(
        "keyed sort reports scalar iteration errors before evaluating the callback",
        ~S'try sort_by(error("key")) catch .',
        ["Cannot iterate over null (null)"]
      ),
      test(
        "a user-defined map leaves the builtin keyed sorter unchanged",
        ~S'def map(f): error("custom"); sort_by(.)',
        [[1, 2, 3]],
        inputs: [[3, 1, 2]]
      )
    ]
  end

  defp group_by_cases do
    [
      test(
        "sort, group, and unique preserve ties across multiple runs",
        "[(sort_by(.[0]) | map(.[1])), (group_by(.[0]) | map(map(.[1]))), (unique_by(.[0]) | map(.[1]))]",
        [
          [
            [3, 4, 7, 11, 1, 5, 9, 0, 2, 6, 8, 10],
            [[3, 4, 7, 11], [1, 5, 9], [0, 2, 6, 8, 10]],
            [3, 1, 0]
          ]
        ],
        inputs: [
          [
            [3, 0],
            [2, 1],
            [3, 2],
            [1, 3],
            [1, 4],
            [2, 5],
            [3, 6],
            [1, 7],
            [3, 8],
            [2, 9],
            [3, 10],
            [1, 11]
          ]
        ]
      ),
      test(
        "sort, group, and unique preserve the order of interleaved tied keys",
        "[(sort_by(.k)|map(.id)),(group_by(.k)|map(map(.id))),(unique_by(.k)|map(.id))]",
        [[["b", "d", "a", "c"], [["b", "d"], ["a", "c"]], ["b", "a"]]],
        inputs: [
          [
            %{"k" => 2, "id" => "a"},
            %{"k" => 1, "id" => "b"},
            %{"k" => 2, "id" => "c"},
            %{"k" => 1, "id" => "d"}
          ]
        ]
      ),
      test(
        "group_by orders groups by key and preserves source order within each group",
        "[group_by(.kind)[] | map(.id)]",
        [[["b", "d"], ["a", "c"]]],
        inputs: [
          [
            %{"id" => "a", "kind" => 2},
            %{"id" => "b", "kind" => 1},
            %{"id" => "c", "kind" => 2},
            %{"id" => "d", "kind" => 1}
          ]
        ]
      ),
      test(
        "grouping and deduplication retain first representatives across numeric representations",
        ~S'[{k:(-0.0+(-0.0)),id:"negative zero"},{k:(0.0+0.0),id:"positive zero"},{k:1,id:"integer"},{k:(0.5+0.5),id:"computed"},{k:infinite,id:"infinity"}] | [(group_by(.k)|map(map(.id))), (unique_by(.k)|map(.id))]',
        [
          [
            [["negative zero", "positive zero"], ["integer", "computed"], ["infinity"]],
            ["negative zero", "integer", "infinity"]
          ]
        ]
      ),
      test(
        "group_by separates an empty key from a key that emits null",
        "group_by(if . == 2 then empty else null end)",
        [[[2], [1, 3]]],
        inputs: [[1, 2, 3]]
      ),
      test(
        "group_by compares all results from the key filter",
        "group_by(.[0], .[1])",
        [[[[0, 5]], [[1, 1]], [[1, 2], [1, 2]]]],
        inputs: [[[1, 2], [1, 1], [0, 5], [1, 2]]]
      ),
      test(
        "group_by groups numerically equal keys regardless of their numeric representation",
        "[0, 1, 1.0, (1+0), 0.0] | group_by(.) | map(length)",
        [[2, 3]]
      ),
      test(
        "group_by groups equal object keys regardless of field order",
        "[{b:2,a:1},{a:1,b:2},{a:0,b:2}] | group_by(.) | map(length)",
        [[1, 2]]
      ),
      test(
        "group_by leaves an empty input array empty",
        ~S'group_by(error("key"))',
        [[]],
        inputs: [[]]
      ),
      test(
        "group_by can surface a key error before reporting a non-array input",
        ~S'try group_by(error("key")) catch .',
        ["key"],
        inputs: [%{"a" => 1}]
      )
    ]
  end

  defp unique_cases do
    [
      test("unique removes duplicates after sorting", "unique", [[nil, false, 1, 2, "x", []]],
        inputs: [[2, "x", 1, nil, 2, [], "x", false, []]]
      ),
      test(
        "unique handles equal nested values in differently ordered objects",
        "[{b:[2],a:1},{a:1,b:[2]},{a:0,b:[2]}] | unique | map([.[]])",
        [[[0, [2]], [[2], 1]]]
      ),
      test(
        "grouping and uniqueness treat a shared container with NaN as one value",
        "(0*(1e308*1e308)) as $n | [$n] as $a | [$a,$a,[$n]] | [(unique | length), (unique_by(.) | length), (group_by(.) | map(length))]",
        [[2, 2, [2, 1]]]
      ),
      test(
        "unique keeps independently generated NaN values",
        "[(0*(1e308*1e308)), (0*(1e308*1e308)), null] | unique | map(type)",
        [["null", "number", "number"]]
      ),
      test(
        "unique returns an empty array for an empty input array",
        "unique",
        [[]],
        inputs: [[]]
      ),
      test(
        "unique rejects non-array input",
        "try unique catch .",
        [~S'string ("x") cannot be sorted, as it is not an array'],
        inputs: ["x"]
      ),
      test(
        "unique_by keeps the first input element per key in sorted key order",
        "[unique_by(.rank)[] | .id]",
        [["low", "first"]],
        inputs: [
          [
            %{"id" => "first", "rank" => 2},
            %{"id" => "low", "rank" => 1},
            %{"id" => "second", "rank" => 2}
          ]
        ]
      ),
      test(
        "unique_by uses every key result to distinguish entries",
        "[unique_by(.k, .n)[] | .id]",
        [["first", "next"]],
        inputs: [
          [
            %{"id" => "first", "k" => 1, "n" => 2},
            %{"id" => "next", "k" => 1, "n" => 3},
            %{"id" => "duplicate", "k" => 1, "n" => 2}
          ]
        ]
      ),
      test(
        "unique_by groups all empty key results together",
        "unique_by(empty)",
        [[3]],
        inputs: [[3, 1, 2]]
      ),
      test(
        "unique_by can use Unicode string lengths as keys",
        "unique_by(length)",
        [["a", "e\u0301", "abc"]],
        inputs: [["e\u0301", "a", "ab", "abc", "🙂"]]
      ),
      test(
        "unique_by evaluates later keys even after finding duplicates",
        ~S'try unique_by(if . == 3 then error("key") else 0 end) catch .',
        ["key"],
        inputs: [[1, 2, 3]]
      ),
      test(
        "a user definition can shadow unique_by",
        ~S'def unique_by(k): 9; unique_by(error("key"))',
        [9],
        inputs: [[1, 2]]
      )
    ]
  end

  defp length_cases do
    [
      test(
        "length counts scalars separately from UTF-8 bytes and preserves decimal magnitude",
        ~S'[("é💡"|length), ("é💡"|utf8bytelength), (-1e1000|length|tostring), (-1e1000|abs|tostring)]',
        [[2, 6, "1E+1000", "1E+1000"]]
      ),
      test(
        "length agrees with explode on scalars and counts only distinct object fields",
        ~S'[("e\u0301\u0000😀" | [length, (explode | length), utf8bytelength]), ({a: 1, a: null, b: false} | [length, keys])]',
        [[[4, 4, 8], [2, ["a", "b"]]]]
      ),
      test(
        "byte length and object membership preserve Unicode and null bindings",
        ~S'["é😀\u0000" | utf8bytelength] + [({"é😀": null} | has("é😀"), has("é"))] + [(-12.50 | length)]',
        [[7, true, false, 12.5]]
      ),
      test(
        "array length counts each item regardless of its type or internal nesting",
        "map([type, length])",
        [[["array", 0], ["array", 4]]],
        inputs: [[[], [nil, false, [], %{}]]]
      ),
      test(
        "length counts array elements and object fields, and returns zero for null",
        "map(length)",
        [[2, 2, 0, 0, 0]],
        inputs: [[[nil, false], %{"a" => nil, "b" => []}, nil, [], %{}]]
      ),
      test(
        "length counts Unicode codepoints and embedded null characters",
        "map(length)",
        [[0, 3, 6, 3]],
        inputs: [["", "e\u0301🙂", "e\u0301🙂👩‍💻", "a\u0000b"]]
      ),
      test("length counts distinct fields in a constructed object", "{a:1,a:2,b:null} | length", [
        2
      ]),
      test("length gives the absolute value of a number", "map(length)", [[5, 1.5, 0, 3]],
        inputs: [[-5, -1.5, 0, 3]]
      ),
      test(
        "length preserves the exact magnitude of numeric literals",
        "(-9007199254740993 | length), (-1.0000000000000000001 | length > 1)",
        [9_007_199_254_740_993, true]
      ),
      test(
        "length handles negative infinity and NaN from arithmetic",
        "((-1e308)*1e308 | length > 1e308), (0*(1e308*1e308) | length)",
        [true, nil]
      ),
      test("length raises jq's error for a boolean", "length", [],
        inputs: [true],
        status: 5,
        stderr: "jq: error (at <stdin>:1): boolean (true) has no length\n"
      ),
      test(
        "length errors are catchable as values",
        "try length catch .",
        ["boolean (false) has no length"],
        inputs: [false]
      ),
      test(
        "an unchanged computed magnitude can retain its path",
        "((1+1) | path(length)), (try (2 | path(length)) catch .)",
        [[], "Invalid path expression with result 2"]
      ),
      test(
        "a caller can shadow length by defining the same arity",
        "def length: 9; [length, .]",
        [[9, [1, 2]]],
        inputs: [[1, 2]]
      )
    ]
  end

  defp type_cases do
    [
      test(
        "type recognizes all JSON value kinds",
        "map(type)",
        [["number", "boolean", "array", "object", "null", "string", "boolean"]],
        inputs: [[0, false, [], %{}, nil, "hello", true]]
      ),
      test(
        "type recognizes numeric literals and computed numbers",
        "[1.25, (1 + 2), (1e308*1e308), (0*(1e308*1e308))] | map(type)",
        [["number", "number", "number", "number"]]
      ),
      test(
        "type works on constructed objects and arrays",
        "{x:1} as $doc | [($doc | type), ([.a] | type)]",
        [["object", "array"]]
      ),
      test(
        "type can select paths during recursive descent",
        ~S'[path(.. | select(type == "number"))]',
        [[["a", 0], ["a", 2, "b"]]],
        inputs: [%{"a" => [1, false, %{"b" => 2}], "z" => nil}]
      ),
      test(
        "type produces a new string even when it equals the input",
        "try path(type) catch .",
        [~S'Invalid path expression with result "string"'],
        inputs: ["string"]
      ),
      test(
        "a user definition of type can be passed as a filter",
        ~S'def type: "custom"; map(type)',
        [["custom", "custom"]],
        inputs: [[1, false]]
      )
    ]
  end

  defp keys_cases do
    [
      test(
        "object keys are ordered across runs with long shared prefixes",
        ~S'{"prefix9":null,"prefix6":{},"prefix3":0,"prefix8":[],"prefix0":true,"prefix7":false,"prefix2":1,"prefix5":"","prefix4":0,"prefix1":0,"prefix":0,"prefix\u0000":0} | keys',
        [
          [
            "prefix",
            "prefix\0",
            "prefix0",
            "prefix1",
            "prefix2",
            "prefix3",
            "prefix4",
            "prefix5",
            "prefix6",
            "prefix7",
            "prefix8",
            "prefix9"
          ]
        ]
      ),
      test(
        "keys keeps every field name across several native sort runs",
        ~S'{"😀":0,"z":1,"é":2,"":3,"a":4,"z\u0000":5,"b":6,"e\u0301":7,"A":8,"æ":9,"B":10} | keys',
        [["", "A", "B", "a", "b", "e\u0301", "z", "z\0", "æ", "é", "😀"]]
      ),
      test(
        "sorted keys compare ASCII and multibyte names regardless of their values",
        ~S'{"é": null, a: [false]} | keys',
        [["a", "é"]]
      ),
      test(
        "keys yields every array index, including positions containing null",
        "keys",
        [[0, 1, 2]],
        inputs: [[1, nil, false]]
      ),
      test(
        "array keys and keys_unsorted enumerate the same positions regardless of element type",
        "[keys, keys_unsorted]",
        [[[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]], [[], []]],
        inputs: [[nil, %{}, [], false, "é", 2.5], []]
      ),
      test("keys returns an empty array for either empty container", "keys", [[], []],
        inputs: [[], %{}]
      ),
      test(
        "keys sorts object fields independently of their insertion order",
        "{z:0,abc:1,abcd:2,Foo:3} | keys",
        [["Foo", "abc", "abcd", "z"]]
      ),
      test(
        "keys uses Unicode codepoint order without normalization",
        "keys",
        [["\u0000", "A", "e\u0301", "z", "å", "é", "𐀀", "💡", "😀"]],
        inputs: [
          %{
            "z" => 0,
            "é" => 1,
            "💡" => 2,
            "e\u0301" => 3,
            "😀" => 4,
            "å" => 5,
            "\u0000" => 6,
            "A" => 7,
            "𐀀" => 8
          }
        ]
      ),
      test("keys keeps numeric-looking object field names as strings", "keys", [["01", "1", "2"]],
        inputs: [%{"2" => 0, "1" => 0, "01" => 0}]
      ),
      test(
        "keys indices work in arithmetic and type filters",
        "keys as $k | [($k | map(.+1)), ($k | map(type))]",
        [[[1, 2, 3], ["number", "number", "number"]]],
        inputs: [[nil, false, "x"]]
      ),
      test(
        "keys can drive dynamic access using the original container",
        "[keys[] as $key | [$key, .[$key], has($key)]]",
        [[[0, nil, true], [1, false, true]], [["a", nil, true], ["z", false, true]]],
        inputs: [[nil, false], %{"z" => false, "a" => nil}]
      ),
      test(
        "keys rejects values that are not arrays or objects",
        "map(try keys catch .)",
        [
          [
            ~S'string ("abc") has no keys',
            "null (null) has no keys",
            "boolean (false) has no keys",
            "number (2) has no keys"
          ]
        ],
        inputs: [["abc", nil, false, 2]]
      ),
      test(
        "indices and container lengths remain computed numbers in subsequent paths",
        "[length | path(length)], [keys[] | path(length)]",
        [[[]], [[], []]],
        inputs: [[1, 2]]
      ),
      test("a user-defined keys filter can shadow the builtin", "def keys: [9]; keys", [[9]],
        inputs: [%{"a" => 1}]
      )
    ]
  end

  defp has_cases do
    [
      test(
        "has finds object keys with null and false values",
        ~S'[has("a"), has("b"), has("missing")]',
        [[true, true, false]],
        inputs: [%{"a" => nil, "b" => false}]
      ),
      test(
        "has can read a dynamic key from the original object",
        "has(.key)",
        [true, false],
        inputs: [%{"key" => "a", "a" => nil}, %{"key" => "a", "b" => nil}]
      ),
      test(
        "has tests indices rather than their values",
        "[has(0), has(1), has(2), has(-1)]",
        [[true, true, false, false]],
        inputs: [[nil, false]]
      ),
      test(
        "has truncates fractional array indices toward zero",
        "[has(-1.01), has(-0.99), has(0.99), has(1.99), has(2.01)]",
        [[false, true, true, true, false]],
        inputs: [[1, 2]]
      ),
      test(
        "has returns false for oversized and nonfinite array indices",
        "[has(2147483648), has(4294967296), has(1e100), has(1e308*1e308), has(0*(1e308*1e308))]",
        [[false, false, false, false, false]],
        inputs: [[1]]
      ),
      test(
        "array has checks fractional boundaries and rejects nonfinite keys",
        "[([null,false] | [has(-1), has(-0.9999999999999999), has(0.9999999999999999), has(1.9999999999999998), has(2), has(2147483647.9999998), has(2147483648), has(nan), has(infinite), has(-infinite)]), ([] | [has(-0.5), has(0)])]",
        [[[false, true, true, true, false, false, false, false, false, false], [false, false]]]
      ),
      test("has returns false on null for every evaluated key", "[has(false,null,1,{},[])]", [
        [false, false, false, false, false]
      ]),
      test("has emits nothing if its key filter does not produce a value", "has(empty)", [],
        inputs: [[1]]
      ),
      test(
        "has evaluates its key filter even on a null input",
        ~S'try has(error("key")) catch .',
        ["key"]
      ),
      test(
        "has can produce earlier results before an invalid key type",
        ~S'try has("a",1,"b") catch .',
        [true, "Cannot check whether object has a number key"],
        inputs: [%{"a" => nil, "b" => true}]
      ),
      test(
        "has reports incompatible container and key types",
        ~S'map(try has("0") catch .)',
        [
          [
            "Cannot check whether array has a string key",
            "Cannot check whether string has a string key",
            "Cannot check whether number has a string key",
            "Cannot check whether boolean has a string key"
          ]
        ],
        inputs: [[[1], "x", 0, false]]
      ),
      test(
        "has handles an embedded null character in an object key",
        ~S'has("\u0000")',
        [true],
        inputs: [%{"\u0000" => nil}]
      ),
      test("has can be used as a map callback", ~S'map(has("id"))', [[true, false, false]],
        inputs: [[%{"id" => nil}, %{"other" => true}, nil]]
      ),
      test(
        "has and type can choose paths without changing their input",
        ~S'[path(.. | select(type == "object" and has("id")))]',
        [[[], ["rows", 0]]],
        inputs: [%{"id" => nil, "rows" => [%{"id" => false}, %{"other" => 1}]}]
      ),
      test(
        "has consumes keys from the shared input cursor",
        "([1,2] | [has(inputs)]), [inputs]",
        [[true, false, true], []],
        inputs: [0, 2, 1],
        null_input: true
      ),
      test("a user-defined has filter can shadow the builtin", "def has(k): k; has(2)", [2],
        inputs: [%{}]
      )
    ]
  end

  defp select_cases do
    [
      test(
        "select emits the original input when the predicate succeeds",
        ~S'.[] | select(.id == "second")',
        [%{"id" => "second", "val" => 2}],
        inputs: [[%{"id" => "first", "val" => 1}, %{"id" => "second", "val" => 2}]]
      ),
      test(
        "select treats only false and null as falsy",
        ~S'[select(false, null, 0, "", [], {}, true)]',
        [[3, 3, 3, 3, 3]],
        inputs: [3]
      ),
      test("select can emit a null input", "select(true)", [nil]),
      test("select emits nothing when its predicate yields nothing", "select(empty)", [],
        inputs: [3]
      ),
      test(
        "select and its continuation share inputs between predicate results",
        "(select(inputs) | [., input]), .",
        [["root", 10], ["root", 20], "root"],
        inputs: ["root", false, 0, 10, nil, "", 20]
      ),
      test(
        "select emits earlier matches before a later predicate error",
        ~S'try select(false, true, error("predicate")) catch .',
        [7, "predicate"],
        inputs: [7]
      ),
      test(
        "select keeps the selected location when computing a path",
        "[path(.. | select(. == true))]",
        [[["a", 0], ["b"]]],
        inputs: [%{"a" => [true, false, 1], "b" => true}]
      ),
      test(
        "select resolves filter arguments and variables from their lexical scopes",
        "2 as $min | def above: . >= $min; def keep(f): select(f); [.[] | keep(above)]",
        [[2, 3]],
        inputs: [[0, 1, 2, 3]]
      ),
      test(
        "a custom select definition leaves the condition in recurse unchanged",
        ~S'def select(f): "custom"; [select(empty), recurse(if .==3 then 2 else empty end; false)]',
        [["custom", 3]],
        inputs: [3]
      )
    ]
  end

  defp map_cases do
    [
      test(
        "map visits overwritten object keys in insertion order and shares the input cursor",
        "({z:1,a:2,z:3} | map(.,input)), [inputs]",
        [[3, 8, 2, 9], [10]],
        inputs: [0, 8, 9, 10]
      ),
      test("map transforms each array element", "map(.+1)", [[2, 3, 4]], inputs: [[1, 2, 3]]),
      test(
        "map collects object values in insertion order",
        "{z: 2, a: 1} | map(. * 2)",
        [[4, 2]]
      ),
      test(
        "map collects every result in element order",
        "map(., .+10, null, false)",
        [[1, 11, nil, false, 2, 12, nil, false]],
        inputs: [[1, 2]]
      ),
      test("map can filter elements with select", "map(select(. >= 2))", [[5, 3, 7]],
        inputs: [[1, 5, 3, 0, 7]]
      ),
      test(
        "map distinguishes a missing optional result from an emitted null",
        "map(.x?)",
        [[2, nil]],
        inputs: [[1, %{"x" => 2}, %{}]]
      ),
      test("map yields an empty array when every callback is empty", "map(empty)", [[]],
        inputs: [[1, 2]]
      ),
      test(
        "map does not run its callback for empty containers",
        ~S'map(error("callback"))',
        [[], []],
        inputs: [[], %{}]
      ),
      test(
        "nested map callbacks receive the elements of each inner array",
        "map(map(.+1))",
        [[[2, 3], [], [4]]],
        inputs: [[[1, 2], [], [3]]]
      ),
      test(
        "map reevaluates caller filters on each value",
        "4 as $offset | def transform(f): map(f); transform(.+$offset)",
        [[5, 7]],
        inputs: [[1, 3]]
      ),
      test(
        "a map callback error discards the partial array",
        ~S'try map(if . == 2 then error("callback") else .+1 end) catch .',
        ["callback"],
        inputs: [[1, 2, 3]]
      ),
      test(
        "map rejects scalar inputs using iteration errors",
        "map(.)",
        [],
        inputs: [nil],
        status: 5,
        stderr: "jq: error (at <stdin>:1): Cannot iterate over null (null)\n"
      ),
      test(
        "map's callback shares one input cursor across all elements",
        "([0,0] | map(inputs)), [inputs]",
        [[1, 2, 3, 4], []],
        inputs: [1, 2, 3, 4],
        null_input: true
      ),
      test("a custom map definition shadows the builtin", "def map(f): f; map(.+1)", [5],
        inputs: [4]
      )
    ]
  end

  defp map_values_cases do
    [
      test(
        "map_values transforms array elements and object values in their original shape",
        "map_values(.+1)",
        [[2, 3], %{"a" => 2, "b" => 3}],
        inputs: [[1, 2], %{"a" => 1, "b" => 2}]
      ),
      test(
        "map_values uses only the first result for each entry",
        "map_values(.+1, .+100)",
        [[2, 3], %{"a" => 2, "b" => 3}],
        inputs: [[1, 2], %{"a" => 1, "b" => 2}]
      ),
      test(
        "map_values stops evaluating the callback after the first result",
        ~S'map_values(select(. == 1, true, error("later")))',
        [[1, 2]],
        inputs: [[1, 2]]
      ),
      test(
        "map_values preserves false and null results",
        "map_values(if . == 1 then false else null end)",
        [[false, nil], %{"a" => false, "b" => nil}],
        inputs: [[1, 2], %{"a" => 1, "b" => 2}]
      ),
      test(
        "map_values deletes empty array entries without shifting pending indices",
        "map_values(select(. % 2 == 0))",
        [[2, 4]],
        inputs: [[1, 2, 3, 4, 5]]
      ),
      test(
        "later map_values updates use original indices after multiple deferred deletions",
        ~S'map_values(if . == "drop" then empty else [.,input] end), [inputs]',
        [[["second", 11], ["fourth", 22]], [99]],
        inputs: [["drop", "second", "drop", "fourth"], 11, 22, 99]
      ),
      test(
        "map_values drops empty object entries and keeps the order of surviving fields",
        "{z: 1, b: false, a: 2, y: null} | map_values(. // empty) | [.[]]",
        [[1, 2]]
      ),
      test(
        "map_values can delete all entries while preserving the container type",
        "map_values(empty)",
        [[], %{}],
        inputs: [[1, 2], %{"a" => 1}]
      ),
      test(
        "map_values leaves empty containers unchanged without running the callback",
        ~S'map_values(error("callback"))',
        [[], %{}],
        inputs: [[], %{}]
      ),
      test(
        "map_values can run assignments on each value",
        "map_values(.n += 1)",
        [[%{"n" => 3}, %{"n" => 4}]],
        inputs: [[%{"n" => 2}, %{"n" => 3}]]
      ),
      test(
        "map_values discards updates when a later entry fails before producing a value",
        ~S'try map_values(if . == 2 then error("callback") else .+1 end) catch .',
        ["callback"],
        inputs: [[1, 2, 3]]
      ),
      test(
        "map_values rejects a scalar input before running the callback",
        ~S'try map_values(error("callback")) catch .',
        [~S'Cannot iterate over string ("text")'],
        inputs: ["text"]
      ),
      test(
        "map_values consumes only the requested result per entry from the shared cursor",
        "([0,0,0] | map_values(inputs)), [inputs]",
        [[1, 2, 3], [4]],
        inputs: [1, 2, 3, 4],
        null_input: true
      ),
      test(
        "map_values defers deletion and keeps false and null first results",
        ~S'map_values(if . == "drop" then empty else (input, error("skipped")) end), [inputs]',
        [[false, nil], [9]],
        inputs: [["keep", "drop", "keep"], false, nil, 9]
      ),
      test(
        "map_values is rejected as a path expression like update assignment",
        "try path(.a | map_values(.)) catch .",
        ["Invalid path expression near attempt to access element 0 of [[1,2],[]]"],
        inputs: [%{"a" => [1, 2]}]
      ),
      test(
        "an update callback tracks the surrounding path even for optional access",
        "try path(map_values(.a?)) catch .",
        [~S'Invalid path expression near attempt to access element "a" of 1'],
        inputs: [[1, 2]]
      ),
      test(
        "a select callback suspends path tracking while evaluating its predicate",
        "try path(map_values(select(.a?))) catch .",
        ["Invalid path expression near attempt to access element 0 of [[1,2],[[0],[1]]]"],
        inputs: [[1, 2]]
      ),
      test(
        "a custom map_values definition shadows the builtin",
        "def map_values(f): f; map_values(.+1)",
        [5],
        inputs: [4]
      )
    ]
  end

  defp recursion_cases do
    [
      test(
        "recursive descent visits parents before their children in depth-first order",
        "[..]",
        [[%{"a" => [1, %{"b" => 2}], "z" => 3}, [1, %{"b" => 2}], 1, %{"b" => 2}, 2, 3]],
        inputs: [%{"a" => [1, %{"b" => 2}], "z" => 3}]
      ),
      test(
        "recurse without arguments visits scalar roots and empty containers",
        "[recurse]",
        [[nil], [false], ["a"], [[]], [%{}]],
        inputs: [nil, false, "a", [], %{}]
      ),
      test(
        "recursive descent preserves the order of constructed object fields",
        "{z: [1], a: {y: 2, b: 3}} | [..]",
        [[%{"z" => [1], "a" => %{"y" => 2, "b" => 3}}, [1], 1, %{"y" => 2, "b" => 3}, 2, 3]]
      ),
      test(
        "recursive descent works alongside decimals and quoted dot keys",
        ~S'[(..), .5, .[".."]]',
        [[%{".." => 1}, 1, 0.5, 1]],
        inputs: [%{".." => 1}]
      ),
      test(
        "recursive descent can take a field accessor for each value",
        "[...name?]",
        [["root", "child"]],
        inputs: [%{"name" => "root", "a" => [%{"name" => "child"}]}]
      ),
      test(
        "recursive descent reports the path of each node",
        "[path(..)]",
        [[[], ["a"], ["a", 0], ["a", 0, "b"], ["a", 1]]],
        inputs: [%{"a" => [%{"b" => 1}, []]}]
      ),
      test(
        "recursive descent can supply targets to update assignment",
        "(.. | if . == 2 then . else empty end) |= . * 10",
        [[1, [20, %{"n" => 20}]]],
        inputs: [[1, [2, %{"n" => 2}]]]
      ),
      test(
        "recursive descent paths can supply targets to delpaths",
        "delpaths([path(.. | if . == null then . else empty end)])",
        [[%{"keep" => [1]}, 2]],
        inputs: [[nil, %{"drop" => nil, "keep" => [1, nil]}, 2]]
      ),
      test(
        "a zero-argument recurse definition shadows the recursive descent token",
        "def recurse: 99; [.., recurse]",
        [[99, 99]],
        inputs: [[1, 2]]
      ),
      test(
        "a one-argument recurse definition leaves zero-argument descent available",
        "def recurse(f): 99; [.., recurse(empty)]",
        [[[1, 2], 1, 2, 99]],
        inputs: [[1, 2]]
      ),
      test(
        "recurse follows the branches produced by its step filter",
        "[recurse(.children[]) | .name]",
        [["root", "a", "a1", "b"]],
        inputs: [
          %{
            "name" => "root",
            "children" => [
              %{"name" => "a", "children" => [%{"name" => "a1", "children" => []}]},
              %{"name" => "b", "children" => []}
            ]
          }
        ]
      ),
      test(
        "custom recursion exhausts a child's subtree before its next sibling",
        "[recurse(if . < 2 then .+1, .+2 else empty end)]",
        [[0, 1, 2, 3, 2]],
        inputs: [0]
      ),
      test("an empty step leaves only the root", "recurse(empty)", [0], inputs: [0]),
      test(
        "taking the recursion root leaves the step's input unread",
        "first(recurse(input)), [inputs]",
        [0, [1, 2]],
        inputs: [0, 1, 2]
      ),
      test(
        "recurse checks a condition on each generated value",
        "[recurse(. * .; . < 20)]",
        [[2, 4, 16]],
        inputs: [2]
      ),
      test(
        "a false or empty condition on children still leaves the root",
        "[recurse(.[]?; false)], [recurse(.[]?; empty)]",
        [[[1, 2]], [[1, 2]]],
        inputs: [[1, 2]]
      ),
      test(
        "a condition can emit more than one truthy result for the same child",
        "[recurse(.[]?; (false, 0, true))]",
        [[[1, 2], 1, 1, 2, 2]],
        inputs: [[1, 2]]
      ),
      test(
        "a child rejected by the condition has no recursive descendants",
        "[recurse(if . < 5 then .+1, .+3 else empty end; . != 2 and . < 5)]",
        [[0, 1, 4, 3, 4]],
        inputs: [0]
      ),
      test(
        "step and condition filters can use caller variables and parameters",
        "2 as $step | def visit(f; cond): recurse(f; cond); [visit(.+$step; .<7)]",
        [[1, 3, 5]],
        inputs: [1]
      ),
      test(
        "path tracks the chosen children through a recurse condition",
        "[path(recurse(.children[]; .value != 2))]",
        [[[], ["children", 1]]],
        inputs: [
          %{"children" => [%{"value" => 2, "children" => []}, %{"value" => 3, "children" => []}]}
        ]
      ),
      test(
        "transformed recursion results are rejected as paths",
        "try path(recurse(.+1; .<3)) catch .",
        [[], "Invalid path expression with result 2"],
        inputs: [1]
      ),
      test(
        "a step error is raised after previously visited nodes",
        ~S'try recurse(if . < 2 then .+1 else error("step") end) catch .',
        [1, 2, "step"],
        inputs: [1]
      ),
      test(
        "a condition error is raised after previously visited nodes",
        ~S'try recurse(.[]?; if . == 2 then error("condition") else true end) catch .',
        [[1, 2], 1, "condition"],
        inputs: [[1, 2]]
      ),
      test(
        "optional recurse preserves values emitted before a step error",
        ~S'(recurse(if . < 2 then .+1 else error("step") end))?, 9',
        [1, 2, 9],
        inputs: [1]
      ),
      test(
        "recurse steps and conditions consume the same cursor",
        "recurse(inputs; . < inputs)",
        [nil, 2, 4],
        inputs: [2, 3, 4, 5, 6, 4],
        null_input: true
      )
    ]
  end

  defp path_cases do
    [
      test(
        "path result validation keeps identity and rejects changed values",
        ~S'[path(.a | .), (try path(.a | . + 1) catch .), path(.missing)]',
        [[["a"], "Invalid path expression with result 4", ["missing"]]],
        inputs: [%{"a" => 3}]
      ),
      test(
        "short decimal selectors truncate toward zero and preserve the original path spelling",
        ~S'. as $root | [([0.3,0.8,1.8,-0.3,-1.8,2147483647.5,-2147483649.75] | map(. as $key | $root.row[$key])), path(.row[0.3] as $v | .row[0.8] | $v), (try path(.row[0.3] as $v | .row[1.8] | $v) catch .)]',
        [
          [
            [[1, 2], [1, 2], [1, 2], [1, 2], [3], nil, nil],
            ["row", 0.8],
            "Invalid path expression with result [1,2]"
          ]
        ],
        inputs: [%{"row" => [[1, 2], [1, 2], [3]]}]
      ),
      test(
        "computed keys and getpath preserve navigation while equal array children retain their provenance",
        ~s'[path(.doc[getpath(["key"])].tail), path(.doc | getpath(["value","tail"])), (try path(.row[0] as $v | .row[1] | $v) catch .), path(.row[0] as $v | .row[0] | $v)]',
        [
          [
            ["doc", "value", "tail"],
            ["doc", "value", "tail"],
            "Invalid path expression with result [1,2]",
            ["row", 0]
          ]
        ],
        inputs: [
          %{"key" => "value", "doc" => %{"value" => %{"tail" => 7}}, "row" => [[1, 2], [1, 2]]}
        ]
      ),
      test("the root path is an empty array", "path(.)", [[]], inputs: [42]),
      test("an exact path is emitted even when the fields are missing", "path(.a[0].b)", [
        ["a", 0, "b"]
      ]),
      test("path emits a result for every computed index", "path(.a[0,2])", [["a", 0], ["a", 2]]),
      test(
        "indexed scans preserve nulls, paths and bindings used after lookup",
        "[[range(0;length) as $i | .[$i]], [.[range(length)]?], [path(.[range(length)])], [range(0;length) as $i | [$i, .[$i]]]]",
        [[[1, nil, 3], [1, nil, 3], [[0], [1], [2]], [[0, 1], [1, nil], [2, 3]]]],
        inputs: [[1, nil, 3]]
      ),
      test(
        "repeated reads normalize signed and exceptional indices while paths retain selectors",
        "[range(0;101)] | [[.[64,32,99,-101,-102,65.9,-1.8,2147483648,nan]], [path(.[64.7,-1.8,111])]]",
        [[[64, 32, 99, 0, nil, 65, 100, nil, nil], [[64.7], [-1.8], [111]]]]
      ),
      test(
        "path preserves negative indices and slice bounds",
        "path(.a[-1], .a[1:])",
        [["a", -1], ["a", %{"start" => 1, "end" => nil}]],
        inputs: [%{"a" => [1, 2]}]
      ),
      test(
        "path tracks object and array keys in iteration order",
        "{z: [4], a: [9]} | path(.[][])",
        [["z", 0], ["a", 0]]
      ),
      test("path skips missing iteration results", "path(.missing[]?)", [], inputs: [%{}]),
      test(
        "conditions and computed keys use an independent path context",
        "path(.a[path(.key)[0]] | if . > 2 then . else empty end)",
        [["a", "key"]],
        inputs: [%{"a" => %{"key" => 3}, "key" => true}]
      ),
      test(
        "path can traverse descendants through a recursive filter",
        "def descend: ., (.[]? | descend); [path(descend)]",
        [[[], ["a"], ["a", 0], ["a", 0, "b"]]],
        inputs: [%{"a" => [%{"b" => 1}]}]
      ),
      test(
        "path reports results produced before a later path error",
        "try path(.a, 1) catch .",
        [["a"], "Invalid path expression with result 1"],
        inputs: [%{"a" => 1}]
      ),
      test(
        "nested path returns a value and restores the enclosing path context",
        "try path(path(.a)) catch .",
        [~S'Invalid path expression with result ["a"]'],
        inputs: [%{"a" => 1}]
      ),
      test(
        "a variable bound to the same location retains the path",
        "path(.a as $v | .a | $v)",
        [["a"]],
        inputs: [%{"a" => [1, 2], "b" => [1, 2]}]
      ),
      test(
        "equal values at distinct input locations do not share a path",
        "try path(.a as $v | .b | $v) catch .",
        ["Invalid path expression with result [1,2]"],
        inputs: [%{"a" => [1, 2], "b" => [1, 2]}]
      ),
      test(
        "user-defined filters can shadow the path builtin",
        "def path(f): f | [., .]; path(.a)",
        [[5, 5]],
        inputs: [%{"a" => 5}]
      )
    ]
  end

  defp getpath_cases do
    [
      test(
        "path errors enforce the depth and array write limits",
        ~S'[(try getpath([range(10001)]) catch .), (try delpaths([[range(10001)]]) catch .), (try setpath([536870912]; 0) catch .), (try setpath([nan]; 0) catch .)]',
        [
          [
            "Path too deep",
            "Path too deep",
            "Array index too large",
            "Cannot set array element at NaN index"
          ]
        ]
      ),
      test("getpath returns null for missing nested paths", "getpath([\"a\",0,\"b\"])", [nil]),
      test(
        "getpath accepts multiple paths generated by one filter",
        "getpath([\"a\",\"b\"], [\"a\",\"c\"])",
        [0, 1],
        inputs: [%{"a" => %{"b" => 0, "c" => 1}}]
      ),
      test("an empty path selects the original input", "getpath([])", [%{"a" => 1}],
        inputs: [%{"a" => 1}]
      ),
      test("getpath accepts paths produced by path", "getpath(path(.rows[] | .n))", [2, 3],
        inputs: [%{"rows" => [%{"n" => 2}, %{"n" => 3}]}]
      ),
      test(
        "getpath can supply positions to a path expression",
        "path(.a | getpath([-1]))",
        [["a", -1]],
        inputs: [%{"a" => [1, 2]}]
      ),
      test(
        "getpath can supply the target of an update",
        "getpath([\"rows\",1,\"n\"]) |= . + 4",
        [%{"rows" => [%{"n" => 2}, %{"n" => 7}]}],
        inputs: [%{"rows" => [%{"n" => 2}, %{"n" => 3}]}]
      ),
      test("getpath slices Unicode strings by codepoint", "getpath([{start:1,end:3}])", ["🙂a"],
        inputs: ["e🙂abc"]
      ),
      test(
        "explicit slice bounds support fractional starts and ends",
        "getpath([{start:-2.6,end:3.3}])",
        [[2, 3, 4]],
        inputs: [[1, 2, 3, 4]]
      ),
      test(
        "an array path component finds matching subsequences in an array",
        "getpath([[1,2]])",
        [[0, 2]],
        inputs: [[1, 2, 1, 2]]
      ),
      test(
        "malformed slice objects are rejected for arrays",
        "try getpath([{start:1}]) catch .",
        ["Array/string slice indices must be integers"],
        inputs: [[1, 2]]
      ),
      test("getpath rejects a non-array path", "try getpath(\"a\") catch .", [
        "Path must be specified as an array"
      ]),
      test(
        "getpath reports invalid traversal of an existing scalar",
        "try getpath([\"a\",0]) catch .",
        ["Cannot index number with number (0)"],
        inputs: [%{"a" => 2}]
      )
    ]
  end

  defp setpath_cases do
    [
      test(
        "setpath replaces the middle slice and preserves the surrounding values",
        ~S'[getpath([{start:1,end:2}]), setpath([{start:1,end:2}]; ["x","y"])]',
        [[["middle"], [nil, "x", "y", false]]],
        inputs: [[nil, "middle", false]]
      ),
      test(
        "setpath creates missing objects and arrays and fills gaps with null",
        "setpath([\"a\",2,\"b\"];1)",
        [%{"a" => [nil, nil, %{"b" => 1}]}]
      ),
      test("an empty path replaces the root", "setpath([]; \"new\")", ["new"], inputs: [[1, 2]]),
      test("setpath can use a negative array index", "setpath([-1];8)", [[1, 8]],
        inputs: [[1, 2]]
      ),
      test(
        "setpath rejects an out-of-bounds negative array index",
        "try setpath([-3];8) catch .",
        ["Out of bounds negative array index"],
        inputs: [[1, 2]]
      ),
      test(
        "setpath arguments run rightmost first and each pair starts from the root",
        "setpath(([\"a\"],[\"b\"]);(1,2))",
        [%{"a" => 1}, %{"b" => 1}, %{"a" => 2}, %{"b" => 2}]
      ),
      test(
        "both setpath arguments can read the original input",
        "setpath([.key]; .source)",
        [%{"key" => "a", "source" => 7, "a" => 7}],
        inputs: [%{"key" => "a", "source" => 7}]
      ),
      test(
        "setpath arguments share the input cursor",
        "setpath(inputs; inputs)",
        [%{"a" => 20}, %{"b" => 20}],
        inputs: [20, ["a"], ["b"]],
        null_input: true
      ),
      test("an empty setpath value skips its path filter", ~S'setpath(error("path"); empty)', []),
      test(
        "setpath can write a slice produced by path",
        "setpath(path(.[1:3]); [8])",
        [[1, 8, 4]],
        inputs: [[1, 2, 3, 4]]
      ),
      test(
        "setpath rejects string slice updates",
        "try setpath([{start:0,end:2}]; \"x\") catch .",
        ["Cannot update string slices"],
        inputs: ["abc"]
      ),
      test(
        "setpath rejects array search patterns as destinations",
        "try setpath([[1]];2) catch .",
        ["Cannot update field at array index of array"],
        inputs: [[1, 2]]
      ),
      test("setpath rejects a non-array path", "try setpath(false;1) catch .", [
        "Path must be specified as an array"
      ])
    ]
  end

  defp delpaths_cases do
    [
      test(
        "delpaths keeps parent removals and original array slots when a mixed batch is reversed",
        ~S"""
        . as $root
        | [["data","drop","leaf"],["rows",1],["rows",-1,"drop"],
           ["data","drop"],["rows",2,"drop"],["rows",1]] as $batch
        | ($batch, ($batch | reverse)) as $paths
        | $root | delpaths($paths)
        """,
        List.duplicate(
          %{
            "data" => %{"keep" => nil, "other" => 3},
            "rows" => [
              %{"id" => "first", "drop" => 0},
              %{"id" => "third", "keep" => 2},
              %{"id" => "last"}
            ],
            "side" => true
          },
          2
        ),
        inputs: [
          %{
            "data" => %{"drop" => %{"leaf" => 1}, "keep" => nil, "other" => 3},
            "rows" => [
              %{"id" => "first", "drop" => 0},
              %{"id" => "gone"},
              %{"id" => "third", "keep" => 2, "drop" => 7},
              %{"id" => "last", "drop" => 5}
            ],
            "side" => true
          }
        ]
      ),
      test(
        "delpaths removes nested keys while preserving siblings",
        "delpaths([[\"a\",\"b\"]])",
        [%{"a" => %{}, "x" => %{"y" => 2}}],
        inputs: [%{"a" => %{"b" => 1}, "x" => %{"y" => 2}}]
      ),
      test(
        "delpaths applies duplicate and negative array indices together",
        "delpaths([[3],[1],[1],[-2]])",
        [[0, 2, 4]],
        inputs: [[0, 1, 2, 3, 4]]
      ),
      test(
        "delpaths preserves fields while removing and editing original array slots",
        ~S'delpaths([["rows",0],["rows",-2],["rows",1,"note"],["rows",-1,"note"]])',
        [%{"rows" => [%{"name" => "Ada"}, %{}], "meta" => 1}],
        inputs: [
          %{"rows" => [0, %{"name" => "Ada", "note" => nil}, 2, %{"note" => nil}], "meta" => 1}
        ]
      ),
      test(
        "deleting a parent covers its descendant even with equivalent numeric keys",
        "delpaths([[0,\"x\"],[0.0]])",
        [[2]],
        inputs: [[1, 2]]
      ),
      test(
        "delpaths can delete multiple generated paths at once",
        "delpaths([path(.[] | if . == null then . else empty end)])",
        [[1, 2]],
        inputs: [[nil, 1, nil, 2]]
      ),
      test(
        "delpaths accepts the slice objects emitted by path",
        "delpaths([path(.[1:3])])",
        [[1, 4]],
        inputs: [[1, 2, 3, 4]]
      ),
      test(
        "delpaths unions overlapping slices and aliased indices",
        "delpaths([[{start:1,end:4}],[{start:3,end:-1}],[-1],[6]])",
        [[0]],
        inputs: [[0, 1, 2, 3, 4, 5, 6]]
      ),
      test(
        "delpaths clips, rounds, and defaults slice bounds",
        "delpaths([[{start:-100,end:2.2}],[{start:1.5,end:-2.5}]]), " <>
          "delpaths([[{start:null,end:0}],[{start:3,end:2}]]), " <>
          "delpaths([[{start:null,end:-4}],[{start:-2,end:null}]])",
        [[5, 6], [0, 1, 2, 3, 4, 5, 6], [3, 4]],
        inputs: [[0, 1, 2, 3, 4, 5, 6]]
      ),
      test(
        "delpaths applies nested slice edits before removing terminal array slots",
        "delpaths([[{start:2,end:5},1],[-1],[5]])",
        [[0, 1, 2, 4, 5]],
        inputs: [[0, 1, 2, 3, 4, 5, 6]]
      ),
      test(
        "delpaths sorts alias groups and resolves child indices after each group",
        "delpaths([[2,1],[-1,0]]), delpaths([[-1,0],[2,0]]), delpaths([[2],[-1,0]])",
        [[[0, 1, 2], [3, 4, 5], [7]], [[0, 1, 2], [3, 4, 5], [8]], [[0, 1, 2], [3, 4, 5]]],
        inputs: [[[0, 1, 2], [3, 4, 5], [6, 7, 8]]]
      ),
      test(
        "delpaths defers terminal slots until both nested alias groups finish",
        "delpaths([[1,1],[0],[-1,0]])",
        [[[7, 9]]],
        inputs: [[10, [6, 7, 8, 9]]]
      ),
      test(
        "delpaths writes nested fractional slices back into the enclosing array",
        "delpaths([[{start:0.5,end:1.5},1]]), delpaths([[{start:-2.5,end:-1.5},1]])",
        [[0, 2], [0, 2]],
        inputs: [[0, 1, 2]]
      ),
      test(
        "delpaths sorts interleaved field, alias, and negative slice paths",
        ~S'delpaths([["rows",1,1],["numbers",{start:-2.5,end:-1.5},1],["rows",0],["rows",-1,0]])',
        [%{"rows" => [[7, 9]], "keep" => true, "numbers" => [0, 2]}],
        inputs: [%{"rows" => [10, [6, 7, 8, 9]], "keep" => true, "numbers" => [0, 1, 2]}]
      ),
      test(
        "delpaths rounds negative bounds after adding the array length",
        "delpaths([[{start:-1e-20,end:null}]]), delpaths([[{start:-100.25,end:-0.75}]])",
        [[0, 1, 2], []],
        inputs: [[0, 1, 2]]
      ),
      test(
        "delpaths handles NaN selectors alongside ordered indices",
        "delpaths([[nan],[2],[0]])",
        [[1]],
        inputs: [[0, 1, 2]]
      ),
      test(
        "IEEE path keys order NaN before infinities and finite numbers",
        ~S'[[infinite,"positive"],[nan,"first"],[3/2,"finite"],[nan,"second"],[-infinite,"negative"],[-1/2,"negative finite"]]' <>
          " | sort | map(.[1])",
        [["first", "second", "negative", "negative finite", "finite", "positive"]]
      ),
      test(
        "delpaths applies nested alias edits with IEEE selectors in the batch",
        "delpaths([[1,1],[nan],[0],[infinite],[-1,0],[-infinite]])",
        [[[]], [[]], [[7]], [[7, 9]], [[7, 9, 10, 11]]],
        inputs: [
          [10, []],
          [10, [6]],
          [10, [6, 7]],
          [10, [6, 7, 8, 9]],
          [10, [6, 7, 8, 9, 10, 11]]
        ]
      ),
      test(
        "delpaths applies signed alias edits and preserves siblings on both sides",
        ~S'. as $case | .array | delpaths([[$case.position,nan,0],[$case.position,1],[$case.from_end,0]])',
        [
          [[1, 3]],
          ["left", [7, 9], %{"keep" => true}, nil],
          [false, "left", [7, 9]],
          [nil, 1, [7, 9, 10, 11], 3, 4],
          [0, 1, [], 3, 4, 5]
        ],
        inputs: [
          %{"array" => [[0, 1, 2, 3]], "position" => 0, "from_end" => -1},
          %{
            "array" => ["left", [6, 7, 8, 9], %{"keep" => true}, nil],
            "position" => 1,
            "from_end" => -3
          },
          %{"array" => [false, "left", [6, 7, 8, 9]], "position" => 2, "from_end" => -1},
          %{"array" => [nil, 1, [6, 7, 8, 9, 10, 11], 3, 4], "position" => 2, "from_end" => -3},
          %{"array" => [0, 1, [6], 3, 4, 5], "position" => 2, "from_end" => -4}
        ]
      ),
      test(
        "delpaths applies interleaved signed aliases to multiple slots with mixed nested paths",
        ~S"""
        delpaths([
          [3,"rows",1,"drop"], [1,"meta","gone"], [-2,"rows",0],
          [1,"rows",1,"drop"], [-4,"rows",0], [3,"meta","gone"],
          [-2,"meta","absent"], [-4,"rows",1,"drop"], [{start:nan,end:-infinite}]
        ])
        """,
        [
          [
            %{"keep" => "left"},
            %{"rows" => [%{"id" => "b"}, %{"id" => "c"}], "meta" => %{"stay" => 1}},
            [10, 11],
            %{"rows" => [%{"id" => "e", "drop" => 5}, %{"id" => "f"}], "meta" => %{"stay" => 2}},
            nil
          ]
        ],
        inputs: [
          [
            %{"keep" => "left"},
            %{
              "rows" => [
                %{"id" => "a", "drop" => 1},
                %{"id" => "b", "drop" => 2},
                %{"id" => "c", "drop" => 3}
              ],
              "meta" => %{"gone" => true, "stay" => 1}
            },
            [10, 11],
            %{
              "rows" => [
                %{"id" => "d", "drop" => 4},
                %{"id" => "e", "drop" => 5},
                %{"id" => "f", "drop" => 6}
              ],
              "meta" => %{"gone" => true, "stay" => 2}
            },
            nil
          ]
        ]
      ),
      test(
        "delpaths applies signed aliases at the beginning, middle, and end of one array",
        ~S'delpaths([[4,0,"deep","remove"],[0,0,"deep","remove"],[-3,0],[-5,0],[2,0,"deep","remove"],[-1,0]])',
        [
          [
            [%{"deep" => %{"keep" => 1}}],
            "left",
            [%{"deep" => %{"keep" => 2}}],
            %{"keep" => "right"},
            [%{"deep" => %{"keep" => 3}}]
          ]
        ],
        inputs: [
          [
            [0, %{"deep" => %{"keep" => 1, "remove" => 0}}],
            "left",
            [0, %{"deep" => %{"keep" => 2, "remove" => 0}}],
            %{"keep" => "right"},
            [0, %{"deep" => %{"keep" => 3, "remove" => 0}}]
          ]
        ]
      ),
      test(
        "delpaths applies both signed aliases in every ordering of an IEEE batch",
        ~S"""
        def permutations:
          if length == 0 then []
          else
            . as $items
            | range(length) as $i
            | ($items[:$i] + $items[$i+1:] | permutations) as $rest
            | [$items[$i]] + $rest
          end;
        . as $array
        | [[-3,(1/2)],[2,1],[-1,0],[0,1]]
        | permutations as $paths
        | $array | delpaths($paths)
        """,
        List.duplicate([[1, 3], %{"keep" => true}, [11, 13]], 24),
        inputs: [[[0, 1, 2, 3], %{"keep" => true}, [10, 11, 12, 13]]]
      ),
      test(
        "delpaths groups three signed aliases in rotated and reversed IEEE batches",
        ~S"""
        . as $array
        | [
            [4,1], [-3,0], [0,nan,0], [2,infinite,0], [-5,(1/2)],
            [2,1], [-1,0], [0,1], [4,-infinite,0], [2,1]
          ] as $paths
        | range($paths | length) as $offset
        | ($paths[$offset:] + $paths[:$offset]) as $batch
        | ($batch, ($batch | reverse)) as $request
        | $array | delpaths($request)
        """,
        List.duplicate(
          [[1, 3, 4], "keep", [11, 13, 14], %{"untouched" => true}, [21, 23, 24]],
          20
        ),
        inputs: [
          [
            [0, 1, 2, 3, 4],
            "keep",
            [10, 11, 12, 13, 14],
            %{"untouched" => true},
            [20, 21, 22, 23, 24]
          ]
        ]
      ),
      test(
        "delpaths applies fractional alias edits while preserving the remaining parent slots",
        "delpaths([[0,1],[-1/2,0],[nan,0]])",
        [[[7, 9], [10], 11], [[], 5], [[7, 9, 10]]],
        inputs: [[[6, 7, 8, 9], [10], 11], [[], 5], [[6, 7, 8, 9, 10]]]
      ),
      test(
        "delpaths defaults NaN slice bounds and clips infinite bounds",
        "delpaths([[{start:-infinite,end:nan}]]), delpaths([[{start:1,end:infinite}]])",
        [[], [], [], [0], [], [0], [], [0]],
        inputs: [[], [0], [0, 1, 2, 3], [0, 1, 2, 3, 4, 5]]
      ),
      test(
        "delpaths writes an IEEE slice edit back before applying terminal selectors",
        "delpaths([[{start:nan,end:infinite},1],[2],[nan]])",
        [[], [0], [0], [0, 2], [0, 2], [0, 2, 4, 5]],
        inputs: [[], [0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 1, 2, 3, 4, 5]]
      ),
      test(
        "an empty path array keeps the root and a root path deletes it",
        "delpaths([]), delpaths([[]])",
        [6, nil],
        inputs: [6]
      ),
      test(
        "an absent intermediate field leaves the root usable as the same path",
        "path(delpaths([[\"missing\",\"x\"]]))",
        [[]],
        inputs: [%{}]
      ),
      test("delpaths rejects a non-array collection", "try delpaths(0) catch .", [
        "Paths must be specified as an array"
      ]),
      test(
        "delpaths validates all entries even when the root is selected",
        "try delpaths([[],false]) catch .",
        ["Path must be specified as array, not boolean"]
      ),
      test(
        "delpaths reports an invalid array index type",
        "try delpaths([[true]]) catch .",
        ["Cannot delete boolean element of array"],
        inputs: [[1, 2]]
      ),
      test(
        "delpaths reports an invalid object key type",
        "try delpaths([[null]]) catch .",
        ["Cannot delete null field of object"],
        inputs: [%{}]
      )
    ]
  end

  defp compound_assignment_cases do
    [
      test(
        "nested field updates keep sibling fields and create records from null",
        ".items[].n += 1",
        [%{"keep" => false, "items" => [%{"n" => 1}, %{"n" => 4, "a" => true}]}],
        inputs: [%{"keep" => false, "items" => [nil, %{"n" => 3, "a" => true}]}]
      ),
      test(
        "mapping a field update converts a nested result and keeps the enclosing record",
        ".items |= map(.n |= {old: .})",
        [%{"items" => [%{"n" => %{"old" => 1}}, %{"n" => %{"old" => nil}}], "keep" => 7}],
        inputs: [%{"items" => [%{"n" => 1}, %{}], "keep" => 7}]
      ),
      test(
        "mapped updates preserve field order and create missing fields on null",
        "[{z:1,n:2,a:3}, null, {x:0}] | map(.n += 1) | map([keys_unsorted, .n])",
        [[[["z", "n", "a"], 3], [["n"], 1], [["x", "n"], 1]]]
      ),
      test(
        "a failed mapped update discards earlier results and leaves the next input unread",
        "(try map(.n += 1) catch .), [inputs]",
        [~S'Cannot index boolean with string ("n")', [4, 5]],
        inputs: [[%{"n" => 2}, false, 3], 4, 5]
      ),
      test(
        "compound right-hand branches share input and each starts at the original root",
        "input | (((.a,.b,.b) += (input,input)), [inputs])",
        [%{"a" => 3, "b" => 14}, %{"a" => 4, "b" => 16}, [9]],
        inputs: [%{"a" => 1, "b" => 10}, 2, 3, 9],
        null_input: true
      ),
      test(
        "addition assignment can create and increment fields",
        "(.count, .missing)+=2",
        [%{"count" => 6, "missing" => 2}],
        inputs: [%{"count" => 4}]
      ),
      test("subtraction assignment keeps the target as the left operand", ".n-=3", [%{"n" => -1}],
        inputs: [%{"n" => 2}]
      ),
      test(
        "multiplication assignment updates nested paths",
        ".items[].n*=3",
        [%{"items" => [%{"n" => 6}, %{"n" => 12}]}],
        inputs: [%{"items" => [%{"n" => 2}, %{"n" => 4}]}]
      ),
      test("division assignment supports fractions", ".n/=4", [%{"n" => 1.75}],
        inputs: [%{"n" => 7}]
      ),
      test("remainder assignment reuses jq's arithmetic rules", ".n%=3", [%{"n" => -2}],
        inputs: [%{"n" => -8}]
      ),
      test(
        "alternative assignment updates missing, null, and false targets",
        "(.missing,.nil,.no,.yes,.zero,.list)//=7",
        [%{"missing" => 7, "nil" => 7, "no" => 7, "yes" => true, "zero" => 0, "list" => []}],
        inputs: [%{"nil" => nil, "no" => false, "yes" => true, "zero" => 0, "list" => []}]
      ),
      test(
        "alternative assignment can store a false or null replacement",
        "(.a //= false), (.a //= null)",
        [%{"a" => false}, %{"a" => nil}]
      ),
      test("arithmetic assignment can replace the root", ". += 2", [10], inputs: [8]),
      test(
        "addition assignment supports strings and arrays",
        "(.s += \"!\") | .a += [3]",
        [%{"s" => "hi!", "a" => [1, 2, 3]}],
        inputs: [%{"s" => "hi", "a" => [1, 2]}]
      ),
      test(
        "subtraction assignment removes matching array elements",
        ".a -= [2]",
        [%{"a" => [1, 3]}],
        inputs: [%{"a" => [1, 2, 3, 2]}]
      ),
      test(
        "multiplication assignment recursively merges objects",
        ".a *= {nested:{right:2}}",
        [%{"a" => %{"nested" => %{"left" => 1, "right" => 2}}}],
        inputs: [%{"a" => %{"nested" => %{"left" => 1}}}]
      ),
      test("division assignment splits strings", ~S'.s /= ","', [%{"s" => ["a", "b"]}],
        inputs: [%{"s" => "a,b"}]
      ),
      test(
        "arithmetic assignment runs the right side on the original input",
        "(.a,.b) += .a",
        [%{"a" => 4, "b" => 5}],
        inputs: [%{"a" => 2, "b" => 3}]
      ),
      test(
        "alternative assignment runs the right side on the original input",
        ".item.value //= .fallback",
        [%{"item" => %{"value" => 3, "fallback" => 5}, "fallback" => 3}],
        inputs: [%{"item" => %{"value" => false, "fallback" => 5}, "fallback" => 3}]
      ),
      test("repeated paths read the latest target value", "(.a,.a) += 1", [%{"a" => 4}],
        inputs: [%{"a" => 2}]
      ),
      test(
        "each arithmetic operand starts from the original document",
        "(.a,.b) *= (2,3)",
        [%{"a" => 2, "b" => 8}, %{"a" => 3, "b" => 12}],
        inputs: [%{"a" => 1, "b" => 4}]
      ),
      test(
        "alternative assignment emits each operand branch for mixed targets",
        "(.a,.b) //= (1,2)",
        [%{"a" => 5, "b" => 1}, %{"a" => 5, "b" => 2}],
        inputs: [%{"a" => 5, "b" => false}]
      ),
      test(
        "alternative assignment repeats the original input for truthy targets",
        ".a //= (1,2)",
        [%{"a" => ""}, %{"a" => ""}],
        inputs: [%{"a" => ""}]
      ),
      test(
        "empty arithmetic operands skip the entire assignment",
        "(.a += empty), .",
        [%{"a" => 3}],
        inputs: [%{"a" => 3}]
      ),
      test(
        "empty alternative operands skip the entire assignment on truthy targets",
        ".a //= empty",
        [],
        inputs: [%{"a" => true}]
      ),
      test("an empty operand skips evaluation of the target", ~S'error("target") += empty', []),
      test(
        "an empty target leaves the document intact for each operand",
        "empty -= (1,2)",
        [3, 3],
        inputs: [3]
      ),
      test("optional targets skip invalid input types", ".count? += 1", [false], inputs: [false]),
      test(
        "alternative assignment evaluates a failing right side on a truthy target",
        ~S'try (.a //= error("rhs")) catch .',
        ["rhs"],
        inputs: [%{"a" => true}]
      ),
      test(
        "an arithmetic operand stream can emit before a later error",
        ~S'try (.a += (1,error("later"))) catch .',
        [%{"a" => 4}, "later"],
        inputs: [%{"a" => 3}]
      ),
      test(
        "an alternative operand stream can emit before a later error",
        ~S'try (.a //= (1,error("later"))) catch .',
        [%{"a" => true}, "later"],
        inputs: [%{"a" => true}]
      ),
      test(
        "division assignment surfaces division by zero",
        "try (.n /= 0) catch .",
        ["number (9) and number (0) cannot be divided because the divisor is zero"],
        inputs: [%{"n" => 9}]
      ),
      test(
        "remainder assignment surfaces division by zero",
        "try (.n %= 0) catch .",
        ["number (9) and number (0) cannot be divided (remainder) because the divisor is zero"],
        inputs: [%{"n" => 9}]
      ),
      test(
        "compound assignment has the same precedence as plain assignment",
        "(.n %= 2+2), (.a //= .b // 7)",
        [%{"a" => false, "b" => 5, "n" => 1}, %{"a" => 5, "b" => 5, "n" => 9}],
        inputs: [%{"a" => false, "b" => 5, "n" => 9}]
      ),
      test(
        "a compound operand can contain another assignment in parentheses",
        ".a += (.n += 1 | .n)",
        [%{"a" => 6, "n" => 3}],
        inputs: [%{"a" => 2, "n" => 3}]
      ),
      test(
        "the right side reads inputs before the target and shares its cursor",
        "[10,20] | .[inputs] += inputs",
        [[11, 21]],
        inputs: [1, 0, 1],
        null_input: true
      ),
      test(
        "compound assignment respects caller bindings and filter arguments",
        "2 as $n | def adjust(target; operand): target += operand; adjust(.a; .step + $n)",
        [%{"a" => 9, "step" => 3}],
        inputs: [%{"a" => 4, "step" => 3}]
      ),
      test(
        "a compound assignment result is invalid as a path",
        "try ((.a += .b) = 7) catch .",
        [~S'Invalid path expression near attempt to access element 0 of [{"a":5,"b":5},[]]'],
        inputs: [%{"a" => 0, "b" => 5}]
      ),
      test(
        "a compound target rejects a nested update even if the value stays the same",
        "try ((.a |= .) += 2) catch .",
        [~S'Invalid path expression near attempt to access element 0 of [{"a":1},[]]'],
        inputs: [%{"a" => 1}]
      ),
      test(
        "a compound target rejects a nested deletion before applying it",
        "try ((.a |= empty) //= 2) catch .",
        [~S'Invalid path expression near attempt to access element 0 of [{"a":1},[["a"]]]'],
        inputs: [%{"a" => 1}]
      )
    ]
  end

  defp assignment_cases do
    [
      test(
        "plain assignment walks multiple array targets including a signed alias",
        ~S'((.[0], .[2], .[-4]) = "written"), .',
        [["written", 1, "written", 3], [0, 1, 2, 3]],
        inputs: [[0, 1, 2, 3]]
      ),
      test(
        "plain assignment reads its right side from the original input",
        ".a = .b",
        [
          %{"a" => 20, "b" => 20}
        ],
        inputs: [%{"a" => %{"b" => 10}, "b" => 20}]
      ),
      test(
        "plain assignment leaves sibling output branches on the original input",
        "(.a.b = 3), .",
        [%{"a" => %{"b" => 3}}, %{"a" => %{"b" => 1}}],
        inputs: [%{"a" => %{"b" => 1}}]
      ),
      test("plain assignment creates missing containers and fills gaps with null", ".a[2].b=1", [
        %{"a" => [nil, nil, %{"b" => 1}]}
      ]),
      test("plain assignment replaces the root for every right-hand result", ". = (1,2)", [1, 2]),
      test("each assignment value is applied to every target on a fresh input", "(.a,.b)=(1,2)", [
        %{"a" => 1, "b" => 1},
        %{"a" => 2, "b" => 2}
      ]),
      test(
        "a comma outside assignment separates independent filters",
        ".a, .b = 3",
        [
          1,
          %{"a" => 1, "b" => 3}
        ],
        inputs: [%{"a" => 1, "b" => 2}]
      ),
      test("plain assignment with an empty value stream yields nothing", ".a = empty", []),
      test("plain assignment skips its target when the right side is empty", "1 = empty", []),
      test("an empty target yields the original input for each value", "empty = (1,2)", [4, 4],
        inputs: [4]
      ),
      test(
        "assignment binds more tightly than alternative",
        "(.a = null // .b), (.a = (.b // 7))",
        [
          %{"a" => nil, "b" => false},
          %{"a" => 7, "b" => false}
        ],
        inputs: [%{"a" => 1, "b" => false}]
      ),
      test(
        "assignment can target a pipeline with computed keys",
        "(.rows[] | .[.key]) = 0",
        [
          %{"rows" => [%{"key" => "a", "a" => 0}, %{"key" => "b", "b" => 0}]}
        ],
        inputs: [%{"rows" => [%{"key" => "a", "a" => 1}, %{"key" => "b", "b" => 2}]}]
      ),
      test("assignment accepts more than one computed key", ".[\"a\", \"b\"] = 0", [
        %{"a" => 0, "b" => 0}
      ]),
      test(
        "a computed key runs on the same input as its container expression",
        ".a[.index] = 0",
        [%{"a" => [1, 0], "index" => 1}],
        inputs: [%{"a" => [1, 2], "index" => 1}]
      ),
      test(
        "a function can supply the assignment paths",
        "def target: .rows[].n; target = 0",
        [
          %{"rows" => [%{"n" => 0}, %{"n" => 0}]}
        ],
        inputs: [%{"rows" => [%{"n" => 1}, %{}]}]
      ),
      test("assigning an array slice can change its length", ".[1:3] = [9]", [[0, 9, 3]],
        inputs: [[0, 1, 2, 3]]
      ),
      test(
        "assigning a negative out-of-bounds index fails",
        "try (.[-3] = 0) catch .",
        [
          "Out of bounds negative array index"
        ],
        inputs: [[1, 2]]
      ),
      test(
        "a computed value is rejected as an assignment path",
        "try ((.a | 1) = 3) catch .",
        [
          "Invalid path expression with result 1"
        ],
        inputs: [%{"a" => 1}]
      ),
      test(
        "direct optional access still rejects a value outside the path",
        "try ((1 | .a?) = 2) catch .",
        [
          "Invalid path expression near attempt to access element \"a\" of 1"
        ]
      ),
      test(
        "plain assignment can emit before a later right-hand error",
        ~S'try (.a = (1, error("later"))) catch .',
        [%{"a" => 1}, "later"]
      ),
      test(
        "plain assignment streams all values from inputs",
        "{} | .a = inputs",
        [
          %{"a" => 1},
          %{"a" => 2},
          %{"a" => 3}
        ],
        inputs: [1, 2, 3],
        null_input: true
      )
    ]
  end

  defp update_assignment_cases do
    [
      test(
        "array field updates delete just the selected field and only read first results",
        ~S'(.items[].n |= if . == 0 then empty else (input, error("later")) end), [inputs]',
        [%{"items" => [%{"id" => 1}, %{"n" => false}, %{"n" => nil}, %{"n" => 3}]}, [4]],
        inputs: [%{"items" => [%{"n" => 0, "id" => 1}, %{"n" => 2}, %{}, nil]}, false, nil, 3, 4]
      ),
      test(
        "an invalid array field stops before its update reads the next input",
        "(try (.items[].n |= input) catch .), [inputs]",
        [~S'Cannot index boolean with string ("n")', [5, 6]],
        inputs: [%{"items" => [%{"n" => 1}, false, %{"n" => 3}]}, 4, 5, 6]
      ),
      test(
        "each compound array update branch starts from the saved document",
        "(.items[].n += (input,input)), [inputs]",
        [
          %{"items" => [%{"n" => 3}, %{"n" => 6}]},
          %{"items" => [%{"n" => 4}, %{"n" => 7}]},
          [9]
        ],
        inputs: [%{"items" => [%{"n" => 1}, %{"n" => 4}]}, 2, 3, 9]
      ),
      test(
        "an aliased update reads the earlier write before applying deferred deletions",
        ~S'((.[0], .[1], .[-2]) |= (if . == "first" then empty elif . == "second" then input else . end)), [inputs]',
        [["new", "third"], ["unread"]],
        inputs: [["first", "second", "third"], "new", "unread"]
      ),
      test(
        "a mixed-path update writes the first input and leaves the next value unread",
        "(.rows[-1].status |= (input,input)), [inputs]",
        [%{"rows" => [%{"status" => "keep"}, %{"status" => "new"}]}, ["unread"]],
        inputs: [%{"rows" => [%{"status" => "keep"}, %{"status" => "old"}]}, "new", "unread"]
      ),
      test(
        "updates thread the shared cursor across earlier writes and a deferred deletion",
        "((.a, .b, .c) |= if . == 0 then empty else input end), [inputs]",
        [%{"a" => 100, "c" => 200}, [300]],
        inputs: [%{"a" => 1, "b" => 0, "c" => 1}, 100, 200, 300]
      ),
      test(
        "update assignment reads its right side from the target",
        ".a |= .b",
        [
          %{"a" => 10, "b" => 20}
        ],
        inputs: [%{"a" => %{"b" => 10}, "b" => 20}]
      ),
      test("update assignment can replace the whole input", ". |= . + 1", [3], inputs: [2]),
      test("update assignment deletes the root by replacing it with null", ". |= empty", [nil],
        inputs: [2]
      ),
      test(
        "update assignment transforms every selected array element",
        ".rows[].n |= . + 1",
        [
          %{"rows" => [%{"n" => 2}, %{"n" => 1}]}
        ],
        inputs: [%{"rows" => [%{"n" => 1}, %{}]}]
      ),
      test(
        "update assignment preserves object iteration order after adding fields",
        "{z:1,a:2} | .m = 3 | .[] |= . + 10 | [.[]]",
        [
          [11, 12, 13]
        ]
      ),
      test(
        "overlapping updates read the modified value for the next path",
        "(.a, .a) |= . + 1",
        [
          %{"a" => 3}
        ],
        inputs: [%{"a" => 1}]
      ),
      test(
        "update assignment takes only the first result",
        "(.a,.b) |= (., . + 100)",
        [
          %{"a" => 1, "b" => 2}
        ],
        inputs: [%{"a" => 1, "b" => 2}]
      ),
      test(
        "an error after the first update result is never evaluated",
        ~S'.a |= (0, error("later"))',
        [%{"a" => 0}]
      ),
      test(
        "a failed update discards changes to earlier paths",
        ~S'try ((.a,.b) |= if . then .+1 else error("failed") end) catch .',
        [
          "failed"
        ],
        inputs: [%{"a" => 1, "b" => false}]
      ),
      test(
        "updates can delete multiple array indices without shifting references",
        "(.[-1], .[1]) |= empty",
        [
          [0, 2]
        ],
        inputs: [[0, 1, 2, 3]]
      ),
      test(
        "updates can delete nested object keys and array indices together",
        "(.a[0].x, .a[1], .b) |= empty",
        [
          %{"a" => [%{"y" => 2}, 7]}
        ],
        inputs: [%{"a" => [%{"x" => 1, "y" => 2}, 6, 7], "b" => true}]
      ),
      test("deleting a missing nested path leaves its parent absent", ".a.b |= empty", [%{}],
        inputs: [%{}]
      ),
      test(
        "deferred deletion wins over a later write inside the deleted path",
        "(.a, .a.x) |= if (.x? // false) then empty else 10 end",
        [%{}],
        inputs: [%{"a" => %{"x" => 1}}]
      ),
      test(
        "negative indices are resolved after slice replacement",
        "(.[1:2], .[-1]) |= if (.[0]? // false) then [7,8] else . + 1 end",
        [[1, 7, 8, 4]],
        inputs: [[1, 2, 3]]
      ),
      test("empty update deletes an array slice", "(.[0], .[2:4]) |= empty", [[1, 4]],
        inputs: [[0, 1, 2, 3, 4]]
      ),
      test(
        "assigning a string slice reports jq's runtime error",
        ~S'try (.[1:2] = "x") catch .',
        [
          "Cannot update string slices"
        ],
        inputs: ["abc"]
      ),
      test(
        "a slice only accepts an array replacement",
        "try (.[1:2] |= 0) catch .",
        [
          "A slice of an array can only be assigned another array"
        ],
        inputs: [[1, 2]]
      ),
      test(
        "a conditional can choose which paths to update",
        "(.[] | if . > 1 then . else empty end) |= . * 2",
        [
          [1, 4, 6]
        ],
        inputs: [[1, 2, 3]]
      ),
      test(
        "optional targets skip invalid types",
        "(.a[]?, .b) |= . + 1",
        [
          %{"a" => false, "b" => 4}
        ],
        inputs: [%{"a" => false, "b" => 3}]
      ),
      test(
        "update branches use the caller's variables and a shared input cursor",
        "10 as $n | (({a: 0, b: 0} | (.a,.b) |= (inputs + $n)), [inputs])",
        [
          %{"a" => 11, "b" => 12},
          [3]
        ],
        inputs: [1, 2, 3],
        null_input: true
      )
    ]
  end

  defp reduce_cases do
    [
      test("reduce emits the final accumulated value", "reduce .[] as $x (0; .+$x)", [6],
        inputs: [[1, 2, 3]]
      ),
      test(
        "reduce initializes and generates from the original input",
        "reduce .items[] as $x (.base; .+$x)",
        [15],
        inputs: [%{"base" => 10, "items" => [2, 3]}]
      ),
      test(
        "reduce emits every initial value when the generator is empty",
        "reduce empty as $x (1, 2; .+$x)",
        [1, 2]
      ),
      test(
        "an empty initializer does not evaluate the generator",
        ~S'reduce error("unexpected") as $x (empty; .+$x)',
        []
      ),
      test(
        "reduce starts a new generator for each initial value",
        "reduce (1, 2) as $x (1, 2; .+$x)",
        [4, 5]
      ),
      test(
        "reduce moves the original input into its first generator run",
        "reduce . as $x (1, .base; [$x, .])",
        [[%{"base" => 10}, 1], [nil, 10]],
        inputs: [%{"base" => 10}]
      ),
      test(
        "a later reduce generator run can fail after the first result",
        "reduce .[] as $x (1, 2; .+$x)",
        [4],
        inputs: [[1, 2]],
        status: 5,
        stderr: "jq: error (at <stdin>:1): Cannot iterate over null (null)\n"
      ),
      test(
        "the last result of an update becomes the next accumulator",
        "reduce (1, 2) as $x (0; .+$x, .+$x+10)",
        [23]
      ),
      test("an empty update clears the accumulator", "reduce (1, 2) as $x (10; empty)", [nil]),
      test(
        "reduce and foreach keep the last update and clear state after an empty update",
        "[(reduce (1,2,3) as $x (10; if $x == 2 then empty else [.,$x], $x end)), [foreach (1,2,3) as $x (10; if $x == 2 then empty else [.,$x], $x end; .)]]",
        [[3, [[10, 1], 1, [nil, 3], 3]]]
      ),
      test(
        "reduce continues with null after an empty update",
        "reduce (1, 2, 3) as $x (0; if $x == 2 then empty else .+$x end)",
        [3]
      ),
      test(
        "a reducer's binding shadows the outer variable only in its body",
        "100 as $x | [(reduce .[] as $x ($x; .+$x)), $x]",
        [[103, 100]],
        inputs: [[1, 2]]
      ),
      test(
        "reduce supports user-defined filters in the generator and update",
        "def items: .items[]; def plus($x): .+$x; reduce items as $x (.base; plus($x))",
        [9],
        inputs: [%{"base" => 2, "items" => [3, 4]}]
      ),
      test(
        "reduce initializer and generator consume the same cursor",
        "reduce inputs as $x (inputs; .+$x)",
        [6],
        inputs: [0, 1, 2, 3]
      ),
      test(
        "reduce update and generator consume the same cursor",
        "reduce inputs as $x (0; .+$x + ([inputs] | .[0] // 0)), .",
        [3, 0],
        inputs: [0, 1, 2, 3]
      ),
      test(
        "reduce does not emit a partial result on an update error",
        "reduce (1, 0) as $x (10; ./$x)",
        [],
        status: 5,
        stderr:
          "jq: error (at <stdin>:1): number (10) and number (0) cannot be divided because the divisor is zero\n"
      )
    ]
  end

  defp foreach_cases do
    [
      test(
        "a nested reduce keeps the foreach accumulator for later update results",
        "foreach (1,2) as $x (10; (reduce (2,3) as $y (.; .+$x+$y)), .+$x; [$x,.])",
        [[1, 17], [1, 11], [2, 20], [2, 13]],
        inputs: [0]
      ),
      test(
        "foreach implicitly emits each updated accumulator",
        "foreach .[] as $x (0; .+$x)",
        [1, 3, 6],
        inputs: [[1, 2, 3]]
      ),
      test(
        "foreach extract can read the generator value and updated accumulator",
        "foreach .[] as $x (0; .+1; {index: ., $x})",
        [%{"index" => 1, "x" => "a"}, %{"index" => 2, "x" => "b"}],
        inputs: [["a", "b"]]
      ),
      test(
        "foreach emits nothing for an empty generator",
        "foreach empty as $x (1, 2; .+$x)",
        []
      ),
      test(
        "foreach runs the generator on the original input for each initializer",
        "foreach .[] as $x (1, 2; .+$x)",
        [2, 4, 3, 5],
        inputs: [[1, 2]]
      ),
      test(
        "foreach extracts each update result and keeps the last as state",
        "foreach (1, 2) as $x (0; .+$x, .+$x+10; [$x, .])",
        [[1, 1], [1, 11], [2, 13], [2, 23]]
      ),
      test(
        "an empty update skips extract and clears state for the next item",
        "foreach (1, 2, 3) as $x (0; if $x == 2 then empty else .+$x end; [$x, .])",
        [[1, 1], [3, 3]]
      ),
      test(
        "an empty extract preserves the updated state",
        "foreach (1, 2, 3) as $x (0; .+$x; if $x == 2 then empty else [$x, .] end)",
        [[1, 1], [3, 6]]
      ),
      test(
        "foreach yields all extract results before the next item",
        "foreach (1, 2) as $x (0; .+$x; ., .+10)",
        [1, 11, 3, 13]
      ),
      test(
        "a nested reduce uses its own accumulator and sees the outer binding",
        "foreach .[] as $row (0; .+1; {index: ., sum: reduce $row[] as $x (0; .+$x)})",
        [%{"index" => 1, "sum" => 3}, %{"index" => 2, "sum" => 0}, %{"index" => 3, "sum" => 4}],
        inputs: [[[1, 2], [], [4]]]
      ),
      test(
        "foreach extract can consume inputs from the shared cursor",
        "foreach inputs as $x (0; .+$x; [$x, ., [inputs]]), .",
        [[1, 1, [2, 3]], 0],
        inputs: [0, 1, 2, 3]
      ),
      test(
        "foreach can emit results before the generator fails",
        "try (foreach (1, 2/0) as $x (0; .+$x)) catch .",
        [1, "number (2) and number (0) cannot be divided because the divisor is zero"]
      ),
      test(
        "foreach supports optional extraction without losing the accumulator",
        "foreach (1, 0, 2) as $x (0; .+$x; (1/$x)?, .)",
        [1, 1, 1, 0.5, 3]
      ),
      test(
        "foreach restores the caller's binding when streaming intermediate results",
        "9 as $x | foreach (1, 2) as $x (0; .+$x; [$x, .]) | [$x, .]",
        [[9, [1, 1]], [9, [2, 3]]]
      ),
      test("foreach works as an arithmetic operand", "2 * foreach (1, 2) as $x (0; .+$x)", [2, 6])
    ]
  end

  defp binding_cases do
    [
      test(
        "a binding retains the original input",
        ".a + .b as $sum | [$sum, .a, .b]",
        [[5, 2, 3]],
        inputs: [%{"a" => 2, "b" => 3}]
      ),
      test(
        "each generated binding runs its body on the original input",
        ".items[] as $item | [$item, .name]",
        [[1, "source"], [2, "source"]],
        inputs: [%{"items" => [1, 2], "name" => "source"}]
      ),
      test(
        "empty bindings skip the body and false and null bind normally",
        "[(empty as $x | $x), ((false, null) as $x | $x)]",
        [[false, nil]]
      ),
      test(
        "binding shadowing stays within its scope",
        "1 as $x | [(2 as $x | $x), $x, (($x+2) as $x | $x), $x]",
        [[2, 1, 3, 1]]
      ),
      test(
        "a binding may source its value from the left pipeline",
        ".outer | .a as $a | [$a, .b]",
        [[1, 2]],
        inputs: [%{"outer" => %{"a" => 1, "b" => 2}}]
      ),
      test(
        "a binding after a comma applies to the right generator",
        "1, 2 as $x | $x, .",
        [1, 2, 0],
        inputs: [0]
      ),
      test(
        "bindings consume inputs once per generated value",
        "inputs as $x | [$x, .]",
        [[1, 0], [2, 0]],
        inputs: [0, 1, 2]
      ),
      test(
        "nested binding bodies restore outer scope after consuming inputs",
        ~S'. as $x | (inputs as $x | ("inner" as $y | [$x, $y, .])), [$x, .]',
        [[1, "inner", "root"], [2, "inner", "root"], ["root", "root"]],
        inputs: ["root", 1, 2]
      ),
      test(
        "variables can supply keys, object shorthand and array positions",
        ~S'.key as $key | .index as $index | .obj[$key] as $x | {$x, $key: .items[$index]}',
        [%{"x" => 5, "y" => 8}],
        inputs: [%{"key" => "y", "index" => -1, "obj" => %{"y" => 5}, "items" => [7, 8]}]
      ),
      test(
        "dynamic object keys can pair the current input with a variable value",
        ~S'1 as $x | "a" | {(.): $x}',
        [%{"a" => 1}]
      ),
      test(
        "fallback expressions resume in their own lexical scope",
        ~S'1 as $x | ((2 as $x | false) // $x), $x',
        [1, 1]
      ),
      test(
        "an error unwinds inner bindings before running catch",
        ~S'1 as $x | try (2 as $x | error($x)) catch [$x, .]',
        [[1, 2]]
      )
    ]
  end

  defp definition_cases do
    [
      test(
        "a definition and its filter argument retain different lexical bindings",
        "1 as $x | def body(f): [$x, (9 as $x | f)]; 2 as $x | body($x)",
        [[1, 2]]
      ),
      test(
        "a zero-argument filter uses the input at the call site",
        "def increment: .+1; [increment, 10 | increment]",
        [[2, 11]]
      ),
      test(
        "function bodies may emit multiple results and use earlier definitions",
        "def inc: .+1; def f: inc, inc | inc; [f]",
        [[2, 2]]
      ),
      test(
        "function signatures are resolved by name and arity",
        "def f: 1; def f(a): f, a; def f(a;b): [a,b]; [f, f(2), f(3;4)]",
        [[1, 1, 2, [3, 4]]]
      ),
      test(
        "a declaration in a group shadows a function only inside that group",
        "def f: 1; [(def f: 2; f), f]",
        [[2, 1]]
      ),
      test(
        "calls in earlier definitions use the earlier binding after redefinition",
        "def f: 1; def saved: f; def f: 2; [saved, f]",
        [[1, 2]]
      ),
      test(
        "functions capture the variables visible at their definition",
        "1 as $x | def capture: $x; 2 as $x | [capture, $x]",
        [[1, 2]]
      ),
      test(
        "filter arguments can run repeatedly with different inputs",
        "def twice(f): f | f; twice(.+1)",
        [2],
        inputs: [0]
      ),
      test(
        "filter arguments use the caller's lexical scope",
        "def f: 1; def pair(g): [g, (def f: 9; g)]; pair(f)",
        [[1, 1]]
      ),
      test(
        "functions defined inside a filter capture filter parameters",
        "def outer(f): def inner: f; inner; outer(.+1)",
        [3],
        inputs: [2]
      ),
      test(
        "value parameters are evaluated once against the call input",
        "def pair($x; f): 10 | [$x, $x, f]; pair(.+1; .+1)",
        [[1, 1, 11]],
        inputs: [0]
      ),
      test(
        "value parameters combine generating arguments in declaration order",
        "def pairs($x; $y): [$x, $y]; pairs((1, 2); (3, 4))",
        [[1, 3], [1, 4], [2, 3], [2, 4]]
      ),
      test(
        "filter arguments need not be evaluated when the body skips them",
        "def ignore(f): .; ignore(inputs)",
        [0, 1, 2],
        inputs: [0, 1, 2]
      ),
      test(
        "user definitions can shadow a builtin by arity",
        "def inputs: 9; def error($x): $x; [inputs, error(8)]",
        [[9, 8]]
      ),
      test(
        "recursive filters retain their own definition",
        "def fact: if . <= 1 then 1 else . * ((. - 1) | fact) end; fact",
        [1, 120],
        inputs: [0, 5]
      ),
      test(
        "errors during calls unwind to the catch filter's scope",
        "1 as $x | def fail($x): error($x); try fail(2) catch [$x, .]",
        [[1, 2]]
      ),
      test("unused definition bodies do not need to resolve", "def unused: $not_in_scope; .", [7],
        inputs: [7]
      )
    ]
  end

  defp alternative_cases do
    [
      test(
        "alternative defaults on null, false, and an empty stream",
        ~S'[null // 1, false // 2, empty // 3, 0 // 4, "" // 5, [] // 6, {} // 7]',
        [[1, 2, 3, 0, "", [], %{}]]
      ),
      test(
        "alternative emits all truthy results from the left filter in order",
        "(false, 0, null, 1, empty, false, 2) // 9",
        [0, 1, 2]
      ),
      test(
        "a fallback emits every result including null and false",
        "(false, null) // (false, null, 8)",
        [false, nil, 8]
      ),
      test(
        "comma and pipe bind less tightly than the alternative",
        "[(false, null, 1) // 42, ((false, null, 1) | . // 42), false, null // 9]",
        [[1, 42, 42, 1, false, 9]]
      ),
      test(
        "alternative precedence distinguishes division, comparisons, and booleans",
        "[6/2//9, null//(8/4), false or false // 2, true // false and false, 1 > 2 // 3]",
        [[3, 2, 2, true, 3]]
      ),
      test(
        "alternative keeps nested fallback decisions independent",
        "((null // false), 7, (null // 8)) // 9",
        [7, 8]
      ),
      test(
        "fallback uses the original input after consuming falsey inputs",
        "inputs // .",
        ["head"],
        inputs: ["head", false, nil]
      ),
      test("a skipped fallback leaves later inputs available", "1 // inputs, .", [1, 0, 1, 2],
        inputs: [0, 2]
      ),
      test(
        "several truthy left results leave later inputs outside the cancelled fallback",
        "((false, 0, null, 1) // inputs), inputs",
        [0, 1, "first unread", "second unread"],
        inputs: ["head", "first unread", "second unread"]
      ),
      test(
        "a fallback can consume remaining inputs",
        "false // inputs, .",
        [false, nil, 1, "head"],
        inputs: ["head", false, nil, 1]
      ),
      test(
        "an error on the left propagates without evaluating the fallback",
        "1, (false, 2/0) // 9, 8",
        [1],
        status: 5,
        stderr:
          "jq: error (at <stdin>:1): number (2) and number (0) cannot be divided because the divisor is zero\n"
      ),
      test(
        "alternative fallback works inside object values",
        "{name: .name // .id, flag: .flag // false}",
        [%{"name" => "fallback", "flag" => false}, %{"name" => "Ada", "flag" => true}],
        inputs: [%{"id" => "fallback"}, %{"name" => "Ada", "flag" => true}]
      )
    ]
  end

  defp error_cases do
    [
      test(
        "catch preserves structured and falsey error payloads and receives a diagnostic for an access error",
        ~S'[try error({tag:[null,false]}) catch [type,.], try error([1,2]) catch ., try error(false) catch ., try error(null) catch ., try (false | .a) catch [type,.]]',
        [
          [
            ["object", %{"tag" => [nil, false]}],
            [1, 2],
            false,
            nil,
            ["string", ~S'Cannot index boolean with string ("a")']
          ]
        ]
      ),
      test(
        "catch receives the runtime error message and leaves successful values alone",
        "try .a catch .",
        ["Ada", ~s'Cannot index number with string ("a")', nil],
        inputs: [%{"a" => "Ada"}, 1, nil]
      ),
      test(
        "try without catch discards errors after already emitted values",
        ~S'try (1, error("oops"), 2)',
        [1]
      ),
      test(
        "a catch filter can emit multiple results and run after a partial body",
        "try (1, 2/0, 3) catch (., 4)",
        [1, "number (2) and number (0) cannot be divided because the divisor is zero", 4]
      ),
      test(
        "try does not turn false, null or empty into an error",
        "[try (false, null, empty) catch 9, try empty catch 8]",
        [[false, nil]]
      ),
      test(
        "try captures an access chain and leaves later arithmetic outside",
        ~S'try .a.b catch . + "!"',
        [~s'Cannot index boolean with string ("a")!'],
        inputs: [true]
      ),
      test(
        "an error raised in catch propagates to the enclosing try",
        ~S'try try error("original") catch error("handler") catch .',
        ["handler"]
      ),
      test(
        "try does not catch errors from downstream stages",
        ~S'try ((try 1 catch "wrong") | .a) catch .',
        [~s'Cannot index number with string ("a")']
      ),
      test(
        "an outer catch discards suspended jobs when a downstream error escapes an inner try",
        ~S'try (((try (1, 2) catch "inner") | (., error("downstream"))), "unreached") catch .',
        [1, "downstream"]
      ),
      test(
        "optional access suppresses errors before an enclosing catch",
        ~S'try .a? catch "unexpected"',
        [],
        inputs: [false]
      ),
      test(
        "try and catch share the same input cursor",
        ~S'try (inputs | if . == "bad" then error else . end) catch (., inputs), .',
        [1, "bad", 2, 3, "head"],
        inputs: ["head", 1, "bad", 2, 3]
      ),
      test(
        "error without arguments raises the current value",
        "try error catch .",
        [nil, false, [1], %{"a" => 2}],
        inputs: [nil, false, [1], %{"a" => 2}]
      ),
      test(
        "structured payloads stay intact in catch filters",
        "try error({z: 1, a: 2}) catch .[]",
        [1, 2]
      ),
      test(
        "error evaluates its argument as a filter",
        "try error((.x, .y)) catch .",
        [3],
        inputs: [%{"x" => 3, "y" => 4}]
      ),
      test(
        "try can supply a default through alternative after swallowing an error",
        "(try .a) // 5",
        [5, 0],
        inputs: [false, %{"a" => 0}]
      ),
      test("output before an uncaught runtime error", ~S'1, error("boom"), 2', [1],
        status: 5,
        stderr: "jq: error (at <stdin>:1): boom\n"
      ),
      test("an uncaught structured error reports the JSON payload", "error({z: 1, a: false})", [],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1) (not a string): {"z":1,"a":false}\n'
      ),
      test("uncaught errors preserve multiline and empty messages", "error(.message)", [],
        inputs: [%{"message" => "first\nsecond\n"}, %{"message" => ""}],
        status: 5,
        stderr: "jq: error (at <stdin>:1): first\nsecond\n\njq: error (at <stdin>:2): \n"
      )
    ]
  end

  defp boolean_cases do
    [
      test("not inverts jq truthiness", "not", [true, true, false, false, false, false, false],
        inputs: [nil, false, true, 0, "", [], %{}]
      ),
      test(
        "and and or short-circuit and return booleans",
        ~S'[false and (1/0), null and (1/0), true or (1/0), 0 or (1/0), "" and 2, {} and []]',
        [[false, false, true, true, true, true]]
      ),
      test(
        "boolean operands evaluate against the same current input",
        ".left and .right",
        [true, false],
        inputs: [%{"left" => 1, "right" => []}, %{"left" => 1, "right" => nil}]
      ),
      test(
        "boolean operators preserve the order and multiplicity of generated results",
        "[(true, false) and (false, true), (false, true) or (false, null)]",
        [[false, true, false, false, false, true]]
      ),
      test(
        "empty emits nothing on evaluated boolean branches",
        "[empty and (1/0), empty or (1/0), true and empty, false or empty, false and empty, true or empty]",
        [[false, true]]
      ),
      test(
        "and runs its right operand only after a truthy left result",
        "inputs and inputs, .",
        [false, false, true, "start"],
        inputs: ["start", false, 0, nil, 2]
      ),
      test(
        "or runs its right operand only after a falsey left result",
        "inputs or inputs, .",
        [true, false, true, "start"],
        inputs: ["start", false, 0, nil, 2]
      ),
      test(
        "and binds tighter than or and comparison binds tighter than and",
        "[true or false and false, false or 1 + 2 == 3 and 4 > 2, false or (true and false)]",
        [[true, true, false]]
      ),
      test(
        "a pipe applies not to each boolean expression result",
        "[true and true, false or false | not]",
        [[false, true]]
      ),
      test(
        "NaN is truthy before jq turns it into null at output",
        "[((1e308 * 1e308) * 0) | not, if . then 1 else 2 end]",
        [[false, 1]]
      ),
      test("a required boolean operand propagates its error", "1, true and (1 / 0)", [1],
        status: 5,
        stderr:
          "jq: error (at <stdin>:1): number (1) and number (0) cannot be divided because the divisor is zero\n"
      )
    ]
  end

  defp conditional_cases do
    [
      test(
        "conditional branches retain the original value and share the predicate's input cursor",
        ~S'if inputs then ("then", ., inputs) else ("else", .) end',
        ["else", "origin", "then", "origin", 5, 6],
        inputs: ["origin", false, 0, 5, 6]
      ),
      test(
        "if branches use jq truthiness",
        ~S'if . then "yes" else "no" end',
        ["no", "no", "yes", "yes", "yes", "yes", "yes"],
        inputs: [false, nil, true, 0, "", [], %{}]
      ),
      test(
        "the selected branch receives the original input after a condition pipeline",
        "if .gate | not then .name else .other end",
        ["Ada", "Grace"],
        inputs: [%{"gate" => false, "name" => "Ada"}, %{"gate" => [], "other" => "Grace"}]
      ),
      test(
        "an if without else returns the original value on the false branch",
        "if .test then .value end",
        [4, %{"test" => false, "value" => 7}],
        inputs: [%{"test" => true, "value" => 4}, %{"test" => false, "value" => 7}]
      ),
      test(
        "each condition result runs its selected branch on the original input",
        "if .a, .b, empty, false then .id, .a else .b, .id end",
        ["x", 1, nil, "x", nil, "x"],
        inputs: [%{"a" => 1, "b" => nil, "id" => "x"}]
      ),
      test(
        "a condition or selected branch with no results emits nothing",
        "[if empty then 1 else 2 end, if true then empty else 3 end, if false then 4 else empty end]",
        [[]]
      ),
      test(
        "only selected branches can raise errors",
        "[if false then 1/0 else 2 end, if true then 3 else 1/0 end]",
        [[2, 3]]
      ),
      test(
        "a skipped branch leaves inputs untouched",
        "if false then inputs else . end",
        [0, 1, 2],
        inputs: [0, 1, 2]
      ),
      test(
        "the condition and its branches share one input cursor",
        "if inputs then inputs else . end, .",
        ["head", nil, 2, "head"],
        inputs: ["head", false, 1, nil, 2]
      ),
      test(
        "elif conditions run only after false results and can generate branches",
        ~S'if .a then "first" elif (.b, .c) then "next" else .id end',
        ["first", "fallthrough", "next"],
        inputs: [%{"a" => 1}, %{"b" => false, "c" => true, "id" => "fallthrough"}]
      ),
      test(
        "elif can omit its final else and skip later conditions",
        "if .first then 1 elif .second then 2 elif .third then 3 end",
        [1, 2, 3, %{}],
        inputs: [%{"first" => true}, %{"second" => true}, %{"third" => true}, %{}]
      ),
      test(
        "nested if expressions work in conditions and branches",
        ~S'if (if .a then .b else false end) then (if .c then "both" else "one" end) else "none" end',
        ["both", "one", "none"],
        inputs: [%{"a" => true, "b" => true, "c" => true}, %{"a" => true, "b" => true}, %{}]
      ),
      test(
        "conditionals work inside object values and allow postfix indexing",
        ~S'{selected: if .ok then ["yes"] else ["no"] end[0], other: 3}',
        [%{"selected" => "yes", "other" => 3}, %{"selected" => "no", "other" => 3}],
        inputs: [%{"ok" => true}, %{}]
      ),
      test(
        "keywords remain valid field names",
        "{if: if .then and .end then true else false end, and: .or, not}",
        [%{"if" => true, "and" => 1, "not" => "value"}],
        inputs: [%{"then" => true, "end" => 0, "or" => 1, "not" => "value"}]
      ),
      test(
        "keywords and adjacent punctuation need no whitespace",
        "if(false)then(1)else(2)end+3",
        [5]
      ),
      test("a condition error does not select either branch", "if .a then 1 else 2 end", [],
        inputs: [0],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot index number with string ("a")\n'
      ),
      test(
        "a selected branch can fail after an earlier result",
        "if (true, false) then 1 else 1/0 end, 9",
        [1],
        status: 5,
        stderr:
          "jq: error (at <stdin>:1): number (1) and number (0) cannot be divided because the divisor is zero\n"
      ),
      test(
        "optional if catches selected branch errors",
        "[(if . then 1/0 else 2 end)?]",
        [[], [2]],
        inputs: [true, false]
      )
    ]
  end

  defp arithmetic_cases do
    [
      test(
        "adding a literal to null preserves precision while numeric addition rounds",
        "map(.v + 9007199254740993) | map(tostring)",
        [["9007199254740993", "9007199254740992"]],
        inputs: [[%{}, %{"v" => 1}]]
      ),
      test(
        "a failed array update reports the original decimal divisor",
        "try map_values(. / 0.000) catch .",
        ["number (1) and number (0.000) cannot be divided because the divisor is zero"],
        inputs: [[1, 2]]
      ),
      test(
        "array subtraction keeps exact and computed numeric comparisons separate",
        ~S'[[9007199254740992,9007199254740993,(9007199254740992+0)] - [9007199254740992,false], [9007199254740992,9007199254740993] - [(9007199254740992+0),null], ([nan,nan,0] - [nan,-0.0] | map(isnan))]',
        [[[9_007_199_254_740_993], [], [true, true]]]
      ),
      test(
        "indexed subtraction keeps all surviving duplicates in order",
        ".a - .b",
        [["β", false, "β", 2]],
        inputs: [
          %{"a" => ["β", nil, false, "x", "β", true, 2, "x"], "b" => [nil, "x", true, "x"]}
        ]
      ),
      test(
        "add reports the combined prefix and leaves later inputs unread on a type error",
        "(try add(inputs) catch .), [inputs]",
        ["array ([1,[2],3]) and boolean (false) cannot be added", [[4]]],
        inputs: [[1, [2]], nil, [], [3], false, [4]],
        null_input: true
      ),
      test(
        "array addition stops at the limit without flattening nested values",
        "add(limit(3; inputs)), [inputs]",
        [[1, 2, [3]], [[4]]],
        inputs: [[1], [], [2, [3]], [4]],
        null_input: true
      ),
      test(
        "array entries retain numeric positions and key before value",
        ~S'[{z:1,a:2},null,[3]] | to_entries | map([keys_unsorted,.key,.value])',
        [
          [
            [["key", "value"], 0, %{"z" => 1, "a" => 2}],
            [["key", "value"], 1, nil],
            [["key", "value"], 2, [3]]
          ]
        ]
      ),
      test(
        "value addition and computed negation preserve jq representations",
        ~S'[("e"+null), (null+["x"]), ("é"+"💡"), ([1,null]+[false,2]), ((0.0+0.0)|-.|tostring), ((-0.0+(-0.0))|-.|tostring), ((0*infinite)|-.|isnan), (infinite|-.|.<0)]',
        [["e", ["x"], "é💡", [1, nil, false, 2], "-0", "-0", true, true]]
      ),
      test(
        "binary operand cross products finish each left run before resuming the right",
        "((input, input) - (input, input)), [inputs]",
        [2, 7, 6, 16, [40]],
        inputs: [1, 3, 8, 4, 10, 20, 40],
        null_input: true
      ),
      test(
        "arithmetic precedence, grouping, and left association",
        "[1+2*3, (1+2)*3, 20-6-4, 20/5*3, 20%6*2, 1--2]",
        [[7, 9, 10, 12, 4, 3]]
      ),
      test(
        "arithmetic works with filters inside constructors and pipes",
        "{total: .unit * .count + .fee, other: .unit} | .total / 2",
        [13.5],
        inputs: [%{"unit" => 5, "count" => 5, "fee" => 2}]
      ),
      test(
        "negation works on selectors, groups, and generating filters",
        "[-.value, -(.value + 2), -(.value, -3), --.value]",
        [[-4, -6, -4, 3, 4]],
        inputs: [%{"value" => 4}]
      ),
      test("arithmetic combines operand outputs in jq order", "(1, 2) - (10, 20)", [
        -9,
        -8,
        -19,
        -18
      ]),
      test("both binary operands share the input cursor", "inputs - inputs, .", [2, 7, 0],
        inputs: [0, 1, 3, 8]
      ),
      test(
        "a right operand producing nothing leaves the input cursor untouched",
        "inputs + empty, .",
        [0, 1, 2],
        inputs: [0, 1, 2]
      ),
      test(
        "an empty left operand runs after the right operand consumes inputs",
        "empty + inputs, .",
        [0],
        inputs: [0, 1, 2]
      ),
      test("null is an identity for addition", "[null + [2], true + null, null + null]", [
        [[2], true, nil]
      ]),
      test(
        "strings concatenate and arrays concatenate without flattening",
        ~S'["é" + "🙂", [1, [2]] + [3, [4]]]',
        [["é🙂", [1, [2], 3, [4]]]]
      ),
      test(
        "array subtraction removes all matching values using jq equality",
        ~S'[1, 1.0, "1", {"a":[2]}, {"a":[3]}, [4,5], null] - [1, {"a":[2.0]}, [4,5]]',
        [["1", %{"a" => [3]}, nil]]
      ),
      test(
        "object addition is shallow and right-biased",
        "(. + {y: 4, settings: {b: 2}}) | .[]",
        [%{"b" => 2}, 1, 4],
        inputs: [%{"settings" => %{"a" => 1}, "z" => 1}]
      ),
      test(
        "object multiplication merges recursively in field order",
        "({z: {x: 1, y: 3}, b: 1} * {z: {a: 2, y: 4}, b: 5, q: 9}).z[]",
        [1, 4, 2]
      ),
      test(
        "string multiplication truncates positive counts and returns null for negative counts",
        ~S'["a" * 2.9, 2 * "b", "c" * 0, "d" * -0.5]',
        [["aa", "bb", "", nil]]
      ),
      test(
        "string division splits on the exact separator or into Unicode codepoints",
        ~S'["a,,b," / ",", "e\u0301🙂" / "", "" / "x", "" / ""]',
        [[["a", "", "b", ""], ["e", "\u0301", "🙂"], [], []]]
      ),
      test(
        "division and signed remainder use jq numeric rules",
        "[5/2, -5%2, 5%-2, 5.9%2.1, 1e300%7]",
        [[2.5, -1, 1, 1, 0]]
      ),
      test(
        "arithmetic handles signed zeros, infinities, NaN, and truncated divisors",
        "[(infinite + -infinite | isnan), (infinite - infinite | isnan), (infinite * -0.0 | isnan), (-infinite / infinite | isnan), (-3 / infinite | tostring), (try (. / -0.0) catch .), (-5.9 % 3.1), (5.9 % -3.1), (try (. % -0.9) catch .), (infinite % 3), (-infinite % 3), (5 % infinite), (nan % 0 | isnan)]",
        [
          [
            true,
            true,
            true,
            true,
            "-0",
            "number (2) and number (0.0) cannot be divided because the divisor is zero",
            -2,
            2,
            "number (2) and number (-0.9) cannot be divided (remainder) because the divisor is zero",
            1,
            -2,
            5,
            true
          ]
        ],
        inputs: [2]
      ),
      test(
        "arithmetic rounds to binary64 while literal integer comparison stays exact",
        "[9007199254740993 + 0, 9007199254740993 > 9007199254740992, (0.1 + 0.2) == 0.3]",
        [[9_007_199_254_740_992, true, false]]
      ),
      test(
        "decimal literal comparisons preserve digits beyond binary64 precision",
        "[0.123456789012345678901 < 0.123456789012345678902, 1e-3 == 0.0010, 1e3 == 1000, -1.01 < -1.00]",
        [[true, true, true, true]]
      ),
      test(
        "overflow and NaN follow jq arithmetic and output rules",
        "[1e308 * 1e308, 1e308 * -1e308, (1e308 * 1e308) > 1.7976931348623157e308, (1e308 * 1e308) * 0]",
        [[1.797_693_134_862_315_7e308, -1.797_693_134_862_315_7e308, true, nil]]
      ),
      test(
        "finite arithmetic returns rounded values and preserves the sign of overflow",
        "[(1.5+2.25), (1.5-2.25), (-1.5*2.25), (7.5/2), ((1e308+1e308)|isinfinite and .>0), ((-1e308-1e308)|isinfinite and .<0), ((1e308 * -2)|isinfinite and .<0), ((1e308 / 1e-10)|isinfinite and .>0)]",
        [[3.75, -0.75, -3.375, 3.75, true, true, true, true]]
      ),
      test("division by zero is a runtime error after earlier results", "1, (2 + 3) / .", [1],
        inputs: [0],
        status: 5,
        stderr:
          "jq: error (at <stdin>:1): number (5) and number (0) cannot be divided because the divisor is zero\n"
      ),
      test("decimal precision is retained in operator diagnostics", "1.0e20 / 0", [],
        status: 5,
        stderr:
          "jq: error (at <stdin>:1): number (1.0E+20) and number (0) cannot be divided because the divisor is zero\n"
      ),
      test("signed arithmetic zero is retained in operator diagnostics", "(0 * -1) / 0", [],
        status: 5,
        stderr:
          "jq: error (at <stdin>:1): number (-0) and number (0) cannot be divided because the divisor is zero\n"
      ),
      test("remainder by a fraction that truncates to zero is an error", "5 % 0.1", [],
        status: 5,
        stderr:
          "jq: error (at <stdin>:1): number (5) and number (0.1) cannot be divided (remainder) because the divisor is zero\n"
      ),
      test("incompatible operand types report a jq runtime error", ~S'1, "abc" + []', [1],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): string ("abc") and array ([]) cannot be added\n'
      ),
      test("unary minus reports a type error for booleans", "-.", [],
        inputs: [false],
        status: 5,
        stderr: "jq: error (at <stdin>:1): boolean (false) cannot be negated\n"
      ),
      test("optional arithmetic keeps later successful results", ".[] | (1 / .)?", [1, -1],
        inputs: [[1, 0, -1]]
      ),
      test("oversized string repetition returns a runtime error", ~S'"hi" * 2147483647', [],
        status: 5,
        stderr: "jq: error (at <stdin>:1): Repeat string result too long\n"
      )
    ]
  end

  defp comparison_cases do
    [
      test(
        "decimal order uses exact digits when cached floating-point values tie or underflow",
        ~S'[("9007199254740993.000" | tonumber) > ("9007199254740992.0" | tonumber), ("1234.500" | tonumber) > ("1234.4999" | tonumber), ("-0.000" | tonumber) == ("0e10" | tonumber), ("-0.000" | tonumber) > ("-1e-400" | tonumber)]',
        [[true, true, true, true]]
      ),
      test(
        "stored decimal coefficients compare by sign and scale after trailing zeros",
        ~S'[("1.200" | tonumber) == ("12e-1" | tonumber), ("-20.00" | tonumber) < ("-19.000" | tonumber), ("9.90" | tonumber) < ("1e1" | tonumber), ("-0.000" | tonumber) == 0]',
        [[true, true, true, true]]
      ),
      test(
        "object comparison orders sorted keys before reading corresponding values",
        ~S'[({"a":999} < {"é":-999}), ({"a":-99,"z":0} > {"a":99,"b":0}), ({"b":99,"a":1} < {"a":2,"b":0}), ({"z":true,"nested":{"a":[1,2]}} == {"nested":{"a":[1,2]},"z":true})]',
        [[true, true, true, true]]
      ),
      test(
        "object ordering scans sorted fields only after all key names match",
        ~S'[({"é":1000,"z":11,"a":10} < {"😀":-1000,"a":0,"é":0}), ({"é":{"v":[0]},"z":-100,"a":true} < {"a":true,"z":100,"é":{"v":[-1]}}), ({"z":0,"é":{"v":[0]},"a":true} > {"é":{"v":[-1]},"a":true,"z":0})]',
        [[true, true, true]]
      ),
      test(
        "a mixed integer and computed-number tie defers to the next nested array element",
        "[[null,[9007199254740993,0]] < [null,[9007199254740992+0,1]], [null,[9007199254740992+0,0]] < [null,[9007199254740993,1]], [null,[9007199254740993]] > [null,[9007199254740992]], [null,[-9007199254740993]] >= [null,[-9007199254740992+0]]]",
        [[true, true, true, true]]
      ),
      test(
        "nested arrays compare computed binary64 numbers, including signed zeros",
        "[[false,[5/2,100]] < [false,[7/2,0]], [true,[1/2]] < [true,[1/2,0]], [null,[-1/infinite,5/2]] <= [null,[1/infinite,5/2]], [null,[5/2,1,999]] > [null,[5/2,0,1000]]]",
        [[true, true, true, true]]
      ),
      test(
        "nested array comparison stops at the first differing scalar or the end of the shared prefix",
        ~S'[[null,true,["é",1]] < [null,true,["é",2]], [false,["😀"]] > [false,["é",8]], [null,[1]] < [null,[1,2]], [true,["é",1]] == [true,["é",1]]]',
        [[true, true, true, true]]
      ),
      test(
        "all six comparison operators return booleans",
        "[1 == 1, 1 != 2, 1 < 2, 2 <= 2, 2 > 1, 2 >= 3]",
        [[true, true, true, true, true, false]]
      ),
      test(
        "arithmetic binds tighter than comparison and comparison binds tighter than comma",
        "[.a + 1 == .b * 2, .a < .b | ., .]",
        [[true, true, false, false]],
        inputs: [%{"a" => 3, "b" => 2}]
      ),
      test("comparison evaluates both sides against the current input", ".a == .b", [true, false],
        inputs: [%{"a" => [1], "b" => [1.0]}, %{"a" => 1, "b" => "1"}]
      ),
      test("comparison combines generator results in right-first order", "[(1, 3) < (0, 2, 4)]", [
        [false, false, true, false, true, true]
      ]),
      test(
        "comparison follows jq JSON type ordering",
        ~S'[null < false, false < true, true < -1, 9 < "", "" < [], [] < {}]',
        [[true, true, true, true, true, true]]
      ),
      test(
        "arrays compare lexicographically by their elements and length",
        ~S'[[5] > [4,9], [1,2] < [1,2,0], [1,"2"] > [1,2], [1,[2.0]] == [1.0,[2]]]',
        [[true, true, true, true]]
      ),
      test(
        "objects compare sorted keys first and then their values",
        "[{z: 0} > {a: 9, b: 9}, {a: 9, z: 0} > {a: 0, z: 9}, {z: 2, a: 1} == {a: 1.0, z: 2}]",
        [[true, true, true]]
      ),
      test(
        "Unicode strings compare by codepoint and types are strict",
        ~S'["a" < "é", "é" < "🙂", "1" == 1, 0 == false, null == false]',
        [[true, true, false, false, false]]
      )
    ]
  end

  defp constructor_cases, do: array_constructor_cases() ++ object_constructor_cases()

  defp array_constructor_cases do
    [
      test(
        "array literals collect scalar and nested values",
        ~S'[1, "name", true, false, null, [], [.5, -1.25e1]]',
        [[1, "name", true, false, nil, [], [0.5, -12.5]]]
      ),
      test(
        "an array constructor runs once per current input",
        "[., .]",
        [[1, 1], [nil, nil], [[], []]],
        inputs: [1, nil, []]
      ),
      test("array collection preserves every generator result", "[.[] | .name?]", [[1, nil, 2]],
        inputs: [[%{"name" => 1}, false, %{}, %{"name" => 2}]]
      ),
      test("array collection distinguishes empty from null", "[empty], [null], [[], empty]", [
        [],
        [nil],
        [[]]
      ]),
      test("collecting inputs consumes the original input cursor", "[inputs], .", [[1, 2, 3], 0],
        inputs: [0, 1, 2, 3]
      ),
      test(
        "nested collections keep their results separate",
        "[[inputs], [inputs]]",
        [[[1, 2], []]],
        inputs: [1, 2],
        null_input: true
      ),
      test("a collected array can be sliced and iterated", "[.[] | ., .][1:3][]", [1, 2],
        inputs: [[1, 2]]
      ),
      test("an error discards the partial collection", "1, [.[] | .name], 2", [1],
        inputs: [[%{"name" => "Ada"}, false]],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot index boolean with string ("name")\n'
      ),
      test(
        "catching an array collection error resumes at the next unread input",
        ~S'(try [input, input, error("bad")] catch .), [inputs]',
        ["bad", [3, 4]],
        inputs: [1, 2, 3, 4],
        null_input: true
      ),
      test(
        "optional collection discards partial results after an error",
        "([.[] | .name])?, 9",
        [9],
        inputs: [[%{"name" => "Ada"}, false]]
      )
    ]
  end

  defp object_constructor_cases do
    [
      test(
        "selected rows retain the first position of overwritten object keys",
        "[.items[] | select(.active) | {z: .id, a: 0, z: .active}] | map(keys_unsorted)",
        [[["z", "a"], ["z", "a"]]],
        inputs: [%{"items" => [%{"active" => 0}, %{"active" => false}, %{"active" => ""}]}]
      ),
      test(
        "an overwritten field still evaluates the right operand first",
        "try map({x: (.left + .right), x: 0}) catch .",
        [~s'Cannot index number with string ("right")'],
        inputs: [[%{}, 3]]
      ),
      test(
        "invalid computed keys are checked after the value's first output",
        ~s'input | ((try {(.): (input, error("late"))} catch .), [inputs])',
        ["Cannot use number (7) as object key", [5, 6]],
        inputs: [7, 4, 5, 6],
        null_input: true
      ),
      test(
        "a constructor value error wins when the value has emitted nothing",
        ~s'input | ((try {(.): error("value")} catch .), [inputs])',
        ["value", [4, 5, 6]],
        inputs: [7, 4, 5, 6],
        null_input: true
      ),
      test("constructs an empty object", "{}", [%{}]),
      test("object literals support bare and quoted keys", ~S'{ok: true, "a-b": "value",}', [
        %{"ok" => true, "a-b" => "value"}
      ]),
      test(
        "object shorthand copies fields and preserves missing nulls",
        ~S'{name, "a-b", missing}',
        [%{"name" => "Ada", "a-b" => 1, "missing" => nil}],
        inputs: [%{"name" => "Ada", "a-b" => 1}]
      ),
      test(
        "field values use pipes on the original input",
        "{first: .items | .[0], count: .count}",
        [%{"first" => 8, "count" => 2}],
        inputs: [%{"items" => [8, 9], "count" => 2}]
      ),
      test("object members produce an ordered product", "{a: (1, 2), b: (3, 4)}", [
        %{"a" => 1, "b" => 3},
        %{"a" => 1, "b" => 4},
        %{"a" => 2, "b" => 3},
        %{"a" => 2, "b" => 4}
      ]),
      test("a member emitting no result yields no objects", "{a: 1, b: empty}, 9", [9]),
      test(
        "computed key filters can emit multiple keys",
        "{(.keys[]): (.left, .right)}",
        [%{"z" => 1}, %{"z" => 2}, %{"a" => 1}, %{"a" => 2}],
        inputs: [%{"keys" => ["z", "a"], "left" => 1, "right" => 2}]
      ),
      test("an empty key generator skips its value", "{(empty): .bad[]}, 9", [9], inputs: [1]),
      test("computed keys are validated only when their value emits", "{(.key): empty}, 9", [9],
        inputs: [%{"key" => 1}]
      ),
      test("a nonstring computed key is a runtime error", "{(.key): .value}", [],
        inputs: [%{"key" => 1, "value" => 2}],
        status: 5,
        stderr: "jq: error (at <stdin>:1): Cannot use number (1) as object key\n"
      ),
      test(
        "a constructed object used as a key retains its order in the diagnostic",
        "{({z: .key, a: 2}): .value}",
        [],
        inputs: [%{"key" => 7, "value" => 2}],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot use object ({"z":7,"a":2}) as object key\n'
      ),
      test(
        "duplicate keys keep their first position and last value",
        "{z: .[0], a: 2, z: 3} | .[]",
        [3, 2],
        inputs: [[1]]
      ),
      test(
        "constructed objects nested in arrays preserve iteration order",
        "[{z: 1, a: 2}][0][]",
        [1, 2]
      ),
      test(
        "objects and arrays can nest in the output",
        "{people: [.[] | {name}], meta: {ok: true}}",
        [%{"people" => [%{"name" => "Ada"}, %{"name" => "Grace"}], "meta" => %{"ok" => true}}],
        inputs: [[%{"name" => "Ada"}, %{"name" => "Grace"}]]
      ),
      test(
        "object fields share the source as they backtrack",
        "{a: (1, 2), b: inputs}",
        [%{"a" => 1, "b" => 5}, %{"a" => 1, "b" => 6}],
        inputs: [0, 5, 6]
      ),
      test(
        "computed object keys and values share input across overwritten fields",
        "{(input, input): (input, input), k: input} | .[]",
        [2, 4, 5, 6, 7, 8],
        inputs: [nil, "k", 1, 2, 3, 4, "b", 5, 6, 7, 8]
      ),
      test(
        "each object field can take from the same source",
        "{a: inputs, b: inputs}",
        [%{"a" => 1, "b" => 2}, %{"a" => 1, "b" => 3}],
        inputs: [0, 1, 2, 3]
      )
    ]
  end

  defp collection_cases, do: iteration_cases() ++ optional_cases() ++ slicing_cases()

  defp iteration_cases do
    object = Map.new(1..40, fn number -> {"key#{number}", number} end)

    [
      test("array iteration emits individual values in order", ".[]", [3, nil, [1], 3],
        inputs: [[3, nil, [1], 3]]
      ),
      test("object iteration emits values rather than keys", ".[]", [5, nil, 5],
        inputs: [%{"z" => 5, "a" => 5, "m" => nil}]
      ),
      test(
        "object iteration follows the serialized map order",
        ".[]",
        Enum.map(object, &elem(&1, 1)),
        inputs: [object]
      ),
      test("empty arrays and objects do not emit any values", ".[]", [], inputs: [[], %{}]),
      test(
        "chained iteration passes each element through the pipe",
        ".groups[].members[] | .name",
        ["Ada", "Grace", "Barbara"],
        inputs: [
          %{
            "groups" => [
              %{"members" => [%{"name" => "Ada"}, %{"name" => "Grace"}]},
              %{"members" => []},
              %{"members" => [%{"name" => "Barbara"}]}
            ]
          }
        ]
      ),
      test("iteration reports a runtime error for null", ".[]", [],
        status: 5,
        stderr: "jq: error (at <stdin>:1): Cannot iterate over null (null)\n"
      ),
      test("iteration reports a runtime error for scalar strings", ".[]", [],
        inputs: ["text"],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot iterate over string ("text")\n'
      ),
      test(
        "iteration followed by inputs shares the original input cursor",
        ".[] | ., inputs",
        [1, 3, 4, 2],
        inputs: [[1, 2], 3, 4]
      ),
      test(
        "nested array iteration preserves paths and resumes the caller after consuming inputs",
        "path(.[][]), (.[][] | [., input]), .",
        [[0, 0], [0, 1], [2, 0], [10, 1], [20, 2], [30, 3], [[10, 20], [], [30]]],
        inputs: [[[10, 20], [], [30]], 1, 2, 3]
      )
    ]
  end

  defp optional_cases do
    mixed = [[%{"name" => 1}, false, %{"name" => 2}]]

    [
      test(
        "optional lookup propagates an invalid-path error before lookup",
        "try path((1 + 1).x?) catch .",
        [~S'Invalid path expression near attempt to access element "x" of 2']
      ),
      test(
        "optional fields emit null for missing keys and skip wrong types",
        ".name?",
        [nil, nil, "Ada"],
        inputs: [%{}, 1, nil, %{"name" => "Ada"}]
      ),
      test("optional array positions preserve out-of-range nulls", ".[2]?", [nil, 3, nil],
        inputs: [[], %{"2" => 3}, [1, 2, 3], nil]
      ),
      test("optional bracket keys skip numeric inputs", ~S'.["first-name"]?', ["Ada", nil],
        inputs: [1, %{"first-name" => "Ada"}, %{}]
      ),
      test("optional iteration skips scalars and null", ".[]?", [1, 2, false],
        inputs: [true, nil, [1, 2], %{"x" => false}, %{}]
      ),
      test("optional iteration suppresses errors from the iterator", ".a[]?", [1, 2],
        inputs: [%{"a" => 0}, %{}, %{"a" => [1, 2]}]
      ),
      test("optional iteration leaves earlier field errors visible", ".a[]?", [],
        inputs: [0],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot index number with string ("a")\n'
      ),
      test("an optional field does not suppress later iterator errors", ".a?[]", [],
        inputs: [%{}],
        status: 5,
        stderr: "jq: error (at <stdin>:1): Cannot iterate over null (null)\n"
      ),
      test(
        "an optional pipeline aborts the group at its first error",
        "(.[] | .name)?, 9",
        [1, 9],
        inputs: mixed
      ),
      test("an optional field after iteration skips only the bad element", ".[] | .name?", [1, 2],
        inputs: mixed
      ),
      test("an optional iterator does not suppress downstream errors", "(.[])? | .name", [1],
        inputs: mixed,
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot index boolean with string ("name")\n'
      ),
      test(
        "a grouped optional access suppresses errors anywhere in the chain",
        "(.a.b)?",
        [nil, 4],
        inputs: [0, %{}, %{"a" => %{"b" => 4}}]
      ),
      test(
        "nested optional groups recover at the nearest boundary",
        "((1, .a)?, 2, .b)?, 3",
        [1, 2, 3],
        inputs: [0]
      )
    ]
  end

  defp slicing_cases do
    values = [0, 1, 2, 3, 4]

    [
      test("slicing includes the start and excludes the end", ".[1:4]", [[1, 2, 3]],
        inputs: [values]
      ),
      test(
        "omitted and null bounds select the ends of the array",
        ".[:2], .[2:], .[null:2], .[2:null], .[null:null]",
        [[0, 1], [2, 3, 4], [0, 1], [2, 3, 4], values],
        inputs: [values]
      ),
      test(
        "negative bounds count from the end",
        ".[-4:-1], .[-2:], .[:-3]",
        [[1, 2, 3], [3, 4], [0, 1]],
        inputs: [values]
      ),
      test(
        "slice bounds clamp outside the array",
        ".[-20:50], .[10:20], .[1:-20]",
        [values, [], []],
        inputs: [values]
      ),
      test("equal or reversed bounds emit one empty array each", ".[2:2], .[3:1]", [[], []],
        inputs: [values]
      ),
      test(
        "slicing an empty array emits an array and slicing null emits null",
        ".[1:2]",
        [[], nil],
        inputs: [[], nil]
      ),
      test("a sliced field can be iterated and piped", ".items[1:-1][] | .name", ["Grace"],
        inputs: [%{"items" => [%{"name" => "Ada"}, %{"name" => "Grace"}, %{"name" => "Barbara"}]}]
      ),
      test("string slices count Unicode codepoints", ".[1:3], .[-1:]", ["\u0301🙂", "z"],
        inputs: ["e\u0301🙂z"]
      ),
      test(
        "UTF-8 slices keep complete characters across clipped, empty, and fractional spans",
        "[.[1:4], .[-2:], .[2:2], .[99:999], .[-99:99], getpath([{start:0.5,end:2.5}])]",
        [["é\u0301\0", "🙂z", "", "", "aé\u0301\0🙂z", "aé\u0301"]],
        inputs: ["aé\u0301\0🙂z"]
      ),
      test(
        "array and UTF-8 slices normalize finite, omitted, and special endpoints",
        "[.array, .text] | map([.[(1.5+0):(3.5+0)], .[(-3.5+0):(3.5+0)], .[(infinite):(-infinite)], .[(nan):null], .[(-infinite):], try getpath([{start:false,end:null}]) catch .])",
        [
          [
            [
              [1, 2, 3],
              [1, 2, 3],
              [],
              [0, 1, 2, 3, 4],
              [0, 1, 2, 3, 4],
              "Array/string slice indices must be integers"
            ],
            [
              "é\u0301🙂",
              "é\u0301🙂",
              "",
              "Aé\u0301🙂Z",
              "Aé\u0301🙂Z",
              "Array/string slice indices must be integers"
            ]
          ]
        ],
        inputs: [%{"array" => [0, 1, 2, 3, 4], "text" => "Aé\u0301🙂Z"}]
      ),
      test(
        "exact decimal slice bounds round before clipping array and Unicode spans",
        "[.array,.text] | map([.[0:1.00000000000000015], .[0.999999999999999995:2], .[-1.00000000000000015:], .[-1.23456789123456789e1000:1.23456789123456789e1000], .[-1.23456789123456789e-1000:1.23456789123456789e-1000]])",
        [
          [
            [[0, 1], [1], [4], [0, 1, 2, 3, 4], []],
            ["Aé", "é", "Z", "Aé\u0301🙂Z", ""]
          ]
        ],
        inputs: [%{"array" => [0, 1, 2, 3, 4], "text" => "Aé\u0301🙂Z"}]
      ),
      test(
        "parsed decimal slice bounds select Unicode scalars and array elements",
        ~s/("0.5"|tonumber) as $half | ("1e-1000"|tonumber) as $tiny | [.text[$half:$half], .array[$half:$half], .text[$tiny:$tiny], .array[$tiny:$tiny]]/,
        [["é", [1], "", []]],
        inputs: [%{"array" => [1, 2, 3], "text" => "é🙂A"}]
      ),
      test(
        "slice bounds accept signed mantissas and padded exponents",
        ~S'(["+.5E+0000","-1.5e-0000","+4.e+0000"] | map(tonumber)) as [$first,$negative,$stop] | [.array[$first:$negative], .text[$first:$negative], .array[$negative:$stop], .text[$negative:$stop]]',
        [[[0, 1, 2, 3], "Aé🙂中", [3], "中"]],
        inputs: [%{"array" => [0, 1, 2, 3, 4], "text" => "Aé🙂中Z"}]
      ),
      test("slicing an object reports a runtime error", ".[:2]", [],
        inputs: [%{}],
        status: 5,
        stderr:
          ~s'jq: error (at <stdin>:1): Cannot index object with object ({"start":null,"end":2})\n'
      ),
      test("optional slicing skips invalid input types", ".[1:]?", [[1, 2], nil],
        inputs: [false, [0, 1, 2], %{}, nil]
      )
    ]
  end

  def evaluator_result(test, expected, options \\ []) do
    case BeamJQ.compile(test.filter, Keyword.put(options, :bindings, test.bindings)) do
      {:ok, program} ->
        {errors, outputs} =
          program
          |> BeamJQ.stream(test.inputs,
            null_input: test.null_input,
            on_error: :emit,
            time_zone: List.keyfind(test.env, "TZ", 0, {"TZ", "UTC"}) |> elem(1)
          )
          |> Enum.split_with(&match?({:error, %RuntimeError{}}, &1))

        compare_evaluation(
          expected,
          outputs,
          Enum.map(errors, fn {:error, error} -> error.message end)
        )

      {:error, message} ->
        {:fail, "BeamJQ did not compile #{inspect(test.filter)}: #{message}"}
    end
  end

  defp compare_evaluation(reference, outputs, errors) do
    expected = %{outputs: reference.outputs, errors: error_messages(reference.stderr)}
    actual = %{outputs: outputs, errors: errors}

    if actual == expected,
      do: :pass,
      else: {:fail, "expected #{inspect(expected)}\ngot      #{inspect(actual)}"}
  end

  defp error_messages(""), do: []

  defp error_messages(stderr) do
    prefix = ~r/(?:\A|\n)jq: error \(at [^)\n]+\)(?: \(not a string\))?: /

    case Regex.split(prefix, String.replace_suffix(stderr, "\n", "")) do
      ["" | messages] -> messages
      _ -> [stderr]
    end
  end

  defp evaluator_cases do
    mixed_values = [%{"a" => [1, nil]}, [], false, "text"]

    [
      test("identity preserves values in order", ".", mixed_values, inputs: mixed_values),
      test("identity with zero inputs", ".", [], inputs: []),
      test("identity with synthetic null", ".", [nil], inputs: [1], null_input: true),
      test(
        "named compile bindings are available in a synthetic-null stream",
        ~S'., [$label, $ARGS.named.label, input]',
        [nil, ["ready", "ready", 4]],
        inputs: [4],
        bindings: %{"label" => "ready"},
        null_input: true
      ),
      test("no output", "empty", [], inputs: [1, 2]),
      test("one null", "null", [nil]),
      test("one empty array", "[]", [[]]),
      test(
        "compiled identity, empty, and literal branches keep their behavior for each input",
        "., empty, null",
        [false, nil, %{"seed" => 1}, nil],
        inputs: [false, %{"seed" => 1}]
      ),
      test("comma emits both numbers for each input", "1, 2", [1, 2, 1, 2], inputs: [nil, 0]),
      test("ordered outputs", "3, 1, 2", [3, 1, 2]),
      test("comma distinguishes null, empty array, and no output", "empty,\n null,\t[ ], -3", [
        nil,
        [],
        -3
      ]),
      test("inputs emits values after the current input", "inputs", [1, nil, []],
        inputs: [0, 1, nil, []]
      ),
      test("inputs accepts no input values", "inputs", [], inputs: []),
      test("inputs with a single current value", "inputs", [], inputs: [0]),
      test("inputs can read every value with synthetic null", "inputs", [0, 1, 2],
        inputs: [0, 1, 2],
        null_input: true
      ),
      test("inputs shares the source across comma branches", "., inputs, inputs, .", [0, 1, 2, 0],
        inputs: [0, 1, 2]
      ),
      test(
        "a limited inputs generator leaves the next read and line counter in sync",
        "[limit(2; inputs | {v: ., n: input_line_number})], input, [inputs], input_line_number",
        [[%{"v" => 1, "n" => 1}, %{"v" => 2, "n" => 2}], 3, [4, 5], 5],
        inputs: [1, 2, 3, 4, 5],
        null_input: true
      ),
      test(
        "limiting a multi-output binding drops pending results without consuming another input",
        "limit(3; inputs as $x | $x, ($x + 10)), [inputs]",
        [1, 11, 2, [3, 4]],
        inputs: [1, 2, 3, 4],
        null_input: true
      ),
      test(
        "a downstream inputs consumes the shared source before the next comma branch",
        ~S'((., inputs) | ("branch", ., inputs)), "done"',
        ["branch", 0, 1, 2, 3, "done"],
        inputs: [0, 1, 2, 3]
      ),
      test("identity resumes after inputs exhausts the source", "inputs, .", [nil],
        inputs: [],
        null_input: true
      )
    ]
  end

  defp navigation_cases do
    object = %{
      "left" => %{"x" => 1, "y" => 2},
      "right" => %{"x" => 3, "y" => 4},
      "y" => 5,
      "team" => [%{"name" => "Ada"}, %{"name" => "Grace"}],
      "a.b" => %{"0" => "quoted"},
      "" => "empty key"
    }

    [
      test(
        "slice bounds can emit several results and run against the container's original input",
        "(.xs[(1,2):(3,4)]), .xs[.low:.high]",
        [[1, 2], [1, 2, 3], [2], [2, 3], [1, 2]],
        inputs: [%{"xs" => [0, 1, 2, 3, 4], "low" => 1, "high" => 3}]
      ),
      test(
        "computed slices retain their paths for updates",
        ~S'1 as $low | path(.[$low:2]), (.[$low:2] = [8,9])',
        [[%{"start" => 1, "end" => 2}], [0, 8, 9, 2]],
        inputs: [[0, 1, 2]]
      ),
      test("field access and chained fields", ".left.x", [1], inputs: [object]),
      test("identifier fields accept underscores and digits", "._a1", [false],
        inputs: [%{"_a1" => false}]
      ),
      test("missing object fields and null inputs produce null", ".missing.name", [nil, nil],
        inputs: [object, nil]
      ),
      test("quoted fields and bracket keys", ~S'."a.b"["0"], .[""]', ["quoted", "empty key"],
        inputs: [object]
      ),
      test("quoted keys decode JSON escapes", ~S'.["a\"b\u263a"]', ["escaped"],
        inputs: [%{"a\"b☺" => "escaped"}]
      ),
      test("zero-based and negative indices", ".[0], .[2], .[-1], .[-3]", [10, 30, 30, 10],
        inputs: [[10, 20, 30]]
      ),
      test(
        "out-of-range indices and null arrays produce null",
        ".[3], .[-4]",
        List.duplicate(nil, 6),
        inputs: [[1, 2, 3], [], nil]
      ),
      test("mix field access with array indexing", ".team[1].name", ["Grace"], inputs: [object]),
      test("chained indices", ".[0][1]", [2], inputs: [[[1, 2]]]),
      test("pipe passes values to later stages", ".team | .[0] | .name", ["Ada"],
        inputs: [object]
      ),
      test("comma binds tighter than pipe on both sides", ".left, .right | .x, .y", [1, 2, 3, 4],
        inputs: [object]
      ),
      test("groups can change pipe and comma precedence", "(.left | .x), .y", [1, 5],
        inputs: [object]
      ),
      test(
        "indexing applies to every result of a group",
        "(.team[0], .team[1])[\"name\"]",
        ["Ada", "Grace"],
        inputs: [object]
      ),
      test("pipe skips its right side when the left side emits nothing", "empty | .name", [],
        inputs: [1]
      ),
      test("pipe outputs each downstream result in order", "(1, 2) | ., 3", [1, 3, 2, 3]),
      test("pipe maps future inputs", "inputs | .name", [nil, "Ada"],
        inputs: [0, %{}, %{"name" => "Ada"}]
      ),
      test("inputs at two pipe stages share the same source", "inputs | inputs", [2, 3],
        inputs: [0, 1, 2, 3]
      ),
      test(
        "a pipe branch consuming inputs leaves the next branch its current value",
        "(.left.x, .right.x) | ., inputs",
        [1, 7, 8, 3],
        inputs: [object, 7, 8]
      ),
      test("a field lookup on an array reports a runtime error", ".name", [],
        inputs: [[1]],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot index array with string ("name")\n'
      ),
      test("an array index on an object reports a runtime error", ".[-1]", [],
        inputs: [object],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot index object with number (-1)\n'
      ),
      test("invalid lookup keeps the quoted key escaped", ~S'.["\u001f\u007f"]', [],
        inputs: [1],
        status: 5,
        stderr:
          ~S'jq: error (at <stdin>:1): Cannot index number with string ("\u001f\u007f")' <> "\n"
      ),
      test(
        "invalid lookup truncates long Unicode keys at a character boundary",
        ~S'.["你好é🙂名字你好é🙂名字你好"]',
        [],
        inputs: [1],
        status: 5,
        stderr: ~s'jq: error (at <stdin>:1): Cannot index number with string ("你好é🙂名字你好...")\n'
      ),
      test(
        "runtime errors preserve earlier results and allow later inputs",
        "., .name, 7",
        [1, %{"name" => 2}, 2, 7],
        inputs: [1, %{"name" => 2}],
        stderr: ~s'jq: error (at <stdin>:1): Cannot index number with string ("name")\n'
      )
    ]
  end

  def result(test, actual) do
    if actual.outputs == test.outputs and actual.status == test.status and
         matches?(test.stderr, actual.stderr) do
      :pass
    else
      {:fail,
       "expected #{inspect(Map.take(test, [:outputs, :status, :stderr]))}\n" <>
         "got      #{inspect(actual)}"}
    end
  end

  defp shell_cases do
    [
      test(
        "shtest:47 inputs preserve embedded NULs in string values",
        "[inputs]",
        [["a\0b", "c\0d", "e"]],
        inputs: ["a\0b", "c\0d", "e"],
        null_input: true
      ),
      test("shtest:209 CRLF separates tokens", "1\r\n+\r\n2", [3]),
      test(
        "shtest:280 debug and stderr return their arguments",
        ~S("test" | debug, stderr),
        ["test", "test"],
        stderr: "[\"DEBUG:\",\"test\"]\ntest"
      ),
      test(
        "shtest:290 named bindings appear in ARGS",
        ~S({$foo, $bar} | ., . == $ARGS.named),
        [%{"foo" => "1", "bar" => 2}, true],
        bindings: %{"foo" => "1", "bar" => 2}
      ),
      test(
        "shtest:387 module import binding order",
        ~S(import "test_bind_order" as check; check::check),
        [true]
      ),
      test("shtest:401 cyclic imports fail to compile", ~S(import "cycle_a" as a; null), [],
        status: 3,
        stderr: ~r/^jq: error: circular import of .*cycle_a\.jq\n\njq: 1 compile error\n$/
      ),
      test("shtest:420 halt stops all output and input consumption", "., halt, 2", [1],
        inputs: [1, 3]
      ),
      test(
        "shtest:448 halt_error returns its status and emits its payload",
        ~S'1, ("xy" | halt_error(11)), 2',
        [1],
        status: 11,
        stderr: "xy"
      ),
      test("shtest:456 halt_error renders an object payload", ~S'{"a":"xyz"} | halt_error(1)', [],
        status: 1,
        stderr: "{\"a\":\"xyz\"}\n"
      ),
      test(
        "shtest:725 multiline syntax error keeps source locations",
        "[\n  try if .\n         then 1\n         else 2\n  catch ]",
        [],
        status: 3,
        stderr:
          ~r/unexpected catch[^\n]*line 5, column 3:.*unterminated 'if'[^\n]*line 2, column 7:.*unterminated 'try'[^\n]*line 2, column 3:/s
      ),
      test("shtest:748 syntax error at end of input", "if\n", [],
        status: 3,
        stderr: ~r/unexpected end of file[^\n]*line 1, column 3:/
      ),
      test("shtest:762 comments extend past a carriage return", "1 # foo\r + 2", [1]),
      test(
        "shtest:792 backslash continues a comment across CRLF",
        "[\r\n1,# comment\r\n2,# comment\\\r\ncomment\r\n3\r\n]",
        [[1, 2, 3]]
      ),
      test(
        "shtest:844 local time observes the timezone",
        ~S'1731627341 | strflocaltime("%F %T %z %Z")',
        ["2024-11-15 08:35:41 +0900 JST"],
        env: [{"TZ", "Asia/Tokyo"}]
      )
    ]
  end

  defp matches?(%Regex{} = pattern, actual), do: Regex.match?(pattern, actual)
  defp matches?(expected, actual), do: expected == actual

  defp test(name, filter, outputs, opts \\ []) do
    %{
      name: name,
      filter: filter,
      inputs: Keyword.get(opts, :inputs, [nil]),
      null_input: Keyword.get(opts, :null_input, false),
      evaluator?: false,
      env: Keyword.get(opts, :env, []),
      bindings: Keyword.get(opts, :bindings, %{}),
      outputs: outputs,
      status: Keyword.get(opts, :status, 0),
      stderr: Keyword.get(opts, :stderr, "")
    }
  end
end

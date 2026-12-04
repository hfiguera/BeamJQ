defmodule BeamJQ.Builtins do
  @moduledoc false

  # Filter definitions from jq 1.8.2, src/builtin.jq.
  # jq is copyright (C) 2012 Stephen Dolan
  #
  # Permission is hereby granted, free of charge, to any person obtaining
  # a copy of this software and associated documentation files (the
  # "Software"), to deal in the Software without restriction, including
  # without limitation the rights to use, copy, modify, merge, publish,
  # distribute, sublicense, and/or sell copies of the Software, and to
  # permit persons to whom the Software is furnished to do so, subject to
  # the following conditions:
  #
  # The above copyright notice and this permission notice shall be
  # included in all copies or substantial portions of the Software.
  #
  # THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
  # EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
  # MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
  # NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE
  # LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION
  # OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
  # WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

  @definitions %{
    {"split", 2} => "def split($re; $flags): [splits($re; $flags)]; .",
    {"halt_error", 0} => "def halt_error: halt_error(5); .",
    {"debug", 1} => "def debug(msgs): (msgs | debug | empty), .; .",
    {"fromdateiso8601", 0} => ~S'def fromdateiso8601: strptime("%Y-%m-%dT%H:%M:%SZ") | mktime; .',
    {"todateiso8601", 0} => ~S'def todateiso8601: strftime("%Y-%m-%dT%H:%M:%SZ"); .',
    {"fromdate", 0} => "def fromdate: fromdateiso8601; .",
    {"todate", 0} => "def todate: todateiso8601; .",
    {"isfinite", 0} => "def isfinite: type == \"number\" and (isinfinite | not); .",
    {"finites", 0} => "def finites: select(isfinite); .",
    {"normals", 0} => "def normals: select(isnormal); .",
    {"match", 2} => ~S"""
    def match(re; mode): _match_impl(re; mode; false)|.[];
    .
    """,
    {"match", 1} => ~S"""
    def match($val): ($val|type) as $vt | if $vt == "string" then match($val; null)
       elif $vt == "array" and ($val | length) > 1 then match($val[0]; $val[1])
       elif $vt == "array" and ($val | length) > 0 then match($val[0]; null)
       else error( $vt + " not a string or array") end;
    .
    """,
    {"test", 2} => ~S"""
    def test(re; mode): _match_impl(re; mode; true);
    .
    """,
    {"test", 1} => ~S"""
    def test($val): ($val|type) as $vt | if $vt == "string" then test($val; null)
       elif $vt == "array" and ($val | length) > 1 then test($val[0]; $val[1])
       elif $vt == "array" and ($val | length) > 0 then test($val[0]; null)
       else error( $vt + " not a string or array") end;
    .
    """,
    {"capture", 2} => ~S"""
    def capture(re; mods): match(re; mods) | reduce ( .captures | .[] | select(.name != null) | { (.name) : .string } ) as $pair ({}; . + $pair);
    .
    """,
    {"capture", 1} => ~S"""
    def capture($val): ($val|type) as $vt | if $vt == "string" then capture($val; null)
       elif $vt == "array" and ($val | length) > 1 then capture($val[0]; $val[1])
       elif $vt == "array" and ($val | length) > 0 then capture($val[0]; null)
       else error( $vt + " not a string or array") end;
    .
    """,
    {"scan", 2} => ~S"""
    def scan($re; $flags):
      match($re; "g" + $flags)
        | if (.captures|length > 0)
          then [ .captures | .[] | .string ]
          else .string
          end;
    .
    """,
    {"scan", 1} => ~S"""
    def scan($re): scan($re; null);
    .
    """,
    {"splits", 2} => ~S"""
    def splits($re; $flags):
      .[foreach (match($re; $flags+"g"), null) as {$offset, $length}
          (null; {start: .next, end: $offset, next: ($offset+$length)})];
    .
    """,
    {"splits", 1} => ~S"""
    def splits($re): splits($re; null);
    .
    """,
    {"sub", 3} => ~S"""
    def sub($re; s; $flags):
       . as $in
       | (reduce match($re; $flags) as $edit
            ({result: [], previous: 0};
                $in[ .previous: ($edit | .offset) ] as $gap
                | [reduce ( $edit | .captures | .[] | select(.name != null) | { (.name) : .string } ) as $pair
                     ({}; . + $pair) | s ] as $inserts
                | reduce range(0; $inserts|length) as $ix (.; .result[$ix] += $gap + $inserts[$ix])
                | .previous = ($edit | .offset + .length ) )
              | .result[] + $in[.previous:] )
          // $in;
    .
    """,
    {"sub", 2} => ~S"""
    def sub($re; s): sub($re; s; "");
    .
    """,
    {"gsub", 3} => ~S"""
    def gsub($re; s; flags): sub($re; s; flags + "g");
    .
    """,
    {"gsub", 2} => ~S"""
    def gsub($re; s): sub($re; s; "g");
    .
    """,
    {"del", 1} => ~S"""
    def del(f): delpaths([path(f)]);
    .
    """,
    {"abs", 0} => ~S"""
    def abs: if . < 0 then - . else . end;
    .
    """,
    {"to_entries", 0} => ~S"""
    def to_entries: [keys_unsorted[] as $k | {key: $k, value: .[$k]}];
    .
    """,
    {"from_entries", 0} => ~S"""
    def from_entries: map({ (.key // .Key // .name // .Name):
      if has("value") then .value else .Value end }) | add // {};
    .
    """,
    {"with_entries", 1} => ~S"""
    def with_entries(f): to_entries | map(f) | from_entries;
    .
    """,
    {"reverse", 0} => ~S"""
    def reverse: [.[length - 1 - range(0;length)]];
    .
    """,
    {"paths", 0} => ~S"""
    def paths: path(recurse)|select(length > 0);
    .
    """,
    {"paths", 1} => ~S"""
    def paths(node_filter): path(recurse|select(node_filter))|select(length > 0);
    .
    """,
    {"arrays", 0} => ~S"""
    def arrays: select(type == "array");
    .
    """,
    {"objects", 0} => ~S"""
    def objects: select(type == "object");
    .
    """,
    {"iterables", 0} => ~S"""
    def iterables: select(type|. == "array" or . == "object");
    .
    """,
    {"booleans", 0} => ~S"""
    def booleans: select(type == "boolean");
    .
    """,
    {"numbers", 0} => ~S"""
    def numbers: select(type == "number");
    .
    """,
    {"strings", 0} => ~S"""
    def strings: select(type == "string");
    .
    """,
    {"nulls", 0} => ~S"""
    def nulls: select(. == null);
    .
    """,
    {"values", 0} => ~S"""
    def values: select(. != null);
    .
    """,
    {"scalars", 0} => ~S"""
    def scalars: select(type|. != "array" and . != "object");
    .
    """,
    {"while", 2} => ~S"""
    def while(cond; update):
         def _while:
             if cond then ., (update | _while) else empty end;
         _while;
    .
    """,
    {"until", 2} => ~S"""
    def until(cond; next):
         def _until:
             if cond then . else (next|_until) end;
         _until;
    .
    """,
    {"skip", 2} => ~S"""
    def skip($n; expr):
      if $n > 0 then foreach expr as $item ($n; . - 1; if . < 0 then $item else empty end)
      elif $n == 0 then expr
      else error("skip doesn't support negative count") end;
    .
    """,
    {"isempty", 1} => ~S"""
    def isempty(g): first((g|false), true);
    .
    """,
    {"combinations", 0} => ~S"""
    def combinations:
        if length == 0 then [] else
            .[0][] as $x
              | (.[1:] | combinations) as $y
              | [$x] + $y
        end;
    .
    """,
    {"combinations", 1} => ~S"""
    def combinations(n):
        . as $dot
          | [range(n) | $dot]
          | combinations;
    .
    """,
    {"transpose", 0} => ~S"""
    def transpose: [range(0; map(length)|max // 0) as $i | [.[][$i]]];
    .
    """,
    {"in", 1} => ~S"""
    def in(xs): . as $x | xs | has($x);
    .
    """,
    {"repeat", 1} => ~S"""
    def repeat(exp):
         def _repeat:
             exp, _repeat;
         _repeat;
    .
    """,
    {"truncate_stream", 1} => ~S"""
    def truncate_stream(stream):
      . as $n | null | stream | . as $input | if (.[0]|length) > $n then setpath([0];$input[0][$n:]) else empty end;
    .
    """,
    {"fromstream", 1} => ~S"""
    def fromstream(i): {x: null, e: false} as $init |
      foreach i as $i ($init
      ; if .e then $init else . end
      | if $i|length == 2
        then setpath(["e"]; $i[0]|length==0) | setpath(["x"]+$i[0]; $i[1])
        else setpath(["e"]; $i[0]|length==1) end
      ; if .e then .x else empty end);
    .
    """,
    {"tostream", 0} => ~S"""
    def tostream:
      path(def r: (.[]?|r), .; r) as $p |
      getpath($p) |
      reduce path(.[]?) as $q ([$p, .]; [$p+$q]);
    .
    """,
    {"walk", 1} => ~S"""
    def walk(f):
      def w:
        if type == "object"
        then map_values(w)
        elif type == "array" then map(w)
        else .
        end
        | f;
      w;
    .
    """,
    {"pick", 1} => ~S"""
    def pick(pathexps):
      . as $in
      | reduce path(pathexps) as $a (null;
          setpath($a; $in|getpath($a)) );
    .
    """,
    {"INDEX", 2} => ~S"""
    def INDEX(stream; idx_expr):
      reduce stream as $row ({}; .[$row|idx_expr|tostring] = $row);
    .
    """,
    {"INDEX", 1} => ~S"""
    def INDEX(idx_expr): INDEX(.[]; idx_expr);
    .
    """,
    {"JOIN", 2} => ~S"""
    def JOIN($idx; idx_expr):
      [.[] | [., $idx[idx_expr]]];
    .
    """,
    {"JOIN", 3} => ~S"""
    def JOIN($idx; stream; idx_expr):
      stream | [., $idx[idx_expr]];
    .
    """,
    {"JOIN", 4} => ~S"""
    def JOIN($idx; stream; idx_expr; join_expr):
      stream | [., $idx[idx_expr]] | join_expr;
    .
    """,
    {"IN", 1} => ~S"""
    def IN(s): any(s == .; .);
    .
    """,
    {"IN", 2} => ~S"""
    def IN(src; s): any(src == s; .);
    .
    """
  }

  @signatures ~w(
    have_literal_numbers/0 have_decnum/0 input_line_number/0 input_filename/0 now/0
    localtime/0 gmtime/0 mktime/0 strflocaltime/1 strftime/1 strptime/1 stderr/0 debug/0
    input/0 modulemeta/0 get_jq_origin/0 get_prog_origin/0 get_search_list/0 halt_error/1
    halt/0 env/0 format/1 error/0 max/0 min/0 bsearch/1 unique/0 sort/0 nan/0 infinite/0
    isnormal/0 isnan/0 isinfinite/0 type/0 utf8bytelength/0 length/0 contains/1 has/1
    delpaths/1 getpath/1 setpath/2 rtrim/0 ltrim/0 trim/0 implode/0 explode/0 split/1
    endswith/1 startswith/1 keys_unsorted/0 keys/0 tostring/0 toboolean/0 tonumber/0
    fromjson/0 tojson/0 lgamma_r/0 frexp/0 modf/0 ldexp/2 trunc/0 significand/0 scalbln/2
    scalb/2 round/0 rint/0 nexttoward/2 nextafter/2 nearbyint/0 logb/0 log1p/0 lgamma/0
    gamma/0 fmod/2 fmin/2 fmax/2 fma/3 fdim/2 fabs/0 expm1/0 exp10/0 erfc/0 erf/0 drem/2
    copysign/2 ceil/0 yn/2 jn/2 y1/0 y0/0 tgamma/0 tanh/0 tan/0 sqrt/0 sinh/0 sin/0
    remainder/2 pow/2 log2/0 log10/0 log/0 j1/0 j0/0 hypot/2 floor/0 exp2/0 exp/0 cosh/0
    cos/0 cbrt/0 atanh/0 atan2/2 atan/0 asinh/0 asin/0 acosh/0 acos/0 empty/0 not/0 path/1
    last/1 range/2 halt_error/0 error/1 map/1 select/1 sort_by/1 group_by/1 unique_by/1
    max_by/1 min_by/1 add/1 add/0 del/1 abs/0 map_values/1 recurse/1 recurse/2 recurse/0
    to_entries/0 from_entries/0 with_entries/1 reverse/0 indices/1 index/1 rindex/1
    paths/0 paths/1 isfinite/0 arrays/0 objects/0 iterables/0 booleans/0 numbers/0
    normals/0 finites/0 strings/0 nulls/0 values/0 scalars/0 join/1 flatten/1 flatten/0
    range/1 fromdateiso8601/0 todateiso8601/0 fromdate/0 todate/0 ltrimstr/1 rtrimstr/1
    trimstr/1 match/2 match/1 test/2 test/1 capture/2 capture/1 scan/2 scan/1 splits/2
    splits/1 split/2 sub/3 sub/2 gsub/3 gsub/2 while/2 until/2 limit/2 skip/2 range/3
    first/1 isempty/1 all/2 any/2 all/1 any/1 all/0 any/0 nth/2 first/0 last/0 nth/1
    combinations/0 combinations/1 transpose/0 in/1 inside/1 repeat/1 inputs/0
    ascii_downcase/0 ascii_upcase/0 truncate_stream/1 fromstream/1 tostream/0 walk/1
    pick/1 debug/1 INDEX/2 INDEX/1 JOIN/2 JOIN/3 JOIN/4 IN/1 IN/2 builtins/0
  )

  def signatures, do: @signatures

  def fetch(signature), do: Map.fetch(@definitions, signature)
end

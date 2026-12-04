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

  def fetch(signature), do: Map.fetch(@definitions, signature)
end

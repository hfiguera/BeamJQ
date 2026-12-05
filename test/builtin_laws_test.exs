defmodule BeamJQ.BuiltinLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Builtins

  laws "builtin signatures and definition lookup",
    options: [maxRecDepth: 12_000, maxHeartbeats: 3_000_000] do
    law(date_aliases_and_path_overloads_are_registered(),
      expects:
        :lists.member("fromdate/0", Builtins.signatures()) and
          :lists.member("todate/0", Builtins.signatures()) and
          :lists.member("paths/0", Builtins.signatures()) and
          :lists.member("paths/1", Builtins.signatures()) and
          not :lists.member("fromdate/1", Builtins.signatures()),
      proof: ~LEAN"set_option cbv.maxSteps 2000000 in cbv"
    )

    law(date_definition_lookup_uses_the_name_and_arity(),
      expects:
        {Builtins.fetch({"fromdate", 0}), Builtins.fetch({"todate", 0}),
         Builtins.fetch({"fromdate", 1})} ===
          {{:ok, "def fromdate: fromdateiso8601; ."}, {:ok, "def todate: todateiso8601; ."},
           :error},
      proof: ~LEAN"cbv"
    )
  end
end

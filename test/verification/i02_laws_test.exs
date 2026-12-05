defmodule BeamJQ.Verification.I02LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "built-in registry distinguishes selected arities",
    options: [maxRecDepth: 12_000, maxHeartbeats: 3_000_000] do
    law(source_registry_rejects_unregistered_arities(),
      expects:
        {BeamJQ.Builtins.fetch({"INDEX", 3}), BeamJQ.Builtins.fetch({"JOIN", 5}),
         BeamJQ.Builtins.fetch({"IN", 0}), BeamJQ.Builtins.fetch({"truncate_stream", 0})} ===
          {:error, :error, :error, :error},
      proof: ~LEAN"""
      cbv
      """
    )
  end
end

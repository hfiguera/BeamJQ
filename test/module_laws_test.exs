defmodule BeamJQ.ModuleLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Modules

  laws "module access" do
    cutoff(&Modules.load_import/2)

    law(disabled_context_rejects_every_import(declaration),
      expects:
        Modules.load(declaration, %{
          allow_imports: false,
          paths: [],
          location: {"<top-level>", ""}
        }) ===
          {:error, "Module imports are disabled"},
      proof: ~LEAN"cbv"
    )
  end

  laws "compiled module declarations" do
    postlude("module_laws")
    cutoff(&Map.new/2)
    termination_suffix(&Modules.signatures/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Modules.append_exports/2, ~LEAN"partial_fixpoint")

    law(include_preserves_export_names(exports),
      expects: Modules.export_names(:include, exports) === exports,
      proof: ~LEAN"""
      simp [«include_preserves_export_names:ensures/1», Elixir.BeamJQ.Modules.«export_names/2»]
      """
    )

    law(module_signatures_keep_source_order(first, second),
      expects:
        Modules.signatures(
          {:declare, first, [], :identity, {:declare, second, [:arg], :identity, :identity}}
        ) === [{first, 0}, {second, 1}],
      proof: ~LEAN"exact signature_order_law first second"
    )

    law(module_exports_follow_the_existing_declarations(name, body, exports),
      expects:
        Modules.append_exports({:declare, name, [], body, :identity}, exports) ===
          {:declare, name, [], body, exports},
      proof: ~LEAN"exact appended_exports_law name body exports"
    )
  end
end

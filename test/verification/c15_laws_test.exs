defmodule BeamJQ.Verification.C15LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "iterables and scalars use complementary type tests" do
    law(type_selectors_use_complementary_guards(selector),
      requires: selector in [:iterables, :scalars],
      ensures:
        (
          object =
            {:pipe,
             {:binary, if(selector == :iterables, do: :eq, else: :neq), :identity,
              {:literal, "object"}}, :truthy}

          guard =
            case selector do
              :iterables ->
                {:conditional, {:binary, :eq, :identity, {:literal, "array"}}, {:literal, true},
                 object}

              :scalars ->
                {:conditional, {:binary, :neq, :identity, {:literal, "array"}}, object,
                 {:literal, false}}
            end

          BeamJQ.Resolver.container_selector_filter(selector) ===
            {:conditional, {:pipe, :type, guard}, :identity, :empty}
        ),
      proof: ~LEAN"""
      have choices : selector = .atom "iterables" ∨ selector = .atom "scalars" := by
        simp [«type_selectors_use_complementary_guards:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl <;> cbv
      """
    )
  end
end

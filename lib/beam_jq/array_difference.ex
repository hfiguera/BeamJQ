defmodule BeamJQ.ArrayDifference do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Comparison, Decimal, Number, RuntimeError}

  defguardp plain?(value) when is_binary(value) or is_boolean(value) or is_nil(value)

  # Integer map keys are safe only when no other number representation
  # participates in the comparison.
  defp direct?(value), do: plain?(value) or is_integer(value)

  # For one lookup or one exclusion, avoid building an index altogether.
  def run(left, right) do
    remaining =
      case {left, right} do
        {[_, _ | _], [_, _ | _]} -> indexed(left, right)
        _ -> Enum.reject(left, &member?(&1, right))
      end

    {:ok, {:array, remaining}}
  catch
    :equality_too_deep -> {:error, RuntimeError.equality_too_deep()}
  end

  defp indexed(left, right) do
    if :lists.all(&direct?/1, right) and :lists.all(&direct?/1, left) do
      keys = :maps.from_keys(right, true)
      Enum.reject(left, &Map.has_key?(keys, &1))
    else
      {keys, rest} = Enum.split_with(right, &plain?(&1))
      {numbers, containers} = Enum.split_with(rest, &is_numeric(&1))
      index = {:maps.from_keys(keys, true), number_index(numbers), containers}
      Enum.reject(left, &excluded?(&1, index))
    end
  end

  defp excluded?(value, {keys, _, _}) when plain?(value), do: Map.has_key?(keys, value)

  defp excluded?(value, {_, numbers, _}) when is_numeric(value),
    do: numeric_member?(value, numbers)

  # Containers can observe shared identity or fail at the depth limit. Retain
  # their original comparison order, even when an equal value occurs later.
  defp excluded?(value, {_, _, containers}), do: member?(value, containers)

  # Number.compare/2 compares two exact operands by decimal ordering key,
  # but uses binary64 if either operand is computed. A single hash key would
  # conflate distinct integers that round to the same double.
  defp number_index([]), do: nil

  defp number_index(numbers) do
    {computed, exact} = Enum.split_with(numbers, &match?({:number, _}, &1))

    %{
      exact: index_by(exact, &Decimal.ordering_key/1),
      rounded: index_by(exact, &double_key/1),
      computed: index_by(computed, &double_key/1)
    }
  end

  defp index_by(values, key), do: :maps.from_keys(Enum.map(values, key), true)

  defp numeric_member?(_, nil), do: false
  defp numeric_member?({:number, :nan}, _), do: false

  defp numeric_member?({:number, _} = value, %{computed: computed, rounded: rounded}) do
    key = double_key(value)
    Map.has_key?(computed, key) or Map.has_key?(rounded, key)
  end

  defp numeric_member?(value, %{computed: computed, exact: exact}) do
    Map.has_key?(exact, Decimal.ordering_key(value)) or
      Map.has_key?(computed, double_key(value))
  end

  defp double_key(value) do
    case Number.double(value) do
      zero when zero == 0 -> 0.0
      other -> other
    end
  end

  defp member?(value, items) do
    Enum.any?(items, fn item ->
      case Comparison.equal_bounded(value, item) do
        :too_deep -> throw(:equality_too_deep)
        equal? -> equal?
      end
    end)
  end
end

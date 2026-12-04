defmodule BeamJQ.Operators do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Comparison, Number, Object, RuntimeError}

  @arithmetic [:add, :subtract, :multiply, :divide, :remainder]
  @max_repeat 2_147_483_647
  @max_string_bytes @max_repeat - 8

  defguardp is_array(value)
            when is_list(value) or
                   (is_tuple(value) and tuple_size(value) == 2 and elem(value, 0) == :array)

  def negate(value) when is_numeric(value), do: {:ok, Number.negate(value)}
  def negate(value), do: {:error, RuntimeError.invalid_negation(value)}

  def binary(operator, left, right)
      when operator in @arithmetic and is_numeric(left) and is_numeric(right) do
    case Number.binary(operator, left, right) do
      {:error, :zero_divisor} ->
        {:error,
         RuntimeError.invalid_arithmetic(
           left,
           right,
           description(operator) <> " because the divisor is zero"
         )}

      result ->
        result
    end
  end

  def binary(:add, nil, right), do: {:ok, right}
  def binary(:add, left, nil), do: {:ok, left}

  def binary(:add, left, right) when is_binary(left) and is_binary(right),
    do: {:ok, left <> right}

  def binary(:add, left, right) when is_array(left) and is_array(right),
    do: {:ok, {:array, items(left) ++ items(right)}}

  def binary(:add, left, right) when is_map(left) and is_map(right),
    do: {:ok, merge_objects(left, right, :shallow)}

  def binary(:subtract, left, right) when is_array(left) and is_array(right) do
    excluded = items(right)

    remaining =
      Enum.reject(items(left), fn value ->
        Enum.any?(excluded, &(Comparison.compare(value, &1) == :eq))
      end)

    {:ok, {:array, remaining}}
  end

  def binary(:multiply, string, count) when is_binary(string) and is_numeric(count),
    do: repeat(string, count)

  def binary(:multiply, count, string) when is_numeric(count) and is_binary(string),
    do: repeat(string, count)

  def binary(:multiply, left, right) when is_map(left) and is_map(right),
    do: {:ok, merge_objects(left, right, :recursive)}

  def binary(:divide, "", separator) when is_binary(separator), do: {:ok, {:array, []}}

  def binary(:divide, string, "") when is_binary(string),
    do: {:ok, {:array, String.codepoints(string)}}

  def binary(:divide, string, separator) when is_binary(string) and is_binary(separator),
    do: {:ok, {:array, :binary.split(string, separator, [:global])}}

  def binary(operator, left, right) when operator in @arithmetic,
    do: {:error, RuntimeError.invalid_arithmetic(left, right, description(operator))}

  def binary(operator, left, right),
    do: {:ok, matches?(operator, Comparison.compare(left, right))}

  defp matches?(:eq, order), do: order == :eq
  defp matches?(:neq, order), do: order != :eq
  defp matches?(:lt, order), do: order == :lt
  defp matches?(:lte, order), do: order != :gt
  defp matches?(:gt, order), do: order == :gt
  defp matches?(:gte, order), do: order != :lt

  defp description(:add), do: "cannot be added"
  defp description(:subtract), do: "cannot be subtracted"
  defp description(:multiply), do: "cannot be multiplied"
  defp description(:divide), do: "cannot be divided"
  defp description(:remainder), do: "cannot be divided (remainder)"

  defp items({:array, items}), do: items
  defp items(items), do: items

  defp repeat(string, count) do
    case Number.double(count) do
      number when number in [:negative_infinity, :nan] or number < 0 -> {:ok, nil}
      :positive_infinity -> copy_string(string, @max_repeat)
      number -> copy_string(string, min(trunc(number), @max_repeat))
    end
  end

  defp copy_string(string, times) when byte_size(string) * times >= @max_string_bytes,
    do: {:error, %RuntimeError{message: "Repeat string result too long"}}

  defp copy_string(string, times), do: {:ok, :binary.copy(string, times)}

  defp merge_objects(left, right, mode) do
    Enum.reduce(Object.entries(right), Object.from_map(left), fn {key, value}, object ->
      previous = Map.get(object.fields, key)
      Object.put(object, key, merge_member(previous, value, mode))
    end)
  end

  defp merge_member(left, right, :recursive) when is_map(left) and is_map(right),
    do: merge_objects(left, right, :recursive)

  defp merge_member(_left, right, _mode), do: right
end

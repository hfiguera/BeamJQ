defmodule BeamJQ.Operators do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{ArrayDifference, Comparison, Number, Object, RuntimeError, Value}

  @arithmetic [:add, :subtract, :multiply, :divide, :remainder]
  @max_repeat 2_147_483_647
  @max_string_bytes @max_repeat - 8
  @max_merge_depth 10_000

  defguardp is_array(value)
            when is_list(value) or
                   (is_tuple(value) and tuple_size(value) == 2 and elem(value, 0) == :array)

  def negate(value) when is_numeric(value), do: {:ok, Number.negate(value)}
  def negate(value), do: {:error, RuntimeError.invalid_negation(value)}

  # Only numeric arithmetic can use a rounded operand. Other types may
  # return the literal unchanged (null + x), repeat a string or report it.
  def with_literal(operator, right) when operator in @arithmetic and is_numeric(right) do
    rounded = {:number, Number.double(right)}

    fn
      left when is_numeric(left) -> arithmetic(operator, left, right, rounded)
      left -> binary(operator, left, right)
    end
  end

  def with_literal(operator, right), do: &binary(operator, &1, right)

  def binary(operator, left, right)
      when operator in @arithmetic and is_numeric(left) and is_numeric(right),
      do: arithmetic(operator, left, right, right)

  def binary(:add, nil, right), do: {:ok, right}
  def binary(:add, left, nil), do: {:ok, left}

  def binary(:add, left, right) when is_binary(left) and is_binary(right),
    do: {:ok, left <> right}

  def binary(:add, left, right) when is_array(left) and is_array(right),
    do: {:ok, {:array, items(left) ++ items(right)}}

  def binary(:add, left, right) when is_map(left) and is_map(right),
    do: {:ok, Enum.reduce(Object.entries(right), Object.from_map(left), &put_member/2)}

  def binary(:subtract, left, right) when is_array(left) and is_array(right),
    do: ArrayDifference.run(items(left), items(right))

  def binary(:multiply, string, count) when is_binary(string) and is_numeric(count),
    do: repeat(string, count)

  def binary(:multiply, count, string) when is_numeric(count) and is_binary(string),
    do: repeat(string, count)

  def binary(:multiply, left, right) when is_map(left) and is_map(right) do
    {:ok, merge_objects(left, right, 0)}
  catch
    :merge_too_deep -> {:error, RuntimeError.from_value("Object merge too deep")}
  end

  def binary(:divide, string, separator) when is_binary(string) and is_binary(separator),
    do: Value.split(string, separator)

  def binary(operator, left, right) when operator in @arithmetic,
    do: {:error, RuntimeError.invalid_arithmetic(left, right, description(operator))}

  def binary(operator, left, right) when operator in [:eq, :neq] do
    case Comparison.equal_bounded(left, right) do
      :too_deep -> {:error, RuntimeError.equality_too_deep()}
      equal? -> {:ok, equal? == (operator == :eq)}
    end
  end

  def binary(operator, left, right) do
    case Comparison.compare_bounded(left, right) do
      :too_deep -> {:error, RuntimeError.comparison_too_deep()}
      order -> {:ok, matches?(operator, order)}
    end
  end

  @compile {:inline, arithmetic: 4}
  defp arithmetic(operator, left, right, operand) do
    case Number.binary(operator, left, operand) do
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

  defverified copy_string(string, times) when byte_size(string) * times >= @max_string_bytes,
    do: {:error, %RuntimeError{message: "Repeat string result too long"}}

  defverified copy_string(string, times), do: {:ok, :binary.copy(string, times)}

  defp put_member({key, value}, object), do: Object.put(object, key, value)

  defp merge_objects(_left, _right, depth) when depth > @max_merge_depth,
    do: throw(:merge_too_deep)

  defp merge_objects(left, right, depth) do
    Enum.reduce(Object.entries(right), Object.from_map(left), fn {key, value}, object ->
      previous = Map.get(object.fields, key)
      Object.put(object, key, merge_member(previous, value, depth + 1))
    end)
  end

  defverified merge_member(left, right, depth) when is_map(left) and is_map(right),
    do: merge_objects(left, right, depth)

  defverified merge_member(_left, right, _depth), do: right
end

defmodule BeamJQ.Pattern do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  def compile(patterns, resolve) do
    names = patterns |> Enum.flat_map(&names/1) |> Enum.uniq()

    patterns
    |> Enum.reduce_while({:ok, []}, fn pattern, {:ok, matchers} ->
      case compile_matcher(pattern, names, resolve) do
        {:ok, matcher} -> {:cont, {:ok, [matcher | matchers]}}
        {:error, _reason} = error -> {:halt, error}
      end
    end)
    |> case do
      {:ok, matchers} -> {:ok, Enum.reverse(matchers), names}
      {:error, _reason} = error -> error
    end
  end

  defp names({names, children}), do: names ++ Enum.flat_map(children, fn {_, p} -> names(p) end)

  defp compile_matcher(pattern, names, resolve) do
    with {:ok, bindings, captured} <- bind(pattern, :identity, [], %{}, resolve) do
      values = Enum.map(names, &capture(captured, &1))
      result = {:array, {:comma, values}}

      {:ok,
       Enum.reduce(bindings, result, fn {slot, source}, body -> {:bind, slot, source, body} end)}
    end
  end

  defverified capture(captured, name) do
    case captured do
      %{^name => slot} -> {:variable, slot}
      _ -> {:literal, nil}
    end
  end

  defp bind({names, fields}, source, bindings, captured, resolve) do
    slot = make_ref()
    captured = Enum.reduce(names, captured, &Map.put_new(&2, &1, slot))
    bindings = [{slot, source} | bindings]

    Enum.reduce_while(fields, {:ok, bindings, captured}, fn field, {:ok, bindings, captured} ->
      case bind_field(field, slot, bindings, captured, resolve) do
        {:ok, _, _} = result -> {:cont, result}
        {:error, _reason} = error -> {:halt, error}
      end
    end)
  end

  defp bind_field({key, pattern}, parent, bindings, captured, resolve) do
    with {:ok, key} <- resolve.(key) do
      bind(pattern, field_source(parent, key), bindings, captured, resolve)
    end
  end

  defverified field_source(parent, key),
    do: {:pipe, {:variable, parent}, {:index, :identity, key, false}}
end

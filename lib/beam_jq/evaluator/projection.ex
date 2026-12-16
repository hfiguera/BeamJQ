defmodule BeamJQ.Evaluator.Projection do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.Evaluator.{Assignment, Core}
  alias BeamJQ.{Object, Operators, Path, RegexEngine}

  # Only row consumers can skip results. In an update, an empty result
  # deletes the target and must stay on the ordinary assignment path.
  def rows({:conditional, predicate, :identity, :empty}),
    do: select(prepare(predicate), prepare(:identity))

  def rows({:pipe, {:conditional, predicate, :identity, :empty}, rest}),
    do: select(prepare(predicate), rows(rest))

  def rows(filter), do: prepare(filter)

  # Conversion is safe only for the last constructor of a public result.
  # Predicates and value expressions still operate on jq's internal values.
  def public_object({:pipe, {:conditional, predicate, :identity, :empty}, rest}, mode, convert)
      when mode in [:map, :replace],
      do: select(prepare(predicate), public_object(rest, mode, convert))

  def public_object({:object, members}, _mode, convert),
    do: prepare_members(members, [], %Object{}, convert)

  def public_object(_, _, _), do: :fallback

  defp select(:fallback, _project), do: :fallback
  defp select(_predicate, :fallback), do: :fallback

  defp select(predicate, project), do: &branch(&1, predicate, project, fn _ -> :skip end)

  # Prepare once, before visiting any items. Only accept filters that always
  # return one value or an error without observing the input cursor or scope.
  defp prepare(:identity), do: &{:ok, &1}
  defp prepare(:truthy), do: &{:ok, Core.truthy?(&1)}
  defp prepare(:not), do: &{:ok, not Core.truthy?(&1)}
  defp prepare({:literal, value}), do: fn _ -> {:ok, value} end
  defp prepare({:access, key}) when is_binary(key), do: &Path.access(&1, key)
  defp prepare({:prepared_regex, regex, test?}), do: &RegexEngine.run(&1, regex, test?)

  defp prepare({:pipe, first, second}) do
    with left when is_function(left) <- prepare(first),
         right when is_function(right) <- prepare(second) do
      &pipe(&1, left, right)
    end
  end

  defp prepare({:binary, operator, :identity, {:literal, right}}),
    do: Operators.with_literal(operator, right)

  defp prepare({:binary, operator, left, {:literal, right}}) do
    with lhs when is_function(lhs) <- prepare(left) do
      apply_operator = Operators.with_literal(operator, right)
      &pipe(&1, lhs, apply_operator)
    end
  end

  defp prepare({:binary, operator, {:access, left}, {:access, right}})
       when is_binary(left) and is_binary(right),
       do: &field_binary(&1, operator, left, right)

  defp prepare({:binary, operator, left, right}) do
    with rhs when is_function(rhs) <- prepare(right),
         lhs when is_function(lhs) <- prepare(left) do
      &binary(&1, operator, lhs, rhs)
    end
  end

  defp prepare({:conditional, condition, yes, no}) do
    with predicate when is_function(predicate) <- prepare(condition),
         on_true when is_function(on_true) <- prepare(yes),
         on_false when is_function(on_false) <- prepare(no) do
      &branch(&1, predicate, on_true, on_false)
    end
  end

  defp prepare({:object, members}), do: prepare_members(members, [], %Object{}, :ordered)

  defp prepare({:assignment, kind, {:access, key}, rhs}) when is_binary(key),
    do: field(field_edit(kind, rhs), key)

  defp prepare(_filter), do: :fallback

  # Only an update runs its RHS on the field. Assignment and compound
  # assignment evaluate theirs on the whole input, so require a literal.
  def field_edit(:update, filter), do: prepare(filter)
  def field_edit(:assign, {:literal, _} = filter), do: prepare(filter)

  def field_edit({:compound, op}, {:literal, value}),
    do: prepare(Assignment.compound_update(op, value))

  def field_edit(_, _), do: :fallback

  defp pipe(item, left, right) do
    with {:ok, value} <- left.(item), do: right.(value)
  end

  # jq evaluates the right operand first, including when both can fail.
  defp field_binary(item, operator, left, right)
       when is_map(item) and not is_struct(item, Object),
       do: Operators.binary(operator, Map.get(item, left), Map.get(item, right))

  defp field_binary(item, operator, left, right) do
    with {:ok, b} <- Path.access(item, right),
         {:ok, a} <- Path.access(item, left) do
      Operators.binary(operator, a, b)
    end
  end

  defp binary(item, operator, lhs, rhs) do
    with {:ok, b} <- rhs.(item),
         {:ok, a} <- lhs.(item) do
      Operators.binary(operator, a, b)
    end
  end

  defp branch(item, predicate, on_true, on_false) do
    with {:ok, value} <- predicate.(item) do
      if Core.truthy?(value), do: on_true.(item), else: on_false.(item)
    end
  end

  # Build the field order once. Repeated keys keep their first position,
  # but every value expression must still run in source order.
  defp prepare_members([], reversed, template, mode) do
    members = :lists.reverse(reversed)

    case mode do
      :ordered -> &build(members, &1, template.fields, template)
      convert -> &build_public(members, &1, template.fields, convert)
    end
  end

  defp prepare_members([{{:literal, key}, filter} | rest], reversed, template, mode)
       when is_binary(key) do
    filter = if filter === :shorthand, do: {:access, key}, else: filter

    case prepare(filter) do
      :fallback ->
        :fallback

      project ->
        prepare_members(rest, [{key, project} | reversed], Object.put(template, key, nil), mode)
    end
  end

  defp prepare_members(_members, _reversed, _template, _mode), do: :fallback

  # Write pairs together to avoid copying the intermediate map for each key.
  defverified build_public([{k, first}, {j, second} | rest], item, fields, convert) do
    with {:ok, a} <- first.(item),
         {:ok, b} <- second.(item) do
      build_public(rest, item, %{fields | k => convert.(a), j => convert.(b)}, convert)
    end
  end

  defverified build_public([], _item, fields, _convert), do: {:ok, fields}

  defverified build_public([{key, project} | rest], item, fields, convert) do
    with {:ok, value} <- project.(item) do
      build_public(rest, item, %{fields | key => convert.(value)}, convert)
    end
  end

  defp build([], _item, fields, template), do: {:ok, %{template | fields: fields}}

  defp build([{key, project} | rest], item, fields, template) do
    with {:ok, value} <- project.(item) do
      build(rest, item, %{fields | key => value}, template)
    end
  end

  def edit({:assign, value}, suffix), do: at_path(prepare({:literal, value}), suffix)
  def edit({:update, filter, _}, suffix), do: at_path(prepare(filter), suffix)

  defp at_path(project, []), do: project
  defp at_path(project, [key]), do: field(project, key)

  defp field(:fallback, _key), do: :fallback
  defp field(project, key), do: &Path.update_field(&1, key, project)

  def map({:array, items}, project), do: map(items, project)
  def map(items, project), do: collect(items, project, [])

  defp collect([], _project, reversed), do: {:ok, {:array, :lists.reverse(reversed, [])}}

  defp collect([item | rest], project, reversed) do
    case project.(item) do
      {:ok, value} -> collect(rest, project, [value | reversed])
      {:error, _} = error -> error
      :skip -> collect(rest, project, reversed)
    end
  end
end

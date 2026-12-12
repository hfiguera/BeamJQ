defmodule BeamJQ.Compiler do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]

  alias BeamJQ.{
    Decimal,
    JSON.Parser,
    Modules,
    Number,
    Object,
    Operators,
    Program,
    Resolver,
    RuntimeError
  }

  defguardp identifier_start?(c) when c in ?A..?Z or c in ?a..?z or c == ?_

  @qualified ~r/\A[A-Za-z_][A-Za-z_0-9]*(?:::[A-Za-z_][A-Za-z_0-9]*)*/
  @number ~r/\A(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?/
  @formatter ~r/\A[A-Za-z_0-9]+/
  @string_text ~r/\A[^"\\]+/
  @string_escapes ~r/\A(?:\\[^u(]|\\u[A-Za-z0-9]{0,4})+/
  @assignments [
    {"|=", :update},
    {"=", :assign},
    {"+=", {:compound, :add}},
    {"-=", {:compound, :subtract}},
    {"*=", {:compound, :multiply}},
    {"/=", {:compound, :divide}},
    {"%=", {:compound, :remainder}},
    {"//=", {:compound, :alternative}}
  ]
  @disjunction [{"or", :or}]
  @conjunction [{"and", :and}]
  @comparisons [{"==", :eq}, {"!=", :neq}, {"<=", :lte}, {">=", :gte}, {"<", :lt}, {">", :gt}]
  @addition [{"+", :add}, {"-", :subtract}]
  @multiplication [{"*", :multiply}, {"/", :divide}, {"%", :remainder}]
  @literals %{
    "null" => {:literal, nil},
    "true" => {:literal, true},
    "false" => {:literal, false}
  }
  @keywords ~w(as import include module def if then else elif and or end reduce foreach try catch label break)

  def interpolate_string(prefix, expression, formatter),
    do: {:binary, :add, prefix, {:pipe, expression, {:format, formatter}}}

  def compile(source, options) do
    with {:ok, unit} <- parse_unit(source, :program) do
      unit
      |> Modules.link()
      |> Resolver.resolve_program(unit.source, options)
      |> Program.from_resolution()
    end
  end

  def parse_unit(source, mode) do
    with {:ok, metadata, rest} <- read_module(skip_whitespace(source)),
         {:ok, imports, rest} <- read_imports(rest, []),
         {:ok, filter} <- parse(unit_source(rest, mode)) do
      {:ok,
       %{metadata: metadata, imports: imports, filter: filter, source: unit_source(source, mode)}}
    end
  end

  defp unit_source(source, :module), do: source <> "\n."
  defp unit_source(source, :program), do: source

  defp read_module(source) do
    case take_identifier(source) do
      {:ok, "module", rest} -> read_metadata(skip_whitespace(rest))
      _ -> {:ok, %Object{}, source}
    end
  end

  defp read_metadata(source) do
    with {:ok, filter, rest} <- parse_pipe(source),
         {:ok, metadata} <- module_metadata(filter),
         {:ok, rest} <- close(rest, ";") do
      {:ok, metadata, skip_whitespace(rest)}
    end
  end

  defp module_metadata(filter) do
    case constant(filter) do
      {:ok, %Object{} = metadata} -> {:ok, metadata}
      {:ok, _value} -> {:error, "Module metadata must be an object"}
      :dynamic -> {:error, "Module metadata must be constant"}
    end
  end

  defp constant({:literal, value}), do: {:ok, value}

  defp constant({:binary, operator, left, right})
       when operator in [
              :add,
              :subtract,
              :multiply,
              :divide,
              :remainder,
              :eq,
              :neq,
              :lt,
              :lte,
              :gt,
              :gte
            ] do
    with {:ok, left} <- constant(left),
         {:ok, right} <- constant(right),
         {:ok, result} <- Operators.binary(operator, left, right) do
      {:ok, result}
    else
      _nonconstant -> :dynamic
    end
  end

  defp constant({:object, members}) do
    Enum.reduce_while(members, {:ok, %Object{}}, &constant_member/2)
  end

  defp constant({:array, {:comma, filters}}), do: constant_array(filters)
  defp constant({:array, filter}), do: constant_array([filter])
  defp constant(_filter), do: :dynamic

  defp constant_member({key, value}, {:ok, object}) do
    with {:ok, key} when is_binary(key) <- constant(key),
         {:ok, value} <- constant(value) do
      {:cont, {:ok, Object.put(object, key, value)}}
    else
      _nonconstant -> {:halt, :dynamic}
    end
  end

  defp constant_array(filters) do
    Enum.reduce_while(filters, [], fn filter, values ->
      case constant(filter) do
        {:ok, value} -> {:cont, [value | values]}
        :dynamic -> {:halt, :dynamic}
      end
    end)
    |> case do
      :dynamic -> :dynamic
      values -> {:ok, {:array, Enum.reverse(values)}}
    end
  end

  defp read_imports(source, imports) do
    case take_identifier(source) do
      {:ok, kind, rest} when kind in ["import", "include"] ->
        read_import_tail(skip_whitespace(rest), kind, imports)

      _ ->
        {:ok, Enum.reverse(imports), source}
    end
  end

  defp read_import_tail(source, kind, imports) do
    with {:ok, import, rest} <- read_import(source, kind) do
      read_imports(rest, [import | imports])
    end
  end

  defp read_import(<<?", _::binary>> = source, kind) do
    with {:ok, filter, rest} <- read_quoted(source),
         {:ok, path} <- import_path(filter),
         {:ok, alias_name, rest} <- read_import_alias(skip_whitespace(rest), kind),
         {:ok, metadata, rest} <- read_import_metadata(skip_whitespace(rest)) do
      {:ok, %{path: path, alias: alias_name, metadata: metadata}, rest}
    end
  end

  defp read_import(source, _kind), do: syntax_error("expected an import path", source)

  defp import_path({:literal, path}), do: {:ok, path}
  defp import_path(_filter), do: {:error, "Import path must be constant"}

  defp read_import_alias(source, "include"), do: {:ok, :include, source}

  defp read_import_alias(source, "import") do
    with {:ok, rest} <- require_keyword(source, "as") do
      read_import_target(rest)
    end
  end

  defp read_import_target(<<"$", _::binary>> = source) do
    with {:ok, name, rest} <- read_variable(source), do: {:ok, {:data, name}, rest}
  end

  defp read_import_target(source) do
    with {:ok, name, rest} <- read_function_name(source), do: {:ok, {:namespace, name}, rest}
  end

  defp read_import_metadata(<<";", rest::binary>>), do: {:ok, %Object{}, skip_whitespace(rest)}
  defp read_import_metadata(source), do: read_metadata(source)

  def parse(source) do
    case parse_pipe(skip_whitespace(source)) do
      {:ok, filter, ""} -> {:ok, filter}
      {:ok, _filter, rest} -> syntax_error("expected end of filter", rest)
      {:error, _reason} = error -> error
    end
  end

  defp parse_pipe(source, context \\ :query) do
    case parse_expression(source, context) do
      {:ok, left, <<"|", rest::binary>>} ->
        with {:ok, right, rest} <- parse_pipe(skip_whitespace(rest), context) do
          {:ok, {:pipe, left, right}, rest}
        end

      result ->
        result
    end
  end

  defp parse_expression(source, :query), do: parse_comma(source, [])
  defp parse_expression(source, :member), do: parse_alternative(source)

  defp parse_comma(source, branches) do
    with {:ok, filter, rest} <- read_query_part(source) do
      case rest do
        <<",", rest::binary>> ->
          parse_comma(skip_whitespace(rest), [filter | branches])

        _ when branches == [] ->
          {:ok, filter, rest}

        _ ->
          {:ok, {:comma, flatten_commas(Enum.reverse([filter | branches]))}, rest}
      end
    end
  end

  defp read_query_part(source) do
    case take_identifier(source) do
      {:ok, "def", rest} -> read_definition(skip_whitespace(rest))
      {:ok, "label", rest} -> read_label(skip_whitespace(rest))
      _ -> read_binding(source)
    end
  end

  defp read_label(source) do
    with {:ok, name, rest} <- read_variable(source),
         {:ok, rest} <- close(skip_whitespace(rest), "|"),
         {:ok, body, rest} <- parse_pipe(skip_whitespace(rest)) do
      {:ok, {:label, name, body}, rest}
    end
  end

  defp read_binding(source) do
    with {:ok, filter, rest} <- parse_alternative(source) do
      case take_identifier(rest) do
        {:ok, "as", rest} -> read_binding_body(filter, skip_whitespace(rest))
        _ -> {:ok, filter, rest}
      end
    end
  end

  defp read_binding_body(filter, source) do
    with {:ok, patterns, rest} <- read_patterns(source, []),
         {:ok, rest} <- close(skip_whitespace(rest), "|"),
         {:ok, body, rest} <- parse_pipe(skip_whitespace(rest)) do
      {:ok, binding(patterns, filter, body), rest}
    end
  end

  defp binding([{[name], []}], filter, body), do: {:bind, name, filter, body}
  defp binding(patterns, filter, body), do: {:destructure, patterns, filter, body}

  defp read_patterns(source, patterns) do
    with {:ok, pattern, rest} <- read_pattern(source) do
      case skip_whitespace(rest) do
        <<"?//", rest::binary>> -> read_patterns(skip_whitespace(rest), [pattern | patterns])
        rest -> {:ok, Enum.reverse([pattern | patterns]), rest}
      end
    end
  end

  defp read_pattern(<<"[", rest::binary>>) do
    with {:ok, children, rest} <- pattern_items(rest, "]", &read_pattern/1, []) do
      # jq indexes array patterns from right to left.
      children =
        children
        |> Enum.with_index()
        |> Enum.reverse()
        |> Enum.map(fn {pattern, index} -> {{:literal, index}, pattern} end)

      {:ok, {[], children}, rest}
    end
  end

  defp read_pattern(<<"{", rest::binary>>) do
    with {:ok, children, rest} <- pattern_items(rest, "}", &read_pattern_member/1, []) do
      {:ok, {[], children}, rest}
    end
  end

  defp read_pattern(source) do
    with {:ok, name, rest} <- read_variable(source), do: {:ok, {[name], []}, rest}
  end

  defp pattern_items(source, terminator, read, items) do
    with {:ok, item, rest} <- read.(skip_whitespace(source)) do
      pattern_tail(skip_whitespace(rest), terminator, read, [item | items])
    end
  end

  defp pattern_tail(<<",", rest::binary>>, terminator, read, items),
    do: pattern_items(rest, terminator, read, items)

  defp pattern_tail(rest, terminator, _read, items) do
    with {:ok, rest} <- close(rest, terminator), do: {:ok, Enum.reverse(items), rest}
  end

  defp read_pattern_member(<<"$", _::binary>> = source) do
    with {:ok, name, rest} <- read_variable(source) do
      read_pattern_alias(name, skip_whitespace(rest))
    end
  end

  defp read_pattern_member(source) do
    with {:ok, key, rest} <- read_pattern_key(source),
         {:ok, rest} <- close(skip_whitespace(rest), ":"),
         {:ok, pattern, rest} <- read_pattern(skip_whitespace(rest)) do
      {:ok, {key, pattern}, rest}
    end
  end

  defp read_pattern_alias(name, <<":", rest::binary>>) do
    with {:ok, {names, children}, rest} <- read_pattern(skip_whitespace(rest)),
         do: {:ok, {{:literal, name}, {[name | names], children}}, rest}
  end

  defp read_pattern_alias(name, rest), do: {:ok, {{:literal, name}, {[name], []}}, rest}

  defp read_pattern_key(<<"(", inner::binary>>) do
    with {:ok, key, rest} <- read_group(inner),
         :ok <- validate_pattern_key(key, skip_whitespace(inner)) do
      {:ok, key, rest}
    end
  end

  defp read_pattern_key(<<start, _::binary>> = source) when start in [?", ?@],
    do: read_quoted(source)

  defp read_pattern_key(source) do
    with {:ok, key, rest} <- read_static_key(source), do: {:ok, {:literal, key}, rest}
  end

  defp validate_pattern_key(_key, <<"-", _::binary>>), do: :ok
  defp validate_pattern_key(key, _source), do: validate_key(key)

  defp read_definition(source) do
    with {:ok, name, rest} <- read_function_name(source),
         {:ok, params, rest} <- read_parameters(skip_whitespace(rest)),
         {:ok, rest} <- close(skip_whitespace(rest), ":"),
         {:ok, body, rest} <- parse_pipe(skip_whitespace(rest)),
         {:ok, rest} <- close(rest, ";"),
         {:ok, continuation, rest} <- parse_pipe(skip_whitespace(rest)) do
      {:ok, {:declare, name, params, body, continuation}, rest}
    end
  end

  defp read_parameters(<<"(", rest::binary>>), do: read_arguments(rest, &read_parameter/1, [])
  defp read_parameters(rest), do: {:ok, [], rest}

  defp read_parameter(<<"$", _::binary>> = source) do
    with {:ok, name, rest} <- read_variable(source), do: {:ok, {:value, name}, rest}
  end

  defp read_parameter(source) do
    with {:ok, name, rest} <- read_function_name(source), do: {:ok, {:filter, name}, rest}
  end

  defp read_function_name(source) do
    case take_identifier(source) do
      {:ok, name, rest} when name not in @keywords -> {:ok, name, rest}
      _ -> syntax_error("expected a filter name", source)
    end
  end

  defp read_arguments(source, read_argument, arguments) do
    with {:ok, argument, rest} <- read_argument.(skip_whitespace(source)) do
      case skip_whitespace(rest) do
        <<";", rest::binary>> -> read_arguments(rest, read_argument, [argument | arguments])
        <<")", rest::binary>> -> {:ok, Enum.reverse([argument | arguments]), rest}
        rest -> syntax_error("expected ';' or ')'", rest)
      end
    end
  end

  defp parse_alternative(source) do
    case parse_assignment(source) do
      {:ok, left, <<"//", rest::binary>>} ->
        with {:ok, right, rest} <- parse_alternative(skip_whitespace(rest)) do
          {:ok, {:alternative, left, right}, rest}
        end

      result ->
        result
    end
  end

  defp parse_assignment(source) do
    with {:ok, left, rest} <- parse_disjunction(source) do
      parse_assignment_tail(left, rest, take_operator(rest, @assignments))
    end
  end

  defp parse_assignment_tail(left, source, nil), do: {:ok, left, source}

  defp parse_assignment_tail(left, _source, {operator, right_source}) do
    with {:ok, right, rest} <- parse_disjunction(right_source),
         :ok <- check_assignment_tail(rest) do
      {:ok, {:assignment, operator, left, right}, rest}
    end
  end

  defp check_assignment_tail(source) do
    case take_operator(source, @assignments) do
      nil -> :ok
      _ -> syntax_error("expected parentheses around chained assignments", source)
    end
  end

  defp parse_disjunction(source), do: parse_binary(source, &parse_conjunction/1, @disjunction)
  defp parse_conjunction(source), do: parse_binary(source, &parse_comparison/1, @conjunction)

  defp flatten_commas(filters) do
    Enum.flat_map(filters, fn
      {:comma, branches} -> branches
      filter -> [filter]
    end)
  end

  defp parse_comparison(source) do
    with {:ok, left, rest} <- parse_addition(source) do
      parse_comparison_tail(left, rest)
    end
  end

  defp parse_comparison_tail(left, source) do
    case take_operator(source, @comparisons) do
      {operator, right_source} ->
        with {:ok, right, rest} <- parse_addition(right_source),
             :ok <- check_comparison_tail(rest) do
          {:ok, {:binary, operator, left, right}, rest}
        end

      nil ->
        {:ok, left, source}
    end
  end

  defp check_comparison_tail(source) do
    case take_operator(source, @comparisons) do
      nil -> :ok
      _ -> syntax_error("expected parentheses around chained comparisons", source)
    end
  end

  defp parse_addition(source), do: parse_binary(source, &parse_multiplication/1, @addition)
  defp parse_multiplication(source), do: parse_binary(source, &parse_term/1, @multiplication)

  defp parse_binary(source, operand, operators) do
    with {:ok, left, rest} <- operand.(source),
         do: parse_binary_tail(left, rest, operand, operators)
  end

  defp parse_binary_tail(left, source, operand, operators) do
    case take_operator(source, operators) do
      {operator, right_source} ->
        with {:ok, right, rest} <- operand.(right_source) do
          parse_binary_tail(infix_filter(operator, left, right), rest, operand, operators)
        end

      nil ->
        {:ok, left, source}
    end
  end

  def infix_filter(:and, left, right) do
    {:conditional, left, {:pipe, right, :truthy}, {:literal, false}}
  end

  def infix_filter(:or, left, right) do
    {:conditional, left, {:literal, true}, {:pipe, right, :truthy}}
  end

  def infix_filter(operator, left, right), do: {:binary, operator, left, right}

  # Closing delimiters unwind every precedence level.
  defp take_operator("", _), do: nil
  defp take_operator(<<c, _::binary>>, _) when c in [?), ?], ?}, ?,, ?;], do: nil

  defp take_operator(source, operators) do
    Enum.find_value(operators, &read_operator(source, &1))
  end

  defp read_operator(source, {token, operator}) when operator in [:and, :or] do
    case take_identifier(source) do
      {:ok, ^token, rest} -> {operator, skip_whitespace(rest)}
      _ -> nil
    end
  end

  defp read_operator(<<"//", _::binary>>, {"/", :divide}), do: nil

  defp read_operator(<<symbol, ?=, _::binary>>, {<<symbol>>, _operator})
       when symbol in [?+, ?-, ?*, ?/, ?%],
       do: nil

  defp read_operator(source, {token, operator}) do
    size = byte_size(token)

    case source do
      <<^token::binary-size(^size), rest::binary>> -> {operator, skip_whitespace(rest)}
      _ -> nil
    end
  end

  defp parse_term(<<"-", rest::binary>>) do
    with {:ok, filter, rest} <- parse_term(skip_whitespace(rest)) do
      {:ok, negate(filter), rest}
    end
  end

  defp parse_term(source) do
    with {:ok, filter, rest} <- read_term(source) do
      read_accessors(filter, skip_whitespace(rest))
    end
  end

  defp negate({:literal, number}) when is_numeric(number), do: {:literal, Number.negate(number)}
  defp negate(filter), do: {:negate, filter}

  defp read_term(<<"..", rest::binary>>), do: {:ok, {:invoke, "recurse", []}, rest}

  defp read_term(<<".", digit, _::binary>> = source) when digit in ?0..?9,
    do: read_number(source)

  defp read_term(<<".", rest::binary>>) do
    case read_dot(:identity, rest) do
      :none -> {:ok, :identity, rest}
      result -> result
    end
  end

  defp read_term(<<"\"", _::binary>> = source), do: read_quoted(source)
  defp read_term(<<"@", rest::binary>>), do: read_format(rest, :filter)

  defp read_term(<<"(", rest::binary>>), do: read_group(rest)
  defp read_term(<<"[", rest::binary>>), do: read_array(skip_whitespace(rest))
  defp read_term(<<"{", rest::binary>>), do: read_object(skip_whitespace(rest), [])

  defp read_term(<<digit, _::binary>> = source) when digit in ?0..?9, do: read_number(source)

  defp read_term(<<"$", rest::binary>> = source) do
    case take_string_chunk(@qualified, rest) do
      {:ok, name, rest} -> {:ok, variable(name, source), rest}
      {:error, _} -> syntax_error("expected a name after '$'", source)
    end
  end

  defp read_term(source) do
    case take_identifier(source) do
      {:ok, "if", rest} ->
        read_conditional(rest)

      {:ok, "try", rest} ->
        read_try(rest)

      {:ok, "reduce", rest} ->
        read_fold(:reduce, rest)

      {:ok, "foreach", rest} ->
        read_fold(:foreach, rest)

      {:ok, "break", rest} ->
        with {:ok, name, rest} <- read_variable(skip_whitespace(rest)),
             do: {:ok, {:break, name}, rest}

      {:ok, name, rest} when name not in @keywords ->
        read_qualified_filter(name, rest, source)

      {:ok, _, _} ->
        syntax_error("expected a supported filter", source)

      :none ->
        syntax_error("expected a supported filter", source)
    end
  end

  defp read_qualified_filter(_name, <<"::", _::binary>>, source) do
    with {:ok, qualified, rest} <- take_string_chunk(@qualified, source),
         do: read_named_filter(qualified, skip_whitespace(rest))
  end

  defp read_qualified_filter(name, rest, _source),
    do: read_named_filter(name, skip_whitespace(rest))

  defp read_fold(kind, source) do
    with {:ok, generator, rest} <- parse_alternative(skip_whitespace(source)),
         {:ok, rest} <- require_keyword(rest, "as"),
         {:ok, patterns, rest} <- read_patterns(rest, []),
         {:ok, rest} <- close(skip_whitespace(rest), "("),
         {:ok, clauses, rest} <- read_arguments(rest, &parse_pipe/1, []),
         {:ok, initial, update, mode} <- fold_clauses(kind, clauses) do
      {:ok, {:fold, generator, fold_binding(patterns), initial, update, mode}, rest}
    end
  end

  defp fold_binding([{[name], []}]), do: name
  defp fold_binding(patterns), do: patterns

  defp fold_clauses(:reduce, [initial, update]), do: {:ok, initial, update, :reduce}

  defp fold_clauses(:foreach, [initial, update]),
    do: {:ok, initial, update, {:foreach, :identity}}

  defp fold_clauses(:foreach, [initial, update, extract]),
    do: {:ok, initial, update, {:foreach, extract}}

  defp fold_clauses(:reduce, _clauses), do: {:error, "reduce expects (initial; update)"}

  defp fold_clauses(:foreach, _clauses),
    do: {:error, "foreach expects (initial; update; extract) or (initial; update)"}

  defp read_named_filter(name, <<"(", rest::binary>>) do
    with {:ok, arguments, rest} <- read_arguments(rest, &parse_pipe/1, []) do
      {:ok, {:invoke, name, arguments}, rest}
    end
  end

  defp read_named_filter(name, rest) do
    case @literals do
      %{^name => filter} -> {:ok, filter, rest}
      _ -> {:ok, {:invoke, name, []}, rest}
    end
  end

  defp read_variable(<<"$", rest::binary>> = source) do
    case take_identifier(rest) do
      {:ok, _, _} = variable -> variable
      :none -> syntax_error("expected a name after '$'", source)
    end
  end

  defp read_variable(source), do: syntax_error("expected a variable binding", source)

  defp variable("__loc__", source), do: {:location, byte_size(source)}
  defp variable(name, _source), do: {:variable, name}

  defp read_try(source) do
    with {:ok, body, rest} <- parse_term(skip_whitespace(source)) do
      case take_identifier(rest) do
        {:ok, "catch", rest} ->
          read_handler(body, skip_whitespace(rest))

        _ ->
          {:ok, {:try, body, :empty}, rest}
      end
    end
  end

  defp read_handler(body, source) do
    with {:ok, handler, rest} <- parse_term(source) do
      {:ok, {:try, body, handler}, rest}
    end
  end

  defp read_conditional(source) do
    with {:ok, condition, rest} <- parse_pipe(skip_whitespace(source)),
         {:ok, rest} <- require_keyword(rest, "then"),
         {:ok, on_true, rest} <- parse_pipe(rest),
         {:ok, on_false, rest} <- read_conditional_tail(rest) do
      {:ok, {:conditional, condition, on_true, on_false}, rest}
    end
  end

  defp read_conditional_tail(source) do
    case take_identifier(source) do
      {:ok, "end", rest} ->
        {:ok, :identity, rest}

      {:ok, "elif", rest} ->
        read_conditional(rest)

      {:ok, "else", rest} ->
        with {:ok, filter, rest} <- parse_pipe(skip_whitespace(rest)),
             {:ok, rest} <- require_keyword(rest, "end") do
          {:ok, filter, rest}
        end

      _ ->
        syntax_error("expected 'elif', 'else', or 'end'", source)
    end
  end

  defp require_keyword(source, keyword) do
    case take_identifier(source) do
      {:ok, ^keyword, rest} -> {:ok, skip_whitespace(rest)}
      _ -> syntax_error("expected '#{keyword}'", source)
    end
  end

  defp read_number(source) do
    case Regex.run(@number, source, return: :index) do
      [{0, size}] ->
        <<literal::binary-size(^size), rest::binary>> = source

        with {:ok, number} <- parse_number(literal), do: {:ok, {:literal, number}, rest}

      nil ->
        syntax_error("expected a number", source)
    end
  end

  defp parse_number(literal), do: Decimal.parse(literal)

  defp read_format(source, context) do
    case take_string_chunk(@formatter, source) do
      {:ok, name, rest} -> read_format_tail(skip_whitespace(rest), name, context)
      {:error, _} -> syntax_error("expected a formatter name", "@" <> source)
    end
  end

  defp read_format_tail(<<"\"", content::binary>>, name, _context),
    do: read_template(content, name)

  defp read_format_tail(rest, name, :filter), do: {:ok, {:format, name}, rest}

  defp read_format_tail(rest, _name, :string),
    do: syntax_error("expected a quoted string after the formatter", rest)

  defp read_template(source, name), do: read_template(source, name, {:literal, ""}, [])

  defp read_template(<<"\"", rest::binary>>, _name, prefix, text),
    do: {:ok, append_string_text(prefix, text), rest}

  defp read_template(<<"\\(", rest::binary>>, name, prefix, text) do
    with {:ok, expression, rest} <- read_group(rest) do
      prefix = interpolate_string(append_string_text(prefix, text), expression, name)
      read_template(rest, name, prefix, [])
    end
  end

  defp read_template(source, name, prefix, text) do
    with {:ok, chunk, rest} <- read_string_chunk(source) do
      read_template(rest, name, prefix, [chunk | text])
    end
  end

  defp append_string_text(prefix, []), do: prefix

  defp append_string_text({:literal, ""}, text),
    do: {:literal, text |> Enum.reverse() |> IO.iodata_to_binary()}

  defp append_string_text(prefix, text) do
    {:binary, :add, prefix, {:literal, text |> Enum.reverse() |> IO.iodata_to_binary()}}
  end

  defp read_string_chunk(<<"\\", _::binary>> = source) do
    with {:ok, escapes, rest} <- take_string_chunk(@string_escapes, source),
         {:ok, text} <- Parser.decode("\"" <> escapes <> "\"") do
      {:ok, text, rest}
    end
  end

  defp read_string_chunk(source), do: take_string_chunk(@string_text, source)

  defp take_string_chunk(pattern, source) do
    case Regex.run(pattern, source, return: :index) do
      [{0, size}] ->
        <<text::binary-size(^size), rest::binary>> = source
        {:ok, text, rest}

      nil ->
        syntax_error("expected a string fragment", source)
    end
  end

  defp read_quoted(<<"\"", rest::binary>>), do: read_template(rest, "text")
  defp read_quoted(<<"@", rest::binary>>), do: read_format(rest, :string)

  defp read_group(source) do
    with {:ok, filter, rest} <- parse_pipe(skip_whitespace(source)),
         {:ok, rest} <- close(rest, ")") do
      {:ok, filter, rest}
    end
  end

  defp read_array(<<"]", rest::binary>>), do: {:ok, {:literal, {:array, []}}, rest}

  defp read_array(source) do
    with {:ok, filter, rest} <- parse_pipe(source),
         {:ok, rest} <- close(rest, "]") do
      {:ok, array(filter), rest}
    end
  end

  defp array({:literal, value}), do: {:literal, {:array, [value]}}

  defp array({:comma, filters} = filter) do
    case Enum.split_with(filters, &match?({:literal, _}, &1)) do
      {literals, []} -> {:literal, {:array, Enum.map(literals, &elem(&1, 1))}}
      _ -> {:array, filter}
    end
  end

  defp array(filter), do: {:array, filter}

  defp read_object(<<"}", rest::binary>>, members), do: {:ok, object(Enum.reverse(members)), rest}

  defp read_object(source, members) do
    with {:ok, member, rest} <- read_member(source) do
      members = [member | members]

      case skip_whitespace(rest) do
        <<",", rest::binary>> -> read_object(skip_whitespace(rest), members)
        <<"}", _::binary>> = rest -> read_object(rest, members)
        rest -> syntax_error("expected ',' or '}'", rest)
      end
    end
  end

  defp read_member(<<"(", rest::binary>>) do
    with {:ok, key, rest} <- read_group(rest),
         :ok <- validate_key(key),
         {:ok, rest} <- close(skip_whitespace(rest), ":") do
      read_member_value(key, rest)
    end
  end

  defp read_member(<<"$", _::binary>> = source) do
    with {:ok, name, rest} <- read_variable(source) do
      variable = variable(name, source)

      case skip_whitespace(rest) do
        <<":", rest::binary>> -> read_member_value(variable, rest)
        rest -> {:ok, {{:literal, name}, variable}, rest}
      end
    end
  end

  defp read_member(<<start, _::binary>> = source) when start in [?", ?@] do
    with {:ok, key, rest} <- read_quoted(source) do
      case skip_whitespace(rest) do
        <<":", rest::binary>> -> read_member_value(key, rest)
        rest -> {:ok, {key, shorthand_value(key)}, rest}
      end
    end
  end

  defp read_member(source) do
    with {:ok, key, rest} <- read_static_key(source) do
      literal = {:literal, key}

      case skip_whitespace(rest) do
        <<":", rest::binary>> -> read_member_value(literal, rest)
        rest -> {:ok, {literal, {:access, key}}, rest}
      end
    end
  end

  defp shorthand_value({:literal, key}), do: {:access, key}
  defp shorthand_value(_key), do: :shorthand

  defp read_member_value(key, source) do
    with {:ok, value, rest} <- parse_pipe(skip_whitespace(source), :member) do
      {:ok, {key, value}, rest}
    end
  end

  defp validate_key({:literal, value}) when not is_binary(value) do
    {:error, RuntimeError.invalid_object_key(value).message}
  end

  defp validate_key(_key), do: :ok

  defp read_static_key(source) do
    case take_identifier(source) do
      :none -> syntax_error("expected an object key", source)
      key -> key
    end
  end

  defp object(members) do
    constant =
      Enum.reduce_while(members, %Object{}, fn
        {{:literal, key}, {:literal, value}}, object -> {:cont, Object.put(object, key, value)}
        _member, _object -> {:halt, :dynamic}
      end)

    case constant do
      :dynamic -> {:object, members}
      object -> {:literal, object}
    end
  end

  defp read_accessors(filter, <<"[", rest::binary>>) do
    with {:ok, next, rest} <- read_bracket(filter, rest) do
      read_accessors(next, skip_whitespace(rest))
    end
  end

  defp read_accessors(filter, <<".", rest::binary>>) do
    case read_dot(filter, rest) do
      {:ok, next, rest} -> read_accessors(next, skip_whitespace(rest))
      :none -> syntax_error("expected a field or index after '.'", rest)
      {:error, _} = error -> error
    end
  end

  defp read_accessors(filter, <<"?//", _::binary>> = rest), do: {:ok, filter, rest}

  defp read_accessors(filter, <<"?", rest::binary>>) do
    read_accessors({:optional, filter}, skip_whitespace(rest))
  end

  defp read_accessors(filter, rest), do: {:ok, filter, rest}

  defp read_dot(filter, source) do
    case take_identifier(source) do
      {:ok, key, rest} -> accessor(filter, {:access, key}, rest)
      :none -> read_dot_suffix(filter, skip_whitespace(source))
    end
  end

  defp take_identifier(<<first, tail::binary>> = source) when identifier_start?(first) do
    size = identifier_size(tail, 1)
    <<key::binary-size(^size), rest::binary>> = source
    {:ok, key, rest}
  end

  defp take_identifier(_), do: :none

  defp identifier_size(<<c, tail::binary>>, size) when identifier_start?(c) or c in ?0..?9,
    do: identifier_size(tail, size + 1)

  defp identifier_size(_, size), do: size

  defp read_dot_suffix(filter, <<start, _::binary>> = source) when start in [?", ?@] do
    case read_quoted(source) do
      {:ok, {:literal, key}, rest} -> accessor(filter, {:access, key}, rest)
      {:ok, key, rest} -> accessor(filter, {:index, key}, rest)
      {:error, _} = error -> error
    end
  end

  defp read_dot_suffix(filter, <<"[", rest::binary>>), do: read_bracket(filter, rest)
  defp read_dot_suffix(_filter, _rest), do: :none

  defp read_bracket(filter, source) do
    with {:ok, operation, rest} <- read_bracket_operation(skip_whitespace(source)),
         {:ok, rest} <- close(skip_whitespace(rest), "]") do
      accessor(filter, operation, rest)
    end
  end

  defp accessor(filter, operation, rest) do
    case skip_whitespace(rest) do
      <<"?//", _::binary>> = rest -> {:ok, chain(filter, operation), rest}
      <<"?", rest::binary>> -> {:ok, chain(filter, {:optional_access, operation}), rest}
      rest -> {:ok, chain(filter, operation), rest}
    end
  end

  defp chain(container, {:index, key}), do: {:index, container, key, false}

  defp chain(container, {:optional_access, {:index, key}}),
    do: {:index, container, key, true}

  defp chain(:identity, operation), do: operation
  defp chain(filter, operation), do: {:pipe, filter, operation}

  defp read_bracket_operation(<<"]", _::binary>> = rest), do: {:ok, :iterate, rest}

  defp read_bracket_operation(<<":", rest::binary>>) do
    with {:ok, last, rest} <- parse_pipe(skip_whitespace(rest)) do
      {:ok, slice({:literal, nil}, last), rest}
    end
  end

  defp read_bracket_operation(source) do
    with {:ok, key, rest} <- parse_pipe(source) do
      read_index_tail(key, skip_whitespace(rest))
    end
  end

  defp read_index_tail(first, <<":", rest::binary>>) do
    read_slice_end(first, skip_whitespace(rest))
  end

  defp read_index_tail({:literal, index}, rest)
       when is_integer(index) or is_binary(index),
       do: {:ok, {:access, index}, rest}

  defp read_index_tail(key, rest), do: {:ok, {:index, key}, rest}

  defp read_slice_end(first, <<"]", _::binary>> = rest),
    do: {:ok, slice(first, {:literal, nil}), rest}

  defp read_slice_end(first, source) do
    with {:ok, last, rest} <- parse_pipe(source), do: {:ok, slice(first, last), rest}
  end

  defp slice(first, last),
    do: {:index, {:object, [{{:literal, "start"}, first}, {{:literal, "end"}, last}]}}

  defp close(<<token::binary-size(1), rest::binary>>, token), do: {:ok, rest}
  defp close(source, token), do: syntax_error("expected '#{token}'", source)

  defp skip_whitespace(<<char, rest::binary>>) when char in [?\s, ?\t, ?\r, ?\n],
    do: skip_whitespace(rest)

  defp skip_whitespace(<<?#, rest::binary>>), do: skip_comment(rest)
  defp skip_whitespace(source), do: source

  defp skip_comment(<<?\\, escaped, rest::binary>>) when escaped in [?\\, ?\n],
    do: skip_comment(rest)

  defp skip_comment(<<?\\, ?\r, ?\n, rest::binary>>), do: skip_comment(rest)
  defp skip_comment(<<?\n, rest::binary>>), do: skip_whitespace(rest)
  defp skip_comment(<<_byte, rest::binary>>), do: skip_comment(rest)
  defp skip_comment(""), do: ""

  defp syntax_error(message, ""), do: {:error, "#{message} at end of source"}

  defp syntax_error(message, source),
    do: {:error, "#{message} near #{inspect(source, printable_limit: 24)}"}
end

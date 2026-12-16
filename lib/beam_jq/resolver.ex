defmodule BeamJQ.Resolver do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Builtins, Compiler, Modules, Numeric, Object, Pattern, RegexEngine}

  def select_filter(predicate), do: {:conditional, predicate, :identity, :empty}
  def map_filter(filter), do: {:array, {:pipe, :iterate, filter}}
  def map_values_filter(filter), do: {:assignment, :update, :iterate, filter}
  def order_filter(mode, key), do: {:order_by, mode, map_filter({:array, key})}

  def add_filter(generator, slot) do
    {:fold, generator, slot, {:literal, nil}, {:binary, :add, :identity, {:variable, slot}},
     :reduce}
  end

  def index_filter(pattern, :first), do: {:pipe, {:indices, pattern}, {:access, 0}}

  def index_filter(pattern, :last),
    do: {:pipe, {:indices, pattern}, {:pipe, {:slice, -1, nil}, {:access, 0}}}

  def inside_filter(container, slot),
    do: {:bind, slot, :identity, {:pipe, container, {:contains, {:variable, slot}}}}

  def label_filter(name, body) do
    key = {:label, name}
    matches_label = {:binary, :eq, :identity, {:variable, key}}
    handler = {:conditional, matches_label, :empty, {:invoke, "error", []}}
    {:bind, key, :new_label, {:try, body, handler}}
  end

  def break_filter(name), do: {:pipe, {:variable, {:label, name}}, {:invoke, "error", []}}

  def to_entries_filter(slot) do
    key = {:variable, slot}

    entry =
      {:object,
       [{{:literal, "key"}, key}, {{:literal, "value"}, {:index, :identity, key, false}}]}

    {:array, {:bind, slot, {:pipe, :keys_unsorted, :iterate}, entry}}
  end

  def from_entries_filter(slot) do
    key =
      {:alternative, {:access, "key"},
       {:alternative, {:access, "Key"}, {:alternative, {:access, "name"}, {:access, "Name"}}}}

    value = {:conditional, {:has, {:literal, "value"}}, {:access, "value"}, {:access, "Value"}}
    entries = map_filter({:object, [{key, value}]})
    merged = {:alternative, add_filter(:iterate, slot), {:literal, %Object{}}}
    {:pipe, entries, merged}
  end

  def index_rows_filter(stream, key, slot) do
    row = {:variable, slot}
    key_string = {:pipe, row, {:pipe, key, :tostring}}
    update = {:assignment, :assign, {:index, :identity, key_string, false}, row}
    {:fold, stream, slot, {:literal, %Object{}}, update, :reduce}
  end

  def sql_join_filter(index, slot, stream, key, mode) do
    lookup = {:index, {:variable, slot}, key, false}
    pair = {:array, {:comma, [:identity, lookup]}}

    body =
      case mode do
        :collect -> {:array, {:pipe, stream, pair}}
        :emit -> {:pipe, stream, pair}
        {:project, projection} -> {:pipe, stream, {:pipe, pair, projection}}
      end

    {:bind, slot, index, body}
  end

  def membership_filter(left, right),
    do: {:quantify, true, {:binary, :eq, left, right}, :identity}

  def truncate_stream_filter(stream, count_slot, entry_slot) do
    count = {:variable, count_slot}
    entry = {:variable, entry_slot}
    zero = {:decimal, "0", 0, false, 0}
    path = {:index, :identity, {:literal, zero}, false}
    entry_path = {:index, entry, {:literal, zero}, false}
    has_suffix = {:binary, :gt, {:pipe, path, :length}, count}
    bounds = {:object, [{{:literal, "start"}, count}, {{:literal, "end"}, {:literal, nil}}]}
    suffix = {:index, entry_path, bounds, false}
    rebase = {:setpath, {:literal, {:array, [zero]}}, suffix}
    truncate = {:bind, entry_slot, :identity, {:conditional, has_suffix, rebase, :empty}}
    {:bind, count_slot, :identity, {:pipe, {:literal, nil}, {:pipe, stream, truncate}}}
  end

  def isempty_filter(generator) do
    {:first, {:comma, [{:pipe, generator, {:literal, false}}, {:literal, true}]}}
  end

  def skip_filter(count_filter, count_slot, generator, item_slot) do
    count = {:variable, count_slot}
    zero = {:literal, {:decimal, "0", 0, false, 0}}
    one = {:literal, {:decimal, "1", 0, false, 1}}
    decrement = {:binary, :subtract, :identity, one}
    remaining = {:conditional, {:binary, :lt, :identity, zero}, {:variable, item_slot}, :empty}
    skip_prefix = {:fold, generator, item_slot, count, decrement, {:foreach, remaining}}
    invalid_count = {:raise, {:literal, "skip doesn't support negative count"}}
    nonpositive = {:conditional, {:binary, :eq, count, zero}, generator, invalid_count}

    {:bind, count_slot, count_filter,
     {:conditional, {:binary, :gt, count, zero}, skip_prefix, nonpositive}}
  end

  def type_selector_filter(type), do: select_filter({:binary, :eq, :type, {:literal, type}})

  def container_selector_filter(mode) do
    predicate =
      case mode do
        :iterables ->
          {:conditional, {:binary, :eq, :identity, {:literal, "array"}}, {:literal, true},
           {:pipe, {:binary, :eq, :identity, {:literal, "object"}}, :truthy}}

        :scalars ->
          {:conditional, {:binary, :neq, :identity, {:literal, "array"}},
           {:pipe, {:binary, :neq, :identity, {:literal, "object"}}, :truthy}, {:literal, false}}
      end

    select_filter({:pipe, :type, predicate})
  end

  def recurse_filter(step, condition), do: {:recurse, {:pipe, step, select_filter(condition)}}

  def in_filter(container, slot) do
    {:bind, slot, :identity, {:pipe, container, {:has, {:variable, slot}}}}
  end

  @type_selectors %{
    "arrays" => "array",
    "objects" => "object",
    "booleans" => "boolean",
    "numbers" => "number",
    "strings" => "string"
  }

  @builtins %{
    {"all", 0} => {:quantify, false, :iterate, :identity},
    {"any", 0} => {:quantify, true, :iterate, :identity},
    {"debug", 0} => {:report, :debug},
    {"empty", 0} => :empty,
    {"explode", 0} => :explode,
    {"first", 0} => {:access, 0},
    {"have_decnum", 0} => {:literal, true},
    {"have_literal_numbers", 0} => {:literal, true},
    {"flatten", 0} => :flatten,
    {"fromjson", 0} => :fromjson,
    {"gmtime", 0} => {:time, :gmtime},
    {"halt", 0} => :halt,
    {"implode", 0} => :implode,
    {"infinite", 0} => {:literal, {:number, :positive_infinity}},
    {"input", 0} => :input,
    {"input_filename", 0} => :input_filename,
    {"input_line_number", 0} => :input_line_number,
    {"inputs", 0} => :inputs,
    {"keys", 0} => :keys,
    {"keys_unsorted", 0} => :keys_unsorted,
    {"last", 0} => {:access, -1},
    {"length", 0} => :length,
    {"ltrim", 0} => {:trim, :left},
    {"localtime", 0} => {:time, :localtime},
    {"max", 0} => {:order, :max},
    {"min", 0} => {:order, :min},
    {"mktime", 0} => {:time, :mktime},
    {"nan", 0} => {:literal, {:number, :nan}},
    {"isinfinite", 0} => {:number_predicate, :infinite},
    {"isnan", 0} => {:number_predicate, :nan},
    {"isnormal", 0} => {:number_predicate, :normal},
    {"not", 0} => :not,
    {"now", 0} => :now,
    {"recurse", 0} => {:recurse, {:optional_access, :iterate}},
    {"rtrim", 0} => {:trim, :right},
    {"sort", 0} => {:order, :sort},
    {"stderr", 0} => {:report, :stderr},
    {"tojson", 0} => :tojson,
    {"toboolean", 0} => :toboolean,
    {"tonumber", 0} => :tonumber,
    {"tostring", 0} => :tostring,
    {"trim", 0} => {:trim, :both},
    {"type", 0} => :type,
    {"unique", 0} => {:order, :unique},
    {"utf8bytelength", 0} => :utf8bytelength,
    {"error", 0} => {:raise, :identity}
  }

  def resolve_program(filter, source, options) do
    bindings = Keyword.fetch!(options, :bindings)
    arguments = Keyword.fetch!(options, :arguments)

    globals = Map.put_new(bindings, "ARGS", %{"named" => bindings, "positional" => arguments})

    {globals, env} = environment(Keyword.fetch!(options, :env), globals, filter, source)
    resolve(filter, module_scope(globals, Modules.context(source, options), env))
  end

  defverified environment(:system, globals, filter, source) do
    # Imported code can reference $ENV even if the main source does not.
    globals =
      if match?({:import, _, _}, filter) or String.contains?(source, "ENV") do
        Map.put_new_lazy(globals, "ENV", &System.get_env/0)
      else
        globals
      end

    {globals, :env}
  end

  defverified environment(env, globals, _filter, _source) do
    object = Object.from_map(env)
    {Map.put(globals, "ENV", object), {:literal, object}}
  end

  defp module_scope(globals, context, env),
    do: %{
      variables: %{},
      functions: %{},
      constants: globals,
      globals: globals,
      modules: context,
      env: env
    }

  defp resolve({:import, import, continuation}, scope) do
    case Modules.load(import, scope.modules) do
      {:ok, :missing} ->
        resolve(continuation, scope)

      {:ok, {:data, values}} ->
        resolve_data_import(import.alias, values, continuation, scope)

      {:ok, {:module, unit, context}} ->
        resolve_module(import.alias, unit, context, continuation, scope)

      {:error, _reason} = error ->
        error
    end
  end

  defp resolve({:module_exports, names, alias_name, continuation, caller}, scope) do
    names = scope.functions |> Map.take(names) |> then(&Modules.export_names(alias_name, &1))
    resolve(continuation, %{caller | functions: Map.merge(caller.functions, names)})
  end

  defp resolve({:location, remaining}, scope) do
    {name, source} = scope.modules.location
    prefix = binary_part(source, 0, byte_size(source) - remaining)
    line = length(:binary.matches(prefix, "\n")) + 1
    location = %Object{} |> Object.put("file", name) |> Object.put("line", line)
    {:ok, {:literal, location}}
  end

  defp resolve({:label, name, body}, scope), do: resolve(label_filter(name, body), scope)

  defp resolve({:break, name}, scope) do
    key = {:label, name}

    if Map.has_key?(scope.variables, key) do
      resolve(break_filter(name), scope)
    else
      {:error, "break used outside labeled control structure: $#{name}"}
    end
  end

  defp resolve({:variable, name}, scope), do: resolve_name(name, scope.variables, scope.constants)

  defp resolve({:bind, name, source, body}, scope) do
    slot = make_ref()

    with {:ok, source} <- resolve(source, scope),
         {:ok, body} <- resolve(body, put_in(scope.variables[name], slot)) do
      {:ok, {:bind, slot, source, body}}
    end
  end

  defp resolve({:destructure, patterns, source, body}, scope) do
    with {:ok, source} <- resolve(source, scope),
         {:ok, binding, body_scope} <- resolve_patterns(patterns, scope),
         {:ok, body} <- resolve(body, body_scope) do
      {:ok, {:destructure, binding, source, body}}
    end
  end

  defp resolve({:fold, source, binding, initial, update, mode}, scope) do
    with {:ok, [source, initial]} <- resolve_list([source, initial], scope),
         {:ok, binding, iteration_scope} <- resolve_binding(binding, scope),
         {:ok, update} <- resolve(update, iteration_scope),
         {:ok, mode} <- resolve_fold_mode(mode, iteration_scope) do
      {:ok, {:fold, source, binding, initial, update, mode}}
    end
  end

  defp resolve({:declare, name, params, body, continuation}, scope) do
    id = make_ref()
    signature = {name, length(params)}
    scope = put_in(scope.functions[signature], id)

    with {:ok, continuation} <- resolve(continuation, scope) do
      if references?(continuation, id) do
        resolve_definition(id, params, body, continuation, scope)
      else
        {:ok, continuation}
      end
    end
  end

  defp resolve({:invoke, name, arguments}, scope) do
    signature = {name, length(arguments)}

    with {:ok, arguments} <- resolve_list(arguments, scope) do
      case scope.functions do
        %{^signature => id} -> {:ok, {:call, id, arguments}}
        _ -> resolve_context_builtin(signature, arguments, scope)
      end
    end
  end

  defp resolve({:format, name}, scope) do
    case scope.functions do
      %{{"format", 1} => id} -> {:ok, {:call, id, [{:literal, name}]}}
      _ -> {:ok, builtin_formatter(name)}
    end
  end

  defp resolve({tag, child}, scope)
       when tag in [:array, :negate, :optional, :optional_access, :raise] do
    with {:ok, child} <- resolve(child, scope), do: {:ok, {tag, child}}
  end

  defp resolve({tag, left, right}, scope) when tag in [:pipe, :try, :alternative] do
    with {:ok, [left, right]} <- resolve_list([left, right], scope) do
      {:ok, {tag, left, right}}
    end
  end

  defp resolve({tag, operator, left, right}, scope) when tag in [:assignment, :binary] do
    with {:ok, [left, right]} <- resolve_list([left, right], scope) do
      {:ok, {tag, operator, left, right}}
    end
  end

  defp resolve({:index, container, key, optional?}, scope) do
    with {:ok, [container, key]} <- resolve_list([container, key], scope) do
      {:ok, {:index, container, key, optional?}}
    end
  end

  defp resolve({:conditional, condition, on_true, on_false}, scope) do
    with {:ok, [condition, on_true, on_false]} <-
           resolve_list([condition, on_true, on_false], scope) do
      {:ok, {:conditional, condition, on_true, on_false}}
    end
  end

  defp resolve({:comma, filters}, scope) do
    with {:ok, filters} <- resolve_list(filters, scope), do: {:ok, {:comma, filters}}
  end

  defp resolve({:object, members}, scope) do
    with {:ok, members} <- resolve_each(members, &resolve_member(&1, scope), []) do
      {:ok, {:object, members}}
    end
  end

  defp resolve(filter, _scope), do: {:ok, filter}

  defp resolve_data_import({:data, name}, values, continuation, scope) do
    constants = Map.merge(scope.constants, %{name => values, "#{name}::#{name}" => values})
    resolve(continuation, %{scope | constants: constants})
  end

  defp resolve_module(alias_name, unit, context, continuation, scope) do
    exports = {:module_exports, Modules.signatures(unit.filter), alias_name, continuation, scope}
    filter = Modules.append_exports(unit.filter, exports)

    resolve(
      Modules.link(%{unit | filter: filter}),
      module_scope(scope.globals, context, scope.env)
    )
  end

  defverified resolve_name(name, variables, constants) do
    case variables do
      %{^name => slot} ->
        {:ok, {:variable, slot}}

      _ ->
        case Map.fetch(constants, name) do
          {:ok, value} -> {:ok, {:literal, value}}
          :error -> {:error, "$" <> name <> " is not defined"}
        end
    end
  end

  defp resolve_context_builtin({"env", 0}, [], scope), do: {:ok, scope.env}

  defp resolve_context_builtin({name, 0}, [], %{modules: %{allow_imports: false}})
       when name in ["modulemeta", "get_prog_origin", "get_jq_origin"],
       do: {:error, "#{name}/0 is disabled when module imports are disabled"}

  defp resolve_context_builtin({"modulemeta", 0}, [], scope),
    do: {:ok, {:module_metadata, scope.modules}}

  defp resolve_context_builtin({"get_search_list", 0}, [], scope),
    do: {:ok, {:literal, {:array, scope.modules.paths}}}

  defp resolve_context_builtin({"get_prog_origin", 0}, [], scope),
    do: {:ok, {:literal, scope.modules.root}}

  defp resolve_context_builtin({"get_jq_origin", 0}, [], _scope),
    do: {:ok, {:literal, :beamjq |> :code.lib_dir() |> List.to_string()}}

  defp resolve_context_builtin(signature, arguments, _scope),
    do: resolve_builtin(signature, arguments)

  defp resolve_binding(name, scope) when is_binary(name) do
    slot = make_ref()
    {:ok, slot, put_in(scope.variables[name], slot)}
  end

  defp resolve_binding(patterns, scope), do: resolve_patterns(patterns, scope)

  defp resolve_patterns(patterns, scope) do
    with {:ok, matchers, names} <- Pattern.compile(patterns, &resolve(&1, scope)) do
      slots = Enum.map(names, fn _name -> make_ref() end)
      variables = Map.merge(scope.variables, Map.new(Enum.zip(names, slots)))
      {:ok, {matchers, slots}, %{scope | variables: variables}}
    end
  end

  defp resolve_fold_mode(:reduce, _scope), do: {:ok, :reduce}

  defp resolve_fold_mode({:foreach, extract}, scope) do
    with {:ok, extract} <- resolve(extract, scope), do: {:ok, {:foreach, extract}}
  end

  defp resolve_member({key, value}, scope) do
    with {:ok, [key, value]} <- resolve_list([key, value], scope), do: {:ok, {key, value}}
  end

  defp builtin_formatter("text"), do: :tostring
  defp builtin_formatter("json"), do: :tojson
  defp builtin_formatter(name), do: {:format_value, name}

  defp resolve_definition(id, params, body, continuation, scope) do
    {params, body_scope} = Enum.map_reduce(params, scope, &resolve_parameter/2)

    with {:ok, body} <- resolve(body, body_scope) do
      {:ok,
       {:define, id, Enum.map(params, &elem(&1, 0)), bind_parameters(params, body), continuation}}
    end
  end

  # jq resolves the bodies of definitions reachable from the continuation.
  defp references?({:call, id, _arguments}, id), do: true
  defp references?({:literal, _value}, _id), do: false
  defp references?(node, id) when is_tuple(node), do: references?(Tuple.to_list(node), id)
  defp references?(nodes, id) when is_list(nodes), do: Enum.any?(nodes, &references?(&1, id))
  defp references?(_node, _id), do: false

  defp resolve_parameter({:filter, name}, scope) do
    slot = make_ref()
    {{slot, nil}, put_in(scope.functions[{name, 0}], slot)}
  end

  defp resolve_parameter({:value, name}, scope) do
    slot = make_ref()
    binding = make_ref()
    {{slot, binding}, put_in(scope.variables[name], binding)}
  end

  defp bind_parameters(params, body) do
    List.foldr(params, body, fn
      {_slot, nil}, body -> body
      {slot, binding}, body -> {:bind, binding, {:call, slot, []}, body}
    end)
  end

  defp resolve_builtin({"error", 1}, [argument]), do: {:ok, {:raise, argument}}

  defp resolve_builtin({"builtins", 0}, []),
    do: {:ok, {:literal, {:array, Builtins.signatures()}}}

  defp resolve_builtin({"halt_error", 1}, [code]), do: {:ok, {:halt_error, code}}
  defp resolve_builtin({"bsearch", 1}, [target]), do: {:ok, {:lookup, :bsearch, target}}
  defp resolve_builtin({"_strindices", 1}, [target]), do: {:ok, {:lookup, :strindices, target}}
  defp resolve_builtin({"format", 1}, [name]), do: {:ok, {:format_filter, name}}

  defp resolve_builtin({"strptime", 1}, [pattern]), do: {:ok, {:time_format, :strptime, pattern}}
  defp resolve_builtin({"strftime", 1}, [pattern]), do: {:ok, {:time_format, :strftime, pattern}}

  defp resolve_builtin({"strflocaltime", 1}, [pattern]),
    do: {:ok, {:time_format, :strflocaltime, pattern}}

  # The one-argument jq wrappers also accept arrays. Only a known string
  # selects the same branch as an explicit null modifier.
  defp resolve_builtin({name, 1}, [{:literal, pattern} = argument])
       when name in ["test", "match"] and is_binary(pattern),
       do: resolve_builtin({name, 2}, [argument, {:literal, nil}])

  defp resolve_builtin({name, 2}, [{:literal, pattern}, {:literal, flags}])
       when name in ["test", "match"] and is_binary(pattern) and
              (is_binary(flags) or is_nil(flags)) do
    filter = {:prepared_regex, RegexEngine.prepare(pattern, flags), name == "test"}
    if name == "match", do: {:ok, {:pipe, filter, :iterate}}, else: {:ok, filter}
  end

  defp resolve_builtin({"_match_impl", 3}, [pattern, flags, test]),
    do: {:ok, {:regex_match, pattern, flags, test}}

  defp resolve_builtin({"path", 1}, [target]), do: {:ok, {:path, target}}
  defp resolve_builtin({"getpath", 1}, [path]), do: {:ok, {:getpath, path}}
  defp resolve_builtin({"setpath", 2}, [path, value]), do: {:ok, {:setpath, path, value}}
  defp resolve_builtin({"delpaths", 1}, [paths]), do: {:ok, {:delpaths, paths}}
  defp resolve_builtin({"has", 1}, [key]), do: {:ok, {:has, key}}

  defp resolve_builtin({"in", 1}, arguments) do
    lower_library(arguments, fn [container] -> in_filter(container, make_ref()) end)
  end

  defp resolve_builtin({"select", 1}, [predicate]), do: {:ok, select_filter(predicate)}
  defp resolve_builtin({"map", 1}, [filter]), do: {:ok, map_filter(filter)}

  defp resolve_builtin({"map_values", 1}, [filter]),
    do: {:ok, map_values_filter(filter)}

  defp resolve_builtin({"sort_by", 1}, [key]), do: {:ok, order_filter(:sort, key)}
  defp resolve_builtin({"group_by", 1}, [key]), do: {:ok, order_filter(:group, key)}
  defp resolve_builtin({"unique_by", 1}, [key]), do: {:ok, order_filter(:unique, key)}
  defp resolve_builtin({"min_by", 1}, [key]), do: {:ok, order_filter(:min, key)}
  defp resolve_builtin({"max_by", 1}, [key]), do: {:ok, order_filter(:max, key)}

  defp resolve_builtin({"add", 0}, []), do: {:ok, add_filter(:iterate, make_ref())}
  defp resolve_builtin({"add", 1}, [generator]), do: {:ok, add_filter(generator, make_ref())}

  defp resolve_builtin({name, 1}, [condition]) when name in ["any", "all"],
    do: {:ok, {:quantify, name == "any", :iterate, condition}}

  defp resolve_builtin({name, 2}, [generator, condition]) when name in ["any", "all"],
    do: {:ok, {:quantify, name == "any", generator, condition}}

  defp resolve_builtin({"flatten", 1}, [depth]), do: {:ok, {:flatten, depth}}
  defp resolve_builtin({"range", 1}, [stop]), do: {:ok, {:range, {:literal, 0}, stop}}
  defp resolve_builtin({"range", 2}, [start, stop]), do: {:ok, {:range, start, stop}}
  defp resolve_builtin({"range", 3}, [start, stop, step]), do: {:ok, {:range, start, stop, step}}
  defp resolve_builtin({"limit", 2}, [count, generator]), do: {:ok, {:limit, count, generator}}

  defp resolve_builtin({"first", 1}, [generator]), do: {:ok, {:first, generator}}
  defp resolve_builtin({"last", 1}, [generator]), do: {:ok, {:last, generator}}
  defp resolve_builtin({"nth", 1}, [index]), do: {:ok, {:index, :identity, index, false}}
  defp resolve_builtin({"nth", 2}, [index, generator]), do: {:ok, {:nth, index, generator}}

  defp resolve_builtin({"indices", 1}, [pattern]), do: {:ok, {:indices, pattern}}

  defp resolve_builtin({"index", 1}, [pattern]),
    do: {:ok, index_filter(pattern, :first)}

  defp resolve_builtin({"rindex", 1}, [pattern]),
    do: {:ok, index_filter(pattern, :last)}

  defp resolve_builtin({"contains", 1}, [pattern]), do: {:ok, {:contains, pattern}}

  defp resolve_builtin({"inside", 1}, [container]),
    do: {:ok, inside_filter(container, make_ref())}

  defp resolve_builtin({"startswith", 1}, [prefix]),
    do: {:ok, {:string_predicate, :startswith, prefix}}

  defp resolve_builtin({"endswith", 1}, [suffix]),
    do: {:ok, {:string_predicate, :endswith, suffix}}

  defp resolve_builtin({"ltrimstr", 1}, [prefix]),
    do: {:ok, trim_string(:startswith, prefix, make_ref())}

  defp resolve_builtin({"rtrimstr", 1}, [suffix]),
    do: {:ok, trim_string(:endswith, suffix, make_ref())}

  defp resolve_builtin({"trimstr", 1}, [pattern]),
    do: {:ok, trim_string(:both, pattern, make_ref())}

  defp resolve_builtin({"split", 1}, [separator]), do: {:ok, {:split, separator}}

  defp resolve_builtin({"join", 1}, [separator]),
    do: {:ok, join_filter(separator, make_ref(), make_ref())}

  defp resolve_builtin({"ascii_downcase", 0}, []),
    do: {:ok, ascii_case_filter(?A, ?Z, ?a - ?A)}

  defp resolve_builtin({"ascii_upcase", 0}, []),
    do: {:ok, ascii_case_filter(?a, ?z, ?A - ?a)}

  defp resolve_builtin({"recurse", 1}, [step]), do: {:ok, {:recurse, step}}

  defp resolve_builtin({"recurse", 2}, [step, condition]) do
    {:ok, recurse_filter(step, condition)}
  end

  defp resolve_builtin({"to_entries", 0}, []),
    do: {:ok, {:to_entries, to_entries_filter(make_ref())}}

  defp resolve_builtin({"from_entries", 0}, []), do: {:ok, from_entries_filter(make_ref())}

  defp resolve_builtin({"reverse", 0} = signature, []) do
    with {:ok, fallback} <- resolve_library(signature, []), do: {:ok, {:reverse_array, fallback}}
  end

  defp resolve_builtin({"INDEX", 1}, [key]), do: resolve_builtin({"INDEX", 2}, [:iterate, key])

  defp resolve_builtin({"INDEX", 2}, arguments) do
    lower_library(arguments, fn [stream, key] -> index_rows_filter(stream, key, make_ref()) end)
  end

  defp resolve_builtin({"JOIN", 2}, arguments) do
    lower_library(arguments, fn [index, key] ->
      sql_join_filter(index, make_ref(), :iterate, key, :collect)
    end)
  end

  defp resolve_builtin({"JOIN", 3}, arguments) do
    lower_library(arguments, fn [index, stream, key] ->
      sql_join_filter(index, make_ref(), stream, key, :emit)
    end)
  end

  defp resolve_builtin({"JOIN", 4}, arguments) do
    lower_library(arguments, fn [index, stream, key, projection] ->
      sql_join_filter(index, make_ref(), stream, key, {:project, projection})
    end)
  end

  defp resolve_builtin({"IN", 1}, arguments) do
    lower_library(arguments, fn [source] -> membership_filter(source, :identity) end)
  end

  defp resolve_builtin({"IN", 2}, arguments) do
    lower_library(arguments, fn [source, target] -> membership_filter(source, target) end)
  end

  defp resolve_builtin({"truncate_stream", 1}, arguments) do
    lower_library(arguments, fn [stream] ->
      truncate_stream_filter(stream, make_ref(), make_ref())
    end)
  end

  defp resolve_builtin({"isempty", 1}, arguments) do
    lower_library(arguments, fn [generator] -> isempty_filter(generator) end)
  end

  defp resolve_builtin({"skip", 2}, arguments) do
    lower_library(arguments, fn [count, generator] ->
      skip_filter(count, make_ref(), generator, make_ref())
    end)
  end

  defp resolve_builtin({name, 0}, []) when is_map_key(@type_selectors, name),
    do: {:ok, type_selector_filter(:erlang.map_get(name, @type_selectors))}

  defp resolve_builtin({"iterables", 0}, []), do: {:ok, container_selector_filter(:iterables)}
  defp resolve_builtin({"scalars", 0}, []), do: {:ok, container_selector_filter(:scalars)}

  defp resolve_builtin(signature, arguments) do
    with :error <- direct_builtin(signature),
         :error <- Numeric.fetch(signature) do
      resolve_library(signature, arguments)
    else
      {:ok, operation} when is_atom(operation) -> {:ok, operation}
      {:ok, filter} -> {:ok, filter}
      {:numeric, operation} -> {:ok, {:numeric, operation, arguments}}
    end
  end

  defverified direct_builtin(signature), do: Map.fetch(@builtins, signature)

  defp lower_library(arguments, build_body) do
    id = make_ref()
    parameters = Enum.map(arguments, fn _argument -> make_ref() end)
    parameter_calls = Enum.map(parameters, fn slot -> {:call, slot, []} end)
    {:ok, {:define, id, parameters, build_body.(parameter_calls), {:call, id, arguments}}}
  end

  defp resolve_library({name, arity} = signature, arguments) do
    with {:ok, source} <- Builtins.fetch(signature),
         {:ok, {:declare, ^name, params, body, :identity}} <- Compiler.parse(source) do
      id = make_ref()
      scope = %{variables: %{}, constants: %{}, functions: %{signature => id}}
      resolve_definition(id, params, body, {:call, id, arguments}, scope)
    else
      :error -> {:error, "#{name}/#{arity} is not defined"}
      {:error, _reason} = error -> error
    end
  end

  def ascii_case_filter(first, last, offset) do
    at_least_first = {:binary, :gte, :identity, {:literal, first}}
    at_most_last = {:binary, :lte, :identity, {:literal, last}}
    shift = {:binary, :add, :identity, {:literal, offset}}

    convert =
      {:conditional, at_least_first, {:conditional, at_most_last, shift, :identity}, :identity}

    {:pipe, :explode, {:pipe, map_filter(convert), :implode}}
  end

  def trim_string(:both, pattern, slot) do
    variable = {:variable, slot}
    trim = {:pipe, trim_match(:startswith, variable), trim_match(:endswith, variable)}
    {:bind, slot, pattern, trim}
  end

  def trim_string(predicate, pattern, slot),
    do: {:bind, slot, pattern, trim_match(predicate, {:variable, slot})}

  defp trim_match(predicate, pattern_value) do
    pattern_length = {:pipe, pattern_value, :length}
    {first, last} = trim_bounds(predicate, pattern_length)
    key = {:object, [{{:literal, "start"}, first}, {{:literal, "end"}, last}]}
    trim = {:index, :identity, key, false}
    condition = {:string_predicate, predicate, pattern_value}

    {:conditional, condition, trim, :identity}
  end

  defp trim_bounds(:startswith, size), do: {size, {:literal, nil}}
  defp trim_bounds(:endswith, size), do: {{:literal, nil}, {:binary, :subtract, :length, size}}

  def join_filter(separator, separator_slot, item) do
    empty = {:literal, ""}
    initial = {:literal, nil}
    append_separator = {:binary, :add, :identity, {:variable, separator_slot}}
    is_initial = {:binary, :eq, :identity, initial}
    prefix = {:conditional, is_initial, empty, append_separator}
    text = {:pipe, {:variable, item}, :join_value}
    update = {:binary, :add, prefix, text}
    fold = {:fold, :iterate, item, initial, update, :reduce}

    {:bind, separator_slot, separator, {:alternative, fold, empty}}
  end

  defp resolve_list(items, scope), do: resolve_each(items, &resolve(&1, scope), [])
  defp resolve_each([], _resolver, results), do: {:ok, Enum.reverse(results)}

  defp resolve_each([item | rest], resolver, results) do
    with {:ok, result} <- resolver.(item), do: resolve_each(rest, resolver, [result | results])
  end
end

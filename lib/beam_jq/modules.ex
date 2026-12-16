defmodule BeamJQ.Modules do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Compiler, JSON.Parser, Object, RuntimeError}

  def context(source, options) do
    name = Keyword.fetch!(options, :source_name)

    if Keyword.fetch!(options, :allow_imports) do
      search_context(name, source, Keyword.fetch!(options, :module_paths))
    else
      %{allow_imports: false, location: {name, source}, paths: []}
    end
  end

  defp search_context(name, source, paths) do
    origin = if name == "<top-level>", do: File.cwd!(), else: Path.dirname(Path.expand(name))

    %{
      allow_imports: true,
      origin: origin,
      root: origin,
      location: {name, source},
      paths: Enum.map(paths, &Path.expand/1),
      active: MapSet.new()
    }
  end

  def link(%{imports: imports, filter: filter}) do
    imports
    |> Enum.reverse()
    |> Enum.reduce(filter, fn import, body -> {:import, import, body} end)
  end

  def load(import, %{allow_imports: true} = context), do: load_import(import, context)
  def load(_import, _context), do: {:error, "Module imports are disabled"}

  defp load_import(%{path: name, alias: {:data, _}, metadata: metadata}, context) do
    with {:ok, path} <- find_import(name, metadata, ".json", context),
         {:ok, source} <- File.read(path),
         {:ok, values} <- load_data(source, metadata) do
      {:ok, {:data, values}}
    else
      :missing -> {:ok, :missing}
      {:error, reason} -> optional_import(metadata, name, reason)
    end
  end

  defp load_import(%{path: name, metadata: metadata}, context) do
    with {:ok, path} <- find_import(name, metadata, ".jq", context),
         {:ok, active} <- enter(path, context.active),
         {:ok, unit} <- read(path) do
      inner = %{
        context
        | active: active,
          origin: Path.dirname(path),
          location: {path, unit.source}
      }

      {:ok, {:module, unit, inner}}
    else
      :missing -> {:ok, :missing}
      {:error, reason} -> {:error, import_error(name, reason)}
    end
  end

  def metadata(name, context) when is_binary(name) do
    with {:ok, path} <- find(name, context.paths, ".jq", context),
         {:ok, unit} <- read(path) do
      imports = Enum.map(unit.imports, &dependency/1)
      signatures = Enum.map(signatures(unit.filter), fn {name, arity} -> "#{name}/#{arity}" end)

      {:ok,
       unit.metadata
       |> Object.put("deps", {:array, imports})
       |> Object.put("defs", {:array, signatures})}
    else
      {:error, reason} -> {:error, RuntimeError.from_value(import_error(name, reason))}
    end
  end

  def metadata(_value, _context),
    do: {:error, RuntimeError.from_value("modulemeta input module name must be a string")}

  def signatures({:declare, name, params, _body, continuation}),
    do: [{name, length(params)} | signatures(continuation)]

  def signatures(_end), do: []

  def export_names(:include, functions), do: functions

  def export_names({:namespace, prefix}, functions) do
    Map.new(functions, fn {{name, arity}, id} -> {{prefix <> "::" <> name, arity}, id} end)
  end

  def append_exports({:declare, name, params, body, continuation}, exports),
    do: {:declare, name, params, body, append_exports(continuation, exports)}

  def append_exports(:identity, exports), do: exports

  defp read(path) do
    with {:ok, source} <- File.read(path), do: Compiler.parse_unit(source, :module)
  end

  defp load_data(source, %Object{fields: %{"raw" => true}}),
    do: {:ok, String.replace_invalid(source)}

  defp load_data(source, _metadata), do: Parser.decode_many(source)

  defp find_import(name, metadata, extension, context) do
    case {find(name, search(metadata, context), extension, context), metadata} do
      {{:error, _reason}, %Object{fields: %{"optional" => true}}} -> :missing
      {result, _metadata} -> result
    end
  end

  defp optional_import(%Object{fields: %{"optional" => true}}, _name, _reason),
    do: {:ok, :missing}

  defp optional_import(_metadata, name, reason), do: {:error, import_error(name, reason)}

  defp enter(path, active) do
    with {:ok, stat} <- File.stat(path) do
      id = {stat.major_device, stat.inode}

      if MapSet.member?(active, id),
        do: {:error, "module import cycle at #{path}"},
        else: {:ok, MapSet.put(active, id)}
    end
  end

  defp search(metadata, context) do
    case Map.fetch(metadata.fields, "search") do
      :error -> ["." | context.paths]
      {:ok, {:array, paths}} -> paths
      {:ok, path} -> [path]
    end
  end

  defp find(name, paths, extension, context) when is_binary(name) do
    with :ok <- validate_path(name) do
      paths
      |> Enum.take_while(&(not is_nil(&1)))
      |> Enum.filter(&(is_binary(&1) and &1 != "" and not String.contains?(&1, <<0>>)))
      |> Enum.find_value({:error, "module not found: #{name}"}, fn path ->
        find_file(expand_path(path, context), name, extension)
      end)
    end
  end

  defp find(_name, _paths, _extension, _context), do: {:error, "Module path must be a string"}

  defp find_file(directory, name, extension) do
    base = Path.join(directory, name)

    candidates = [
      base <> extension,
      Path.join(base, "jq/main" <> extension),
      Path.join(base, Path.basename(name) <> extension)
    ]

    case Enum.find(candidates, &File.regular?/1) do
      nil -> nil
      path -> {:ok, Path.expand(path)}
    end
  end

  defp validate_path(name) do
    cond do
      String.contains?(name, <<0>>) ->
        {:error, "Module path contains a NUL byte"}

      String.contains?(name, "\\") ->
        {:error, "Modules must be named by relative paths using '/', not '\\' (#{name})"}

      ".." in String.split(name, "/") ->
        {:error, "Relative paths to modules may not traverse to parent directories (#{name})"}

      repeated_component?(name) ->
        {:error, "module names must not have equal consecutive components: #{name}"}

      true ->
        :ok
    end
  end

  defp repeated_component?(name),
    do:
      name
      |> String.split("/")
      |> Enum.chunk_every(2, 1, :discard)
      |> Enum.any?(fn [a, b] -> a == b end)

  defp expand_path(".", _context), do: File.cwd!()
  defp expand_path(<<"$ORIGIN/", rest::binary>>, context), do: Path.expand(rest, context.root)
  defp expand_path(path, context), do: Path.expand(path, context.origin)

  defp dependency(%{metadata: metadata, path: path, alias: alias_name}) do
    {name, data?} = dependency_alias(alias_name)

    metadata
    |> Object.put("as", name)
    |> Object.put("is_data", data?)
    |> Object.put("relpath", path)
  end

  defverified dependency_alias(:include), do: {nil, false}
  defverified dependency_alias({mode, name}), do: {name, mode == :data}

  defp import_error(_name, reason) when is_binary(reason), do: reason
  defp import_error(name, reason), do: "#{name}: #{:file.format_error(reason)}"
end

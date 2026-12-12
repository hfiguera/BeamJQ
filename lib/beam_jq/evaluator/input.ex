defmodule BeamJQ.Evaluator.Input do
  @moduledoc false

  def project(values, project) do
    Stream.resource(fn -> {:unopened, values} end, &project_next(&1, project), &close/1)
  end

  defp project_next(source, project) do
    case next(source) do
      {:ok, value, rest} -> project_result(project.(value), rest)
      :done -> {:halt, :done}
      {:source_failure, _, _, _} = failure -> {[failure], :done}
    end
  end

  defp project_result({:ok, value}, rest), do: {[{:value, value}], rest}
  defp project_result(:skip, rest), do: {[], rest}
  defp project_result({:error, _} = error, rest), do: {[error], rest}

  # Leave the source unopened until the first request, including in null-input
  # mode. Lists and ranges need no suspended reducer or cleanup callback.
  def next({:unopened, items}) when is_list(items), do: next(items)
  def next({:unopened, first..last//step}), do: next({:range, first, last, step})
  def next([item | rest]), do: {:ok, item, rest}
  def next([]), do: :done

  def next({:range, first, last, step})
      when step > 0 and first <= last
      when step < 0 and first >= last,
      do: {:ok, first, {:range, first + step, last, step}}

  def next({:range, _, _, _}), do: :done
  def next(:done), do: :done

  def next(source), do: next_enumerable(source)

  defp next_enumerable(source) do
    case pull(source) do
      {:suspended, {:value, value}, resume} -> {:ok, value, {:suspended, resume}}
      # A bounded stream can halt with its final value in the accumulator.
      {tag, {:value, value}} when tag in [:done, :halted] -> {:ok, value, :done}
      {tag, :unread} when tag in [:done, :halted] -> :done
    end
  catch
    kind, reason -> {:source_failure, kind, reason, __STACKTRACE__}
  end

  defp pull({:unopened, values}) do
    Enumerable.reduce(values, {:cont, :unread}, fn value, _acc ->
      {:suspend, {:value, value}}
    end)
  end

  defp pull({:suspended, resume}), do: resume.({:cont, :unread})

  def close({:stopped, source}), do: close(source)
  def close({:suspended, resume}), do: resume.({:halt, :unread})
  def close(_source), do: :ok
end

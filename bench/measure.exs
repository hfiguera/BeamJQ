defmodule BeamJQ.Bench.Measure do
  @moduledoc "Isolated timing samples and a separate process heap profile."

  def run({operation, verify}, kind, warmup, samples) do
    for _ <- 1..warmup//1, do: sample(operation, verify)
    trials = for _ <- 1..samples, do: sample(operation, verify)
    times = Enum.map(trials, &elem(&1, 0))
    elapsed = median(times)

    summary = %{
      time_ns: times,
      median_ns: elapsed,
      operations_per_second: Float.round(1_000_000_000 / max(elapsed, 1), 2)
    }

    if kind == :jq do
      summary
    else
      reductions = Enum.map(trials, &elem(&1, 1))

      summary
      |> Map.merge(%{reductions: reductions, median_reductions: median(reductions)})
      |> Map.merge(profile(operation, verify))
    end
  end

  defp median(list) do
    sorted = Enum.sort(list)
    mid = div(length(list), 2)

    if rem(length(list), 2) == 1 do
      Enum.at(sorted, mid)
    else
      div(Enum.at(sorted, mid - 1) + Enum.at(sorted, mid), 2)
    end
  end

  # Pass only the operation to the worker. Copying fixtures, checking results,
  # transferring the result and starting the worker are outside the timer.
  defp sample(operation, verify) do
    task =
      Task.async(fn ->
        :erlang.garbage_collect()
        {:reductions, before} = Process.info(self(), :reductions)
        start = System.monotonic_time()
        result = operation.()
        stop = System.monotonic_time()
        {:reductions, after_run} = Process.info(self(), :reductions)
        {result, System.convert_time_unit(stop - start, :native, :nanosecond), after_run - before}
      end)

    {result, time, reductions} = Task.await(task, :infinity)
    verify.(result)
    {time, reductions}
  end

  # The initial and final forced collections bracket the interval even for
  # operations too small to trigger a collection of their own.
  defp profile(operation, verify) do
    session = :trace.session_create(:beamjq_bench, self(), [])

    try do
      task =
        Task.async(fn ->
          :trace.process(session, self(), true, [:garbage_collection])
          :erlang.garbage_collect()
          result = operation.()
          :erlang.garbage_collect()
          :trace.process(session, self(), false, [:garbage_collection])
          result
        end)

      result = Task.await(task, :infinity)
      ref = :trace.delivered(session, task.pid)
      stats = collect(task.pid, ref, nil, nil, 0, 0, 0)
      verify.(result)
      stats
    after
      :trace.session_destroy(session)
    end
  end

  # Estimate allocations from heap growth between the end of one collection
  # and the start of the next. Do not count survivors moved during GC twice.
  defp collect(pid, ref, initial, previous, allocated, peak, count) do
    receive do
      {:trace, ^pid, event, data} when event in [:gc_major_end, :gc_minor_end] ->
        live = used(data)
        collect(pid, ref, initial || live, live, allocated, peak, count)

      {:trace, ^pid, event, data} when event in [:gc_major_start, :gc_minor_start] ->
        if previous do
          words = used(data)

          collect(
            pid,
            ref,
            initial,
            nil,
            allocated + max(words - previous, 0),
            max(peak, words),
            count + 1
          )
        else
          collect(pid, ref, initial, nil, allocated, peak, count)
        end

      {:trace_delivered, ^pid, ^ref} when count > 0 and is_integer(previous) ->
        bytes = :erlang.system_info(:wordsize)

        %{
          initial_live_heap_bytes: initial * bytes,
          final_live_heap_bytes: previous * bytes,
          peak_above_initial_bytes: max(peak - initial, 0) * bytes,
          estimated_allocated_bytes: allocated * bytes,
          peak_observed_heap_bytes: peak * bytes,
          garbage_collections: count - 1
        }

      {:trace_delivered, ^pid, ^ref} ->
        raise "missing GC samples"
    end
  end

  defp used(data), do: data[:heap_size] + data[:old_heap_size]
end

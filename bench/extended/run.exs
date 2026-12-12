Code.require_file("../measure.exs", __DIR__)
Code.require_file("workloads.exs", __DIR__)
alias BeamJQ.Bench.{Measure, Workloads}

for {name, _} = workload <- Workloads.all() do
  stats = Measure.run(Workloads.prepare(workload, 8000), :evaluate, 2, 31)

  IO.puts(
    Enum.join(
      [name, stats.median_ns, stats.median_reductions, stats.estimated_allocated_bytes],
      " "
    )
  )
end

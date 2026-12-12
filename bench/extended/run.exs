Code.require_file("../runner.exs", __DIR__)
Code.require_file("workloads.exs", __DIR__)
BeamJQ.Bench.Runner.main(System.argv(), BeamJQ.Bench.Workloads)

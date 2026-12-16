defmodule BeamJQ.Test.OTPLists do
  @moduledoc false

  def run(args) do
    {options, _, _} =
      OptionParser.parse(args, switches: [exclude: :keep, include: :keep, only: :keep])

    if {:exclude, "laws"} in options and {:include, "laws"} not in options and
         {:only, "laws"} not in options do
      Mix.Task.run("test", args)
    else
      run_with_debug_info(args)
    end
  end

  # Start a separate VM instead of replacing a sticky stdlib module in place.
  defp run_with_debug_info(args) do
    if System.get_env("BEAMJQ_REBUILT_LISTS") do
      Mix.raise("The test VM did not load the rebuilt lists.beam")
    end

    source =
      System.get_env("BEAMJQ_OTP_LISTS_SOURCE") ||
        Path.join([to_string(:code.lib_dir(:stdlib)), "src", "lists.erl"])

    beam = rebuild!(source, :lists.module_info(:md5))
    dir = Path.join(System.tmp_dir!(), "beamjq-lists-#{System.pid()}")
    File.mkdir!(dir)

    try do
      File.write!(Path.join(dir, "lists.beam"), beam)
      flags = System.get_env("ERL_AFLAGS", "") <> ~s( -pa "#{dir}")
      env = [{"ERL_AFLAGS", flags}, {"BEAMJQ_REBUILT_LISTS", "1"}]

      case System.cmd("mix", ["test" | args], env: env, into: IO.stream()) do
        {_, 0} -> :ok
        {_, code} -> exit({:shutdown, code})
      end
    after
      File.rm_rf!(dir)
    end
  end

  def rebuild!(source, checksum) do
    case :compile.file(String.to_charlist(source), [:binary, :debug_info]) do
      {:ok, :lists, beam} ->
        case :beam_lib.md5(beam) do
          {:ok, {:lists, ^checksum}} -> beam
          _ -> Mix.raise("Rebuilt #{source} does not match the running OTP :lists module")
        end

      _ ->
        Mix.raise(
          "Cannot rebuild #{source}. Install the matching OTP sources or set " <>
            "BEAMJQ_OTP_LISTS_SOURCE to the matching lists.erl file."
        )
    end
  end
end

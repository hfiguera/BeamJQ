Code.require_file("../mix/otp_lists.exs", __DIR__)

defmodule BeamJQ.OTPListsTest do
  use ExUnit.Case, async: true

  alias BeamJQ.Test.OTPLists

  # Compile a small fixture in memory. Never load it into the running VM.
  @moduletag :tmp_dir
  setup %{tmp_dir: dir} do
    source = Path.join(dir, "lists.erl")
    File.write!(source, "-module(lists).\n-export([sample/0]).\nsample() -> original.\n")
    {:ok, :lists, beam} = :compile.file(String.to_charlist(source), [:binary, :no_debug_info])
    {:ok, {:lists, checksum}} = :beam_lib.md5(beam)
    {:ok, source: source, checksum: checksum}
  end

  test "rebuilding the same module restores its abstract code", context do
    beam = OTPLists.rebuild!(context.source, context.checksum)

    assert {:ok, {:lists, [abstract_code: {:raw_abstract_v1, forms}]}} =
             :beam_lib.chunks(beam, [:abstract_code])

    assert Enum.any?(forms, &match?({:function, _, :sample, 0, _}, &1))
  end

  test "a different implementation cannot stand in for the installed module", context do
    File.write!(context.source, "-module(lists).\n-export([sample/0]).\nsample() -> changed.\n")

    assert_raise Mix.Error, ~r/does not match/, fn ->
      OTPLists.rebuild!(context.source, context.checksum)
    end
  end
end

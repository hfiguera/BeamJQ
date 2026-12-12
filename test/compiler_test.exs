defmodule BeamJQ.CompilerTest do
  use ExUnit.Case, async: false

  test "ASCII identifiers stop at operators, delimiters and invalid bytes" do
    filter = "def or2: .a9 or ._B; [or2, .and_1, (.n2+1), {Z3}]"
    {:ok, program} = BeamJQ.compile(filter)
    input = %{"a9" => false, "_B" => true, "and_1" => 2, "n2" => 4, "Z3" => 6}
    assert Enum.to_list(BeamJQ.stream(program, [input])) == [[true, 2, 5, %{"Z3" => 6}]]

    for source <- [".xé", ".é", "def 1a: .; 1a", ".a and2 .b", ".a or_ .b"] do
      assert {:error, _} = BeamJQ.compile(source)
    end
  end

  @tag :tmp_dir
  test "direct and imported environment reads share compile-time snapshot semantics", %{
    tmp_dir: dir
  } do
    key = "BEAMJQ_TEST_#{System.unique_integer([:positive])}"
    on_exit(fn -> System.delete_env(key) end)
    System.put_env(key, "early")
    on_exit(fn -> File.rm(Path.join(dir, "settings.jq")) end)
    File.write!(Path.join(dir, "settings.jq"), "def setting: $ENV.#{key};")
    {:ok, imported} = BeamJQ.compile(~s|import "settings" as s; s::setting|, module_paths: [dir])
    {:ok, direct} = BeamJQ.compile("[$ENV.#{key},env.#{key}]")
    {:ok, bound} = BeamJQ.compile("[$ENV,$ARGS]", bindings: %{"ENV" => 1, "ARGS" => 2})
    System.put_env(key, "late")
    assert Enum.to_list(BeamJQ.stream(imported, [nil])) == ["early"]
    assert Enum.to_list(BeamJQ.stream(direct, [nil])) == [["early", "late"]]
    assert Enum.to_list(BeamJQ.stream(bound, [nil])) == [[1, 2]]
  end
end

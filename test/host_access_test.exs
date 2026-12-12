defmodule BeamJQ.HostAccessTest do
  use ExUnit.Case, async: true

  test "a supplied environment is complete, reusable and separate from named arguments" do
    env = %{"REGION" => "west", "LANG" => "日本語"}
    bindings = %{"id" => 1}
    source = "[$ENV, env, $ARGS.named, (env | keys), $ENV.MISSING]"
    assert {:ok, program} = BeamJQ.compile(source, env: env, bindings: bindings)

    for input <- [nil, %{"REGION" => "east"}] do
      assert Enum.to_list(BeamJQ.stream(program, [input])) ==
               [[env, env, bindings, ["LANG", "REGION"], nil]]
    end
  end

  test "environment and import controls are independent and cannot be changed by streams" do
    assert {:ok, program} = BeamJQ.compile("[env, $ENV]", env: %{})
    assert Enum.to_list(BeamJQ.stream(program, [nil])) == [[%{}, %{}]]

    for options <- [[env: :system], [allow_imports: true]] do
      assert_raise ArgumentError, fn -> BeamJQ.stream(program, [nil], options) end
    end

    assert {:ok, program} =
             BeamJQ.compile("$ENV", bindings: %{"ENV" => 42}, env: :system, allow_imports: false)

    assert Enum.to_list(BeamJQ.stream(program, [nil])) == [42]
  end

  @tag :tmp_dir
  test "nested imports and includes inherit both environment readers", %{tmp_dir: dir} do
    on_exit(fn -> File.rm_rf!(dir) end)
    File.write!(Path.join(dir, "inner.jq"), "def vars: [$ENV, env];")
    File.write!(Path.join(dir, "outer.jq"), ~s|include "inner"; def settings: vars;|)

    for env <- [%{}, %{"REGION" => "east"}] do
      assert {:ok, program} =
               BeamJQ.compile(~s|import "outer" as m; m::settings|,
                 env: env,
                 module_paths: [dir]
               )

      assert Enum.to_list(BeamJQ.stream(program, [nil])) == [[env, env]]
    end
  end

  test "lexical variables and local functions still shadow builtins" do
    source = ~s|def modulemeta: "local"; def env: "value"; [modulemeta, env, $ENV]|
    assert {:ok, program} = BeamJQ.compile(source, env: %{}, allow_imports: false)
    assert Enum.to_list(BeamJQ.stream(program, [nil])) == [["local", "value", %{}]]

    assert {:ok, program} = BeamJQ.compile(". as $ENV | [$ENV, env]", env: %{})
    assert Enum.to_list(BeamJQ.stream(program, [1])) == [[1, %{}]]
  end

  test "disabled imports reject code and data before lookup, including optional imports" do
    for source <- [
          ~s|import "example" as m; .|,
          ~s|include "example"; .|,
          ~s|import "example" as $data; $data|,
          ~s|import "example" as $data {raw: true, optional: true, search: "."}; .|,
          ~s|module {}; include "example" {optional: true, search: ["elsewhere"]}; .|
        ] do
      assert {:error, "Module imports are disabled"} =
               BeamJQ.compile(source, allow_imports: false)
    end
  end

  test "resolving a module builtin fails at compile time even under jq error handlers" do
    for name <- ["modulemeta", "get_prog_origin", "get_jq_origin"],
        source <- [
          name,
          "try #{name} catch null",
          "def f: #{name}; map(f)",
          "if false then #{name} else . end"
        ] do
      assert {:error, message} = BeamJQ.compile(source, allow_imports: false)
      assert message == "#{name}/0 is disabled when module imports are disabled"
    end
  end

  test "disabled imports preserve explicit locations and an empty search list" do
    source = ~S|[get_search_list, $__loc__.file, .modulemeta, "include"]|
    assert {:ok, program} = BeamJQ.compile(source, allow_imports: false, source_name: "orders")

    assert Enum.to_list(BeamJQ.stream(program, [%{"modulemeta" => 1}])) ==
             [[[], "orders", 1, "include"]]
  end

  test "fixed environment, disabled imports and UTC avoid host lookups" do
    session = :trace.session_create(:host_access, self(), [])

    try do
      for {module, name, arity} <- [
            {System, :get_env, :_},
            {File, :cwd!, 0},
            {File, :read, 1},
            {File, :regular?, 1},
            {File, :stat, 1},
            {BeamJQ.Modules, :load_import, 2},
            {BeamJQ.Modules, :metadata, 2}
          ] do
        Code.ensure_loaded!(module)
        assert :trace.function(session, {module, name, arity}, true, [:local]) > 0
      end

      task =
        Task.async(fn ->
          :trace.process(session, self(), true, [:call])
          options = [env: %{}, allow_imports: false]
          assert {:error, _} = BeamJQ.compile(~s|include "missing" {search: "."}; .|, options)
          assert {:error, _} = BeamJQ.compile("modulemeta", options)
          {:ok, program} = BeamJQ.compile("[$ENV, env, (localtime | .[3])]", options)
          Enum.to_list(BeamJQ.stream(program, [0], time_zone: "UTC"))
        end)

      assert Task.await(task) == [[%{}, %{}, 0]]
      pid = task.pid
      ref = :trace.delivered(session, pid)
      assert_receive {:trace_delivered, ^pid, ^ref}, 1000
      refute_received {:trace, ^pid, :call, _}
    after
      :trace.session_destroy(session)
    end
  end

  test "invalid and conflicting controls fail before parsing" do
    for env <- [nil, false, :inherit, [], %{key: "a"}, %{"key" => 1}, %{"key" => <<255>>}, %URI{}] do
      assert_raise ArgumentError, ~r/:env/, fn -> BeamJQ.compile("(", env: env) end
    end

    for options <- [
          [allow_imports: nil],
          [allow_imports: "false"],
          [allow_imports: false, module_paths: ["."]],
          [env: %{}, bindings: %{"ENV" => %{}}],
          [env: %{}, env: :system],
          [allow_imports: false, allow_imports: true]
        ] do
      assert_raise ArgumentError, fn -> BeamJQ.compile("(", options) end
    end
  end
end

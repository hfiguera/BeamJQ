defmodule BeamJQ.Internal do
  @moduledoc false

  # Lynx checks exports for remote calls. Keep a single definition for both
  # builds and let only the test suite call these helpers across modules.
  @visibility if Mix.env() == :test, do: :def, else: :defp

  defmacro defverified(head, body) do
    {@visibility, [], [head, body]}
  end
end

defmodule BeamJQ.JSONCodecTest do
  use ExUnit.Case, async: true

  alias BeamJQ.{Decimal, JSON, JSON.Parser}

  test "integer tokens keep decimal storage, signed zero and jq extensions" do
    for sign <- ["", "+", "-"],
        digits <- [
          "0",
          "000",
          "0012",
          "9007199254740993",
          String.duplicate("9", 128),
          "0.0100",
          ".5",
          "1e-400",
          "1e400",
          "Inf",
          "NaN",
          "",
          "12x"
        ] do
      token = sign <> digits

      case Decimal.parse(token) do
        {:ok, decimal} ->
          assert {:ok, parsed} = Parser.decode(token)
          assert parsed === decimal

        :error ->
          assert {:error, _} = Parser.decode(token)
      end
    end
  end

  test "integer spelling keeps negative zero and normalizes leading zeros without rounding" do
    assert {:ok, values} = Parser.decode("[-000,+012,9007199254740993]")
    assert JSON.encode(values) == "[-0,12,9007199254740993]"
  end

  test "invalid UTF-8 retains the byte error of the standard encoder" do
    for size <- [0, 512, 1024] do
      value = String.duplicate("x", size) <> <<255>>
      assert catch_error(JSON.encode(value)) == catch_error(Elixir.JSON.encode!(value))
    end
  end

  test "control characters, DEL and literal escape sequences retain their spelling" do
    controls = :binary.list_to_bin(Enum.to_list(0..31) ++ [127])

    expected =
      ~S|\u0000\u0001\u0002\u0003\u0004\u0005\u0006\u0007\b\t\n\u000b\f\r\u000e\u000f\u0010\u0011\u0012\u0013\u0014\u0015\u0016\u0017\u0018\u0019\u001a\u001b\u001c\u001d\u001e\u001f\u007f|

    for size <- [0, 1, 3, 4, 511, 512, 513, 4096] do
      prefix = String.duplicate("x", size)
      string = prefix <> controls <> "é💡" <> ~S|\u00FF"|
      text = ~s|"#{prefix}#{expected}é💡\\\\u00FF\\""|
      assert JSON.encode(string) == text
      assert Parser.decode(text) == {:ok, string}
      assert JSON.encode(prefix) == ~s|"#{prefix}"|
      assert JSON.encode(prefix <> <<127>>) == ~s|"#{prefix}\\u007f"|
    end
  end

  test "ordered keys, escape boundaries and many-value parsing agree" do
    for size <- 0..12 do
      prefix = String.duplicate("a", size)
      source = ~s|{"#{prefix}é":0,"a":[],"#{prefix}\\u00e9" : {"k":"#{prefix}\\\"é"}}|
      expected = ~s|{"#{prefix}é":{"k":"#{prefix}\\\"é"},"a":[]}|
      assert {:ok, value} = Parser.decode(source)
      assert JSON.encode(value) == expected

      assert Parser.decode_many(source <> " null " <> source) ==
               {:ok, {:array, [value, nil, value]}}
    end
  end

  test "the scanner reports byte columns, including after plain keys and newlines" do
    for {source, message} <- [
          {~S|{"é":1 "x":2}|, "Expected separator between values at line 1, column 11"},
          {~S|{"a":"x""y"}|, "Expected separator between values at line 1, column 11"},
          {~S|{"a":"bad\x"}|, "Invalid escape at line 1, column 12"},
          {"{\"a\":123x\n}", "Invalid numeric literal at line 2, column 0"},
          {"{\"a\":\"a\nb\"}",
           "Invalid string: control characters from U+0000 through U+001F must be escaped at line 2, column 2"}
        ] do
      assert Parser.decode(source) == {:error, "#{message} (while parsing '#{source}')"}
    end
  end
end

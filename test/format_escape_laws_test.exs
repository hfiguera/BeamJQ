defmodule BeamJQ.FormatEscapeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Format, JSON, RuntimeError}

  @compile {:no_warn_undefined, {Format, :quote_field, 2}}

  laws "HTML and TSV byte escaping" do
    postlude("format_escape_laws")
    termination_suffix(&Format.escape/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Format.row/3, ~LEAN"partial_fixpoint")
    cutoff(&JSON.encode/1)
    cutoff(&Format.decode_uri/1)
    cutoff(&Format.decode_base64/1)
    cutoff(&Base.encode64/1)
    cutoff(&URI.encode/2)
    cutoff(&RuntimeError.from_value/1)
    cutoff(&RuntimeError.invalid_type/2)
    cutoff(&String.Chars.to_string/1)

    law(html_and_tsv_escape_bytes_without_reescaping_replacements(),
      expects:
        {Format.run("html", "é<&>\"'&amp;\0"), Format.quote_field("😀\t\n\r\\x\0", "tsv")} ===
          {{:ok, "é&lt;&amp;&gt;&quot;&apos;&amp;amp;\\0"}, "😀\\t\\n\\r\\\\x\\0"},
      proof: ~LEAN"exact escape_examples"
    )

    law(csv_and_shell_quote_strings_and_escape_nul(),
      expects:
        {Format.quote_field("é\0\"'", "csv"), Format.quote_field("é\0\"'", "sh")} ===
          {"\"é\\0\"\"'\"", "'é\\0\"'\\'''"},
      proof: ~LEAN"exact quote_examples"
    )

    law(table_rows_keep_empty_fields_and_accept_both_array_representations(),
      expects:
        {Format.run("csv", [nil, "é\0", nil]), Format.run("csv", {:array, [nil, "é\0", nil]}),
         Format.run("tsv", [nil, "é\t", nil]), Format.run("sh", ["a", "", "c"])} ===
          {{:ok, ",\"é\\0\","}, {:ok, ",\"é\\0\","}, {:ok, "\té\\t\t"}, {:ok, "'a' '' 'c'"}},
      proof: ~LEAN"exact row_examples"
    )
  end
end

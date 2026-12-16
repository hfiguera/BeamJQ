defmodule BeamJQ.FormatEscapeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Format, JSON, RuntimeError}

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

    law(html_and_tsv_escape_bytes_without_reescaping_replacements(nul),
      requires: is_boolean(nul),
      ensures:
        {Format.run("html", if(nul, do: "é<&>\"'&amp;\0", else: "é<&>\"'&amp;")),
         Format.quote_field(if(nul, do: "😀\t\n\r\\x\0", else: "😀\t\n\r\\x"), "tsv")} ===
          {{:ok,
            if(nul,
              do: "é&lt;&amp;&gt;&quot;&apos;&amp;amp;\\0",
              else: "é&lt;&amp;&gt;&quot;&apos;&amp;amp;"
            )}, if(nul, do: "😀\\t\\n\\r\\\\x\\0", else: "😀\\t\\n\\r\\\\x")},
      proof: ~LEAN"""
      have choices : nul = Lynx.Term.true ∨ nul = Lynx.Term.false := by
        unfold «html_and_tsv_escape_bytes_without_reescaping_replacements:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact escape_examples true
      · exact escape_examples false
      """
    )

    law(csv_and_shell_quote_strings_and_escape_nul(nul),
      requires: is_boolean(nul),
      ensures:
        {Format.quote_field(if(nul, do: "é\0\"'", else: "é\"'"), "csv"),
         Format.quote_field(if(nul, do: "é\0\"'", else: "é\"'"), "sh")} ===
          {if(nul, do: "\"é\\0\"\"'\"", else: "\"é\"\"'\""),
           if(nul, do: "'é\\0\"'\\'''", else: "'é\"'\\'''")},
      proof: ~LEAN"""
      have choices : nul = Lynx.Term.true ∨ nul = Lynx.Term.false := by
        unfold «csv_and_shell_quote_strings_and_escape_nul:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact quote_examples true
      · exact quote_examples false
      """
    )

    law(table_rows_keep_empty_fields_and_accept_both_array_representations(tagged),
      requires: is_boolean(tagged),
      ensures:
        (
          csv = [nil, "é\0", nil]
          tsv = [nil, "é\t", nil]
          shell = ["a", "", "c"]

          {Format.run("csv", if(tagged, do: {:array, csv}, else: csv)),
           Format.run("tsv", if(tagged, do: {:array, tsv}, else: tsv)),
           Format.run("sh", if(tagged, do: {:array, shell}, else: shell))} ===
            {{:ok, ",\"é\\0\","}, {:ok, "\té\\t\t"}, {:ok, "'a' '' 'c'"}}
        ),
      proof: ~LEAN"""
      have choices : tagged = Lynx.Term.true ∨ tagged = Lynx.Term.false := by
        unfold «table_rows_keep_empty_fields_and_accept_both_array_representations:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact row_examples true
      · exact row_examples false
      """
    )
  end
end

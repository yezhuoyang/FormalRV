(* `extract ... over FAM[PLO,PHI)` (owner decision 2026-10-06): the reader and the printer agree on
   a real program, and the reader refuses the clause where it has no meaning.
     extract_over_roundtrip FILE.qec
   FILE is a single-file `.qec` that R1 printed with `--opt fuse-fanout` on a k > 1 code. *)
open Formalrv_compile

let replace_first old next text =
  let n = String.length old in
  let rec go i =
    if i + n > String.length text then failwith ("test replacement absent: " ^ old)
    else if String.sub text i n = old then
      String.sub text 0 i ^ next ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1) in
  go 0

let refused what text =
  match Qec_text_input.parse text with
  | _ -> Printf.printf "FAIL %s: accepted\n" what; exit 1
  | exception Qec_text_input.Error m -> Printf.printf "refused %s: %s\n" what m

let count_sub sub text =
  let n = String.length sub in
  let rec go i k = if i + n > String.length text then k
    else if String.sub text i n = sub then go (i + 1) (k + 1) else go (i + 1) k in
  go 0 0

let () =
  let path = Sys.argv.(1) in
  let text = In_channel.with_open_bin path In_channel.input_all in
  let clauses = count_sub " over " text in
  if clauses = 0 then (print_endline "FAIL: the file has no `over` clause"; exit 1);
  let file = Qec_text_input.parse text in
  let again = Qec_print.render file in
  if again <> text then (print_endline "FAIL: render (parse text) differs from the text"; exit 1);
  Printf.printf "round trip exact, %d `over` clauses, %d bytes\n" clauses (String.length text);
  refused "a family other than the members'"
    (replace_first " over LogicData[" " over LogicalAncilla[" text);
  refused "`over` on a merge that is not a family merge"
    (replace_first "extract LogicDataMerged0[0][0] rounds=" "extract LogicDataMerged0[0][0] over LogicData[0,1) rounds=" text);
  if count_sub " mask=input" text = 0 then (print_endline "FAIL: no `mask=input` clause"; exit 1);
  refused "`mask=input` on a mask that reads no array"
    (replace_first "%2 . X[LogicData[(rv_database + qecParam8 + i)/1480][(rv_database + qecParam8 + i)%1480]] with"
       "%2 . X[LogicData[(rv_database + qecParam8 + i)/1480][(rv_database + qecParam8 + i)%1480]] mask=input with" text);
  refused "a malformed range"
    (replace_first " over LogicData[" " over LogicData(" text);
  print_endline "ok"

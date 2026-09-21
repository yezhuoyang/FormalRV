open Formalrv_compile

let contains text fragment =
  let length = String.length fragment in
  let rec seek offset =
    offset + length <= String.length text
    && (String.sub text offset length = fragment || seek (offset + 1)) in
  seek 0

let () =
  let path = match Array.to_list Sys.argv with
    | [_; path] -> path
    | _ -> failwith "usage: call_loop_guard <source.qppm>" in
  let source = Qppm_parse.parse_file (Artifact_io.read_file path) in
  let refusals =
    try List.map snd (Rules1.compile (Code.of_name "surface" 1) source).refusals
    with Rules1.Refuse1 reason -> [reason] in
  if not (List.exists (fun reason ->
      contains reason "source outcome c[0]" && contains reason "loop-carried overwrite")
      refusals) then
    failwith "guarded-loop admission changed: review record separation and Lean coverage";
  print_endline "PASS: guarded-loop retains the explicit record-alias refusal"

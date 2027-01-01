(* The `.qec` stages of the audits whose guide gives a command of at most half a minute: each is, byte for byte, what
   the compiler writes today with that command. The stages of AliceBobLdpc, Beverland2022, Gidney2025, Gidney2025Fixed
   and Pinnacle take minutes to hours and are not compiled here. *)

open Formalrv_compile
open Test_support

type text =
  | Same
  | Without_stores
      (** the stored text is older: the compiler now also keeps the outcome of each reset read, in a line
          `source c[…] <- …` *)

type stage = { audit : string; qppm : string; qec : string; text : text; options : string }

let stage ?(text = Same) ?qppm audit name options =
  { audit; qppm = Option.value ~default:name qppm; qec = name; text; options }

(* `--opt` before each word. *)
let opt names = String.concat " " (List.map (( ^ ) "--opt ") (words names))

let fused =
  "synth-rotations grid-layers fuse-cx fuse-cz fuse-fanout fuse-ccz fuse-toffoli dead-port-read fuse-cx-pair"

let lifted_product =
  "synth-rotations grid-layers fuse-cx fuse-cz fuse-ccz fuse-toffoli dead-port-read fuse-cx-pair reset-read \
   fuse-hcxh autoccz fuse-fanout"

let stages =
  [
    stage "AliceBob" "AliceBob" ~qppm:"AliceBobCat"
      ("--code RepCat15 --distance 15 --codes-from @/Resource/Inputs/RepetitionCat.codes --requires \
        --closed-program " ^ "<@/Resource/Inputs/Instance/spec.args "
      ^ opt
          "synth-rotations grid-layers read-frames reset-read reset-read-linear fuse-toffoli fuse-ccz \
           fuse-cx-pair fuse-cx transversal-gates dead-port-read");
    stage "CainXu2026" "CainXu2026"
      ("--code LP24 --distance 24 --codes-from "
     ^ "FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec --requires "
     ^ opt lifted_product);
    stage "CainXuFixedFixCode" "CainXuFixedFixCode"
      ("--code LP24c --distance 24 --codes-from @/Resource/Inputs/LP24c.qec --requires " ^ opt lifted_product);
    stage "CainXuFixedSmallerCode" "CainXuFixedSmallerCode"
      ("--code LP36 --distance 20 --codes-from @/Resource/Inputs/LP36.qec --requires " ^ opt lifted_product);
    stage "GidneyEkera2021" "GE2021" ~text:Without_stores
      ("--code surface --distance 27 --requires "
      ^ opt (fused ^ " reset-read fuse-hcxh pipeline-carry autoccz"));
    stage "GidneyEkera2021Fixed" "GE2021Fixed" ~text:Without_stores
      ("--code surface --distance 31 --requires "
      ^ opt (fused ^ " reset-read reset-read-linear fuse-hcxh pipeline-carry autoccz"));
    stage "Jacinto2026" "Jacinto2026" ~text:Without_stores
      ("--code surface --distance 35 --requires " ^ opt (fused ^ " fuse-hcxh reset-read pipeline-carry"));
    stage "Textbook" "Textbook"
      ("--code surface --distance 27 --requires " ^ opt (fused ^ " reset-read fuse-hcxh autoccz"));
    stage "Zhou2025" "Zhou2025"
      ("--code surface --distance 27 --requires "
      ^ opt
          "synth-rotations grid-layers fuse-toffoli fuse-ccz fuse-hcxh reset-read fuse-cx-pair fuse-cx \
           fuse-cz transversal-gates fuse-fanout dead-port-read");
  ]

(* The words of a command: `@` is the folder of the audit, `<file` the words in a file. *)
let arguments folder options =
  List.concat_map
    (fun word ->
      match String.split_on_char '@' word with
      | [ "<"; file ] -> words (String.trim (Artifact_io.read_file (folder ^ file)))
      | [ ""; file ] -> [ folder ^ file ]
      | _ -> [ word ])
    (words options)

let is_store line = String.starts_with ~prefix:"source c[" (String.trim line) && contains line " <- "

(* The first line at which the compiled text is not the stored one, and the stores that only the compiled one has. *)
let compare_texts text stored now =
  let rec go n stores = function
    | x :: xs, y :: ys when x = y -> go (n + 1) stores (xs, ys)
    | xs, y :: ys when text = Without_stores && is_store y -> go n (stores + 1) (xs, ys)
    | [], [] -> Ok stores
    | xs, ys ->
        let first = function [] -> "the end of the text" | line :: _ -> line in
        Error (Printf.sprintf "line %d\n      stored: %s\n      now:    %s" n (first xs) (first ys))
  in
  go 1 0 (String.split_on_char '\n' stored, String.split_on_char '\n' now)

let compile prepare_qec { audit; qppm; options; _ } =
  let folder = "FormalRV/Audit/" ^ audit in
  with_directory (fun directory ->
      let target = Filename.concat directory "compiled.qec" in
      let command = ((folder ^ "/" ^ qppm ^ ".qppm") :: arguments folder options) @ [ "-o"; target ] in
      match run_program ~log:(Filename.concat directory "log") prepare_qec command with
      | 0, _ -> Ok (Artifact_io.read_file target)
      | code, log ->
          Error
            (Printf.sprintf "prepare_qec ended with %d: %s" code
               (String.sub log 0 (min 600 (String.length log)))))

let verdict prepare_qec stage =
  match compile prepare_qec stage with
  | Error _ as refused -> refused
  | Ok now -> (
      let stored = Artifact_io.read_file (Printf.sprintf "FormalRV/Audit/%s/%s.qec" stage.audit stage.qec) in
      match (stage.text, compare_texts stage.text stored now) with
      | _, (Error _ as difference) -> difference
      | Same, Ok _ -> Ok "the same text"
      | Without_stores, Ok 0 -> Error "it is listed as older, and the compiler writes the same text"
      | Without_stores, Ok stores -> Ok (Printf.sprintf "the same text and %d stores of a reset read" stores))

let () =
  let prepare_qec = Unix.realpath Sys.argv.(1) in
  in_repository (fun () ->
      if not (Canon_service.available ()) then
        print_endline "skip the stored stages: nexpr_canon is not built (lake build nexpr_canon)"
      else
        let failed =
          List.filter
            (fun stage ->
              let result = verdict prepare_qec stage in
              let what = match result with Ok what -> what | Error why -> "FAILED, " ^ why in
              Printf.printf "%s.qec: %s\n%!" stage.qec what;
              Result.is_error result)
            stages
        in
        if failed <> [] then exit 1)

(* Every stored program `NAME.qppm` of the examples and audits is, byte for byte, what the compiler writes today with the
   command in the guide of its folder. A new `NAME.qppm` beside its `NAME.prog` needs a line in `commands`. *)

open Formalrv_compile
open Test_support

type command =
  | Unit of string  (** `prog_passes write UNIT` *)
  | Plain  (** `prepare_qppm --source` *)
  | Mapped of string  (** `prepare_mapped_qppm` with one option *)
  | Psspc of string  (** `prepare_beverland_psspc` with options *)
  | Older of command * string  (** the stored text is older; why it is kept *)

let audits =
  [
    ("AliceBob/AliceBob", Mapped "--accx-open");
    ("AliceBob/AliceBobCat", Mapped "--and-open");
    ("AliceBob/AliceBobLdpc", Mapped "--accx-open");
    ("AliceBob/AliceBobLdpcCat", Mapped "--and-open");
    ("Beverland2022/Beverland2022", Psspc "--materialize-boundaries --data-axis-synthesis --external-ccz");
    ("CainXuFixedFixCode/CainXuFixedFixCode", Mapped "--ccx-open");
    ("CainXuFixedSmallerCode/CainXuFixedSmallerCode", Mapped "--ccx-open");
    ("Gidney2025Fixed/Gidney2025Fixed", Mapped "--accx-open");
    ("Gidney2025Fixed/Gidney2025FixedLanes", Mapped "--accx-open");
    ("GidneyEkera2021Fixed/GE2021Fixed", Mapped "--accx-open");
    ("IonQ/IonQ", Mapped "--ccx-open");
    ("Jacinto2026/Jacinto2026", Mapped "--ccx-open");
    ( "Pinnacle/Pinnacle",
      Older (Mapped "--jones", "FormalRV/Audit/Pinnacle/Resource/Reports/ArtifactIdentity.json") );
    ("Textbook/Textbook", Unit "FormalRV/Audit/Textbook/Textbook.prog");
    ("Zhou2025/Zhou2025", Mapped "--accx-open");
  ]

(* The command of each program, by the path of the compiled stage. *)
let commands =
  ("FormalRV/Examples/Pinnacle/AccumulatorReduction.qppm", Plain)
  :: List.map (fun (path, command) -> ("FormalRV/Audit/" ^ path ^ ".qppm", command)) audits
  @ List.map (fun name -> (Progc.dst_of name, Unit name)) Progc.corpus_units

let source_of stored = Filename.remove_extension stored ^ ".prog"

(* The compiled programs below a folder. A program stage can be a folder itself. *)
let rec compiled_programs folder =
  List.concat_map
    (fun entry ->
      let path = folder ^ "/" ^ entry in
      match Filename.extension entry with
      | ".prog" ->
          let compiled = Filename.remove_extension path ^ ".qppm" in
          if Sys.file_exists compiled then [ compiled ] else []
      | ".qppm" | ".qec" | ".sysprog" -> []
      | _ -> if Sys.is_directory path then compiled_programs path else [])
    (List.sort compare (Array.to_list (Sys.readdir folder)))

let run_to_file program arguments =
  with_directory (fun directory ->
      let target = Filename.concat directory "compiled.qppm" in
      match run_program ~log:(Filename.concat directory "log") program (arguments directory target) with
      | 0, _ -> Artifact_io.read_file target
      | code, log -> failwith (Printf.sprintf "%s ended with %d: %s" (Filename.basename program) code log))

let rec compile ~mapped ~psspc stored command =
  let source = source_of stored in
  match command with
  | Unit name ->
      Canon_emit.enable ();
      Fun.protect ~finally:Canon_emit.disable (fun () -> Progc.compile_unit name)
  | Plain -> Progc.compile_path source
  | Mapped option -> run_to_file mapped (fun _ target -> [ source; option; "-o"; target ])
  | Psspc options ->
      run_to_file psspc (fun directory target ->
          (source :: words options) @ [ "-o"; target; "--report"; Filename.concat directory "report.json" ])
  | Older (command, _) -> compile ~mapped ~psspc stored command

let first_difference a b =
  let rec go n = function
    | x :: xs, y :: ys -> if x = y then go (n + 1) (xs, ys) else (n, x, y)
    | x :: _, [] -> (n, x, "the end of the text")
    | [], y :: _ -> (n, "the end of the text", y)
    | [], [] -> (n, "", "")
  in
  let n, x, y = go 1 (String.split_on_char '\n' a, String.split_on_char '\n' b) in
  Printf.sprintf "line %d\n      stored: %s\n      now:    %s" n x y

let verdict ~mapped ~psspc stored =
  match List.assoc_opt stored commands with
  | None -> Error "no command is known for this program"
  | Some command -> (
      match compile ~mapped ~psspc stored command with
      | exception error -> Error (Refusal.message error)
      | now -> (
          let text = Artifact_io.read_file stored in
          match command with
          | Older _ when now = text -> Error "it is listed as older, and the compiler writes the same text"
          | Older (_, why) -> Ok ("compiles; the stored text is older, see " ^ why)
          | _ when now = text -> Ok "the same text"
          | _ -> Error (first_difference text now)))

let () =
  let mapped, psspc =
    match Sys.argv with
    | [| _; mapped; psspc |] -> (Unix.realpath mapped, Unix.realpath psspc)
    | _ -> failwith "usage: stored_programs PREPARE_MAPPED_QPPM PREPARE_BEVERLAND_PSSPC"
  in
  in_repository (fun () ->
      if not (Canon_service.available ()) then
        print_endline "skip the stored programs: nexpr_canon is not built (lake build nexpr_canon)"
      else begin
        let stored = List.sort_uniq compare (compiled_programs "FormalRV" @ List.map fst commands) in
        let failed =
          List.filter
            (fun path ->
              match verdict ~mapped ~psspc path with
              | Ok what ->
                  Printf.printf "%s: %s\n%!" path what;
                  false
              | Error why ->
                  Printf.printf "%s: FAILED, %s\n%!" path why;
                  true)
            stored
        in
        Printf.printf "%d compiled programs, %d failed\n" (List.length stored) (List.length failed);
        if failed <> [] then exit 1
      end)

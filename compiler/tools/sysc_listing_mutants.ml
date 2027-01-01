(* Mutation controls for the listing-level checkers (Sysc_listing; design §7, F16-F18).

     sysc_listing_mutants (input.qec --machine M --system-spec K [--maintenance m] [--opt a,b] [--point FILE] | --dump FILE)
                          [--gaps | --spans | --fan | --clocks | --family | --routes]
                          [--limit N] [--units a,b] [--no-k6]

   The example is compiled without the listing checks, or read from a dump of SYSC_DUMP_LISTING.  Each fault is planted at
   N sites of a unit at most, spread over the unit; `--units` names the units, for a paper listing has dozens.  The exit
   code is 1 when the clean listing is refused or a mutant accepted.  Listing_mutants.Mutation_controls lists the modes,
   and the header of each mode's module says which faults it plants.  `--no-k6` drops K6, so that a fault it would catch
   shows what L1 to L3 see. *)

open Formalrv_compile
open Listing_mutants

let usage =
  "usage: sysc_listing_mutants (input.qec --machine M --system-spec K | --dump FILE) [--MODE] [options]"

let fail fmt =
  Printf.ksprintf
    (fun message ->
      prerr_endline message;
      exit 2)
    fmt

let args = Array.to_list Sys.argv
let given flag = List.mem flag args

let value flag =
  let rec go = function f :: v :: _ when f = flag -> Some v | _ :: rest -> go rest | [] -> None in
  go args

let names text = List.filter (( <> ) "") (String.split_on_char ',' text)

(* a listing written by SYSC_DUMP_LISTING, by a compiler built from the same sources *)
let dumped path =
  let channel = open_in_bin path in
  let (checked, file, tables, explicit) :
      Listing_report.listing_inputs * Sys_ast.sys_file * (string * int array) list * bool =
    Marshal.from_channel channel
  in
  close_in channel;
  List.iter (fun (name, table) -> Sys_ast.register_table name table) tables;
  Expand_maintenance.explicit_maintenance := explicit;
  Gexpr.tight_division := true;
  (checked, file, [])

let compiled source =
  let need flag = match value flag with Some path -> Artifact_io.read_file path | None -> fail "%s" usage in
  let machine = Sysc_machine.of_text (need "--machine") and spec_text = need "--system-spec" in
  (* the listing is asked about, not its resource line *)
  let input =
    Artifact_io.read_file source |> String.split_on_char '\n'
    |> List.filter (fun line -> not (String.starts_with ~prefix:"resource {" (String.trim line)))
    |> String.concat "\n" |> Qec_text_input.parse
  in
  let maintain =
    match Option.value ~default:"background" (value "--maintenance") with
    | "background" -> true
    | "none" -> false
    | "explicit" ->
        Expand_maintenance.explicit_maintenance := true;
        false
    | other -> fail "--maintenance: %s" other
  in
  Option.iter (fun path -> Parameter_point.point := Some (Point_file.read_numbers path)) (value "--point");
  match
    Sysc.compile ~maintain ~keep_ir:(given "--routes")
      ~opts:(Option.fold ~none:[] ~some:names (value "--opt"))
      ~listing_checks:false ~machine ~spec_text input
  with
  | out -> (out.Compile_output.checked, out.Compile_output.file, out.Compile_output.vsc)
  | exception Sysc_ir.Refused m -> fail "compilation refused: %s" m

let () =
  Canon_emit.enable ();
  let checked, file, vsc =
    match (value "--dump", List.filter (fun a -> Filename.check_suffix a ".qec") args) with
    | Some path, _ -> dumped path
    | None, [ source ] -> compiled source
    | None, _ -> fail "%s" usage
  in
  let session =
    Mutant_session.session ~vsc ~verbose:true
      ~limit:(Option.fold ~none:3 ~some:int_of_string (value "--limit"))
      ?only:(Option.map names (value "--units"))
      checked file
  in
  let session = if given "--no-k6" then Mutant_session.without_k6 session else session in
  let mode =
    Option.value ~default:"units"
      (List.find_opt (fun mode -> given ("--" ^ mode)) (List.map fst Mutation_controls.modes))
  in
  exit (if Mutation_controls.run session mode then 0 else 1)

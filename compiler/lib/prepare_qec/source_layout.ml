(* The layout of `--layout`: which code holds each logical wire, and the accesses that it moves to a scratch wire. *)

open Stage_log

type t = {
  file : (string * string) option; (* the layout file and its text as read *)
  families : Code_layout.t option;
}

let literals bindings = List.map (fun (name, value) -> (name, Gexpr.Lit value)) bindings

(* A symbolic end of a family follows the values of `--specialize`. *)
let read (options : Prepare_options.t) (report : Qppm_specialize.report) (codes : Code.block list) : t =
  let file = Option.map (fun path -> (path, Artifact_io.read_file path)) options.layout in
  let families =
    Option.map
      (fun (_, text) -> Code_layout.specialize report.specialized (Code_layout.parse ~declared:codes text))
      file
  in
  { file; families }

let check_unchanged (t : t) =
  Option.iter
    (fun (path, before) ->
      if Artifact_io.read_file path <> before then failwith "code layout changed during compilation")
    t.file

(* `--opt split-conditions`: a loop is split where one of its wires meets the literal boundary of a family. *)
let split_at_boundaries (families : Code_layout.t) =
  let bounds =
    List.concat_map
      (fun f -> match Code_layout.literal_range f with Some (a, b) -> [ a; b ] | None -> [])
      families
    |> List.sort_uniq compare
  in
  Gadget_copies.split_conditions (Split_conditions.split_at_boundaries bounds)

(* The family of a symbolic wire is decided under the `requires` of its unit and, in a gadget, the conjuncts of the
   program that name only its parameters. *)
let set_facts (report : Qppm_specialize.report) (contract : string) (file : Qppm_ast.qppm_file) =
  let formals = Qec_requires.source_formals contract in
  let of_gadget table gadget = Option.value ~default:[] (List.assoc_opt gadget table) in
  Code_layout.requires_source :=
    Code_layout.requires_hook
      ~gadget_bind:(fun g -> literals (of_gadget report.specialized_calls g))
      ~params:file.params ~formals_of:(of_gadget formals) ~bind:(literals report.specialized)
      (Requires.of_qppm_text contract)

(* `--opt stream-z`: a cold logical that a run of leaves or a call reads only as Z, beside hot operands, is read through
   a hot scratch wire.  A line of the layout that ends in `stream-to=T` allows it. *)
let stream_accesses (t : t) (report : Qppm_specialize.report) (file : Qppm_ast.qppm_file) =
  if not (Stream_accesses.enabled ()) then file
  else begin
    let streams = match t.file with Some (_, text) -> Code_layout.streams text | None -> [] in
    let file, r = Stream_z.apply ~bindings:report.specialized ~layout:t.families ~streams file in
    say_each "Stream z" r.log;
    say_each "Stream z: fact carried as a requires conjunct" r.obligations;
    say "Stream z: %d reads rewritten (%d of them calls), %d candidates kept; fresh records: %s" r.rewritten
      r.calls r.kept
      (if r.records = [] then "none" else String.concat " + " (List.map Gexpr.pp r.records));
    file
  end

let apply (t : t) (report : Qppm_specialize.report) ~(contract : string) (file : Qppm_ast.qppm_file) =
  let file = match t.families with Some families -> split_at_boundaries families file | None -> file in
  if t.families <> None then set_facts report contract file;
  stream_accesses t report file

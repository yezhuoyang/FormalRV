(* The codes and surgeries that `--codes-from` files declare, beside the codes of the program. *)

type t = {
  files : (string * string) list; (* each file and its text as read *)
  codes : Code.block list; (* the codes of the program, then those of the files *)
  surgery : Qec_ast.surgery_decl list; (* parts, systems, placements, symmetries and cat rows, in order *)
}

let same_name (a : string) (b : string) = String.lowercase_ascii a = String.lowercase_ascii b

(* A file is a complete .qec program or its `codes:` section alone. *)
let read_text (text : string) : Code.block list * Qec_ast.surgery_decl list =
  match Qppm_parse.layout text with
  | (header : Qppm_parse.line) :: rows
    when header.ind = 0 && header.txt = "codes:" && rows <> []
         && List.for_all (fun (row : Qppm_parse.line) -> row.ind > 0) rows ->
      Qec_text_input.parse_catalog text
  | _ ->
      let program = Qec_text_input.parse text in
      (program.codes, program.fsurgery)

(* Two declarations of one name must be the same code: none hides the other. *)
let add_code (codes : Code.block list) (code : Code.block) : Code.block list =
  match List.find_opt (fun (other : Code.block) -> same_name other.name code.name) codes with
  | Some other when other = code -> codes
  | Some _ -> failwith ("conflicting external code declaration: " ^ code.name)
  | None -> codes @ [ code ]

let read (paths : string list) ~(codes : Code.block list) : t =
  let files = List.map (fun path -> (path, Artifact_io.read_file path)) paths in
  let catalogs = List.map (fun (_, text) -> read_text text) files in
  {
    files;
    codes = List.fold_left (fun codes (more, _) -> List.fold_left add_code codes more) codes catalogs;
    surgery = List.fold_left (fun acc (_, more) -> Window_shapes.append_declarations acc more) [] catalogs;
  }

let symmetries (t : t) = List.filter (function Qec_ast.SSym _ -> true | _ -> false) t.surgery

(* The declarations that every output carries.  A symmetry is written only where `surgery-windows` uses it. *)
let carried (t : t) = List.filter (function Qec_ast.SSym _ -> false | _ -> true) t.surgery

(* The orbits of the labels of [code] under its declared symmetry. *)
let orbits (t : t) (code : string) : Surgery_windows.orbits option =
  let k =
    match List.find_opt (fun (c : Code.block) -> same_name c.name code) t.codes with
    | Some c -> Lowering_context.data_per_block c
    | None -> failwith ("--opt window-copies: code " ^ code ^ " is not declared by --codes-from")
  in
  List.find_map
    (function
      | Qec_ast.SSym y when same_name y.ycode code ->
          Some { Surgery_windows.k; ell = y.yorder; nfree = y.ystride }
      | _ -> None)
    t.surgery

let check_unchanged (t : t) =
  List.iter
    (fun (path, before) ->
      if Artifact_io.read_file path <> before then
        failwith "external code declarations changed during compilation")
    t.files

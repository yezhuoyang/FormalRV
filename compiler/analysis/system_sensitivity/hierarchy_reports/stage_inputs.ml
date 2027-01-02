(* What a written runtime specification names: the inputs of its stage, its paper and its source program. *)

open Walk_costs

(* This is an analysis projection of the established execution-input syntax:
   native exact cells are retained, large scalars and universally bounded
   tables remain unavailable. They are never replaced by small witnesses. *)
(* An inputs file: its scalars ([overrides] replacing its own values), its
   tables and the names it leaves unavailable. *)
let inputs ?(overrides = []) path =
  let point = ref [] and tables = Hashtbl.create 16 and omitted = ref [] and names = Hashtbl.create 64 in
  let small s =
    let z = Z.of_string (String.trim s) in
    if Z.sign z < 0 then failwith "negative execution input";
    if Z.fits_int z then Some (Z.to_int z) else None
  in
  List.iter
    (fun line ->
      let line = String.trim (List.hd (String.split_on_char '#' line)) in
      if line <> "" then begin
        let k =
          match String.index_opt line '=' with Some k -> k | None -> failwith "invalid execution input"
        in
        let name = String.trim (String.sub line 0 k) in
        let value = String.trim (String.sub line (k + 1) (String.length line - k - 1)) in
        if Hashtbl.mem names name then failwith ("duplicate input: " ^ name);
        Hashtbl.add names name ();
        if String.starts_with ~prefix:"bound[" value then omitted := name :: !omitted
        else if String.starts_with ~prefix:"[" value then begin
          if not (String.ends_with ~suffix:"]" value) then failwith "unclosed input array";
          let cells = String.sub value 1 (String.length value - 2) in
          let cells = if String.trim cells = "" then [] else String.split_on_char ',' cells in
          Hashtbl.add tables name (Array.of_list (List.map small cells))
        end
        else
          match small value with
          | Some n -> point := (name, n) :: !point
          | None -> omitted := name :: !omitted
      end)
    (String.split_on_char '\n' (Artifact_io.read_file path));
  let arrays name i =
    match Hashtbl.find_opt tables name with Some a when i >= 0 && i < Array.length a -> a.(i) | _ -> None
  in
  (overrides @ List.filter (fun (k, _) -> not (List.mem_assoc k overrides)) !point, arrays, List.rev !omitted)

(* The inputs a file of `--specialize name=value` options fixes. *)
let specialize_options path =
  let tokens =
    Artifact_io.read_file path |> String.split_on_char ' ' |> List.map String.trim |> List.filter (( <> ) "")
  in
  let rec loop = function
    | [] -> []
    | "--specialize" :: binding :: tail -> (
        match String.split_on_char '=' binding with
        | [ name; value ] -> (name, int_of_string value) :: loop tail
        | _ -> failwith "invalid source specialization")
    | _ -> failwith "unexpected specialization option"
  in
  loop tokens

(* A stage's inputs: its inputs file with its specialized values. A reserved
   table's entries take both alternatives of everything they decide, so a
   runtime bound holds for every value of the table; counting states reads the
   table itself ([~reserve:false]). *)
let spec_inputs ?(reserve = true) root (spec : Runtime_spec.spec) =
  let overrides = List.concat_map (fun f -> specialize_options (Filename.concat root f)) spec.specialize in
  let point, arrays, unknown_tables = inputs ~overrides (Filename.concat root spec.inputs) in
  let reserved =
    if reserve then List.filter (fun t -> not (List.mem t unknown_tables)) spec.reserve else []
  in
  (overrides, (point, arrays, unknown_tables @ reserved))

(* A source with control blocks (textbook Shor wraps its modular
   exponentiation in `ctrl j:`) is planned as the compiler elaborates it
   ([Progc.elaborate]: control elimination, whose soundness Lean proves for that
   source in Audit/Textbook/Semantic/Compilation/ControlElimination, then
   reversal); a source without one is planned as written, as before. *)
let as_compiled (f : Prog.prog_file) =
  let ctl =
    List.exists (fun (g : Prog.gadget_decl) -> Ctrl_elim.has_ctrl g.dbody) f.fgadgets
    || List.exists (fun (p : Prog.prog_decl) -> Ctrl_elim.has_ctrl p.pbody) f.fprograms
  in
  if ctl then Progc.elaborate ~reserved_slots:true f else f

(* A stage's paper: its spec's `paper`, else the Audit folder of its program. *)
let paper_of (spec : Runtime_spec.spec) =
  match spec.paper with
  | Some p -> p
  | None ->
      let rec after = function
        | "Audit" :: p :: _ -> p
        | _ :: rest -> after rest
        | [] -> refuse ("no paper for program " ^ spec.program)
      in
      after (String.split_on_char '/' spec.program)

(* An opt-in entry wrapper uses the existing gadget contract carrier. The
   program calls it once at identity placement; the original AST body and all
   existing gadgets are unchanged. This is an executable transformation, not
   a proof that the source requirements hold or that every clause is readable. *)
open Qppm_ast

type result =
  { source : string
  ; file : qppm_file
  ; entry : string
  ; parsed_clauses : int }

let refuse message = failwith ("entry contract: " ^ message)

let after_header block =
  match String.index_opt block '\n' with
  | None -> ""
  | Some i -> String.sub block (i + 1) (String.length block - i - 1)

let wrap source =
  let original = Qppm_parse.parse_file source in
  let blocks = Program_source.blocks source in
  let programs = List.filter (fun b -> match Program_source.head_kind b with
    | Program_source.Program _ -> true | _ -> false) blocks in
  let program = match programs with
    | [p] -> p | _ -> refuse "exactly one program declaration is required" in
  let program_name = match Program_source.head_kind program with
    | Program_source.Program (Some n) -> n | _ -> "program" in
  let specs = List.filter (fun b -> Program_source.head_kind b =
      Program_source.Spec program_name) blocks in
  let spec = match specs with
    | [s] -> s | _ -> refuse "exactly one source program specification is required" in
  let requirements = Requires.of_qppm_text source in
  let clauses = Option.value ~default:[] (List.assoc_opt program_name requirements) in
  let parsed_clauses = List.length clauses in
  if parsed_clauses = 0 then refuse "the program has no readable requires clauses";
  let globals = original.params @ List.map fst
      (Option.value ~default:[] original.witness_decl) in
  let check_scope bound expr =
    match List.find_opt (fun v -> not (List.mem v bound)) (Code_layout.free_vars [] expr) with
    | None -> ()
    | Some v -> refuse ("program requirement reads a non-runtime scalar: " ^ v) in
  List.iter (fun (c:Requires.clause) ->
    let scope = List.fold_left (fun scope (v,b) -> check_scope scope b; v::scope)
        globals c.qvars in
    List.iter (fun (a:Requires.atom) -> check_scope scope a.lhs; check_scope scope a.rhs)
      (c.premise @ c.disj)) clauses;
  if Option.value ~default:[] (List.assoc_opt program_name
      (Requires.placement_binders source)) <> [] then
    refuse "program placement binders need an explicit runtime interpretation";
  let callees body = Qppm_call_scope.Names.elements (Qppm_call_scope.callees body) in
  let occupied = original.params
    @ List.concat_map (fun g -> callees g.gbody) original.gadgets
    @ List.concat_map callees (Option.to_list original.prog_body)
    @ List.filter_map (fun b ->
    match Program_source.head_kind b with
    | Program_source.Gadget n | Program_source.Spec n -> Some n
    | _ -> None) blocks in
  let rec fresh n =
    let name = "qecEntryContract" ^ string_of_int n in
    if List.mem name occupied then fresh (n + 1) else name in
  let entry = fresh 0 in
  let header = match String.index_opt program '\n' with
    | Some i -> String.sub program 0 i
    | None -> refuse "the program has no body" in
  let wrapped = String.concat "" (List.map (fun b ->
    if b <> program then b else
      "gadget " ^ entry ^ "():\n" ^ after_header program ^ "\n"
      ^ "spec " ^ entry ^ ":\n" ^ after_header spec ^ "\n"
      ^ header ^ "\n  " ^ entry ^ "() @ id()\n\n") blocks) in
  let file = Qppm_parse.parse_file wrapped in
  let expected = match original.prog_body with
    | Some body -> { original with
        gadgets = original.gadgets @ [{gname=entry;gparams=[];gbody=body}];
        prog_body = Some (Call (entry,[],MapId)) }
    | None -> refuse "the program has no parsed body" in
  (* The wrapper may occur before some original declarations. Check by name;
     parser admission separately rejects duplicate source gadget names. *)
  let ordered f = { f with gadgets = List.sort (fun a b ->
    String.compare a.gname b.gname) f.gadgets } in
  if ordered file <> ordered expected then
    refuse "the wrapper changed a source body, declaration, or program bound";
  ignore (Qppm_admission.check_names file);
  { source=wrapped; file; entry; parsed_clauses }

(* The entry has no source formals. Global specialization therefore cannot
   capture a formal, but must also specialize its attached requirements. A
   native-integer overflow refuses rather than silently dropping a clause. *)
let specialize ~entry ~bindings (file:Qec_ast.qec_file) =
  let env = List.map (fun (n,v) -> n,Gexpr.Lit v) bindings in
  let gadgets = List.map (fun (g:Qec_ast.gadget) ->
    if Code_layout.origin_of g.gname <> entry then g else
      begin
        if List.exists (fun (c:Requires.clause) -> List.exists
            (fun (v,_) -> List.mem_assoc v bindings) c.qvars) g.grequires then
          refuse "specialization shadows a quantified entry-contract variable";
        {g with grequires=Requires.subst env g.grequires}
      end) file.gadgets in
  {file with gadgets}

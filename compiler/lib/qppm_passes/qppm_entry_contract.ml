(* An opt-in entry wrapper uses the existing gadget contract carrier. The
   program calls it once at identity placement; the original AST body and all
   existing gadgets are unchanged. This is an executable transformation, not
   a proof that the source requirements hold or that every clause is readable. *)
open Qppm_ast

type result = {
  source : string;
  file : qppm_file;
  entry : string;
  dimension : Gexpr.idx option;
  parsed_clauses : int;
}

let refuse message = failwith ("entry contract: " ^ message)

let after_header block =
  match String.index_opt block '\n' with
  | None -> ""
  | Some i -> String.sub block (i + 1) (String.length block - i - 1)

let clause_expressions (c : Requires.clause) =
  List.map snd c.qvars @ List.concat_map (fun (a : Requires.atom) -> [ a.lhs; a.rhs ]) (c.premise @ c.disj)

let reads_dimension c = List.exists (Gexpr.mentions "dim") (clause_expressions c)

(* Requires.subst shadows quantified names but does not alpha-rename a binder
   that captures a free name of the replacement. Keep that case refused. The
   shared index admission also refuses bounded sums, whose internal binders
   would need the same treatment; no second expression traversal is needed. *)
let dimension_clauses dimension clauses =
  let free = Code_layout.free_vars [] dimension in
  List.concat_map
    (fun (c : Requires.clause) ->
      if not (reads_dimension c) then [ c ]
      else begin
        if List.exists (fun (v, _) -> v = "dim" || List.mem v free) c.qvars then
          refuse "dimension binding would capture a quantified entry-contract variable";
        List.iter
          (fun e ->
            try ignore (Gexpr.of_gexpr e)
            with Gexpr.Refused _ -> refuse "dimension binding requires binder-free index expressions")
          (clause_expressions c);
        Requires.subst [ ("dim", dimension) ] [ c ]
      end)
    clauses

let wrap source =
  let original = Qppm_parse.parse_file source in
  let blocks = Program_source.blocks source in
  let programs =
    List.filter
      (fun b -> match Program_source.head_kind b with Program_source.Program _ -> true | _ -> false)
      blocks
  in
  let program =
    match programs with [ p ] -> p | _ -> refuse "exactly one program declaration is required"
  in
  let program_name =
    match Program_source.head_kind program with Program_source.Program (Some n) -> n | _ -> "program"
  in
  let specs = List.filter (fun b -> Program_source.head_kind b = Program_source.Spec program_name) blocks in
  let spec =
    match specs with [ s ] -> s | _ -> refuse "exactly one source program specification is required"
  in
  let requirements = Requires.of_qppm_text source in
  let clauses = Option.value ~default:[] (List.assoc_opt program_name requirements) in
  let parsed_clauses = List.length clauses in
  if parsed_clauses = 0 then refuse "the program has no readable requires clauses";
  let globals = original.params @ List.map fst (Option.value ~default:[] original.witness_decl) in
  let check_scope bound expr =
    match List.find_opt (fun v -> not (List.mem v bound)) (Code_layout.free_vars [] expr) with
    | None -> ()
    | Some v -> refuse ("program requirement reads a non-runtime scalar: " ^ v)
  in
  (* BoundContract.DataEndBound fixes a program's logical contract width to
     its parsed QPPM q+c headers. This is not physical capacity, nor a claim
     that q+c is the minimal width of the earlier .prog record embedding. *)
  let dimension =
    if not (List.exists reads_dimension clauses) then None
    else begin
      if List.mem "dim" globals then refuse "reserved semantic dim cannot be supplied as a runtime parameter";
      let q, c =
        match (original.prog_qubits, original.prog_bits) with
        | Some q, Some c -> (q, c)
        | _ -> refuse "dimension binding requires explicit program q and c bounds"
      in
      let width =
        try Gexpr.fold (Gexpr.Add (Gexpr.of_gexpr q, Gexpr.of_gexpr c))
        with Gexpr.Refused _ -> refuse "program dimension has no supported finite index expression"
      in
      check_scope globals width;
      ignore (dimension_clauses width clauses);
      Some width
    end
  in
  let contract_globals = match dimension with None -> globals | Some _ -> "dim" :: globals in
  List.iter
    (fun (c : Requires.clause) ->
      let scope =
        List.fold_left
          (fun scope (v, b) ->
            check_scope scope b;
            v :: scope)
          contract_globals c.qvars
      in
      List.iter
        (fun (a : Requires.atom) ->
          check_scope scope a.lhs;
          check_scope scope a.rhs)
        (c.premise @ c.disj))
    clauses;
  if Option.value ~default:[] (List.assoc_opt program_name (Requires.placement_binders source)) <> [] then
    refuse "program placement binders need an explicit runtime interpretation";
  let callees body = Qppm_call_scope.Names.elements (Qppm_call_scope.callees body) in
  let occupied =
    original.params
    @ List.concat_map (fun g -> callees g.gbody) original.gadgets
    @ List.concat_map callees (Option.to_list original.prog_body)
    @ List.filter_map
        (fun b ->
          match Program_source.head_kind b with
          | Program_source.Gadget n | Program_source.Spec n -> Some n
          | _ -> None)
        blocks
  in
  let rec fresh n =
    let name = "qecEntryContract" ^ string_of_int n in
    if List.mem name occupied then fresh (n + 1) else name
  in
  let entry = fresh 0 in
  let header =
    match String.index_opt program '\n' with
    | Some i -> String.sub program 0 i
    | None -> refuse "the program has no body"
  in
  let wrapped =
    String.concat ""
      (List.map
         (fun b ->
           if b <> program then b
           else
             "gadget " ^ entry ^ "():\n" ^ after_header program ^ "\n" ^ "spec " ^ entry ^ ":\n"
             ^ after_header spec ^ "\n" ^ header ^ "\n  " ^ entry ^ "() @ id()\n\n")
         blocks)
  in
  let file = Qppm_parse.parse_file wrapped in
  let expected =
    match original.prog_body with
    | Some body ->
        {
          original with
          gadgets = original.gadgets @ [ { gname = entry; gparams = []; gbody = body } ];
          prog_body = Some (Call (entry, [], MapId));
        }
    | None -> refuse "the program has no parsed body"
  in
  (* The wrapper may occur before some original declarations. Check by name;
     parser admission separately rejects duplicate source gadget names. *)
  let ordered f = { f with gadgets = List.sort (fun a b -> String.compare a.gname b.gname) f.gadgets } in
  if ordered file <> ordered expected then
    refuse "the wrapper changed a source body, declaration, or program bound";
  ignore (Qppm_admission.check_names file);
  { source = wrapped; file; entry; dimension; parsed_clauses }

(* Run after Qec_requires.attach and before global specialization. Only the
   fresh entry's parsed clauses change; original source/spec text and all
   original gadget contracts retain their own dimension/placement scope. *)
let bind_dimension ~entry ~dimension (file : Qec_ast.qec_file) =
  match dimension with
  | None -> file
  | Some width ->
      {
        file with
        gadgets =
          List.map
            (fun (g : Qec_ast.gadget) ->
              if Code_layout.origin_of g.gname <> entry then g
              else { g with grequires = dimension_clauses width g.grequires })
            file.gadgets;
      }

(* The entry has no source formals. Global specialization therefore cannot
   capture a formal, but must also specialize its attached requirements. A
   conjunct whose specialized constants leave the native integers (`N < 2^bits`
   at bits = 2048) is not carried: it is handed to [on_drop], which reports it as
   a projection gap, and the other conjuncts stay.
   A weaker precondition is sound; no clause is dropped silently. *)
let specialize ?(on_drop = fun (_ : Requires.clause) -> ()) ~entry ~bindings (file : Qec_ast.qec_file) =
  let env = List.map (fun (n, v) -> (n, Gexpr.Lit v)) bindings in
  let gadgets =
    List.map
      (fun (g : Qec_ast.gadget) ->
        if Code_layout.origin_of g.gname <> entry then g
        else begin
          if
            List.exists
              (fun (c : Requires.clause) -> List.exists (fun (v, _) -> List.mem_assoc v bindings) c.qvars)
              g.grequires
          then refuse "specialization shadows a quantified entry-contract variable";
          {
            g with
            grequires =
              List.concat_map
                (fun c ->
                  try Requires.subst env [ c ]
                  with Gexpr.Refused _ ->
                    on_drop c;
                    [])
                g.grequires;
          }
        end)
      file.gadgets
  in
  { file with gadgets }

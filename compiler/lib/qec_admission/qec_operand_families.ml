(* A system unit has one data register and one encoded-ancilla register.
   A source family must resolve to one of those roles before its name is erased. *)
open Qec_ast

let factors = function
  | MergeOp(t,Some {mfan=Some fn;_}) -> t @ [fn.ffactor]
  | MergeOp(t,_) | Frame t | CondFrame(_,t) -> t
  | CondMerge(_,a,b) -> a @ b
  | MergeBatch (ts, _) -> List.concat ts
  | Extract(_,Some s) -> Option.value s.eparents ~default:[]
  | Split(Some s) -> s.yields
  | MeasLogical(f,_) | PrepState(_,PLogical f) -> [f]
  | PpmRot r -> r.raxis
  | Surgery x -> List.concat (surgery_products ~products:x.products ~pfam:x.pfam)
  | SplitSurgery (ts, f, _, _) -> List.concat (surgery_products ~products:ts ~pfam:f)
  | ExtractSurgery _ | Transversal _ -> []
  | Alloc _ | PrepPlus _ | PrepState(_,PFresh _) | Request _ | Extract(_,None)
  | Split None | Release | Decode _ | Magic _ | ParityRec _ | StoreSrc _ -> []

let data_name fallback formals =
  match List.filter_map (function
    | FFam(_,_,name) when name <> "LogicalAncilla" -> Some name
    | _ -> None) formals with
  | [] -> Ok fallback
  | [name] -> Ok name
  | _ -> Error "multiple data families would alias the single system data register"

let validate (file : qec_file) =
  let exception Invalid of string in
  let scope where fallback formals = match data_name fallback formals with
    | Ok name -> name
    | Error message -> raise (Invalid (where ^ ": " ^ message)) in
  let inspect where data body =
    let rec walk = function
      | [] -> ()
      | (Skip | Call _) :: rest -> walk rest
      | Seq(a,b) :: rest -> walk (a :: b :: rest)
      | (ForRange(_,_,_,b) | Guard(_,b)) :: rest -> walk (b :: rest)
      | Stmt s :: rest ->
          List.iter (fun f ->
            if f.lfam <> data && f.lfam <> "LogicalAncilla" then
              raise (Invalid (Printf.sprintf
                "%s: unknown operand family `%s`; this unit has data family `%s` and LogicalAncilla"
                where f.lfam data))) (factors s);
          (* the bound blocks of a surgery window name families too *)
          (match s with
           | Surgery x -> List.iter (fun ((fam : string), _) ->
               if fam <> data && fam <> "LogicalAncilla" then
                 raise (Invalid (Printf.sprintf
                   "%s: surgery `%s` binds a block of unknown family `%s`; this unit has data family `%s` and LogicalAncilla"
                   where x.wname fam data)))
               (x.blocks @ (match x.bfam with Some (_, _, _, f, i) -> [ (f, i) ] | None -> []))
           (* a transversal gate's blocks name families too: data blocks only, for now (a block
              of LogicalAncilla is relocated by the depth it was bound at, which a block address
              does not carry; docs/design/TRANSVERSAL_GATES.md) *)
           | Transversal x -> List.iter (fun ((fam : string), _) ->
               if fam = "LogicalAncilla" then
                 raise (Invalid (Printf.sprintf
                   "%s: transversal %s on a LogicalAncilla block is not supported yet (data blocks only)"
                   where x.tgate))
               else if fam <> data then
                 raise (Invalid (Printf.sprintf
                   "%s: transversal %s acts on a block of unknown family `%s`; this unit has data family `%s`"
                   where x.tgate fam data))) x.tblocks
           | _ -> ());
          walk rest in
    walk [body] in
  try
    (* The canonical data register is implicit in legacy AST headers without family formals.
       An explicit family declaration replaces that default; it never creates another register. *)
    let root=scope "QEC program" "LogicData" file.prog_formals in
    inspect "QEC program" root file.body;
    List.iter (fun g ->
      let where="QEC gadget " ^ g.gname in
      inspect where (scope where root g.gformals) g.gbody) file.gadgets;
    Ok ()
  with Invalid message -> Error message

(* Admission for the canonical surgery protocol verified by SystemSurgery.decode.
   This is deliberately a local protocol grammar, not a quantum-state inference
   engine. The helper must be reset, prepared once, then followed by the check
   allocation. Control boundaries cannot export a conditional preparation fact.
   Alternative equivalent circuits need their own protocol certificate. *)
open Qec_ast

type prefix = Empty | Allocated of band | Plus of band | Ready of band * band

exception Invalid of string

let validate file =
  let rec scan prefix = function
    | Skip -> prefix
    | Seq (a, b) -> scan (scan prefix a) b
    | ForRange (_, _, _, body) | Guard (_, body) ->
        ignore (scan Empty body);
        Empty
    | Call _ -> Empty
    | Stmt (Alloc (APhys, b)) -> ( match prefix with Plus helper -> Ready (helper, b) | _ -> Allocated b)
    | Stmt (PrepPlus b) -> ( match prefix with Allocated helper when helper = b -> Plus b | _ -> Empty)
    | Stmt (MergeOp (_, Some m)) | Stmt (MergeBatch (_, Some m)) -> (
        match prefix with
        | Ready (helper, checks) when helper = m.manc && checks = m.mcheck_anc -> Empty
        | _ ->
            raise
              (Invalid
                 (Printf.sprintf
                    "merge `%s` requires the canonical preparation prefix: alloc helper; prepare |+> helper; \
                     alloc checks, in the same control region"
                    m.mname)))
    | Stmt _ -> Empty
  in
  try
    List.iter (fun g -> ignore (scan Empty g.gbody)) file.gadgets;
    ignore (scan Empty file.body);
    Ok ()
  with Invalid message -> Error message

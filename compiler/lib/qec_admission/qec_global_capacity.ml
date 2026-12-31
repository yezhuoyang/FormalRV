(* Program register capacities are implicit global inputs of every gadget. They
   must survive scalar call binding, even when the source body never reads them.
   Family containment alone is insufficient: a captured, smaller extent can fit
   while silently omitting maintenance of live blocks. Check all syntactic calls,
   including unreachable bodies, before R1 returns an artifact and before the
   staged compiler inserts maintenance that depends on the global capacity. *)
open Gexpr
open Qec_ast

let capacities file =
  Option.to_list file.prog_q
  @ List.filter_map (function FFam (_, size, _) -> Some size | FIdx _ -> None) file.prog_formals

let rec stable bindings = function
  | Lit _ -> true
  | Var name -> ( match List.assoc_opt name bindings with None -> true | Some actual -> actual = Var name)
  | Arr (_, i) | TableMax (_, i) -> stable bindings i
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
      stable bindings a && stable bindings b
  | (IfLt _ | RecBand _ | Sum _) as e -> no_index_image e

let validate (file : qec_file) =
  let exception Invalid of string in
  let reject where text = raise (Invalid (where ^ ": " ^ text)) in
  let sizes = capacities file in
  let check where bindings =
    List.iter
      (fun size ->
        if not (stable bindings size) then
          reject where
            ("scalar binding changes implicit global register capacity `" ^ pp size
           ^ "`; rename the local scalar, or pass the unchanged global parameter"))
      sizes
  in
  let inspect where body =
    let rec walk = function
      | [] -> ()
      | (Skip | Stmt _) :: rest -> walk rest
      | Seq (a, b) :: rest -> walk (a :: b :: rest)
      | Guard (_, b) :: rest -> walk (b :: rest)
      | ForRange (v, _, _, b) :: rest ->
          check (where ^ "/loop " ^ v) [ (v, Lit 0) ];
          walk (b :: rest)
      | Call (name, args) :: rest ->
          let g =
            match List.find_opt (fun g -> g.gname = name) file.gadgets with
            | Some g -> g
            | None -> reject where ("unknown gadget `" ^ name ^ "`")
          in
          let bindings =
            match Qec_call_arguments.project_identity g.gformals args with
            | Ok bindings -> bindings
            | Error text -> reject where text
          in
          check (where ^ "/call " ^ name) bindings;
          walk rest
    in
    walk [ body ]
  in
  try
    List.iter (fun g -> inspect ("QEC gadget " ^ g.gname) g.gbody) file.gadgets;
    inspect "QEC program" file.body;
    Ok ()
  with Invalid text -> Error text

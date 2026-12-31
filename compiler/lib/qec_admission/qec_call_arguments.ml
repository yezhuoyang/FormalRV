(* Pair positions before erasing family arguments. Widths, spans and emitted arguments
   all use this same scalar projection; family identifiers are never scalar values. *)
open Qec_ast

let rec project formals actuals =
  match (formals, actuals) with
  | [], [] -> Ok []
  | FIdx name :: fs, actual :: args -> Result.map (fun rest -> (name, actual) :: rest) (project fs args)
  | FFam (_, _, _) :: fs, Gexpr.Var _ :: args -> project fs args
  | FFam (_, _, name) :: _, _ :: _ -> Error (Printf.sprintf "family argument `%s` must be an identifier" name)
  | _ -> Error "argument count differs from the complete QEC signature"

let scalar_names formals = List.filter_map (function FIdx name -> Some name | FFam _ -> None) formals

(* A system-level call has no family-address argument, so erasing the family
   arguments is valid only for identity family bindings. *)
let rec project_identity formals actuals =
  match (formals, actuals) with
  | [], [] -> Ok []
  | FIdx name :: fs, actual :: args ->
      Result.map (fun rest -> (name, actual) :: rest) (project_identity fs args)
  | FFam (_, _, name) :: fs, Gexpr.Var actual :: args when name = actual -> project_identity fs args
  | FFam (_, _, name) :: _, Gexpr.Var actual :: _ ->
      Error
        (Printf.sprintf
           "family `%s` is bound to `%s`; a system-level call has no family relocation, so the binding must \
            be the identity"
           name actual)
  | _ -> project formals actuals

(* Inspect syntax, not a witness execution. A zero-trip loop or a runtime guard
   must not hide an unknown, mistyped, or undeclared family at a call site. *)
let validate_families ?code_for_family ?(on_unproved_extent = fun message -> Error message) ~code
    (file : qec_file) =
  let exception Invalid of string in
  let reject where message = raise (Invalid (where ^ ": " ^ message)) in
  try
    let declarations = Hashtbl.create 32 in
    List.iter
      (fun g ->
        if Hashtbl.mem declarations g.gname then
          reject "QEC gadgets" ("duplicate declaration `" ^ g.gname ^ "`");
        Hashtbl.add declarations g.gname g.gformals)
      file.gadgets;
    let scope where formals =
      let names = List.map (function FIdx n | FFam (_, _, n) -> n) formals in
      (try Sys_scope.unique where names with Sys_scope.Invalid message -> raise (Invalid message));
      List.filter_map
        (function
          | FIdx _ -> None
          | FFam (declared, count, name) ->
              let code = match code_for_family with None -> code | Some resolve -> resolve name in
              if declared <> code then
                reject where
                  (Printf.sprintf "family `%s` declares code `%s`, but its block is of the declared code `%s`"
                     name declared code);
              Some (name, count))
        formals
    in
    let inspect where formals body =
      let visible = scope where formals in
      let rec walk = function
        | [] -> ()
        | (Skip | Stmt _) :: rest -> walk rest
        | Seq (a, b) :: rest -> walk (a :: b :: rest)
        | (ForRange (_, _, _, body) | Guard (_, body)) :: rest -> walk (body :: rest)
        | Call (name, args) :: rest ->
            let fs =
              match Hashtbl.find_opt declarations name with
              | Some fs -> fs
              | None -> reject where ("unknown QEC gadget `" ^ name ^ "`")
            in
            let bindings =
              match project_identity fs args with
              | Error message -> reject (where ^ "/call " ^ name) message
              | Ok bindings -> bindings
            in
            List.iter
              (function
                | FIdx _ -> ()
                | FFam (_, required, family) -> (
                    match List.assoc_opt family visible with
                    | None ->
                        reject
                          (where ^ "/call " ^ name)
                          ("family `" ^ family ^ "` is not declared in the caller scope")
                    | Some available -> (
                        let demand = Gexpr.subst_idx bindings required in
                        (* A declaration is a call boundary, including unused portions.
                     Check all valuations, not just the file's execution witness.
                     Unresolved inequalities remain explicit refusal obligations. *)
                        let difference = Gexpr.fold (Gexpr.Sub (demand, available)) in
                        if difference <> Gexpr.Lit 0 then
                          let message =
                            Printf.sprintf
                              "family `%s` requires %s blocks, but the caller declares %s; cannot prove the \
                               required extent fits for every parameter value"
                              family (Gexpr.pp demand) (Gexpr.pp available)
                          in
                          match
                            match difference with
                            | Gexpr.Lit _ -> Error message
                            | _ -> on_unproved_extent message
                          with
                          | Ok () -> ()
                          | Error message -> reject (where ^ "/call " ^ name) message)))
              fs;
            walk rest
      in
      walk [ body ]
    in
    List.iter (fun g -> inspect ("QEC gadget " ^ g.gname) g.gformals g.gbody) file.gadgets;
    inspect "QEC program" file.prog_formals file.body;
    Ok ()
  with Invalid message -> Error message

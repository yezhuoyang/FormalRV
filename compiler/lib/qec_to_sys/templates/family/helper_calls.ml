(* C2, families: a call of a representative helper, by its own semantics: the alternative that the (literal)
   selector names, its formals bound to the arguments.  An argument `rv_base_g + x` names cell x of the caller's
   group g (the check qubit, a workspace, a port block).  The helper itself is checked against the declared rows
   by `Dispatch_templates`. *)

open Gexpr
open Sysc_ir
open Fragment_simulation
open Instance_names

(* The alternative of the helper [name] that a call takes, and its formals *)
let alternative n scope name args : prog * (string * idx) list =
  let helper =
    match Hashtbl.find_opt Expand_env.dispatch_units name with
    | Some u -> u
    | None -> mismatch "%s: the helper `%s` is not available to C2" n.unit_name name
  in
  let bound =
    try List.combine helper.uformals args
    with Invalid_argument _ -> mismatch "%s: a call of `%s` with the wrong arity" n.unit_name name
  in
  let selector = literal n scope (List.assoc "sel" bound) in
  match helper.ubody with
  | Cases (Var "sel", alternatives) -> (
      match List.assoc_opt selector alternatives with
      | Some body -> (body, List.remove_assoc "sel" bound)
      | None -> mismatch "%s: `%s` has no alternative %d" n.unit_name name selector)
  | _ -> mismatch "%s: `%s` is not a dispatch on its selector" n.unit_name name

(* What an index names: an address, or a cell of one group of the caller, written base + offset *)
type place = Address of idx | In_group of string * idx | Not_an_offset | Two_groups

let place (e : idx) : place =
  match List.filter Expand_env.is_base_var (expr_vars e) with
  | [] -> Address e
  | [ base ] ->
      let offset = fold (subst_idx [ (base, Lit 0) ] e) in
      let apart = Linear_facts.fsub (Linear_bounds.form_of e) (Linear_bounds.form_of offset) in
      if apart = ([ (base, 1) ], 0) then In_group (Expand_env.group_of_base_var base, offset)
      else Not_an_offset
  | _ -> Two_groups

(* The operations of the call, with literal operands *)
let inline n scope name args : op list =
  let body, formals = alternative n scope name args in
  let literal_at e = match close n scope e with Lit k -> Some k | _ -> None in
  (* An operand written `formal + literal` (every operand of a ladder's alternative): the formal's argument is
     placed once per call, and each gate only adds its literal. *)
  let placed = Hashtbl.create 4 in
  let place_of formal =
    match Hashtbl.find_opt placed formal with
    | Some p -> p
    | None ->
        let p =
          match Option.map (fun argument -> place (fold argument)) (List.assoc_opt formal formals) with
          | Some (Address e) -> Option.map (fun k -> (None, k)) (literal_at e)
          | Some (In_group (g, offset)) -> Option.map (fun k -> (Some g, k)) (literal_at offset)
          | Some (Not_an_offset | Two_groups) | None -> None
        in
        Hashtbl.replace placed formal p;
        p
  in
  let past_formal q formal offset =
    match (place_of formal, q) with
    | Some (Some group, k), _ -> Some (QG (group, Lit (k + offset)))
    | Some (None, k), QD _ -> Some (QD (Lit (k + offset)))
    | Some (None, k), _ -> Some (QP (Lit (k + offset)))
    | None, _ -> None
  in
  let quickly q =
    match q with
    | QD (Var formal) | QP (Var formal) -> past_formal q formal 0
    | QD (Add (Var formal, Lit k) | Add (Lit k, Var formal))
    | QP (Add (Var formal, Lit k) | Add (Lit k, Var formal))
      when k >= 0 ->
        past_formal q formal k
    | _ -> None
  in
  let in_full q =
    let e =
      match q with
      | QD e | QP e -> fold (subst_idx formals e)
      | _ -> mismatch "%s: `%s` names a group of its own" n.unit_name name
    in
    match place e with
    | Address e -> ( match q with QD _ -> QD (close n scope e) | _ -> QP (close n scope e))
    | In_group (g, offset) -> QG (g, close n scope offset)
    | Not_an_offset -> mismatch "%s: `%s` names a cell of a group not as base + offset" n.unit_name (pp e)
    | Two_groups -> mismatch "%s: `%s` names two groups" n.unit_name (pp e)
  in
  let qubit q = match quickly q with Some q -> q | None -> in_full q in
  List.concat_map
    (function
      | Op (G1 (g, q)) -> [ G1 (g, qubit q) ]
      | Op (G2 (g, a, b)) -> [ G2 (g, qubit a, qubit b) ]
      | Op (Frame _) -> []
      | other ->
          mismatch "%s: `%s` holds an operation C2 does not inline: %s" n.unit_name name
            (String.concat "; " (Sysc_ir.prog_lines "" other)))
    (Sysc_ir.items body)

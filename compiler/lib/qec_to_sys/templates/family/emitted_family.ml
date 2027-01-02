(* C2, families: the statements emitted for a family merge, and what their shape depends on. *)

open Gexpr
open Sysc_ir

(* A fixed factor: its block, its logical index, its code and the sites of its emitted ladder *)
type fixed = {
  factor : Qec_ast.lfactor;
  patch : idx;
  index : int;
  code : Code.block;
  sites : (qubit * Code.pauli) list;
}

type t = {
  c : Expand_env.merge_cert;
  fn : Qec_ast.fan;
  emitted : prog;
  member_code : Code.block;
  member_base : idx; (* the address of the members' block 0 *)
  fixed : fixed list;
  shape : string list; (* the variables that the sizes, masks and blocks depend on *)
  others : string list; (* every other free variable *)
  literal_size : bool;
      (* a family of literal size above 3 (a specialized register width): it has no instance of size 1 to 3, and
         its cat is written out for that size *)
}

let binders emitted =
  fold_prog
    (fun acc -> function For (v, _, _, _) | Op (Parity (v, _, _, _, _, _)) -> v :: acc | _ -> acc)
    [] emitted

(* every name in the indices of the statements *)
let names emitted =
  let seen = Hashtbl.create 32 in
  let see e =
    List.iter (fun v -> Hashtbl.replace seen v ()) (expr_vars e);
    e
  in
  ignore (Unit_rewrites.map_idx_prog see emitted);
  Hashtbl.fold (fun v () acc -> v :: acc) seen []

(* The family [fn] of the merge [c] with its statements [emitted], in a file whose code is [code] or, if it has
   several, those of `mc_multi` *)
let make (code : Code.block) (c : Expand_env.merge_cert) (fn : Qec_ast.fan) emitted : t =
  let code_of i = match c.mc_multi with Some m -> List.nth m.mcodes i | None -> code in
  let member_code = code_of c.mc_fixed in
  (* the certified member's block address less its block index times n *)
  let member_base =
    match c.mc_multi with
    | None -> Lit 0
    | Some m ->
        let patch, _, _ = List.nth c.mc_factors c.mc_fixed in
        Sub (List.nth m.mbases c.mc_fixed, Mul (patch, Lit member_code.Code.n))
  in
  let fixed =
    List.combine c.mc_factors c.mc_sites
    |> List.filteri (fun i _ -> i < c.mc_fixed)
    |> List.mapi (fun i ((patch, factor, index), sites) -> { factor; patch; index; code = code_of i; sites })
  in
  let binders = binders emitted in
  let free v = not (List.mem v binders) in
  let shape =
    [ fn.flo; fn.fhi; fn.fmask; fn.ffactor.patch; fn.ffactor.logical ] @ List.map (fun f -> f.patch) fixed
    |> List.concat_map expr_vars
    |> List.filter (fun v -> v <> fn.fbinder && free v)
    |> List.sort_uniq compare
  in
  let others = List.filter (fun v -> (not (List.mem v shape)) && free v) (names emitted) in
  let literal_size = match (fold fn.flo, fold fn.fhi) with Lit a, Lit b -> b - a > 3 | _ -> false in
  { c; fn; emitted; member_code; member_base; fixed; shape; others; literal_size }

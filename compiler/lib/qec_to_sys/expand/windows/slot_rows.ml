(* The rows that one slot of a window measures in a round, on the qubits of its round unit: data q < n, part ancilla n + k,
   the slot's bridge j at n + pancilla + j. *)

open Sysc_ir
open Expand_env

type t = {
  base : Code.oper array;  (** the code's checks with the part's deforms *)
  news : Code.oper array;  (** the part's new checks, its flux rows, then [flux] *)
  flux : Code.oper list;  (** the system's flux rows of this slot *)
}

let row ?(negative = false) sites : Code.oper =
  { negative; sites = List.sort (fun (a, _) (b, _) -> compare a b) sites }

let on letter = List.map (fun q -> (q, letter))

(* The code's checks with the part's deforms, once per part: every slot of a part shares them (a window of 1,456 port slots
   would search the part's rows once per check and slot, for hours). *)
let deformed (e : env) ~(wname : string) (code : Code.block) (part : Qec_ast.surgery_part) : Code.oper array =
  match Hashtbl.find_opt Window_slots.deformed_checks part.pname with
  | Some rows -> rows
  | None ->
      let pairs =
        List.filter_map (function Qec_ast.PrDeform (j, k) -> Some (j, k) | _ -> None) part.prows
      in
      let deforms =
        try Surgery_algebra.group_deformations ~checks:(List.length code.stabs) ~ancilla:part.pancilla pairs
        with Invalid_argument m -> refuse "%s: window `%s`: %s" e.unit_name wname m
      in
      let deform i (h : Code.oper) =
        row ~negative:h.negative (h.sites @ on Code.PZ (List.map (( + ) code.n) deforms.(i)))
      in
      let rows = Array.of_list (List.mapi deform code.stabs) in
      Hashtbl.replace Window_slots.deformed_checks part.pname rows;
      rows

let of_slot (e : env) ~(wname : string) (w : Window_parts.t) (slot : int) (code : Code.block)
    (bridges : Slot_bridges.t) : t =
  let part = w.parts.(slot) in
  let ancilla = List.map (( + ) code.n) and bridge = List.map (( + ) (code.n + part.pancilla)) in
  let new_check (negative, site, ancs) numbers =
    let data = match site with Some (l, q) -> [ (q, Surgery_algebra.code_pauli l) ] | None -> [] in
    row ~negative (data @ on Code.PX (ancilla ancs) @ on Code.PX (bridge numbers))
  in
  let number b =
    let rec at j = if bridges.sites.(j) = b then j else at (j + 1) in
    at 0
  in
  let part_flux = function Qec_ast.PrFlux ancs -> Some (row (on Code.PZ (ancilla ancs))) | _ -> None in
  let system_flux = function
    | Qec_ast.SrFlux (s, ancs, sites) when s = slot ->
        Some (row (on Code.PZ (ancilla ancs) @ on Code.PZ (bridge (List.map number sites))))
    | _ -> None
  in
  let flux = List.filter_map system_flux w.system.srows in
  {
    base = deformed e ~wname code part;
    news =
      Array.of_list
        (List.map2 new_check (Window_parts.new_checks part) bridges.on_new
        @ List.filter_map part_flux part.prows @ flux);
    flux;
  }

(* What tells the round units of one part apart: the bridges on its new checks.  With flux rows of the system the rows depend
   on those too, and a thickened slot's bridges are many: a digest of them all, in the slot's own numbers *)
let shape (rows : t) (bridges : Slot_bridges.t) : string =
  let commas l = String.concat "," (List.map string_of_int l) in
  let check i numbers =
    if numbers = [] then ""
    else Printf.sprintf "_n%db%s" i (String.concat "b" (List.map string_of_int numbers))
  in
  let checks = String.concat "" (List.mapi check bridges.on_new) in
  if rows.flux = [] then checks
  else
    let flux = String.concat ";" (List.map (fun h -> commas (Code.support h)) rows.flux) in
    let all = String.concat "|" [ checks; flux; commas (Array.to_list (Slot_bridges.offsets bridges)) ] in
    "_s" ^ String.sub (Digest.to_hex (Digest.string all)) 0 12

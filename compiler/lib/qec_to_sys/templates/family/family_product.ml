(* C2, families: the product that a family merge declares at an instance: the fixed factors, then the members whose
   mask is 1. *)

open Gexpr
open Sysc_ir
open Fragment_simulation
open Emitted_family
open Instance_names

(* What a source cell reads at the instance: any value (the circuit must be right for every host input), fixed per
   choice of words like a source table's *)
let source n key = Hashtbl.hash (key, n.words) land 1 = 1

(* Whether each member is present.  One selected by a record or a source cell is present when that bit reads 1,
   the very bit the emitted guard reads (the same key as the simulator's), not its mask's value. *)
let present f n scope (i : Family_instances.t) : bool list =
  let fn = f.fn in
  let lo = Instance_names.eval n fn.flo in
  let selected key base =
    List.init i.size (fun m ->
        let scope = bind fn.fbinder (lo + m) scope in
        let cell = literal n scope (Add (base, Sub (Var fn.fbinder, fn.flo))) in
        source n (bkey [] (key (Lit cell))))
  in
  match (fn.frec, fn.fsrc) with
  | Some record, _ -> selected (fun cell -> BQ (Rec, cell, Lit 1)) record
  | None, _ when not fn.finput -> List.map (fun mask -> mask <> 0) i.masks
  | None, Some cells -> selected (fun cell -> BS (Qppm_ast.C, cell)) cells
  | None, None -> mismatch "%s: a `mask=input` family names no source cell" n.unit_name

(* The key of a qubit of a fixed factor, as the simulator names it *)
let key n scope q = raw_key [] (close_qubit n scope q)

let member_row f n scope lo m : bool * (string * Code.pauli) list =
  let member = f.fn.ffactor in
  let scope = bind f.fn.fbinder (lo + m) scope in
  let patch = literal n scope member.patch and index = literal n scope member.logical in
  let row = Expand_operands.factor_row f.member_code member.lkind index in
  let block = literal n scope f.member_base + (patch * f.member_code.n) in
  let site (q, p) = ("d:" ^ Polynomial_forms.canon_key (Lit (block + q)), p) in
  (row.negative, List.map site row.sites)

let declared f n scope (present : bool list) : (string * Code.pauli) list * int =
  let lo = Instance_names.eval n f.fn.flo in
  let fixed { factor; index; code; sites; _ } =
    let row = Expand_operands.factor_row code factor.Qec_ast.lkind index in
    (row.Code.negative, List.map (fun (q, p) -> (key n scope q, p)) sites)
  in
  let members = List.mapi (fun m is -> if is then [ member_row f n scope lo m ] else []) present in
  Pauli_products.product (List.map fixed f.fixed @ List.concat members)

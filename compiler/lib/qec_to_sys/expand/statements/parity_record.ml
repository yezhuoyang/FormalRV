(* P2 expand, `c[dst] = parity over v < n of the selected bits`: a run-time parity of records or syndromes. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_ladders

(* The bits read, trip by trip, where their number is literal: a bound over the binder can exceed the read hull,
   which the VM refuses. *)
let literal_width (v : string) (n : idx) (bands : band list) : idx option =
  match fold n with
  | Lit k when k <= 4096 ->
      let per t = List.map (fun b -> fold (subst_idx [ (v, Lit t) ] (band_len b))) bands in
      let widths = List.concat (List.init k per) in
      if List.for_all (function Lit _ -> true | _ -> false) widths then
        Some (Lit (List.fold_left (fun a x -> match x with Lit y -> a + y | _ -> a) 0 widths))
      else None
  | _ -> None

(* The trips times each band's width at its widest trip. *)
let widest (v : string) (n : idx) (bands : band list) : idx =
  let width b =
    match Gexpr.extremes ~v ~lo:(Lit 0) ~hi:n (band_len b) with Some (_, w) -> w | None -> band_len b
  in
  List.fold_left (fun a b -> fold (Add (a, Mul (n, width b)))) (Lit 0) bands

let expand (e : env) (v : string) (n : idx) (mask : idx) (sels : Qec_ast.csel list) (dst : Qec_ast.band) :
    prog =
  let fv = fresh e "rv_parity" in
  let renamed x = fold (subst_idx [ (v, Var fv) ] x) in
  let bands = List.map (map_band renamed) (sel_bands e sels) in
  let mask = renamed mask in
  let bits = match literal_width fv n bands with Some b -> b | None -> widest fv n bands in
  Op (Parity (fv, n, mask, bands, BQ (Rec, dst.Qec_ast.lo, Lit 1), bits))

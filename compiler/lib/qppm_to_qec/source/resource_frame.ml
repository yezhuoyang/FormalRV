(* Four independent coordinate spaces. Keep placement and cursor advancement in
   one pure operation so a lowering arm cannot advance only three of them. *)
open Gexpr

type t = Recursive_contract.resources

let map f (a : t) : t =
  {
    syndrome = f a.syndrome;
    physical = f a.physical;
    logical = f a.logical;
    records = f a.records;
    source = f a.source;
  }

let advance ~(start : t) (widths : t) : t =
  {
    syndrome = fold (Add (start.syndrome, widths.syndrome));
    physical = fold (Add (start.physical, widths.physical));
    logical = fold (Add (start.logical, widths.logical));
    records = fold (Add (start.records, widths.records));
    source = fold (Add (start.source, widths.source));
  }

let scale n a = map (fun width -> Mul (n, width)) a
let zero : t = { syndrome = Lit 0; physical = Lit 0; logical = Lit 0; records = Lit 0; source = Lit 0 }

type loop = { body : Qec_ast.prog; at : t; finish : t }

let loop ?(has_source = fun _ -> false) ~start ~pitch ~trip ~trips ~depth body =
  let at = advance ~start (scale trip pitch) in
  let body = Qec_shift.shift_syn at.syndrome depth body in
  let body = Qec_shift.shift_anc at.physical body in
  let body = Qec_shift.shift_lanc at.logical depth body in
  let body = Qec_shift.shift_rec at.records depth body in
  let body = if at.source = Gexpr.Lit 0 then body else Qec_shift.shift_src ~has_source at.source body in
  { body; at; finish = advance ~start (scale trips pitch) }

let call ~start ~bindings ~self_rank widths =
  let demand =
    map
      (fun width ->
        let width = fold (subst_idx bindings width) in
        match self_rank with None -> width | Some rank -> fold (Mul (of_gpred (PNonzero (Var rank)), width)))
      widths
  in
  advance ~start demand

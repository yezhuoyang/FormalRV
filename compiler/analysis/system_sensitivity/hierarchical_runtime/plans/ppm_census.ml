(* Census of an installed PPM program by an independent walk: each statement
   kind counted per trip, with undecided alternatives bounded by the larger. *)
open Formalrv_compile
open Qppm_ast

let kinds = [ "prep:T"; "prep:CCZ"; "prep:AutoCCZ"; "prep:Y"; "rot:T"; "M"; "M1" ]

let charges p : Walk_costs.charge list =
  let one tag = [ { Walk_costs.tag; count = Gexpr.Lit 1 } ] in
  match p with
  | PrepMagic (TState, _) -> one "prep:T"
  | PrepMagic (CczState, _) -> one "prep:CCZ"
  | PrepMagic (AutoCczState, _) -> one "prep:AutoCCZ"
  | PrepMagic (YPlus, _) -> one "prep:Y"
  | PpmRot r -> [ { tag = "rot:T"; count = r.pmagic } ]
  | MeasP (fs, _) -> one (if List.length fs > 1 then "M" else "M1")
  | Meas _ -> one "M1"
  | _ -> []

(* [free_table_indices] (`walk free-table-indices`): an index into an
   unavailable table keys nothing, as in the count walks of Shot_count. *)
let census ?free_table_indices ~point ~arrays ~unknown_tables file =
  let profile : Walk_costs.profile =
    {
      name = "PPM census";
      prices = List.map (fun kind -> (kind, Q.zero)) kinds;
      ppm_leaf = charges;
      qec_leaf = (fun _ _ _ -> []);
    }
  in
  (Layer_walk.run_ppm ?free_table_indices ~trip_limit:200_000_000 ~unknown_tables ~point ~arrays ~profile file)
    .totals
    .work

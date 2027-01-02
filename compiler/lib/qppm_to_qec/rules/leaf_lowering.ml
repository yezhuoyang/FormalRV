(* R1, the statements that hold no other statement: the parity of records, magic states, rotations. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports
open Operand_lowering
open Measurement_lowering

(* The parity of the records `c[e(v)]`, v in [0, count), in one fresh record.  The reader's binder is in scope,
   so the family resolves through the same loop exports as a guard's record.  A slot that does not name the
   binder is one record, read in every trip.  A family that no statement of this unit writes is read from the
   source register, one cell for each trip. *)
let record_parity (c : ctx) v count (source : csite) mask (dst : csite) : prog * Drops.t =
  let count = of_gexpr count in
  if List.exists (fun (binder, _, _) -> String.equal binder v) c.c_binders then
    refuse "record-parity binder `%s` shadows an enclosing loop binder" v;
  let selector, drops = of_csite { c with c_binders = (v, Lit 0, count) :: c.c_binders } source in
  let one_record = not (mentions v (of_gexpr source.cidx)) in
  (match selector with
  | SelBits (_, band, _) when one_record || mentions v band.lo -> ()
  | SelSrc (_, cell) when one_record || mentions v cell -> ()
  | _ ->
      refuse "record-parity family %s[%s] does not resolve to a per-trip band"
        (Qppm_ast.creg_pretty source.creg)
        (pp (fold (of_gexpr source.cidx))));
  let bits = { lo = c.c_next; hi = fold (Add (c.c_next, Lit 1)) } in
  c.c_next <- bits.hi;
  let parity = SelBits (CRec, bits, c.depth) in
  bind_slot c dst parity;
  (store_after dst parity (Stmt (ParityRec (v, count, fold (of_gpred mask), [ selector ], bits))), drops)

(* The ports are bound in the order of their preparation, so the last one is the newest binding. *)
let magic_state (c : ctx) species dst : prog =
  let plan = Local_plan.preparation ~start:(resource_cursors c) ~source:(of_gexpr dst) species in
  List.iter
    (fun (source, patch) -> c.anc_env <- PreparedPort (source, patch, c.depth) :: c.anc_env)
    (Local_plan.preparation_bindings plan);
  set_resource_cursors c (Local_plan.preparation_finish plan);
  Local_plan.preparation_body plan

(* A rotation stays one instruction: at a symbolic depth pi/2^e it has no fixed Clifford+T word, and a
   decomposition would lose the angle, the axis and the synthesis band.  This layer adds the rounds, which
   depend on the code.  The source counts its two bands from zero in each rotation; both move to the cursors. *)
let rotation (c : ctx) (r : ppm_rotation) : prog =
  let rcommuting = check_pauli_factors "rotation" r.paxis in
  let raxis = List.map (of_factor c) r.paxis in
  let ancillas = { lo = of_gexpr r.anc_lo; hi = of_gexpr r.anc_hi }
  and records = { lo = of_gexpr r.c_lo; hi = of_gexpr r.c_hi } in
  (match Qec_rotation_resources.bands ancillas records with
  | Ok () -> ()
  | Error message -> refuse "%s" message);
  let from base band = { lo = fold (Add (base, band.lo)); hi = fold (Add (base, band.hi)) } in
  let ranc = from c.anc_next ancillas and rbits = from c.c_next records in
  c.anc_next <- ranc.hi;
  c.c_next <- rbits.hi;
  Stmt
    (PpmRot
       {
         rneg = r.pneg;
         rcommuting;
         raxis;
         rexp = of_gexpr r.pexp;
         rmagic = of_gexpr r.pmagic;
         ranc;
         rbits;
         rrounds = Lit (Code.rounds c.code);
       })

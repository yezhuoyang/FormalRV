(* R1, the loops.  The body is lowered once, in a context whose cursors start at zero; that gives the bands
   that one trip takes.  The loop then moves them by `base + trip * width`, so each trip has bands of its own,
   and the caller's cursors advance by `trips * width`.  Without it every trip would write the same records.

   The width is the widest trip's: [slot_width] turns a width that names the binder into one bound that
   dominates every trip.  With the width of each trip instead, the trips of a shrinking loop would overlap,
   and the binder would escape into the caller's cursor.  A width whose direction is not known is refused. *)

open Gexpr
open Qec_ast
open Lowering_context
open Record_exports
open Operand_lowering
open Gadget_table

(* A rewrite of the `.qec` whose trips need more records than the body writes (`pipeline-carry`): the stride
   that a lowered loop needs, given the gadgets lowered so far. *)
let loop_record_need : (Qec_ast.prog -> Qec_ast.gadget list -> int option) ref = ref (fun _ _ -> None)

let qec_gadgets_so_far (c : ctx) (lg : lenv) : Qec_ast.gadget list =
  List.map
    (fun l ->
      {
        Qec_ast.gname = l.lname;
        gformals =
          Call_summary.declaration ~code:c.code.Code.name ~data_blocks:(Lit 1) ~logical_blocks:(Lit 1)
            l.lsummary;
        gbody = l.lbody;
        gtotals = { t_qubits = Lit 1; t_bits = Lit 0; t_anc = Lit 0 };
        grequires = [];
        gmagic_in = [];
      })
    lg

(* The context of one trip: cursors at zero, and the binder in scope with its range, which [idx_in_range]
   needs to show that a read lies inside the loop that wrote it. *)
let trip_context (c : ctx) (lg : lenv) v lo hi body : ctx =
  {
    (loop_entry c lg ~v lo hi body) with
    syn_next = Lit 0;
    anc_next = Lit 0;
    lanc_next = Lit 0;
    c_next = Lit 0;
    src_next = Lit 0;
    depth = c.depth + 1;
    c_binders = (v, lo, hi) :: c.c_binders;
  }

(* What a trip takes of each register *)
let trip_resources (trip : ctx) v lo hi : Recursive_contract.resources =
  let bound = slot_width ~v ~lo ~hi in
  let syndrome = bound "syndrome" trip.syn_next in
  let physical = bound "physical-ancilla" trip.anc_next in
  let logical = bound "logical-ancilla" trip.lanc_next in
  let records = bound "classical-bit" trip.c_next in
  let source = bound "source-cell" trip.src_next in
  { syndrome; physical; logical; records; source }

let lay_out (c : ctx) (lg : lenv) ~pitch ~trip ~trips body =
  Resource_frame.loop ~has_source:(has_source_in lg) ~start:(resource_cursors c) ~pitch ~trip ~trips
    ~depth:c.depth body

(* The loop, and what each trip takes, for the plan *)
type loop = (prog * Drops.t * int) * Recursive_contract.resources

(* `for lo <= v < hi`.  What the trips export moves with the bands that it names: [lift_exports] keeps the
   binder and its range beside it, so that a later reader can solve for the trip. *)
let ascending ~(lower : lower) (c : ctx) (lg : lenv) (n : int) v lo hi body : loop =
  let lo = of_gexpr lo and hi = of_gexpr hi in
  let trip = trip_context c lg v lo hi body in
  let body, drops, n = lower trip n body in
  let pitch = trip_resources trip v lo hi in
  let pitch =
    match fold pitch.records with
    | Lit width -> (
        match !loop_record_need (ForRange (v, lo, hi, body)) (qec_gadgets_so_far c lg) with
        | Some need when need > width -> { pitch with records = Lit need }
        | _ -> pitch)
    | _ -> pitch
  in
  let layout = lay_out c lg ~pitch ~trip:(Sub (Var v, lo)) ~trips:(Sub (hi, lo)) body in
  lift_exports c trip v lo hi layout.at.records;
  lift_loop_anc c trip lo hi;
  set_resource_cursors c layout.finish;
  c.blk_next <- trip.blk_next;
  ((ForRange (v, lo, hi, layout.body), drops, n), pitch)

(* `for hi > v >= 0`.  The target counts upwards only, so the loop becomes

       for #d in 0 .. hi:
         for v in (hi-1-#d) .. (hi-1-#d)+1:     -- one trip, which binds v
           body

   and `v` takes hi-1, hi-2, ..., 0, in that order.  The bands follow `#d`: with `v` the syndrome record would
   run backwards while the program runs forwards. *)
let descending ~(lower : lower) (c : ctx) (lg : lenv) (n : int) v hi body : loop =
  let lo = Lit 0 and hi = of_gexpr hi in
  let trip = trip_context c lg v lo hi body in
  let counter = Printf.sprintf "rv_d%d" n in
  let body, drops, n = lower trip (n + 1) body in
  let pitch = trip_resources trip v lo hi in
  let layout = lay_out c lg ~pitch ~trip:(Var counter) ~trips:hi body in
  (* A fixed unconditional footprint may use the last source index, zero: its record offset in the source
     binder is hi-1-v.  Other writers keep a barrier against reads after the loop. *)
  let trips_before = fold (Sub (Sub (hi, Lit 1), Var v)) in
  lift_exports ~unsupported:"descending-loop last-writer mapping" ~last_value:(Lit 0) c trip v lo hi
    (fold (Add (c.c_next, Mul (trips_before, pitch.records))));
  lift_loop_anc c trip lo hi;
  set_resource_cursors c layout.finish;
  c.blk_next <- trip.blk_next;
  let here = Sub (Sub (hi, Lit 1), Var counter) in
  ((ForRange (counter, lo, hi, ForRange (v, here, Add (here, Lit 1), layout.body)), drops, n), pitch)

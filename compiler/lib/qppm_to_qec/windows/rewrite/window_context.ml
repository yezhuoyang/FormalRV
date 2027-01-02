(* What the windows of one product group share: the unit, the loop, the product, and where outcomes go. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_shapes
open Window_plan
open Window_ports

type t = {
  env : env;
  cur : cursor;
  v : string;  (** the binder of the loop, over [lo, hi) *)
  lo : int;
  hi : int;
  pr : product;
  mv : moved;
  rounds : idx;
  nrounds : int;
  selectors : Window_selectors.t;
  runs : Window_runs.runs;
  all_outcomes : band option;
}

(* `trip-outcomes`: one band for the outcomes of all windows, trip r at bit r - lo.  Every trip is in a window,
   the outcomes of a window are its trips' alone (no completing product, no residual row), and no window is
   [joined] with one of another loop, which has a band of its own. *)
let trip_outcomes cur ~joined lo hi (pr : product) (mv : moved) (runs : Window_runs.runs) : band option =
  let trips = List.fold_left (fun sum (w : win) -> sum + w.wr2 - w.wr1 + 1) 0 mv.ws in
  let completed (w : win) = w.dummies <> [] and residual w = Hashtbl.mem shape_extras (runs.shape w).sys in
  if
    !(Optional_passes.trip_outcomes.cell)
    && !(Optional_passes.lp_windows.cell) && (not joined) && (not pr.sread)
    && trips = hi - lo
    && (not (List.exists completed mv.ws))
    && (pr.shared <> None || not (List.exists residual mv.ws))
  then Some (take cur `R (hi - lo))
  else None

let create env cur v lo hi ~joined ~moved ((pr : product), (_ : merged_blk), rounds, (mv : moved)) : t =
  let runs = Window_runs.runs_of env pr mv in
  {
    env;
    cur;
    v;
    lo;
    hi;
    pr;
    mv;
    rounds;
    nrounds = Option.get (lit rounds);
    selectors = Window_selectors.create v lo hi ~moved pr mv;
    runs;
    all_outcomes = trip_outcomes cur ~joined lo hi pr mv runs;
  }

(* The outcomes of the trips r1 .. r2, and of [extra] products beside them *)
let outcomes (c : t) ?(extra = 0) r1 r2 () : band =
  match c.all_outcomes with
  | Some all when extra = 0 ->
      let bit r = fold_ (Add (all.lo, Lit (r - c.lo))) in
      { lo = bit r1; hi = bit (r2 + 1) }
  | _ -> take c.cur `R (r2 - r1 + 1 + extra)

(* Trip r of r1 .. r2 has the bit `base + slope (r - r1)`: the readers of the loop's records look here. *)
let record_segment (c : t) ?(slope = 1) r1 r2 (base : idx) : unit =
  c.mv.segs <- (r1, r2, base, slope) :: c.mv.segs

(* A factor of the product in a window *)
let placed (f : lfactor) ?(selector : csel option) ~(patch : idx) ~(logical : idx) () : lfactor =
  { f with patch; logical; bound_depth = 0; lsel = selector }

(* The data label of trip r in block [block] *)
let data_label (c : t) ~(block : int) r : int = c.mv.b + (c.mv.a * r) - (c.env.wires * block)

let port (c : t) : lfactor =
  match c.pr.pfac with
  | Some p -> p
  | None -> failwith "surgery-windows: a window on ports of a product without one"

let write (c : t) shape name members bands : prog list =
  Window_statements.write ~rounds:c.rounds shape name members bands

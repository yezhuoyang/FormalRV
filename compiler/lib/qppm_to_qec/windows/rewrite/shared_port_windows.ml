(* `shared-ports`: the windows whose products' ports are labels of blocks that several trips share, and the
   readouts of those labels. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_shapes
open Window_plan
open Window_context

(* A window with its products listed: each has its data label, and its port's block and label.  The port blocks
   of the window are those of its trips' intervals. *)
type window = { w : win; trips : int list; intervals : int list; shape : shape }

let port_label (sh : shared) r = r - sh.cuts.(interval_of sh r)

let window (c : t) (sh : shared) (w : win) : window =
  let trips = List.init (w.wr2 - w.wr1 + 1) (fun i -> w.wr1 + i) in
  let intervals = List.sort_uniq compare (List.map (interval_of sh) trips) in
  let slot r =
    let rec at j = function
      | interval :: rest -> if interval = interval_of sh r then j else at (j + 1) rest
      | [] -> failwith "surgery-windows: an interval of no slot"
    in
    at 0 intervals
  in
  let letter = (port c).lkind in
  let product r = (c.pr.dfac.lkind, data_label c ~block:w.wblk r, (slot r, (letter, port_label sh r))) in
  let shape = ports_shape c.env (List.map product trips) in
  if Hashtbl.mem shape_extras shape.sys then
    failwith "surgery-windows: a window on shared port blocks that also measures residual rows";
  { w; trips; intervals; shape }

(* Its products and blocks, where the data block is [block] and the block of an interval is [shared] *)
let members (c : t) (sh : shared) (x : window) ~(block : idx) ~(shared : int -> idx) ~selector :
    Window_statements.members =
  let product r =
    let label = Lit (data_label c ~block:x.w.wblk r) and selector = selector r in
    [
      placed c.pr.dfac ?selector ~patch:block ~logical:label ();
      placed (port c) ?selector ~patch:(shared (interval_of sh r)) ~logical:(Lit (port_label sh r)) ();
    ]
  in
  Window_statements.listed (List.map product x.trips)
    ((c.env.data, block) :: List.map (fun interval -> ("LogicalAncilla", shared interval)) x.intervals)

let single (c : t) (sh : shared) (w : win) : prog =
  let x = window c sh w in
  let name = Window_statements.new_name c.env x.shape ~windows:1 in
  let bands =
    Window_statements.take_bands c.cur ~nrounds:c.nrounds x.shape ~outcomes:(outcomes c w.wr1 w.wr2)
  in
  record_segment c w.wr1 w.wr2 bands.sout.lo;
  let members =
    members c sh x ~block:(Lit w.wblk) ~shared:(shared_block sh) ~selector:(Window_selectors.at c.selectors)
  in
  Window_statements.log c.env
    "window %s: %d products of block %d, trips %d .. %d, their ports labels of %d shared blocks" name
    (List.length x.trips) w.wblk w.wr1 w.wr2 (List.length x.intervals);
  seq (write c x.shape name members bands)

(* ---- With `window-runs` ---- *)

(* The periods of a run of [copies] copies from window [i]: the least number of copies a period, at most 8, such
   that the cuts inside every period are at the same trips of it, and the number of periods that one form of the
   selectors covers. *)
let periods (c : t) (sh : shared) (windows : win array) i copies : (int * int) option =
  let first = windows.(i).wr1 and tper = c.runs.tper in
  let cuts_inside trips period =
    let start = first + (period * trips) in
    List.filter_map
      (fun cut -> if cut > start && cut < start + trips then Some (cut - start) else None)
      (Array.to_list sh.cuts)
  in
  let rec covered trips count =
    if count < 2 then None
    else if Window_selectors.uniform c.selectors first (first + (count * trips) - 1) then Some count
    else covered trips (count - 1)
  in
  let rec search per_period =
    let trips = per_period * tper and count = copies / per_period in
    if per_period > 8 || count < 2 then None
    else if List.for_all (fun p -> cuts_inside trips p = cuts_inside trips 0) (List.init count Fun.id) then
      Option.map (fun count -> (per_period, count)) (covered trips count)
    else search (per_period + 1)
  in
  search 1

(* The run from window [i], [m] windows a copy, in [count] periods of [per_period] copies.  Each window lists its
   products as when it is written alone; its data block and its port blocks move by one step a period.  The
   loop over the periods is written for each window of a period: the staged compiler runs the trips of a loop
   of one window together. *)
let run (c : t) (sh : shared) (windows : win array) i m ~per_period ~count : prog =
  let binder = "rv_run_" ^ c.v and first = windows.(i).wr1 in
  let trips = per_period * c.runs.tper and blocks = per_period * c.runs.q in
  let last = first + (count * trips) - 1 in
  let step = interval_of sh (first + trips) - interval_of sh first in
  let selector = Window_selectors.over c.selectors first last in
  let in_period pitch e = fold_ (Add (Mul (Lit pitch, Var binder), e)) in
  let period = List.init (m * per_period) (fun j -> window c sh windows.(i + j)) in
  let outcomes, bands =
    Window_statements.take_periodic c.cur ~nrounds:c.nrounds ~copies:count ~binder ~trips
      ~outcomes:(outcomes c first last)
      (List.map (fun x -> (x.shape, x.w.wr1 - first, List.length x.trips)) period)
  in
  let write_one x bands =
    let name = Window_statements.new_name c.env x.shape ~windows:count in
    let members =
      members c sh x ~block:(in_period blocks (Lit x.w.wblk))
        ~shared:(fun interval -> in_period step (shared_block sh interval))
        ~selector:(fun r -> Option.map (fun form -> form (in_period trips (Lit r))) selector)
    in
    Window_statements.log c.env
      "window %s: %d products of each of the blocks %d, %d, .. (%d of them), their ports labels of %d shared \
       blocks"
      name (List.length x.trips) x.w.wblk (x.w.wblk + blocks) count (List.length x.intervals);
    ForRange (binder, Lit 0, Lit count, seq (write c x.shape name members bands))
  in
  let body = List.map2 write_one period bands in
  record_segment c first last outcomes.lo;
  seq body

(* ---- The readouts ---- *)

(* The readouts of the labels of each shared block as one window on it, a family over the interval's trips.  The
   outcomes of all blocks lie side by side in trip order, so the bit of a reader is affine in its trip over the
   whole loop.  The window of each interval is written alone: the staged compiler places the statements of a
   unit as soon as their blocks are free, so the readouts of different blocks run together.  As the trips of
   loops over stretches of repeating blocks they run together too (with `parity-hulls`) in a quarter fewer
   statements, but a layer of 120 Toffolis then takes 445.8 ms instead of 435.3 ms. *)
let readouts (c : t) (sh : shared) : prog =
  let all = Window_ports.take c.cur `R (c.hi - c.lo) in
  c.mv.segs <- [ (c.lo, c.hi - 1, all.lo, 1) ];
  let binder = c.v ^ "_l" in
  let readout interval =
    let first = sh.cuts.(interval) in
    let n = sh.cuts.(interval + 1) - first and block = shared_block sh interval in
    let shape = readout_shape c.env c.pr.dfac.lkind n in
    let name = Window_statements.new_name c.env shape ~windows:1 in
    let bit r = fold_ (Add (all.lo, Lit (r - c.lo))) in
    let bands =
      Window_statements.take_bands c.cur ~nrounds:c.nrounds shape ~outcomes:(fun () ->
          { lo = bit first; hi = bit (first + n) })
    in
    Window_statements.log c.env "window %s: the readouts of %d labels of a shared block, trips %d .. %d" name
      n first
      (first + n - 1);
    let factor = placed c.pr.dfac ~patch:block ~logical:(Var binder) () in
    let members : Window_statements.members =
      {
        products = [];
        blocks = [ ("LogicalAncilla", block) ];
        fam = Some (binder, Lit 0, Lit n, [ factor ]);
        bfam = None;
      }
    in
    seq (write c shape name members bands)
  in
  seq (List.init (Array.length sh.cuts - 1) readout)

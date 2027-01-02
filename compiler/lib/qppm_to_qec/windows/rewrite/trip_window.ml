(* `masked-fixups`: a product on one data wire at every trip, a window a trip.

   It is a loop over the trips, whose statement is the window of that one product with the trip's port; its bands
   are a cell a trip and its outcome is the trip's bit.  Under selectors the loop is cut where their form
   changes. *)

open Gexpr
open Integers
open Qec_ast
open Window_affine
open Window_operands
open Window_shapes
open Window_ports
open Window_context

let write (c : t) : prog =
  let block = floor_div c.mv.b c.env.wires in
  let label = c.mv.b - (c.env.wires * block) in
  let port = port c in
  let shape = shape_of c.env c.pr.dfac.lkind [ label ] (Some (port.lkind, Option.get (lit port.logical))) in
  if Hashtbl.mem shape_extras shape.sys then
    failwith "surgery-windows: a window a trip that also measures residual rows";
  let trips = c.hi - c.lo and cell = shape.anc + shape.rows and rows = c.nrounds * shape.rows in
  let phys = take c.cur `P (trips * cell) in
  let syns = take c.cur `S (trips * rows) in
  let outs = take c.cur `R trips in
  let rds = take c.cur `R (trips * shape.anc) in
  c.mv.segs <- [ (c.lo, c.hi - 1, outs.lo, 1) ];
  (* the band of trip v, from `pitch (v - lo)` up *)
  let at (b : band) pitch offset width =
    let first = Option.get (lit b.lo) + offset - (pitch * c.lo) and trips = Mul (Lit pitch, Var c.v) in
    let lo = fold_ (if first >= 0 then Add (trips, Lit first) else Sub (trips, Lit (-first))) in
    { lo; hi = fold_ (Add (lo, Lit width)) }
  in
  let bands : Window_statements.bands =
    {
      sanc = at phys cell 0 shape.anc;
      chk = at phys cell shape.anc shape.rows;
      syn = at syns rows 0 rows;
      sout = at outs 1 0 1;
      rd = at rds shape.anc 0 shape.anc;
    }
  in
  let stretch (first, last, form) =
    let name = Window_statements.new_name c.env shape ~windows:(last - first + 1) in
    let selector = Option.map (fun form -> form (Var c.v)) form in
    let data = placed c.pr.dfac ?selector ~patch:(Lit block) ~logical:(Lit label) () in
    let product = [ data; placed port ?selector ~patch:port.patch ~logical:port.logical () ] in
    Window_statements.log c.env
      "window %s: the product of label %d of block %d with its trip's port, a window a trip, trips %d .. %d"
      name label block first last;
    let members = Window_statements.listed [ product ] [ (c.env.data, Lit block); (port.lfam, port.patch) ] in
    ForRange (c.v, Lit first, Lit (last + 1), seq (Window_context.write c shape name members bands))
  in
  seq (List.map stretch (Window_selectors.stretches c.selectors))

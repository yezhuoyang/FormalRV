(* `window-runs`: the windows of a run as one loop over its copies.

   In copy s a window holds the block B + q s.  Its family runs over v < n with the label a v + l0, the same
   literals in every copy since a T = q k, and the port of trip r1 + T s + v; its bands are pitched in s.  The
   outcomes of the run lie side by side in trip order, so the bit of a reader is affine in its trip over the
   whole run, and its loop is not cut inside it.  The copies act on different blocks, ports and bands, so the
   loop is the windows one after another. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_plan
open Window_context

(* The run from window [i], [m] windows in each of [copies] copies *)
let write (c : t) (windows : win array) i m copies : prog =
  let { Window_runs.q; tper; label0; shape; _ } = c.runs in
  let binder = "rv_run_" ^ c.v and first = windows.(i).wr1 in
  let last = first + (copies * tper) - 1 in
  let members = List.init m (fun j -> windows.(i + j)) in
  let shapes = List.map shape members in
  let sized (w : win) shape = (shape, w.wr1 - first, w.wr2 - w.wr1 + 1) in
  let outcomes, bands =
    Window_statements.take_periodic c.cur ~nrounds:c.nrounds ~copies ~binder ~trips:tper
      ~outcomes:(outcomes c first last) (List.map2 sized members shapes)
  in
  (* the trip w.wr1 + tper s + v of copy s *)
  let trip (w : win) = folded (Add (Add (Var c.v, Mul (Lit tper, Var binder)), Lit w.wr1)) in
  let port (w : win) ?selector (p : lfactor) =
    match affine ~range:(c.lo, c.hi) c.v p.patch with
    | None -> failwith "surgery-windows: a port block is not affine in its trip"
    | Some (a, b) ->
        let in_copy = Add (Mul (Lit a, Var c.v), Mul (Lit (a * tper), Var binder)) in
        placed p ?selector ~patch:(folded (Add (in_copy, Lit ((a * w.wr1) + b)))) ~logical:p.logical ()
  in
  let window ((w : win), shape) bands =
    let n = w.wr2 - w.wr1 + 1 and name = Window_statements.new_name c.env shape ~windows:copies in
    let block = folded (Add (Mul (Lit q, Var binder), Lit w.wblk)) in
    let selector = Option.map (fun form -> form (trip w)) (Window_selectors.over c.selectors first last) in
    let logical = folded (Add (Mul (Lit c.mv.a, Var c.v), Lit (label0 w))) in
    let data = placed c.pr.dfac ?selector ~patch:block ~logical () in
    let port = Option.map (port w ?selector) c.pr.pfac in
    Window_statements.log c.env
      "window %s: %d products of each of the blocks %d, %d, .. (%d of them), trips %d + %d j .. %d + %d j%s"
      name n w.wblk (w.wblk + q) copies w.wr1 tper w.wr2 tper
      (if c.pr.pfac = None then "" else ", each with its port");
    Window_context.write c shape name
      {
        products = [];
        blocks = [ (c.env.data, block) ];
        fam = Some (c.v, Lit 0, Lit n, data :: Option.to_list port);
        bfam = Option.map (fun (p : lfactor) -> (c.v, Lit 0, Lit n, p.lfam, p.patch)) port;
      }
      bands
  in
  let body = List.concat (List.map2 window (List.combine members shapes) bands) in
  record_segment c first last outcomes.lo;
  ForRange (binder, Lit 0, Lit copies, seq body)

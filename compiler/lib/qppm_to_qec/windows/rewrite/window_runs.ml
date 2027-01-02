(* `window-runs` (with `lp-windows`): which windows of a merge repeat.

   Trip r is on wire b + a r, so with g = gcd (a, k) the labels come back every T = k/g trips, q = a/g blocks
   further on.  The windows of q consecutive blocks that hold T trips, followed by shifted copies of themselves,
   are one loop over the copies. *)

open Integers
open Window_affine
open Window_shapes
open Window_plan
open Qec_ast

type runs = {
  q : int;  (** the blocks of a period *)
  tper : int;  (** its trips *)
  label0 : win -> int;  (** a window's first label *)
  shape : win -> shape;
  run_at : int -> int * int;
      (** for the window that starts a run: the windows of one copy, and the copies; (1, 1) for a window alone
      *)
}

let runs_of env (pr : product) (mv : moved) : runs =
  let k = env.wires and windows = Array.of_list mv.ws in
  let count = Array.length windows in
  let q = mv.a / gcd mv.a k and tper = k / gcd mv.a k in
  let port = Option.map (fun (p : lfactor) -> (p.lkind, Option.get (lit p.logical))) pr.pfac in
  let label0 (w : win) = mv.b + (mv.a * w.wr1) - (k * w.wblk) in
  let shape (w : win) =
    shape_of env pr.dfac.lkind (List.init (w.wr2 - w.wr1 + 1) (fun t -> label0 w + (mv.a * t))) port
  in
  let all n holds = List.for_all holds (List.init n Fun.id) in
  let run_at i =
    let rec span m =
      if i + m < count && windows.(i + m).wblk < windows.(i).wblk + q then span (m + 1) else m
    in
    let m = span 1 in
    let whole () =
      windows.(i + m - 1).wr2 - windows.(i).wr1 + 1 = tper
      && all (m - 1) (fun j -> windows.(i + j).wr2 + 1 = windows.(i + j + 1).wr1)
    in
    let plain j =
      let w = windows.(i + j) in
      w.dummies = [] && label0 w >= 0 && not (Hashtbl.mem shape_extras (shape w).sys)
    in
    let copy c j =
      let w = windows.(i + j) and later = windows.(i + (c * m) + j) in
      later.wblk = w.wblk + (c * q) && later.wr1 = w.wr1 + (c * tper) && later.wr2 = w.wr2 + (c * tper)
    in
    let rec copies c = if i + ((c + 1) * m) <= count && all m (copy c) then copies (c + 1) else c in
    if !(Optional_passes.lp_windows.cell) && !(Optional_passes.window_runs.cell) && whole () && all m plain
    then (m, copies 1)
    else (1, 1)
  in
  { q; tper; label0; shape; run_at }

(* The windows that are written alone, in trip order *)
let singles_of env (pr : product) (mv : moved) : win list =
  let windows = Array.of_list mv.ws and runs = runs_of env pr mv in
  let rec go i =
    if i >= Array.length windows then []
    else
      let m, copies = runs.run_at i in
      if copies >= 2 then go (i + (m * copies)) else windows.(i) :: go (i + 1)
  in
  go 0

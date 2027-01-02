(* `frame-families` (C-frame): a loop whose trips leave commuting Cliffords carries them as one family, and a join
   whose arms leave different frames carries them as a selection. *)

open Gexpr
open Qppm_ast
open Frame_quarters
open Frame_choices
open Frame_scope

exception Kept of string

let keep why = raise (Kept why)

(* The factor's wire is b + v on the data register, v with coefficient one. *)
let is_affine v (f : pfactor) =
  let key e = try Some (Gexpr.norm (Gexpr.fold (Gexpr.of_gexpr e))) with Gexpr.Refused _ -> None in
  f.reg = Q && f.sel = None && Prog.mentions_e v f.qubit
  &&
  let base = canonical (Grid_layers.subst v (Lit 0) f.qubit) in
  match (key (Add (base, Var v)), key f.qubit) with Some x, Some y -> x = y | _ -> false

(* The Pauli factors that a trip's other operations read, each with the facts where it stands. *)
let rec factors_read v bounds = function
  | Nop | ParityC _ | PrepMagic _ -> []
  | App (a, b) -> factors_read v bounds a @ factors_read v bounds b
  | Cond (_, b) | CondNot (_, b) -> factors_read v bounds b
  | Ite (g, a, b) ->
      factors_read v (branch_bounds bounds g true) a @ factors_read v (branch_bounds bounds g false) b
  | ForRange (w, lo, hi, b) | ForRangeH (w, lo, hi, b) -> factors_in_loop v bounds w lo hi b
  | ForRangeDown (w, hi, b) -> factors_in_loop v bounds w (Lit 0) hi b
  | MeasP (fs, _) | FrameP fs | FrameC fs -> List.map (fun f -> (f, bounds)) fs
  | Meas (q, _) -> [ (Ppmc.zq q, bounds) ]
  | PpmRot r -> List.map (fun f -> (f, bounds)) r.paxis
  | Rot r -> List.map (fun f -> (f, bounds)) r.raxis
  | Call _ | Embed _ | Gate _ -> keep "a trip has an operation that the frame cannot read"

and factors_in_loop v bounds w lo hi b =
  if w = v then keep "an inner loop has the index's name" else factors_read v (loop_bounds bounds w lo hi) b

(* The trips' frames commute with each other: every axis is Z, or no wire belongs to two trips. *)
let trips_commute bounds ~diagonal ~span bases =
  let le a b = try Nat_inequality.le ~hyps:bounds ~monus:true a b with Gexpr.Refused _ -> false in
  let apart a b = a = b || le (Add (a, span)) b || le (Add (b, span)) a in
  diagonal || List.for_all (fun a -> List.for_all (apart a) bases) bases

let family (region : region) scope frame v lo hi body rebuild =
  let trip = in_trip scope v lo hi in
  let body, left = traced region trip [] body in
  if left = [] then keep "the trip leaves no frame";
  if not (List.for_all plain left) then keep "the trip leaves a family or a selection";
  let every_factor p = List.for_all (fun q -> List.for_all p q.rotation.raxis) left in
  if not (every_factor (is_affine v)) then keep "a wire is not b + v";
  let bases = family_bases v left in
  let diagonal = every_factor (fun f -> f.kind = Z) in
  if not (trips_commute trip.bounds ~diagonal ~span:(Sub (hi, lo)) bases) then
    keep "trips neither disjoint nor diagonal";
  let commutes_with_earlier ((f : pfactor), bounds) base =
    member ~bounds base lo (Var v) f.qubit = Out || (diagonal && f.kind = Z)
  in
  List.iter
    (fun (((f : pfactor), _) as read) ->
      if f.reg = Q && not (List.for_all (commutes_with_earlier read) bases) then
        keep "an operation of a trip may not commute with the trips before it")
    (factors_read v trip.bounds body);
  let fid = next_group () in
  let fv = Printf.sprintf "pbcFam%d" fid in
  let member_of_family q =
    let raxis = List.map (Grid_layers.subst_factor v (Var fv)) q.rotation.raxis in
    {
      rotation = { q.rotation with raxis };
      original = Grid_layers.subst_ast v (Var fv) q.original;
      ctx = Fam { fv; flo = lo; fhi = hi; fid };
    }
  in
  scope.pass.report <- { scope.pass.report with families = scope.pass.report.families + 1 };
  (* a loop whose every operation joined the family is gone *)
  ((if Passes.flat body = Nop then Nop else rebuild body), List.map member_of_family left @ frame)

let selection scope frame sel ~yes ~no rebuilt =
  if yes = [] && no = [] then keep "no arm leaves a frame";
  if not (List.for_all plain yes && List.for_all plain no) then keep "an arm leaves a family or a selection";
  let sid = next_group () in
  let tag arm = List.map (fun q -> { q with ctx = Sel { sel; arm; sid } }) in
  scope.pass.report <- { scope.pass.report with selections = scope.pass.report.selections + 1 };
  (rebuilt, tag true yes @ tag false no @ frame)

(** A loop or a join at [head] after [frame]: what it becomes and the frame after it. The frame is first read
    through the head. None, with the report as before, when a condition fails.

    A loop is carried when its trip leaves a Clifford C(v) on wires b + v of the data register, its trips
    commute (their wires are disjoint, or every axis is Z) and its other operations commute with the trips
    before them. A join's selector is an index predicate, or the record of a `when`. *)
let carried (region : region) scope frame head =
  let before = scope.pass.report in
  let kept why =
    note ("family: " ^ why);
    scope.pass.report <- before;
    None
  in
  let arm_of scope body = traced region { scope with in_loop = true } [] body in
  try
    match if frame = [] then head else through scope frame head with
    | ForRange (v, lo, hi, body) ->
        Some (family region scope frame v lo hi body (fun b -> ForRange (v, lo, hi, b)))
    | ForRangeDown (v, hi, body) ->
        Some (family region scope frame v (Lit 0) hi body (fun b -> ForRangeDown (v, hi, b)))
    | Ite (g, a, b) ->
        let a, yes = arm_of (in_arm scope g true) a in
        let b, no = arm_of (in_arm scope g false) b in
        Some (selection scope frame (Index g) ~yes ~no (Ite (g, a, b)))
    | Cond (c, b) ->
        let b, yes = arm_of scope b in
        Some (selection scope frame (Record c) ~yes ~no:[] (cond c b))
    | CondNot (c, b) ->
        let b, no = arm_of scope b in
        Some (selection scope frame (Record c) ~yes:[] ~no (cond_not c b))
    | _ -> None
  with
  | Kept why -> kept why
  | (Refused _ | Import_failed _ | Grid_layers.Unsupported _) as e -> kept (Printexc.to_string e)

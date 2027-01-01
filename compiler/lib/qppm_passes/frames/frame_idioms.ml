(* Clifford frames, the idioms of the source that a frame absorbs, and loops with piecewise wires. *)

open Gexpr
open Qppm_ast
open Frame_quarters
open Frame_choices

(* A corrected X read leaves its target in |+>, including with coherent
   spectators. A following CX into that target is therefore the identity.
   Preserve the read and all correction effects, and remove the generated CX
   capsules. Their literal M records must have no other observer or writer
   in this region or an enclosing continuation. Calls have fresh private M
   namespaces; unsupported local record effects conservatively keep the CX. *)
let corrected_x_cx ~distinct ~bounds ~outside p =
  let same_record a b = a.creg = b.creg && canonical a.cidx = canonical b.cidx in
  let separated bounds a b =
    a.creg <> b.creg
    || Nat_inequality.le ~hyps:bounds ~monus:true (Add (a.cidx, Lit 1)) b.cidx
    || Nat_inequality.le ~hyps:bounds ~monus:true (Add (b.cidx, Lit 1)) a.cidx
  in
  try
    match Fused_two_qubit.spine_take 2 p with
    | Some ([ (MeasP ([ target ], outcome) as measured); (Cond (guard, correction) as corrected) ], tail)
      when target.reg = Q && target.kind = X && target.sel = None && same_record outcome guard -> (
        match Fused_two_qubit.spine_take 17 tail with
        | Some (items, rest) -> (
            match Fused_two_qubit.match_fused items with
            | Some (Fused_two_qubit.FusedCX, control, cx_target)
              when site target = site cx_target && site target <> site control -> (
                let records = List.filter_map (function MeasP (_, dst) -> Some dst | _ -> None) items in
                if
                  List.length records <> 6
                  || not
                       (List.for_all
                          (fun r -> r.creg = M && match canonical r.cidx with Lit n -> n >= 0 | _ -> false)
                          records)
                then None
                else
                  let plain =
                    List.for_all
                      (function
                        | MeasP (fs, _) | FrameP fs -> unselected fs
                        | Cond (_, FrameP fs) -> unselected fs
                        | PrepMagic _ -> true
                        | _ -> false)
                      items
                  in
                  if not plain then None
                  else
                    let rec untouched bounds = function
                      | Nop | PrepMagic _ | Call _ -> true
                      | App (a, b) | Ite (_, a, b) -> untouched bounds a && untouched bounds b
                      | Cond (s, b) | CondNot (s, b) -> safe bounds s && untouched bounds b
                      | ForRange (v, l, h, b) | ForRangeH (v, l, h, b) ->
                          untouched (loop_bounds bounds v l h) b
                      | ForRangeDown (v, h, b) -> untouched (loop_bounds bounds v (Lit 0) h) b
                      | Embed (_, b) -> untouched bounds b
                      | MeasP (fs, s) -> safe bounds s && factors bounds fs
                      | Meas (_, r) -> safe bounds { creg = C; cidx = r }
                      | FrameP fs | FrameC fs -> factors bounds fs
                      | Rot r -> factors bounds r.raxis
                      | Gate _ -> true
                      | ParityC (_, _, src, _, dst) -> src.creg <> M && safe bounds dst
                      | PpmRot _ -> false
                    and safe bounds s = List.for_all (separated bounds s) records
                    and factors bounds fs =
                      List.for_all (fun f -> Option.fold ~none:true ~some:(safe bounds) f.sel) fs
                    in
                    if
                      (not (List.for_all (untouched bounds) [ measured; corrected; rest ]))
                      || not (List.for_all (untouched []) outside)
                    then None
                    else
                      match List.rev (Measurement_lowering.flatten_items correction) with
                      | FrameP fs :: prefix -> (
                          let on_target, others = List.partition (fun f -> site f = site target) fs in
                          if on_target <> [ { target with kind = Z } ] || not (unselected fs) then None
                          else
                            let other_body = seq_all (List.rev prefix @ [ FrameP others ]) in
                            match Measurement_lowering.q_keys other_body with
                            | Some keys
                              when not (List.exists (fun q -> canonical q = canonical target.qubit) keys) ->
                                ignore
                                  (sites ~distinct ~bounds
                                     [
                                       [ target; control ]; List.map (fun qubit -> { target with qubit }) keys;
                                     ]);
                                Some (seq_all [ measured; corrected ], rest)
                            | _ -> None)
                      | _ -> None)
            | _ -> None)
        | _ -> None)
    | _ -> None
  with Refused _ | Gexpr.Refused _ -> None

(* A body that holds a quarter gadget, the shape [take_quarter] reads. *)
let rec holds_quarter = function
  | PrepMagic (YPlus, _) -> true
  | App (a, b) -> holds_quarter a || holds_quarter b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      holds_quarter b
  | Ite (_, a, b) -> holds_quarter a || holds_quarter b
  | _ -> false

(* [unroll] > 0 (frame-unroll, C-frame of the feature closure): a loop of literal bounds
   whose trip count is at most [unroll] and whose body holds a quarter is written out trip by trip, each
   trip its body with the index a number (Grid_layers.subst_ast), so the frame crosses the trips: each
   trip's quarters join the frame, and every later trip's measurements are read through the quarters
   of the trips before it. Writing a loop out is exact; the transport is the one below. A body that
   substitution cannot write out (a circuit leaf) keeps the loop. *)
let unroll_loop unroll p =
  if unroll <= 0 then None
  else
    let trips v lo hi b =
      match (canonical lo, canonical hi) with
      | Lit a, Lit z when z - a > 0 && z - a <= unroll && holds_quarter b -> (
          try Some (List.init (z - a) (fun k -> Grid_layers.subst_ast v (Lit (a + k)) b))
          with Grid_layers.Unsupported _ -> None)
      | _ -> None
    in
    match p with
    | ForRange (v, lo, hi, b) -> trips v lo hi b
    | ForRangeDown (v, hi, b) -> Option.map List.rev (trips v (Lit 0) hi b)
    | _ -> None

(* `frame-families`, piecewise wires: a loop over a literal range whose data wires are not b + v as written but take,
   trip by trip, values that are affine in v on consecutive pieces (an inlined `mapLocal` index built from divisions)
   is written as one loop per piece, each wire there as its affine form w(lo) + c (v - lo) (or minus), checked equal to
   the wire at every trip of the piece; at most [piece_cap] pieces.  The pieces can then form families. *)
let piece_cap = 16

let piecewise head =
  match head with
  | ForRange (v, lo, hi, body) -> (
      match (canonical lo, canonical hi) with
      | Lit a, Lit z when z - a > 1 && z - a <= 4096 -> (
          let key e = try Some (Gexpr.norm (Gexpr.fold (Gexpr.of_gexpr e))) with Gexpr.Refused _ -> None in
          let affine w =
            let base = canonical (Grid_layers.subst v (Lit 0) w) in
            match (key (Add (base, Var v)), key w) with Some x, Some y -> x = y | _ -> false
          in
          let rec wires = function
            | App (x, y) | Ite (_, x, y) -> wires x @ wires y
            | Cond (_, x) | CondNot (_, x) | Embed (_, x) -> wires x
            | ForRange (w, _, _, x) | ForRangeH (w, _, _, x) | ForRangeDown (w, _, x) ->
                if w = v then [] else wires x
            | MeasP (fs, _) | FrameP fs | FrameC fs -> List.map (fun (f : pfactor) -> f) fs
            | PpmRot r -> r.paxis
            | Rot r -> r.raxis
            | _ -> []
          in
          let odd =
            List.sort_uniq compare
              (List.filter_map
                 (fun (f : pfactor) ->
                   if f.reg = Q && Prog.mentions_e v f.qubit && not (affine f.qubit) then Some f.qubit
                   else None)
                 (wires body))
          in
          if odd = [] then None
          else
            match
              List.map
                (fun w ->
                  Array.init (z - a) (fun k ->
                      let e = Grid_layers.subst v (Lit (a + k)) w in
                      if Prog.closed_e e then Prog.eval0 e else raise Exit))
                odd
            with
            | exception (Exit | Failure _ | Division_by_zero | Gexpr.Refused _) -> None
            | values -> (
                (* a piece ends where some wire's step changes *)
                let breaks =
                  List.sort_uniq compare
                    (a :: z
                    :: List.concat_map
                         (fun vals ->
                           List.filter_map
                             (fun k ->
                               if k >= 2 && vals.(k) - vals.(k - 1) <> vals.(k - 1) - vals.(k - 2) then
                                 Some (a + k - 1)
                               else None)
                             (List.init (z - a) Fun.id))
                         values)
                in
                let pieces =
                  List.filter
                    (fun (l, h) -> l < h)
                    (List.map2
                       (fun l h -> (l, h))
                       (List.filteri (fun i _ -> i < List.length breaks - 1) breaks)
                       (List.tl breaks))
                in
                (* one piece over the whole range is no split *)
                if List.length pieces > piece_cap || pieces = [ (a, z) ] then None
                else
                  let piece (l, h) =
                    let form w vals =
                      let w0 = vals.(l - a) in
                      let c = if h - l > 1 then vals.(l - a + 1) - w0 else 0 in
                      (* (w0 - c l) + c v where that is a natural number, so a slope-one piece reads as b + v *)
                      let e =
                        if c >= 0 && w0 >= c * l then
                          if c = 1 then Add (Lit (w0 - l), Var v)
                          else Add (Lit (w0 - (c * l)), Mul (Lit c, Var v))
                        else if c >= 0 then Add (Lit w0, Mul (Lit c, Sub (Var v, Lit l)))
                        else Sub (Lit w0, Mul (Lit (-c), Sub (Var v, Lit l)))
                      in
                      for k = l to h - 1 do
                        if Prog.eval0 (Grid_layers.subst v (Lit k) e) <> vals.(k - a) then raise Exit
                      done;
                      (w, canonical e)
                    in
                    let table = List.map2 form odd values in
                    let fix (f : pfactor) =
                      if f.reg = Q then
                        match List.assoc_opt f.qubit table with Some e -> { f with qubit = e } | None -> f
                      else f
                    in
                    let rec go = function
                      | App (x, y) -> App (go x, go y)
                      | Ite (g, x, y) -> Ite (g, go x, go y)
                      | Cond (c, x) -> Cond (c, go x)
                      | CondNot (c, x) -> CondNot (c, go x)
                      | Embed (e, x) -> Embed (e, go x)
                      | ForRange (w, l', h', x) when w <> v -> ForRange (w, l', h', go x)
                      | ForRangeH (w, l', h', x) when w <> v -> ForRangeH (w, l', h', go x)
                      | ForRangeDown (w, h', x) when w <> v -> ForRangeDown (w, h', go x)
                      | MeasP (fs, d) -> MeasP (List.map fix fs, d)
                      | FrameP fs -> FrameP (List.map fix fs)
                      | FrameC fs -> FrameC (List.map fix fs)
                      | PpmRot r -> PpmRot { r with paxis = List.map fix r.paxis }
                      | Rot r -> Rot { r with raxis = List.map fix r.raxis }
                      | p -> p
                    in
                    ForRange (v, Lit l, Lit h, go body)
                  in
                  try Some (List.map piece pieces) with Exit | Failure _ | Division_by_zero -> None))
      | _ -> None)
  | _ -> None

(* [q] with its wires read through [wire] (data) and [index] (ancilla, record, family range, selector), as a
   caller reads a callee's exported frame. *)
let map_quarter ~wire ~index q =
  let factor (f : pfactor) =
    {
      f with
      qubit = (if f.reg = Q then wire f.qubit else index f.qubit);
      sel = Option.map (fun (c : csite) -> { c with cidx = index c.cidx }) f.sel;
    }
  in
  let pred = function
    | PIsZero e -> PIsZero (index e)
    | PNonzero e -> PNonzero (index e)
    | PTestBit (a, b) -> PTestBit (index a, index b)
  in
  {
    q with
    rotation = { q.rotation with raxis = List.map factor q.rotation.raxis };
    ctx =
      (match q.ctx with
      | Plain -> Plain
      | Fam f -> Fam { f with flo = index f.flo; fhi = index f.fhi }
      | Sel ({ sel = Index g; _ } as x) -> Sel { x with sel = Index (pred g) }
      | Sel ({ sel = Record c; _ } as x) -> Sel { x with sel = Record { c with cidx = index c.cidx } });
  }

(* A call's records are private to it, so a frame selected on a record does not leave the body. *)
let record_selected frame =
  List.exists (fun q -> match q.ctx with Sel { sel = Record _; _ } -> true | _ -> false) frame

(* Whether [p] may write a record that a selected frame in [frame] reads as its selector. *)
let rewrites_selector bounds frame p =
  let selectors =
    List.filter_map (fun q -> match q.ctx with Sel { sel = Record c; _ } -> Some c | _ -> None) frame
  in
  if selectors = [] then false
  else
    let apart (a : csite) (b : csite) =
      a.creg <> b.creg
      ||
      try
        Nat_inequality.le ~hyps:bounds ~monus:true (Add (a.cidx, Lit 1)) b.cidx
        || Nat_inequality.le ~hyps:bounds ~monus:true (Add (b.cidx, Lit 1)) a.cidx
      with Gexpr.Refused _ -> false
    in
    let rec writes = function
      | Nop | PrepMagic _ | FrameP _ | FrameC _ | Rot _ | Gate _ -> []
      | App (a, b) | Ite (_, a, b) -> writes a @ writes b
      | Cond (_, a)
      | CondNot (_, a)
      | ForRange (_, _, _, a)
      | ForRangeH (_, _, _, a)
      | ForRangeDown (_, _, a)
      | Embed (_, a) ->
          writes a
      | MeasP (_, d) | ParityC (_, _, _, _, d) -> [ Some d ]
      | Meas (_, c) -> [ Some { creg = C; cidx = c } ]
      | PpmRot _ | Call _ -> [ None ]
    in
    List.exists
      (function None -> true | Some d -> List.exists (fun c -> not (apart c d)) selectors)
      (writes p)

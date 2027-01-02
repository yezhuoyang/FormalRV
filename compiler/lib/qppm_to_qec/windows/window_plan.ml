(* Surgery windows, the plan of a loop: the trips that each window measures. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_groups
open Window_shapes

(* Phase 1: the plan of a loop *)

(* A windowed merge's records move: its outcome band `P v + [out, out + 2)` over the trips of window w becomes the
   window's bit `c[c0 + v - r1]`. A read anywhere in the unit must be that outcome band in a loop over the same
   trips [lo, hi), or lie outside the merge's record space; otherwise the merge stays serial. *)
(* a window of a moved merge: its block, its trips [wr1, wr2] in trip order, and the labels that complete its orbits
   (`window-completion`; none for a whole-orbit window) *)
type win = { wblk : int; wr1 : int; wr2 : int; dummies : int list; pos0 : int; slope : int }

type moved = {
  pitch : int;
  ml : int;
  mh : int;
  out : int;
  lo : int;
  hi : int;
  a : int;
  b : int;
  ws : win list;
  depth : int;
  mutable segs : (int * int * idx * int) list;
      (* segs: the trips [r1, r2] of one window, or of a run of windows written as one loop, with the record bit of
     trip r: base + slope (r - r1) *)
}

(* a whole-orbit window as a [win]: labels l0, l0 + a, .. of block B are the wires k B + l *)
let win_of env ~a ~b (w : Surgery_windows.window) =
  let r1 = ((env.code.k * w.block) + w.first_orbit - b) / a in
  {
    wblk = w.block;
    wr1 = r1;
    wr2 = r1 + Surgery_windows.products env.orbits w - 1;
    dummies = [];
    pos0 = 0;
    slope = 1;
  }

(* what a windowed group measures: the data factor, the port factor (two-body) *)
(* `shared-ports`: the fresh block of a trip as a label of a block that the trips of an interval share: interval
   i is the trips [cuts.(i), cuts.(i + 1)), its block the i-th of [sblocks], and a trip's label its place in its
   interval *)
type shared = { cuts : int array; sblocks : band }

let interval_of (sh : shared) (r : int) : int =
  let rec go i = if i + 1 >= Array.length sh.cuts - 1 || r < sh.cuts.(i + 1) then i else go (i + 1) in
  go 0

let shared_block (sh : shared) (i : int) : idx = folded (Add (sh.sblocks.lo, Lit i))

type product = {
  dfac : lfactor;
  pfac : lfactor option;
  mask : csel option (* `masked-fixups`: the selector both factors are under *);
  shared :
    shared option (* `shared-ports`: its port, or (a readout) its one factor, is a label of a shared block *);
  sread : bool; (* a product of one factor on a fresh block: its readout *)
  serial : bool; (* `masked-fixups`: its data wire is the same at every trip: a window a trip *)
}

(* gs0: the groups as planned, before their port blocks are renamed (the renaming keeps the trips independent, and
   [independence] reads a trip's blocks side by side) *)
type plan = {
  mutable gs : group array;
  per : (product * merged_blk * idx * moved) option array;
  mutable pre : prog list;
  gs0 : group array;
  indep : bool; (* every trip independent of every other, not cut by `commuting-groups` *)
}

let plan_loop env depth v lo hi (body : prog) : plan option =
  let items = flatten body in
  let note m =
    if diag then
      env.log <- Printf.sprintf "no window: %s: loop %s in [%d,%d): %s" env.unit_name v lo hi m :: env.log
  in
  let z_product =
    List.exists
      (fun (g : group) ->
        match g.merge with
        | Some (t, _, _) ->
            List.exists
              (fun (f : lfactor) -> f.lfam = env.data && List.mem f.lkind Surgery_windows.window_letters)
              t
        | None -> false)
      (groups items)
  in
  (* the groups of the loops the body becomes, and whether a group's trips may be measured at once: every group of
     independent trips; with `commuting-groups`, the segments of a loop whose trips share an operand, and of those
     the ones whose own trips are independent *)
  let wire = wire_of env in
  let gs = groups items in
  let gs =
    if not !(Optional_passes.data_first.cell) then gs
    else begin
      let gs' = data_first ~wire v lo hi gs in
      let moved = List.length (List.filter (fun (x, y) -> x != y) (List.combine gs gs')) in
      if diag && moved > 0 then
        env.log <-
          Printf.sprintf "data-first: %s: loop %s in [%d,%d): %d of %d groups at another place" env.unit_name
            v lo hi moved (List.length gs)
          :: env.log;
      gs'
    end
  in
  let cut =
    match independence ~wire v lo hi items with
    | None -> Some (gs, (fun (_ : group) -> true), true)
    | Some why when !(Optional_passes.commuting_groups.cell) -> (
        match commuting_segments ~wire v lo hi gs with
        | Ok segs ->
            if diag then
              env.log <-
                Printf.sprintf "commuting-groups: %s: loop %s in [%d,%d) cut into %d loops (%s)" env.unit_name
                  v lo hi (List.length segs) why
                :: env.log;
            Some (segs, (fun (g : group) -> independent ~wire v lo hi g.items), false)
        | Error m ->
            if z_product then note (why ^ "; not cut: " ^ m);
            None)
    | Some why ->
        if z_product then note why;
        None
  in
  match cut with
  | None -> None
  | Some (gs, at_once, indep) ->
      let gs = Array.of_list gs and o = env.orbits in
      (* `masked-fixups`: a product of a data wire that is the same at every trip (an address bit a level shares)
       with a port block of its trip: its trips follow one another on that wire, each a window of one product.
       Everything else of the group is its trip's own: the trips are independent once that wire is taken as a
       wire a trip. *)
      let one_wire (g : group) =
        match g.merge with
        | Some (t, m, rounds)
          when m.mfan = None
               && number rounds <> None
               && !(Optional_passes.masked_fixups.cell)
               && !(Optional_passes.lp_windows.cell) -> (
            match List.partition (fun (f : lfactor) -> f.lfam = env.data) t with
            | [ d ], [ p ]
              when List.mem d.lkind Surgery_windows.window_letters
                   && p.lfam = "LogicalAncilla" && env.port_code <> None
                   && number p.logical <> None
                   && d.lsel = p.lsel
                   && (match d.lsel with
                      | None | Some (SelBits (CRec, _, _) | SelSrc _) -> true
                      | Some _ -> false)
                   && match affine ~range:(lo, hi) v p.patch with Some (pa, _) -> pa > 0 | None -> false -> (
                match
                  ( Option.bind (wire_of env d) (affine ~range:(lo, hi) v),
                    affine ~range:(lo, hi) v m.mout.lo,
                    affine ~range:(lo, hi) v m.mout.hi )
                with
                | Some (0, b), Some (pt, ml), Some (pt', mh) when pt = pt' ->
                    let apart (f : lfactor) =
                      match wire f with
                      | Some w when affine ~range:(lo, hi) v w = Some (0, b) ->
                          Some (folded (Add (Mul (Lit (hi + 1), Var v), Lit b)))
                      | w -> w
                    in
                    if independent ~wire:apart v lo hi g.items then
                      Some
                        ( {
                            dfac = d;
                            pfac = Some p;
                            mask = d.lsel;
                            shared = None;
                            sread = false;
                            serial = true;
                          },
                          m,
                          rounds,
                          { pitch = pt; ml; mh; out = mh - 2; lo; hi; a = 0; b; ws = []; depth; segs = [] } )
                    else None
                | _ -> None)
            | _ -> None)
        | _ -> None
      in
      let per =
        Array.map
          (fun g ->
            match g.merge with
            | Some _ when one_wire g <> None -> one_wire g
            | Some (t, m, rounds) when m.mfan = None && number rounds <> None && at_once g -> (
                let datas, others = List.partition (fun (f : lfactor) -> f.lfam = env.data) t in
                let prod =
                  match (datas, others) with
                  | [ d ], [] when List.mem d.lkind Surgery_windows.window_letters && d.lsel = None ->
                      Some
                        { dfac = d; pfac = None; mask = None; shared = None; sread = false; serial = false }
                  (* `shared-ports`: the readout of a fresh block (kept only if the block becomes a label of a shared
                 one, [hoist_ports]) *)
                  | [], [ p ]
                    when !(Optional_passes.shared_ports.cell) && !(Optional_passes.lp_windows.cell)
                         && p.lfam = "LogicalAncilla" && env.port_code <> None && p.lsel = None
                         && List.mem p.lkind Surgery_windows.window_letters
                         && number p.logical = Some 0 ->
                      Some { dfac = p; pfac = None; mask = None; shared = None; sread = true; serial = false }
                  | [ d ], [ p ]
                    when List.mem d.lkind Surgery_windows.window_letters
                         && p.lfam = "LogicalAncilla" && env.port_code <> None
                         && number p.logical <> None
                         && (match affine ~range:(lo, hi) v p.patch with
                            | Some (pa, _) -> pa > 0
                            | None -> false)
                         && d.lsel = p.lsel
                         &&
                         match d.lsel with
                         | None -> true
                         | Some (SelBits (CRec, _, _) | SelSrc _) ->
                             !(Optional_passes.masked_fixups.cell) && !(Optional_passes.lp_windows.cell)
                         | Some _ -> false ->
                      Some
                        {
                          dfac = d;
                          pfac = Some p;
                          mask = d.lsel;
                          shared = None;
                          sread = false;
                          serial = false;
                        }
                  | _ -> None
                in
                match prod with
                | None -> None
                | Some pr -> (
                    match
                      ( (if pr.sread then affine ~range:(lo, hi) v pr.dfac.patch
                         else Option.bind (wire_of env pr.dfac) (affine ~range:(lo, hi) v)),
                        affine ~range:(lo, hi) v m.mout.lo,
                        affine ~range:(lo, hi) v m.mout.hi )
                    with
                    | Some (a, b), Some (p, ml), Some (p', mh) when a > 0 && p = p' && pr.sread ->
                        Some
                          ( pr,
                            m,
                            rounds,
                            { pitch = p; ml; mh; out = mh - 2; lo; hi; a; b; ws = []; depth; segs = [] } )
                    | Some (a, b), Some (p, ml), Some (p', mh) when a > 0 && p = p' ->
                        let ws =
                          if !(Optional_passes.lp_windows.cell) then
                            (* one window per block for the trips that fall in it, no completion *)
                            List.filter_map
                              (fun (blk, r1, r2) ->
                                if r2 - r1 + 1 <= env.cap then
                                  Some { wblk = blk; wr1 = r1; wr2 = r2; dummies = []; pos0 = 0; slope = 1 }
                                else None)
                              (Surgery_windows.block_runs o ~c:b ~a ~lo ~hi)
                          else if !(Optional_passes.window_completion.cell) then
                            List.filter_map
                              (fun (cw : Surgery_windows.completion) ->
                                let w =
                                  {
                                    wblk = cw.cblock;
                                    wr1 = cw.r1;
                                    wr2 = cw.r2;
                                    dummies = cw.dummies;
                                    pos0 = cw.pos0;
                                    slope = cw.slope;
                                  }
                                in
                                (* a completed window with fewer real products than the minimum is slower than the
                                 serial merges (its dummy readouts and its hub cost one window each) *)
                                let real = w.wr2 - w.wr1 + 1 in
                                if
                                  real + List.length w.dummies <= env.cap
                                  && (w.dummies = [] || real >= completion_min)
                                then Some w
                                else None)
                              (Surgery_windows.completions o ~c:b ~a ~lo ~hi)
                          else
                            List.filter_map
                              (fun w ->
                                if Surgery_windows.products o w <= env.cap then Some (win_of env ~a ~b w)
                                else None)
                              (Surgery_windows.windows ~complete:true o ~c:b ~a ~lo ~hi)
                        in
                        if ws = [] then (
                          note (Printf.sprintf "wire %d + %d %s: no complete orbit set" b a v);
                          None)
                        else if
                          pr.mask <> None
                          && List.fold_left (fun acc (w : win) -> acc + w.wr2 - w.wr1 + 1) 0 ws <> hi - lo
                        then (
                          note "a product under a selector with a trip outside its windows";
                          None)
                        else
                          Some
                            ( pr,
                              m,
                              rounds,
                              { pitch = p; ml; mh; out = mh - 2; lo; hi; a; b; ws; depth; segs = [] } )
                    | _ -> None))
            | _ -> None)
          gs
      in
      if Array.for_all Option.is_none per then None else Some { gs; per; pre = []; gs0 = gs; indep }

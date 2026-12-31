(* P2 expand, merges measured by lattice surgery. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_rotations
open Window_parities
open Lattice_templates

let expand_lattice_split (e : env) (l : lattice) (site : Qec_ast.split_site option) : prog =
  let s = match e.seam with Some s -> s | None -> refuse "a lattice split with no open merge" in
  (match Qec_split_binding.validate ~last_name:s.mname ~last_parents:(Some s.target) site with
  | Ok () -> ()
  | Error m -> refuse "%s" m);
  e.seam <- None;
  let t = l.lt in
  let nfix = Array.length l.lfixed in
  let rd = fresh e "seamrd" and v = fresh e "rv_read" in
  (* a strip's readout written out (a loop is a barrier of P6: it would wait for the classical work before it,
     a decoder latency) *)
  let measure_at i = Op (Meas (Sys_ast.BZ, QG (l.lgroup, i), BI (rd, i, Lit 1))) in
  let read =
    [
      IDef (rd, l.lsize, Rec);
      (match fold l.lsize with
      | Lit k when k <= 64 -> seq_all (List.init k (fun i -> measure_at (Lit i)))
      | _ -> For (v, Lit 0, l.lsize, measure_at (Var v)));
      Op (Decode (Lit 1, [ BI (rd, Lit 0, l.lsize) ], None));
    ]
  in
  let r = fresh e "o" in
  let helper = [ IDef (r, Lit 1, Rec); Op (Meas (Sys_ast.BZ, s.helper, BI (r, Lit 0, Lit 1))) ] in
  let factor (f : Qec_ast.lfactor) = { f with Qec_ast.logical = Lit 0 } in
  (* the fixed blocks' byproducts: the parity of each line, then (once turned back) the frame *)
  let fixed_by = List.filter (fun (bk, line) -> bk < nfix && line <> []) t.Seam_surgery.byproduct in
  let by = fresh e "sby" in
  let fixed_par, fixed_frames =
    if fixed_by = [] then ([], [])
    else
      ( IDef (by, Lit (List.length fixed_by), Rec)
        :: List.mapi
             (fun j (_, line) ->
               parity_of_bits e ~at:(fun k len -> BI (rd, k, len)) line (BI (by, Lit j, Lit 1)))
             fixed_by,
        List.mapi
          (fun j (bk, _) ->
            let cond = BI (by, Lit j, Lit 1) and tgt = [ factor l.lfixed.(bk) ] in
            if !defer_frames then (
              e.held <- e.held @ [ { hcond = cond; htgt = tgt; hemit = window_frame_calls e cond } ];
              Skip)
            else window_frame_calls e cond tgt)
          fixed_by )
  in
  (* a member's: the first block's riser, the run along row [run_row] of the segments before its own (a
     prefix of segment parities), its riser *)
  let member_par, member_frames =
    match (l.lfan, t.Seam_surgery.bus) with
    | Some fn, Some bus ->
        let depth = bus.Seam_surgery.depth and segw = bus.Seam_surgery.gap + t.Seam_surgery.w in
        let members = fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) in
        let nseg = fold (Add (Lit nfix, members)) in
        (* a record parity's bands are ANDed, so each sum below reads one band: [pr] holds, a segment j at
           2j, the prefix (the first block's riser and the run up to j) and at 2j + 1 segment j's run;
           [mr], a member at 2i, the prefix at its segment and at 2i + 1 its riser *)
        let pr = fresh e "sbpre" and mr = fresh e "sbris" and mb = fresh e "sbm" in
        let j = fresh e "rv_seg" and x = fresh e "rv_parity" and vv = fresh e "rv_fan" in
        let idx = fold (Sub (Var vv, fn.Qec_ast.flo)) in
        let seg = fold (Add (Lit nfix, idx)) in
        let riser0 = bus.Seam_surgery.riser.(0) and riser = bus.Seam_surgery.riser.(nfix) in
        (* a riser is never empty: a block's logical of the other letter ends on a face of its interface *)
        if riser0 = [] || riser = [] then refuse "%s: a lattice riser is empty" e.unit_name;
        let one band dst = Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], dst, Lit 1)) in
        ( [
            IDef (pr, fold (Mul (nseg, Lit 2)), Rec);
            IDef (mr, fold (Mul (members, Lit 2)), Rec);
            IDef (mb, members, Rec);
            parity_of_bits e ~at:(fun k len -> BI (rd, k, len)) riser0 (BI (pr, Lit 0, Lit 1));
            For
              ( j,
                Lit 0,
                fold (Sub (nseg, Lit 1)),
                seq_all
                  [
                    Op
                      (Parity
                         ( x,
                           Lit segw,
                           Lit 1,
                           [
                             BI
                               ( rd,
                                 fold
                                   (Add
                                      ( Mul (Add (Mul (Var j, Lit segw), Var x), Lit depth),
                                        Lit bus.Seam_surgery.run_row )),
                                 Lit 1 );
                           ],
                           BI (pr, fold (Add (Mul (Var j, Lit 2), Lit 1)), Lit 1),
                           Lit segw ));
                    Op
                      (Parity
                         ( fresh e "rv_parity",
                           Lit 1,
                           Lit 1,
                           [ BI (pr, fold (Mul (Var j, Lit 2)), Lit 2) ],
                           BI (pr, fold (Mul (Add (Var j, Lit 1), Lit 2)), Lit 1),
                           Lit 2 ));
                  ] );
            For
              ( vv,
                fn.Qec_ast.flo,
                fn.Qec_ast.fhi,
                member_present e fn (Var vv)
                  (seq_all
                     [
                       one (BI (pr, fold (Mul (seg, Lit 2)), Lit 1)) (BI (mr, fold (Mul (idx, Lit 2)), Lit 1));
                       parity_of_bits e
                         ~at:(fun k len -> BI (rd, fold (Add (Mul (seg, Lit l.lsegq), k)), len))
                         riser
                         (BI (mr, fold (Add (Mul (idx, Lit 2), Lit 1)), Lit 1));
                       Op
                         (Parity
                            ( fresh e "rv_parity",
                              Lit 1,
                              Lit 1,
                              [ BI (mr, fold (Mul (idx, Lit 2)), Lit 2) ],
                              BI (mb, idx, Lit 1),
                              Lit 2 ));
                     ]) );
          ],
          let v2 = fresh e "rv_fan" in
          let f2 =
            {
              fn.Qec_ast.ffactor with
              Qec_ast.patch =
                fold (subst_idx [ (fn.Qec_ast.fbinder, Var v2) ] fn.Qec_ast.ffactor.Qec_ast.patch);
              logical = Lit 0;
            }
          in
          [
            For
              ( v2,
                fn.Qec_ast.flo,
                fn.Qec_ast.fhi,
                member_present e fn (Var v2)
                  (window_frame_calls e (BI (mb, fold (Sub (Var v2, fn.Qec_ast.flo)), Lit 1)) [ f2 ]) );
          ] )
    | _ -> ([], [])
  in
  (* the outcome of each round: its raw product and the held frames' conditions that flip it *)
  let corrections =
    match l.lraw with
    | None -> []
    | Some (g, rounds) ->
        let k = 1 + List.length l.lfold in
        let c = fresh e "seamfix" and v = fresh e "rv_fix" in
        let one band dst = Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], dst, band_len band)) in
        let bit r j = BI (c, fold (Add (Mul (r, Lit k), Lit j)), Lit 1) in
        let round r =
          seq_all
            ((one (BI (g, r, Lit 1)) (bit r 0) :: List.mapi (fun j cond -> one cond (bit r (j + 1))) l.lfold)
            @ [
                Op
                  (Parity
                     ( fresh e "rv_parity",
                       Lit 1,
                       Lit 1,
                       [ BI (c, fold (Mul (r, Lit k)), Lit k) ],
                       BQ (Rec, fold (Add (l.lout.Qec_ast.lo, Mul (r, Lit 2))), Lit 1),
                       Lit k ));
              ])
        in
        (* one loop, as the rounds write the band's other bits (L3 reads the band as tiled by the two) *)
        [ IDef (c, fold (Mul (rounds, Lit k)), Rec); For (v, Lit 0, rounds, round (Var v)) ]
  in
  seq_all
    (read @ helper @ fixed_par @ member_par @ lattice_turn e l @ fixed_frames @ member_frames @ corrections
   @ l.ldecodes)

(* P2 expand, high-rate surgery windows. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Window_slots
open Window_parities

let decode_window ?(joint_split = false) (e : env) (rounds : idx) (wname : string) (w : window) : prog =
  if w.w_graph <> None && not joint_split then
    refuse "%s: graph window `%s` requires adjacent syndrome decode, outcome decode and split" e.unit_name
      wname;
  let r, s = Option.get w.w_syn in
  if not (lit_eq r rounds) then
    refuse "%s: window `%s` is decoded over %s rounds, extracted over %s" e.unit_name wname (pp rounds) (pp r);
  if w.w_decoded then refuse "%s: window `%s` decoded twice" e.unit_name wname;
  w.w_decoded <- true;
  let last = fold (Mul (Sub (r, Lit 1), Lit w.w_rows)) in
  let slot_major = slot_major_windows (Array.length w.w_slots) r in
  let rl = match fold r with Lit n -> n | _ -> 0 in
  let slot_rows (x : window_slot) = Array.length x.ws_base + Array.length x.ws_news in
  let slot_of_block = window_slot_of_block w in
  let targets = Array.of_list w.w_targets in
  let outcome (j, l) =
    let bits =
      List.concat_map
        (fun (sl, g) ->
          if sl < 0 || sl >= Array.length w.w_slots then
            refuse "%s: window `%s`: product %d names slot %d" e.unit_name wname j sl;
          let x = w.w_slots.(sl) in
          match
            List.find_map
              (function Qec_ast.PrGives (g', neg, _, ns, bs) when g' = g -> Some (neg, ns, bs) | _ -> None)
              x.ws_part.Qec_ast.prows
          with
          | None ->
              refuse "%s: window `%s`: product %d names gives[%d] of part `%s`, which has none" e.unit_name
                wname j g x.ws_part.Qec_ast.pname
          | Some (true, _, _) ->
              refuse
                "%s: window `%s`: product %d uses a signed gives row; a constant flip of a record has no \
                 .sysprog form yet"
                e.unit_name wname j
          | Some (false, ns, bs) ->
              List.map (fun b -> x.ws_roff + b) bs @ List.map (fun i -> x.ws_roff + x.ws_checks + i) ns)
        l
    in
    (* a row named twice cancels *)
    let bits = odd_bits bits in
    if bits = [] then refuse "%s: window `%s`: product %d reads no row" e.unit_name wname j;
    if j < 0 || j >= Array.length targets then
      refuse "%s: window `%s`: product %d has no target" e.unit_name wname j;
    check_window_product e wname w slot_of_block j targets.(j) bits;
    if not slot_major then
      parity_of_bits e
        ~at:(fun k len -> BQ (Syn, fold (Add (s.Qec_ast.lo, Add (last, k))), len))
        bits
        (BQ (Rec, fold (Add (w.w_out.Qec_ast.lo, Lit j)), Lit 1))
    else
      (* row k of the last round, in the slot-major band: its slot's start, the slot's earlier rounds, its
         index in the slot *)
      let at_last k =
        let x =
          List.find
            (fun (x : window_slot) -> x.ws_roff <= k && k < x.ws_roff + slot_rows x)
            (Array.to_list w.w_slots)
        in
        (x.ws_roff * rl) + ((rl - 1) * slot_rows x) + (k - x.ws_roff)
      in
      parity_of_bits ~sparse:true e
        ~at:(fun k len -> BQ (Syn, fold (Add (s.Qec_ast.lo, k)), len))
        (List.map at_last bits)
        (BQ (Rec, fold (Add (w.w_out.Qec_ast.lo, Lit j)), Lit 1))
  in
  let products =
    List.filter_map (function Qec_ast.SrProduct (j, l) -> Some (j, l) | _ -> None) w.w_sys.Qec_ast.srows
  in
  let decodes =
    if joint_split then []
    else if not slot_major then [ Op (Decode (rounds, [ BQ (Syn, s.Qec_ast.lo, width_of s) ], None)) ]
    else
      Array.to_list
        (Array.map
           (fun (x : window_slot) ->
             Op
               (Decode
                  ( rounds,
                    [ BQ (Syn, fold (Add (s.Qec_ast.lo, Lit (x.ws_roff * rl))), Lit (rl * slot_rows x)) ],
                    None )))
           w.w_slots)
  in
  seq_all (decodes @ List.map outcome products)

let split_window ?graph_outcome (e : env) (wname : string) (b : Qec_ast.band) : prog =
  let w = find_window e wname in
  if w.w_syn = None then refuse "%s: window `%s` is split before its extraction" e.unit_name wname;
  if not w.w_decoded then
    refuse "%s: window `%s`: its syndrome band is not decoded before its split" e.unit_name wname;
  Hashtbl.remove windows (e.unit_name, wname);
  require_width "surgery readout band" b (Lit w.w_anc);
  let bit k = BQ (Rec, fold (Add (b.Qec_ast.lo, Lit k)), Lit 1) in
  let at k len = BQ (Rec, fold (Add (b.Qec_ast.lo, k)), len) in
  (* every ancilla qubit of the band, in order: one loop (a window of 1,456 ports reads 275k qubits) *)
  let reads =
    if w.w_anc <= 2 then
      List.init w.w_anc (fun k -> Op (Meas (Sys_ast.BZ, QG (w.w_group, fold (Add (w.w_off, Lit k))), bit k)))
    else
      let v = fresh e "rv_read" in
      [
        For
          ( v,
            Lit 0,
            Lit w.w_anc,
            Op
              (Meas
                 ( Sys_ast.BZ,
                   QG (w.w_group, fold (Add (w.w_off, Var v))),
                   BQ (Rec, fold (Add (b.Qec_ast.lo, Var v)), Lit 1) )) );
      ]
  in
  let decode = Op (Decode (Lit 1, [ BQ (Rec, b.Qec_ast.lo, Lit w.w_anc) ], None)) in
  (* Graph recovery restores the parent code and the complete target-centralizer state.
     It replaces, rather than follows, the declared logical `by` corrections.  Each edge's
     physical Pauli is conditioned on its own decoded Z readout; no guessed decoder value. *)
  match w.w_graph with
  | Some g ->
      let x = w.w_slots.(0) in
      let rounds, syndrome = Option.get w.w_syn in
      let outcomes =
        match graph_outcome with
        | Some p -> p
        | None -> refuse "%s: graph window `%s` has no adjacent joint-decode bundle" e.unit_name wname
      in
      (* The adjacent source decode/decode/split bundle observes no outcome between its
         statements.  One joint decoder consumes the history and edge readouts, then the
         logical parity and its decode become visible before physical recovery. *)
      let joint_decode =
        Op
          (Decode
             ( rounds,
               [ BQ (Syn, syndrome.Qec_ast.lo, width_of syndrome); BQ (Rec, b.Qec_ast.lo, Lit w.w_anc) ],
               None ))
      in
      let recovery =
        Array.to_list
          (Array.mapi
             (fun edge (row : Code.oper) ->
               let sites =
                 List.map (fun (q, p) -> (block_qubit e x.ws_factor q, paxis_of p)) row.Code.sites
               in
               if sites = [] then Skip else Op (Frame ([ bit (x.ws_aoff + edge) ], sites)))
             g.Graph_protocol.gd_recovery)
      in
      seq_all (reads @ [ joint_decode; outcomes ] @ recovery)
  | None ->
      (* one frame row: the parity of its readout bits, then its logical rows' frame on that record *)
      let frame_row (factors : Qec_ast.lfactor list) (bits : int list) =
        let bits = odd_bits bits in
        if bits = [] || factors = [] then Skip
        else
          let r = fresh e "sby" in
          seq_all
            [
              IDef (r, Lit 1, Rec);
              parity_of_bits e ~at bits (BI (r, Lit 0, Lit 1));
              window_frame_calls e (BI (r, Lit 0, Lit 1)) factors;
            ]
      in
      let logical (x : window_slot) (l, i) = { x.ws_factor with Qec_ast.logical = Lit i; lkind = l } in
      let by_rows (x : window_slot) =
        List.filter_map
          (function Qec_ast.PrBy (ops, ks) -> Some (ops, ks) | _ -> None)
          x.ws_part.Qec_ast.prows
      in
      (* b - a when it is a literal: equal linear terms (Exact_forms.exact), the constants' difference *)
      let step a b =
        let ta, ca = Exact_forms.exact (fold a) and tb, cb = Exact_forms.exact (fold b) in
        if List.sort compare ta = List.sort compare tb then Some (cb - ca) else None
      in
      (* A run of consecutive slots of one part, its block and part ancilla advancing by one literal step each: the
     part's frame rows as one loop over the run, the records in one band of the run's length (a window of 1,456
     port slots with 127 rows each would write 185k frame rows, each resolving its port block). *)
      let run_frames (x0 : window_slot) (len : int) (dp : int) (da : int) =
        List.concat_map
          (fun (ops, ks) ->
            let bits = odd_bits (List.map (fun k -> x0.ws_aoff + k) ks) in
            if bits = [] || ops = [] then []
            else begin
              let r = fresh e "sby" and v = fresh e "rv_slot" in
              let outer = e.loops in
              e.loops <- (v, Lit 0, Lit len) :: outer;
              let body =
                Fun.protect
                  ~finally:(fun () -> e.loops <- outer)
                  (fun () ->
                    let at' k len = at (fold (Add (k, Mul (Lit da, Var v)))) len in
                    let factors =
                      List.map
                        (fun (l, i) ->
                          {
                            x0.ws_factor with
                            Qec_ast.patch = fold (Add (x0.ws_factor.Qec_ast.patch, Mul (Lit dp, Var v)));
                            logical = Lit i;
                            lkind = l;
                          })
                        ops
                    in
                    seq_all
                      [
                        parity_of_bits e ~at:at' bits (BI (r, Var v, Lit 1));
                        window_frame_calls e (BI (r, Var v, Lit 1)) factors;
                      ])
              in
              [ IDef (r, Lit len, Rec); For (v, Lit 0, Lit len, body) ]
            end)
          (by_rows x0)
      in
      let slots = Array.to_list w.w_slots in
      let rec runs acc = function
        | [] -> List.rev acc
        | (x0 : window_slot) :: rest ->
            let same (x : window_slot) =
              x.ws_part.Qec_ast.pname = x0.ws_part.Qec_ast.pname
              && x.ws_factor.Qec_ast.lfam = x0.ws_factor.Qec_ast.lfam
            in
            let rec extend len (prev : window_slot) d = function
              | (x : window_slot) :: more when same x -> (
                  match
                    (step prev.ws_factor.Qec_ast.patch x.ws_factor.Qec_ast.patch, x.ws_aoff - prev.ws_aoff)
                  with
                  | Some dp, da when match d with Some d -> d = (dp, da) | None -> true ->
                      extend (len + 1) x (Some (dp, da)) more
                  | _ -> (len, d))
              | _ -> (len, d)
            in
            let len, d = extend 1 x0 None rest in
            let frames =
              match d with
              | Some (dp, da) when len >= 3 -> run_frames x0 len dp da
              | _ ->
                  List.concat_map
                    (fun x ->
                      List.map
                        (fun (ops, ks) ->
                          frame_row (List.map (logical x) ops) (List.map (fun k -> x.ws_aoff + k) ks))
                        (by_rows x))
                    (List.filteri (fun i _ -> i < len) (x0 :: rest))
            in
            runs (List.rev_append frames acc) (List.filteri (fun i _ -> i >= len - 1) rest)
      in
      let slot_frames = Sysc_ir.timed_hook ("window split slots " ^ wname) (fun () -> runs [] slots) in
      let slot sl =
        if sl < 0 || sl >= Array.length w.w_slots then
          refuse "%s: window `%s`: a frame row names slot %d" e.unit_name wname sl
        else w.w_slots.(sl)
      in
      let system_frames =
        Sysc_ir.timed_hook ("window split system " ^ wname) (fun () ->
            List.filter_map
              (function
                | Qec_ast.SrBy (ops, ks) ->
                    Some
                      (frame_row
                         (List.map (fun (sl, l, i) -> logical (slot sl) (l, i)) ops)
                         (List.map
                            (function
                              | Qec_ast.SbAnc (sl, k) -> (slot sl).ws_aoff + k
                              | Qec_ast.SbBridge bb -> w.w_parts + bb)
                            ks))
                | _ -> None)
              w.w_sys.Qec_ast.srows)
      in
      seq_all (reads @ [ decode ] @ slot_frames @ system_frames)

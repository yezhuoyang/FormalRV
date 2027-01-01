(* P2 expand, a body: its statements in order, its loops and its guards. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks
open Round_helpers
open Expand_merge
open Expand_states
open Window_slots
open Window_parities
open Expand_windows
open Expand_stmt
open Expand_premise

let seam_fused = ref 0
let batch_fused = ref 0
let seam_staggered : (string, unit) Hashtbl.t = Hashtbl.create 8

let rec expand_prog (e : env) : Qec_ast.prog -> prog = function
  | Qec_ast.Skip -> Skip
  | Qec_ast.Stmt (Qec_ast.Extract _ as s) -> expand_stmt e s
  | Qec_ast.Stmt s when e.pending <> [] ->
      let pre = flush_pending e in
      seq pre (expand_prog e (Qec_ast.Stmt s))
  | Qec_ast.Stmt s when e.held <> [] -> (
      (* the statements a held frame passes (or that handle it themselves: merges, readouts); before any other,
         the held frames are written. A physical surgery ancilla's preparation touches no block; a logical
         preparation writes those on ports first (it may bring one of their blocks online) *)
      match s with
      | Qec_ast.Alloc _ | Qec_ast.PrepPlus _ | Qec_ast.Extract _ | Qec_ast.Split _ | Qec_ast.Decode _
      | Qec_ast.Frame _ | Qec_ast.CondFrame _ | Qec_ast.ParityRec _ | Qec_ast.MergeOp _
      | Qec_ast.MeasLogical _ ->
          expand_stmt e s
      | Qec_ast.PrepState _ ->
          let pre = release_held e ~keep:(fun h -> not (List.exists is_port h.htgt)) in
          seq pre (expand_stmt e s)
      | _ ->
          let pre = release_held e in
          seq pre (expand_stmt e s))
  | Qec_ast.Stmt s -> expand_stmt e s
  | Qec_ast.Seq _ as p ->
      (* flattened, so that a runtime if/else of two readouts is seen as one pair *)
      let rec go acc items =
        match surgery_residue_dispatch e items with
        | Some (selector, arms, rest) ->
            let pre = seq (release_held e) (flush_pending e) in
            let alternatives =
              List.map
                (fun (j, body) ->
                  let saved = snapshot e in
                  let b =
                    Fun.protect
                      ~finally:(fun () -> restore e saved)
                      (fun () ->
                        let b = expand_prog e body in
                        seq (seq b (release_held e)) (flush_pending e))
                  in
                  (j, b))
                arms
            in
            go (Cases (selector, alternatives) :: pre :: acc) rest
        | None -> (
            match items with
            | (Qec_ast.Stmt (Qec_ast.MergeOp (tgt, Some m)) as s_merge)
              :: (Qec_ast.Stmt (Qec_ast.Extract (_, Some site)) as s_extract)
              :: (Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CSyn, syn))) as s_syn)
              :: (Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, out))) as out_decode)
              :: (Qec_ast.Stmt (Qec_ast.Split (Some ss)) as s_split)
              :: rest
              when (premise_on "bridged_measure" || premise_on "in_block_measure")
                   && m.Qec_ast.mfan = None
                   && site.Qec_ast.eblk.Qec_ast.fam = m.Qec_ast.mname
                   && ss.Qec_ast.sblk = m.Qec_ast.mname
                   && lit_eq syn.Qec_ast.lo site.Qec_ast.edst.Qec_ast.lo
                   && lit_eq out.Qec_ast.lo m.Qec_ast.mout.Qec_ast.lo
                   && lit_eq out.Qec_ast.hi m.Qec_ast.mout.Qec_ast.hi
                   && (match premise_slots tgt with
                      (* lowered when some outcome of the blocks' equality is a premise *)
                      | Some (sure, None) ->
                          (List.length sure >= 2 && premise_on "bridged_measure")
                          || (List.length sure = 1 && premise_on "in_block_measure")
                      | Some (sure, Some _) ->
                          (List.length sure + 1 >= 2 && premise_on "bridged_measure")
                          || (List.length sure = 1 && premise_on "in_block_measure")
                      | None -> false)
                   &&
                   let codes = List.map (factor_code e) tgt in
                   premise_code_ok "bridged_measure" codes && premise_code_ok "in_block_measure" codes ->
                let pre = flush_pending e in
                (* the measurement on these distinct blocks: across two or more blocks the bridged premise, on one block
               the in-block one (a product of two logicals of one block), else, without that premise,
               the compiler's own *)
                let kind_of (fs : Qec_ast.lfactor list) =
                  if List.length fs >= 2 then "bridged_measure" else "in_block_measure"
                in
                let premise_op (fs : Qec_ast.lfactor list) : prog =
                  premise_noted (kind_of fs);
                  Op (Premise (kind_of fs, premise_blocks e fs, [ qband m.Qec_ast.mout ]))
                in
                let on_blocks (fs : Qec_ast.lfactor list) : prog =
                  if premise_on (kind_of fs) then seq (premise_op fs) (expand_prog e out_decode)
                  else begin
                    let saved = !premises in
                    premises := List.filter (fun k -> k <> "bridged_measure" && k <> "in_block_measure") saved;
                    Fun.protect
                      ~finally:(fun () -> premises := saved)
                      (fun () ->
                        expand_prog e
                          (Qec_ast.Seq
                             ( s_merge,
                               Qec_ast.Seq (s_extract, Qec_ast.Seq (s_syn, Qec_ast.Seq (out_decode, s_split)))
                             )))
                  end
                in
                let sure, maybe = Option.get (premise_slots tgt) in
                let body =
                  match maybe with
                  | None -> on_blocks sure
                  | Some (f, distinct) when premise_on (kind_of (sure @ [ f ])) && premise_on (kind_of sure)
                    ->
                      (* both outcomes premises writing one record: the case picks the blocks, one decode follows it *)
                      seq
                        (Cases (distinct, [ (1, premise_op (sure @ [ f ])); (0, premise_op sure) ]))
                        (expand_prog e out_decode)
                  | Some (f, distinct) ->
                      (* the call's values decide whether f's block is another factor's: one arm each *)
                      let arm fs =
                        let saved = snapshot e in
                        Fun.protect
                          ~finally:(fun () -> restore e saved)
                          (fun () -> seq (on_blocks fs) (flush_pending e))
                      in
                      Cases (distinct, [ (1, arm (sure @ [ f ])); (0, arm sure) ])
                in
                Hashtbl.replace premised (e.unit_name, "merge:" ^ m.Qec_ast.mname) ();
                Hashtbl.replace premised (e.unit_name, "syndrome:" ^ pp (fold syn.Qec_ast.lo)) ();
                go (body :: pre :: acc) rest
            | Qec_ast.Stmt (Qec_ast.Surgery s)
              :: Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.APhys, checks))
              :: Qec_ast.Stmt (Qec_ast.ExtractSurgery (name, rounds, using, syn))
              :: Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CSyn, syndrome)))
              :: (Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, out))) as out_decode)
              :: Qec_ast.Stmt (Qec_ast.SplitSurgery (_, _, split, readout))
              :: rest
              when premise_on "in_block_measure" && s.pfam = None && s.bfam = None && name = s.wname
                   && split = s.wname
                   && List.length s.blocks = 1
                   && premise_code_ok "in_block_measure"
                        (List.map (fun (fam, _) -> code_of_family e fam) s.blocks)
                   && lit_eq using.Qec_ast.lo checks.Qec_ast.lo
                   && lit_eq syndrome.Qec_ast.lo syn.Qec_ast.lo
                   && lit_eq out.Qec_ast.lo s.sout.Qec_ast.lo
                   && lit_eq out.Qec_ast.hi s.sout.Qec_ast.hi ->
                let pre = flush_pending e in
                (* the surgery's one block, through a factor of its family at the block's own patch *)
                let family, patch = List.hd s.blocks in
                let f =
                  match
                    List.find_opt
                      (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lfam = family)
                      (List.concat s.products)
                  with
                  | Some f -> { f with Qec_ast.patch }
                  | None ->
                      refuse "%s: in_block_measure: surgery `%s` has no factor on its block" e.unit_name
                        s.wname
                in
                let qs = premise_blocks e [ f ] in
                premise_noted "in_block_measure";
                Hashtbl.replace premised (e.unit_name, "syndrome:" ^ pp (fold syn.Qec_ast.lo)) ();
                let op = Op (Premise ("in_block_measure", qs, [ qband s.sout; qband readout ])) in
                (* the split's readout is decoded, as the split decodes it (split_window): the compiler's,
               not the premise's *)
                let readout_decode = expand_stmt e (Qec_ast.Decode (rounds, Some (Qec_ast.CRec, readout))) in
                go (readout_decode :: expand_prog e out_decode :: op :: pre :: acc) rest
            | (Qec_ast.Stmt (Qec_ast.Transversal _) as tr)
              :: Qec_ast.Stmt (Qec_ast.Extract (rounds, Some st))
              :: rest
              when premise_on "pipelined_round" && one_plain_round rounds st && e.families = None
                   && e.seam = None
                   && premise_code_ok "pipelined_round" [ e.code ] ->
                (* the SE round after a transversal gate (Zhou2025, the round's gates pipelined with the next move):
               the premise on each block's data qubits and its measure qubits, writing nothing, then the
               readout of the measure qubits, writing the round's syndrome bits.  The measure qubits are one
               group, requested before the premise and released after the readout, so they stay held through
               it; the data qubits are free once the premise ends, and the block's next route may run beside
               the readout.  The decode of the band stays the compiler's; the round helpers' workspace band
               (`using`) is not needed. *)
                let pre = flush_pending e in
                let gate = expand_prog e tr in
                (* every block's round of the run after the gate (`transversal CX c t; extract c; extract t`): the claim is
               each block's SE round's *)
                let rec run acc = function
                  | Qec_ast.Stmt (Qec_ast.Extract (r, Some st')) :: more when one_plain_round r st' ->
                      run (st' :: acc) more
                  | more -> (List.rev acc, more)
                in
                let sts, rest = run [ st ] rest in
                let round st =
                  let plan =
                    match
                      Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name:None
                        ~last_parents:None (Some st)
                    with
                    | Ok p -> p
                    | Error m -> refuse "%s: pipelined_round: %s" e.unit_name m
                  in
                  let slots, _ = Qec_extraction_targets.slots plan in
                  let per = per_round e in
                  let one (f, first, prefix) =
                    let m = fresh e "rv_pm" in
                    premise_noted "pipelined_round";
                    when_present e first
                      (seq_all
                         ([
                            Def (m, Lit per, GPhys);
                            Op
                              (Premise
                                 ( "pipelined_round",
                                   premise_blocks e [ f ] @ List.init per (fun i -> QG (m, Lit i)),
                                   [] ));
                          ]
                         @ List.init per (fun i ->
                               Op
                                 (Meas
                                    ( Sys_ast.BZ,
                                      QG (m, Lit i),
                                      BQ
                                        ( Syn,
                                          fold
                                            (Add
                                               (st.Qec_ast.edst.Qec_ast.lo, Add (Mul (prefix, Lit per), Lit i))),
                                          Lit 1 ) )))))
                  in
                  Hashtbl.replace premised (e.unit_name, "extract:" ^ pp (fold st.Qec_ast.edst.Qec_ast.lo)) ();
                  List.map one slots
                in
                go (seq_all (List.concat_map round sts) :: gate :: pre :: acc) rest
            | Qec_ast.Guard _ :: _ as here
              when premise_on "expected_fixup" && List.length (fst (fixup_run here)) >= 2 ->
                (* the record-guarded surgery corrections after a CCZ injection (Jacinto2026): the group is one premise
               on the data blocks its merges name, at the paper's expected cost of the group, after the classical
               read of every record its guards read (it waits for the injection's decode, as the guards did);
               the records the bodies write are written at its end.  Three corrections (a Toffoli's) are
               `spec premise.expected_fixup`, two (a lookup node's AND) `spec premise.expected_fixup2` *)
                let run, rest = fixup_run here in
                let name =
                  match List.length run with
                  | 3 -> "expected_fixup"
                  | 2 -> "expected_fixup2"
                  | n ->
                      refuse
                        "%s: expected_fixup: a run of %d guarded surgery corrections; the premise prices a \
                         group of three (a Toffoli's) or two (a node's AND)"
                        e.unit_name n
                in
                ignore (Sysc_machine.premise e.machine name);
                let pre = flush_pending e in
                let reads =
                  List.concat_map (function Qec_ast.Guard (sels, _) -> sel_bands e sels | _ -> []) run
                in
                let data =
                  List.filter
                    (fun (f : Qec_ast.lfactor) -> (not (is_port f)) && f.Qec_ast.lfam <> "LogicalAncilla")
                    (List.concat_map (function Qec_ast.Guard (_, b) -> merge_factors b | _ -> []) run)
                in
                let blocks =
                  List.sort_uniq compare
                    (List.map
                       (fun (f : Qec_ast.lfactor) -> (f.Qec_ast.lfam, pp (fold f.Qec_ast.patch), f))
                       data)
                in
                let blocks =
                  List.fold_left
                    (fun acc (fam, patch, f) ->
                      if List.exists (fun (fam', patch', _) -> fam = fam' && patch = patch') acc then acc
                      else (fam, patch, f) :: acc)
                    [] blocks
                in
                if blocks = [] then
                  refuse "%s: expected_fixup: the guarded corrections merge no data block" e.unit_name;
                (* the records the bodies write: their merges' outcomes and their logical readouts *)
                let rec writes acc = function
                  | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) -> qband m.Qec_ast.mout :: acc
                  | Qec_ast.Stmt (Qec_ast.MeasLogical (_, b)) -> qband b :: acc
                  | Qec_ast.Seq (a, b) -> writes (writes acc a) b
                  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> writes acc b
                  | _ -> acc
                in
                let written =
                  List.rev
                    (List.fold_left
                       (fun acc g -> match g with Qec_ast.Guard (_, b) -> writes acc b | _ -> acc)
                       [] run)
                in
                List.iter
                  (function
                    | Qec_ast.Guard (_, b) ->
                        Option.iter
                          (fun n -> Hashtbl.replace premised (e.unit_name, "fixup:" ^ n) ())
                          (first_merge_name b)
                    | _ -> ())
                  run;
                premise_noted name;
                let op =
                  Op (Premise (name, premise_blocks e (List.rev_map (fun (_, _, f) -> f) blocks), written))
                in
                go (op :: Op (Frame (reads, [])) :: pre :: acc) rest
            | Qec_ast.Stmt (Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), Qec_ast.PFresh b)) :: rest
              when premise_on "one_round_prep"
                   && lit_eq (width_of b) (Lit 1)
                   && premise_code_ok "one_round_prep" [ e.code ] ->
                let pre = flush_pending e in
                let g, off = port_of e b.Qec_ast.lo in
                let n = e.code.Code.n in
                premise_noted "one_round_prep";
                Hashtbl.replace premised (e.unit_name, "prep:" ^ pp (fold b.Qec_ast.lo)) ();
                let op =
                  Op (Premise ("one_round_prep", List.init n (fun i -> QG (g, fold (Add (off, Lit i)))), []))
                in
                go (op :: pre :: acc) rest
            | Qec_ast.Stmt (Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), Qec_ast.PLogical f)) :: rest
              when premise_on "one_round_prep" && premise_code_ok "one_round_prep" [ factor_code e f ] ->
                (* an existing block prepared again (a reset): the re-encoding is the premise's one round *)
                let pre = flush_pending e in
                let qs = premise_blocks e [ f ] in
                premise_noted "one_round_prep";
                Hashtbl.replace premised
                  (e.unit_name, "prep:" ^ f.Qec_ast.lfam ^ ":" ^ pp (fold f.Qec_ast.patch))
                  ();
                go (Op (Premise ("one_round_prep", qs, [])) :: pre :: acc) rest
            | (Qec_ast.Stmt
                 (Qec_ast.PrepState
                    ((Qec_ast.PSPlus | Qec_ast.PSZero), (Qec_ast.PFresh b | Qec_ast.PFreshOf (_, b)))) as prep)
              :: rest
              when covers_next b rest ->
                Hashtbl.replace preps_before_merge (e.unit_name, pp (fold b.Qec_ast.lo)) ();
                prep_before_merge := true;
                let p =
                  Fun.protect ~finally:(fun () -> prep_before_merge := false) (fun () -> expand_prog e prep)
                in
                go (p :: acc) rest
            | (Qec_ast.Stmt (Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), Qec_ast.PFresh b)) as prep)
              :: rest
              when !merge_prep && merged_next b rest ->
                Hashtbl.replace preps_before_merge (e.unit_name, pp (fold b.Qec_ast.lo)) ();
                prep_before_merge := true;
                let p =
                  Fun.protect ~finally:(fun () -> prep_before_merge := false) (fun () -> expand_prog e prep)
                in
                go (p :: acc) rest
            | (Qec_ast.Stmt (Qec_ast.MeasLogical (f, b)) as read)
              :: (Qec_ast.Stmt (Qec_ast.PrepState (_, Qec_ast.PLogical f')) :: _ as rest)
              when !reset_once && f.Qec_ast.lfam = f'.Qec_ast.lfam && lit_eq f.Qec_ast.patch f'.Qec_ast.patch
              ->
                Hashtbl.replace reads_before_reset (e.unit_name, pp (fold b.Qec_ast.lo)) ();
                read_before_reset := true;
                let p =
                  Fun.protect ~finally:(fun () -> read_before_reset := false) (fun () -> expand_prog e read)
                in
                go (p :: acc) rest
            | Qec_ast.Stmt (Qec_ast.Decode (rounds, Some (Qec_ast.CSyn, syn)))
              :: Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, out)) as out_decode)
              :: Qec_ast.Stmt (Qec_ast.SplitSurgery (_, _, split_name, readout))
              :: rest
              when match window_of_syndrome e syn with Some (_, w) -> w.w_graph <> None | None -> false ->
                let name, w = Option.get (window_of_syndrome e syn) in
                if
                  name <> split_name
                  || (not (lit_eq out.Qec_ast.lo w.w_out.Qec_ast.lo))
                  || not (lit_eq out.Qec_ast.hi w.w_out.Qec_ast.hi)
                then
                  refuse "%s: graph window `%s` requires its own adjacent outcome decode and split"
                    e.unit_name name;
                let pre = seq (release_held e) (flush_pending e) in
                let outcome = decode_window ~joint_split:true e rounds name w in
                let outcome = seq outcome (expand_stmt e out_decode) in
                let body = split_window ~graph_outcome:outcome e name readout in
                go (body :: pre :: acc) rest
            | Qec_ast.Stmt (Qec_ast.MergeBatch (ts, Some m))
              :: (Qec_ast.Stmt (Qec_ast.Extract (_, Some site)) as extract)
              :: rest
              when site.Qec_ast.eblk.Qec_ast.fam = m.Qec_ast.mname -> (
                let pre = flush_pending e in
                let acc = pre :: acc in
                let seams = expand_batch e ts m in
                (* one loop of rounds: the VM reads private blocks of one round as one interval per trip *)
                let major = !round_major in
                round_major := true;
                let extraction =
                  Fun.protect ~finally:(fun () -> round_major := major) (fun () -> expand_prog e extract)
                in
                match Sysc_seam_rounds.fuse_batch ~seams ~extraction with
                | Some fused ->
                    incr batch_fused;
                    go (fused :: acc) rest
                | None -> go (extraction :: seq_all seams :: acc) rest)
            | (Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) as merge)
              :: (Qec_ast.Stmt (Qec_ast.Extract (_, Some site)) as extract)
              :: rest
              when !seam_rounds && site.Qec_ast.eblk.Qec_ast.fam = m.Qec_ast.mname -> (
                seam_cat := None;
                let pre = flush_pending e in
                let acc = pre :: acc in
                let seam = expand_prog e merge in
                let extraction = expand_prog e extract in
                match
                  Sysc_seam_rounds.fuse ?cat:!seam_cat ~contacts:(contact_trip e) ~seam ~extraction ()
                with
                | Some fused ->
                    incr seam_fused;
                    (* a staggered loop needs no overlap between its trips: P6 need not look for one *)
                    (match !seam_cat with
                    | Some (s, _) -> Hashtbl.replace seam_staggered s ()
                    | None -> ());
                    go (fused :: acc) rest
                | None -> go (extraction :: seam :: acc) rest)
            | a :: b :: rest when readout_pair a b <> None ->
                let s, rx, ry = Option.get (readout_pair a b) in
                let pre = seq (release_held e) (flush_pending e) in
                go (expand_readout_pair e s rx ry :: pre :: acc) rest
            | x :: rest -> go (expand_prog e x :: acc) rest
            | [] -> seq_all (List.rev acc))
      in
      go [] (Qec_magic_in.flatten p)
  | Qec_ast.ForRange (v, lo, hi, body) ->
      let pre = seq (release_held e) (flush_pending e) in
      let s = snapshot e in
      let outer = e.loops in
      e.loops <- (v, lo, hi) :: outer;
      let b = Fun.protect ~finally:(fun () -> e.loops <- outer) (fun () -> expand_prog e body) in
      let b = seq (seq b (release_held e)) (flush_pending e) in
      restore e s;
      seq pre (For (v, lo, hi, b))
  | Qec_ast.Guard (sels, body)
    when List.exists (function Qec_ast.SelNot _ -> true | _ -> false) sels && frames_only body ->
      expand_prog e (positive_frame_guards sels body)
  | Qec_ast.Guard (sels, body) ->
      let pre = seq (release_held e) (flush_pending e) in
      (* Negated selectors of any other body: the negated guard,
         inside the guard of the positive ones. *)
      let neg, pos =
        List.partition_map
          (function
            | Qec_ast.SelNot (Qec_ast.SelNot _) -> refuse "a doubly negated selector"
            | Qec_ast.SelNot s -> Either.Left s
            | s -> Either.Right s)
          sels
      in
      let pos = if neg = [] then sel_bands e pos else List.map (sel_band e) pos
      and neg = List.map (sel_band e) neg in
      let s = snapshot e in
      let b = expand_prog e body in
      let b = seq (seq b (release_held e)) (flush_pending e) in
      restore e s;
      (* Each guard after the classical read of its own bands, then the guarded body. *)
      if neg = [] then seq pre (seq (Op (Frame (pos, []))) (Guard (pos, b)))
      else
        let b = seq (Op (Frame (neg, []))) (GuardNot (neg, b)) in
        seq pre (if pos = [] then b else seq (Op (Frame (pos, []))) (Guard (pos, b)))
  | Qec_ast.Call (name, args) ->
      let pre = seq (release_held e) (flush_pending e) in
      seq pre (expand_call e name args)

let reset () =
  batch_fused := 0;
  seam_fused := 0;
  Hashtbl.reset seam_staggered

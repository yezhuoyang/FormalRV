(* Runs lowered as one window or one loop of rounds, and statements whose lowering depends on the next one. *)

open Sysc_ir
open Expand_env
open Expand_checks
open Expand_stmt
open Statement_run

let seam_fused = ref 0
let batch_fused = ref 0
let seam_staggered : (string, unit) Hashtbl.t = Hashtbl.create 8

let reset () =
  batch_fused := 0;
  seam_fused := 0;
  Hashtbl.reset seam_staggered

(* The fresh block of a preparation that the next layer covers, or (`merge-prep`) the next surgery merges: the
   rounds of that surgery are its rounds. *)
let taken_up_by rest : Qec_ast.pdest -> Qec_ast.band option = function
  | PFresh b when Next_statement.covers b rest || (!merge_prep && Next_statement.merges b rest) -> Some b
  | PFreshOf (_, b) when Next_statement.covers b rest -> Some b
  | _ -> None

let preparation_before_merge : Statement_run.t =
 fun expand e -> function
  | (Stmt (PrepState ((PSPlus | PSZero), block)) as prep) :: rest ->
      Option.map
        (fun (b : Qec_ast.band) ->
          Hashtbl.replace preps_before_merge (e.unit_name, Gexpr.pp (Gexpr.fold b.lo)) ();
          ([ marked prep_before_merge (fun () -> expand e prep) ], rest))
        (taken_up_by rest block)
  | _ -> None

let readout_before_reset : Statement_run.t =
 fun expand e -> function
  | (Stmt (MeasLogical (f, b)) as read) :: (Stmt (PrepState (_, PLogical again)) :: _ as rest)
    when !reset_once && f.lfam = again.lfam && lit_eq f.patch again.patch ->
      Hashtbl.replace reads_before_reset (e.unit_name, Gexpr.pp (Gexpr.fold b.lo)) ();
      Some ([ marked read_before_reset (fun () -> expand e read) ], rest)
  | _ -> None

(* The decodes and the split of a graph window. *)
let graph_split : Statement_run.t =
 fun _ e -> function
  | Stmt (Decode (rounds, Some (CSyn, syn)))
    :: Stmt (Decode (_, Some (CRec, out)) as decode_outcome)
    :: Stmt (SplitSurgery (_, _, split_name, readout))
    :: rest -> (
      match Window_parities.window_of_syndrome e syn with
      | Some (name, w) when w.w_graph <> None ->
          if name <> split_name || (not (lit_eq out.lo w.w_out.lo)) || not (lit_eq out.hi w.w_out.hi) then
            refuse "%s: graph window `%s` requires its own adjacent outcome decode and split" e.unit_name name;
          let pre = settled e in
          let outcome = Decode_windows.decode_window ~joint_split:true e rounds name w in
          let outcome = seq outcome (expand_stmt e decode_outcome) in
          Some ([ pre; Split_windows.split_window ~graph_outcome:outcome e name readout ], rest)
      | _ -> None)
  | _ -> None

(* A batch of merges and its extraction: one loop of rounds where they fuse. *)
let batch_rounds : Statement_run.t =
 fun expand e -> function
  | Stmt (MergeBatch (targets, Some m)) :: (Stmt (Extract (_, Some site)) as extract) :: rest
    when site.eblk.fam = m.mname -> (
      let pre = flush_pending e in
      let seams = Expand_merge.expand_batch e targets m in
      (* the VM reads private blocks of one round as one interval per trip *)
      let extraction = marked round_major (fun () -> expand e extract) in
      match Sysc_seam_rounds.fuse_batch ~seams ~extraction with
      | Some fused ->
          incr batch_fused;
          Some ([ pre; fused ], rest)
      | None -> Some ([ pre; seq_all seams; extraction ], rest))
  | _ -> None

(* `seam-rounds`: a merge and its extraction, one loop of rounds where they fuse. *)
let merge_rounds : Statement_run.t =
 fun expand e -> function
  | (Stmt (MergeOp (_, Some m)) as merge) :: (Stmt (Extract (_, Some site)) as extract) :: rest
    when !seam_rounds && site.eblk.fam = m.mname -> (
      seam_cat := None;
      let pre = flush_pending e in
      let seam = expand e merge in
      let extraction = expand e extract in
      match
        Sysc_seam_rounds.fuse ?cat:!seam_cat ~contacts:(Round_helpers.contact_trip e) ~seam ~extraction ()
      with
      | Some fused ->
          incr seam_fused;
          (* a staggered loop needs no overlap between its trips: P6 need not look for one *)
          Option.iter (fun (loop, _) -> Hashtbl.replace seam_staggered loop ()) !seam_cat;
          Some ([ pre; fused ], rest)
      | None -> Some ([ pre; seam; extraction ], rest))
  | _ -> None

(* A runtime if/else of two readouts of one block. *)
let readout_choice : Statement_run.t =
 fun _ e -> function
  | a :: b :: rest ->
      Option.map
        (fun (selector, one, other) ->
          let pre = settled e in
          ([ pre; Expand_states.expand_readout_pair e selector one other ], rest))
        (Expand_states.readout_pair a b)
  | _ -> None

(* A surgery whose support depends on a residue of the call's values: one window for each value. *)
let residue_cases : Statement_run.t =
 fun expand e items ->
  Option.map
    (fun (selector, arms, rest) ->
      let pre = settled e in
      let alternative (value, body) =
        let saved = scope e in
        (value, Fun.protect ~finally:(fun () -> back_to e saved) (fun () -> settled_after e (expand e body)))
      in
      ([ pre; Cases (selector, List.map alternative arms) ], rest))
    (Residue_dispatch.recover e items)

(* L2: the work that a .qec unit demands (Work_census states the entries).

   Entry point: [of_prog]. *)

open Gexpr
open Listing_walk
open Work_census
open Demand_env

(* `over FAM[PLO, PHI)` in a family merge's extraction: one round per block of the range, as the .qec states; else
   one per member under its mask. *)
let member_rounds rounds (fn : Qec_ast.fan) (site : Qec_ast.extract_site option) : idx =
  match site with
  | Some { Qec_ast.erange = Some (_, b); _ } -> fold (Mul (rounds, Member_range.width b.lo b.hi))
  | _ -> fold (Mul (rounds, Sysc_prove.sum_range fn.fbinder fn.flo fn.fhi (Expand_operands.member_weight fn)))

let extraction (e : t) rounds (site : Qec_ast.extract_site option) : census =
  let last_name, last_parents =
    match e.seam with Some (t, n, _) -> (Some n, Some t) | None -> (None, None)
  in
  (* a direct extraction of a declared data family of a multi-code file names that family *)
  let data_family =
    match (e.families, site) with
    | Some fs, Some st when List.exists (fun (n, _, _) -> n = st.eblk.fam) fs -> st.eblk.fam
    | _ -> e.family
  in
  let plan =
    match Qec_extraction_targets.resolve ~data_family ~last_name ~last_parents site with
    | Ok p -> p
    | Error m -> refusal "%s" m
  in
  let slots, _ = Qec_extraction_targets.slots plan in
  (* the phase the extraction selects: its helper measures that phase's checks only *)
  let phase = match site with Some st -> st.ephase | None -> None in
  let merge =
    match (e.seam, site) with Some (_, n, fan), Some st when st.eblk.fam = n -> Some fan | _ -> None
  in
  (* on a merge's extraction, per parent: the phase where the parent's code declares
     phases, every check of an unphased parent (`Code.parent_phase`) *)
  let entry (f : Qec_ast.lfactor) =
    let phase =
      if merge = None then phase
      else try Code.parent_phase (code_of e f) phase with Failure m -> refusal "%s" m
    in
    rounds_entry e ?phase f
  in
  let own =
    List.fold_left (fun acc (f, first, _) -> cadd acc [ (entry f, fold (Mul (first, rounds))) ]) [] slots
  in
  let fan = Option.join merge in
  let members =
    match fan with Some fn -> [ (entry fn.ffactor, member_rounds rounds fn site) ] | None -> []
  in
  let idle = Idle_demand.of_extraction e { rounds; phase; slots; fan } in
  cadd (cadd own members) idle

(* Whether a premise replaced the statement: no work of it in the listing. *)
let replaced (e : t) (s : Qec_ast.stmt) : bool =
  let at lo = pp (fold lo) in
  match s with
  | Extract (_, Some st) -> premised e ("merge:" ^ st.eblk.fam) || premised e ("extract:" ^ at st.edst.lo)
  | Decode (_, Some (CSyn, b)) -> premised e ("syndrome:" ^ at b.lo)
  | PrepState ((PSPlus | PSZero), (PFresh b | PFreshOf (_, b))) -> premised e ("prep:" ^ at b.lo)
  | PrepState ((PSPlus | PSZero), PLogical f) -> premised e ("prep:" ^ f.lfam ^ ":" ^ at f.patch)
  | _ -> false

(* the walk of a synthesized rotation: in a multi-code file that of the axis' family (one family; P2 refuses an axis
   over two) *)
let rotation_walk ~negative (axis : Qec_ast.ltarget) : string =
  let shape = Rotation_synthesis.shape (List.map (fun (f : Qec_ast.lfactor) -> f.lkind) axis) in
  if Expand_env.is_multi () then Rotation_synthesis.family_rotation_name negative shape (List.hd axis).lfam
  else Rotation_synthesis.rotation_name negative shape

let of_statement (e : t) (s : Qec_ast.stmt) : census =
  let before table (b : Qec_ast.band) = Hashtbl.mem table (e.unit, pp (fold b.lo)) in
  match s with
  | MergeOp (tgt, Some m) ->
      e.seam <- Some (tgt, m.mname, m.mfan);
      []
  | MergeBatch (ts, Some m) ->
      e.seam <- Some (List.concat ts, m.mname, None);
      []
  | Split _ ->
      e.seam <- None;
      []
  | Extract (rounds, site) -> extraction e rounds site
  | Decode (_, Some (reg, b)) ->
      [ ((match reg with CSyn -> "decoded:syndrome" | CRec -> "decoded:c"), fold (Sub (b.hi, b.lo))) ]
  (* a surgery window's rounds: per round one call of each slot's round unit (Extract_windows.extract_window) *)
  | ExtractSurgery (w, rounds, _, _) ->
      List.map
        (fun (u, slots) -> (call_key u, fold (Mul (rounds, Lit slots))))
        (Table_lists.find Window_slots.window_calls (e.unit, w))
  (* a surgery window's split decodes its readout band (Split_windows.split_window) *)
  | SplitSurgery (_, _, _, b) -> [ ("decoded:c", fold (Sub (b.hi, b.lo))) ]
  (* a fresh |Y+> is one factory request (Expand_states.request_state), with no rounds *)
  | PrepState (PSYPlus, PFresh _) -> [ (magic_key 3, Lit 1) ]
  | PrepState (_, PFresh b) ->
      if before Expand_checks.preps_before_merge b then [] else reencode e ~port:true e.code
  | PrepState (_, PFreshOf (code, b)) ->
      if before Expand_checks.preps_before_merge b then []
      else reencode e ~port:true (code_of e (Qec_ast.block_factor (Qec_ast.lanc_of code) b.lo))
  | PrepState (_, PLogical f) -> reencode e ~port:false (code_of e f)
  | MeasLogical (f, b) ->
      if Expand_operands.is_port f || before Expand_checks.reads_before_reset b then []
      else reencode e ~port:false (code_of e f)
  | Magic (k, count, _) ->
      [ (magic_key (match k with MTState -> 0 | MCczState -> 1 | MAutoCczState -> 2), count) ]
  | PpmRot { rneg; raxis; _ } when e.synth && raxis <> [] ->
      [ (call_key (rotation_walk ~negative:rneg raxis), Lit 1) ]
  | _ -> []

let rec of_prog (e : t) (p : Qec_ast.prog) : census =
  (* a body's merge is not open after it *)
  let body b =
    let seam = e.seam in
    let c = b () in
    if e.seam != seam then e.seam <- None;
    c
  in
  match p with
  | Skip -> []
  | Stmt s ->
      incr l2_count;
      if replaced e s then [] else of_statement e s
  | Seq (a, b) ->
      let x = of_prog e a in
      let y = of_prog e b in
      at_step "add" (fun () -> cadd x y)
  | ForRange (v, lo, hi, b) ->
      let c = body (fun () -> at_step ("qec loop " ^ v) (fun () -> of_prog e b)) in
      at_step ("qec sum over " ^ v) (fun () -> cmap (Sysc_prove.sum_range v lo hi) c)
  (* an `expected_fixup` premise replaced this guarded correction *)
  | Guard (_, b)
    when match Expand_premise.first_merge_name b with Some n -> premised e ("fixup:" ^ n) | None -> false ->
      []
  | Guard (_, b) -> under_guard (body (fun () -> of_prog e b))
  (* a `call` premise replaced this call (Premise_calls.lower): no call of it in the listing *)
  | Call (n, _) when premised e ("call:" ^ n) -> []
  | Call (n, _) -> [ (call_key n, Lit 1) ]

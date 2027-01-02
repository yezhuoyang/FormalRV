(* Surgery windows, one unit: every loop planned, the kept merges, and the tail of its frame. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_loops
open Window_groups
open Window_shapes
open Window_plan
open Window_ports
open Window_rewrite
open Joint_windows

(* The comparison with the serial stage reads a unit at literal operands (`Qec_window_trace`: a loop's variable
   takes its values and `rv_database` is 0).  The first variable of an operand or of a loop bound that is neither:
   a formal of a copy made without its value (the general form of a gadget beside its literal copies).  A source
   cell's index is no operand here; the comparison names a cell by its terms. *)
let formal_operand (body : prog) : string option =
  let free bound e =
    List.find_opt (fun u -> u <> Qec_shift.data_base_formal && not (List.mem u bound)) (free_vars e)
  in
  let rec go bound (p : prog) =
    match p with
    | Seq (a, b) -> ( match go bound a with None -> go bound b | r -> r)
    | Guard (_, b) -> go bound b
    | ForRange (v, lo, hi, b) -> (
        match (free bound lo, free bound hi) with
        | Some u, _ | None, Some u -> Some u
        | None, None -> go (v :: bound) b)
    | Stmt s -> (
        match stmt_info ~wire:(fun (f : lfactor) -> Some (Add (f.patch, f.logical))) s with
        | Some (_, ops) ->
            List.find_map
              (fun (fam, e) ->
                if String.length fam >= 7 && String.sub fam 0 7 = "source:" then None else free bound e)
              ops
        | None -> None)
    | _ -> None
  in
  go [] body

(* The unit: plan every loop with literal bounds, keep the merges whose records every read of the unit allows,
   then rewrite the planned loops and cut every reader. The tail widths it used, or None when it has no window.
   A unit with an operand that is no literal gets none: its windows could not be compared with the serial
   stage, which refuses such a unit. *)
let rec unit_rewrite ?(masks = !(Optional_passes.masked_fixups.cell) && !(Optional_passes.lp_windows.cell))
    env (cur : cursor) (body0 : prog) : (prog * cursor) option =
  match formal_operand body0 with
  | Some u ->
      if diag then
        env.log <-
          Printf.sprintf "no window: %s: an operand or a loop bound names `%s`, no literal in this copy"
            env.unit_name u
          :: env.log;
      None
  | None ->
      let body = unloop body0 in
      let levels body =
        let body = if !(Optional_passes.unroll_levels.cell) then unroll_levels body else body in
        if !(Optional_passes.magic_chunks.cell) then magic_chunks (magic_chunk_size ()) body else body
      in
      (* the guards are spread before the level loops are written out, which reads a level's statements *)
      let spread, guards = if masks then masked_fixups body else (body, 0) in
      if (not masks) || guards = 0 then unit_body env cur (levels body)
      else begin
        (* `masked-fixups`: with guards spread, every product under a selector must be in a window (the staged compiler
       measures such a product in a window only).  All the guards are tried; then each alone, and those that leave
       no selected product outside a window together (a fix-up one of whose products is on a wire every trip
       measures keeps its guard: those products are no window); else the unit is rewritten with its guards as
       they are. *)
        let state () =
          (cur.phys, cur.syn, cur.recs, cur.logi, env.order, env.used, env.count, env.windows, env.log)
        in
        let restore (a, b, c, d, order, used, count, windows, log) =
          cur.phys <- a;
          cur.syn <- b;
          cur.recs <- c;
          cur.logi <- d;
          env.order <- order;
          env.used <- used;
          env.count <- count;
          env.windows <- windows;
          env.log <- log
        in
        let saved = state () in
        let inside = selected_merges body in
        let attempt (p : prog) =
          match try unit_body env cur (levels p) with Unselectable -> None with
          | Some (out, _) as r when selected_merges out = inside -> r
          | r ->
              (if Sys.getenv_opt "FORMALRV_WINDOW_DEBUG" <> None then
                 match r with
                 | Some (out, _) ->
                     prerr_endline
                       (String.concat "\n"
                          (("== " ^ env.unit_name ^ ": an attempt with guards spread")
                          :: Qec_print.prog_lines env.data 1 out))
                 | None ->
                     prerr_endline ("== " ^ env.unit_name ^ ": an attempt with guards spread has no window"));
              None
        in
        match attempt spread with
        | Some _ as r -> r
        | None -> (
            let _, _, _, _, _, _, _, _, log = saved in
            let rec added l =
              if l == log then [] else match l with x :: rest -> x :: added rest | [] -> []
            in
            let why =
              List.filter (fun m -> String.length m > 10 && String.sub m 0 10 = "no window:") (added env.log)
            in
            restore saved;
            let alone =
              List.filter
                (fun k ->
                  let ok = attempt (fst (masked_fixups ~only:[ k ] body)) <> None in
                  restore saved;
                  ok)
                (List.init guards Fun.id)
            in
            let chosen = if alone = [] then None else attempt (fst (masked_fixups ~only:alone body)) in
            match chosen with
            | Some _ as r ->
                if diag then
                  env.log <-
                    Printf.sprintf
                      "masked-fixups: %s: %d of %d guards spread; the others keep their fix-ups under them"
                      env.unit_name (List.length alone) guards
                    :: env.log;
                r
            | None ->
                restore saved;
                env.log <-
                  (if diag then
                     Printf.sprintf
                       "masked-fixups: %s: a product under a selector is outside every window: the guards \
                        stay"
                       env.unit_name
                     :: List.map (fun m -> "  with the guards spread, " ^ m) why
                     @ log
                   else log);
                unit_rewrite ~masks:false env cur body0)
      end

and unit_body env (cur : cursor) (body : prog) : (prog * cursor) option =
  let plans = ref [] in
  let rec plan_walk depth binders (p : prog) =
    match p with
    | Seq (a, b) ->
        plan_walk depth binders a;
        plan_walk depth binders b
    | Guard (_, b) -> plan_walk depth binders b
    | ForRange (v, lo, hi, b) -> (
        plan_walk (depth + 1) ((v, lo, hi) :: binders) b;
        match (lit lo, lit hi) with
        | Some l, Some h -> (
            match plan_loop env depth v l h b with
            | Some pl -> plans := (b, (v, l, h, pl)) :: !plans
            | None -> ())
        | _ -> ())
    | _ -> ()
  in
  plan_walk 0 [] body;
  let reads = reads_in [] body in
  (* keep a merge only when every read of the unit allows its move *)
  List.iter
    (fun (_, (_, _, _, pl)) ->
      Array.iteri
        (fun i x ->
          match x with
          | Some (_, _, _, mv) when not (List.for_all (read_ok mv) reads) ->
              env.log <- "a merge stays serial: its records are read outside its outcome band" :: env.log;
              pl.per.(i) <- None
          | _ -> ())
        pl.per)
    !plans;
  (* the CCZ ports of each planned loop renamed into the tail, before the moved merges are known: a two-body
     product whose ports have no allocation in its loop stays serial *)
  let start = { phys = cur.phys; syn = cur.syn; recs = cur.recs; logi = cur.logi } in
  List.iter (fun (_, (v, l, h, pl)) -> hoist_ports env cur v l h pl) (List.rev !plans);
  let moved =
    List.concat_map
      (fun (_, (_, _, _, pl)) ->
        List.filter_map (Option.map (fun (_, _, _, mv) -> mv)) (Array.to_list pl.per))
      !plans
  in
  if moved = [] then begin
    cur.phys <- start.phys;
    cur.syn <- start.syn;
    cur.recs <- start.recs;
    cur.logi <- start.logi;
    None
  end
  else begin
    (* `joint-windows`: the consecutive loops of the body that are written side by side *)
    let twins =
      if not (!(Optional_passes.joint_windows.cell) && !(Optional_passes.lp_windows.cell)) then []
      else begin
        let planned = function
          | ForRange (_, _, _, b) -> (
              match List.assq_opt b !plans with
              | Some ((_, _, _, pl) as x) when pl.indep && Array.exists Option.is_some pl.per -> Some (b, x)
              | _ -> None)
          | _ -> None
        in
        (* What a loop touches: its groups as planned, before their fresh blocks are renamed into the tail, so
           every band and block is R1's and is compared with R1's of the other loop.  (The tail's bands are each
           taken once, and where the tail starts differs between the run that sizes it and the run that fills
           it: a comparison of a tail band with one of R1's would decide the two runs differently.) *)
        let touches (b, (v, l, h, (pl : plan))) =
          ignore b;
          loop_touches ~wire:(wire_of env) v l h
            (List.concat_map (fun (g : group) -> g.items) (Array.to_list pl.gs0))
        in
        (* with `magic-chunks`: the states of both loops are within the factories, or the second waits for the first *)
        let states (b, (_, l, h, _)) = (h - l) * magic_requests b in
        let rec scan = function
          | x :: (y :: rest as tl) -> (
              match (planned x, planned y) with
              | Some ((ba, ((va, la, ha, _) as pa)) as a), Some ((bb, ((vb, lb, hb, _) as pb)) as b) -> (
                  let why =
                    if !(Optional_passes.magic_chunks.cell) && states a + states b > magic_chunk_size () then
                      Some
                        (Printf.sprintf "%d magic states for %d factories"
                           (states a + states b)
                           (magic_chunk_size ()))
                    else
                      match (touches a, touches b) with
                      | Some ta, Some tb ->
                          if apart ta (la, ha) tb (lb, hb) then None
                          else Some "they share a wire, a fresh block or a band"
                      | _ -> Some "a statement, band or operand of one is not known here"
                  in
                  match why with
                  | None ->
                      let order, fused = twin_order env pa pb in
                      if diag then
                        env.log <-
                          Printf.sprintf
                            "joint-windows: %s: loops %s in [%d,%d) and %s in [%d,%d) side by side, the \
                             windows of %d pairs of groups joined"
                            env.unit_name va la ha vb lb hb (List.length fused)
                          :: env.log;
                      { ta = ba; tb = bb; torder = order; fused; joined = Hashtbl.create 8 } :: scan rest
                  | Some m ->
                      if diag then
                        env.log <-
                          Printf.sprintf
                            "joint-windows: %s: loops %s in [%d,%d) and %s in [%d,%d) not side by side: %s"
                            env.unit_name va la ha vb lb hb m
                          :: env.log;
                      scan tl)
              | _ -> scan tl)
          | _ -> []
        in
        scan (flatten body)
      end
    in
    (* what stands for a window written alone: the joint window at the first loop's, nothing at the second's *)
    let joint_at b i : (win -> prog option) option =
      List.find_map
        (fun (t : twin) ->
          if t.ta == b then
            Option.map
              (fun (_, j, blocks) ->
                fun (w : win) ->
                 if not (List.mem w.wblk blocks) then None
                 else
                   match (List.assq_opt t.ta !plans, List.assq_opt t.tb !plans) with
                   | Some (va, _, _, pa), Some (vb, _, _, pb) -> (
                       match (pa.per.(i), pb.per.(j)) with
                       | Some (pra, _, rounds, mva), Some (prb, _, _, mvb) -> (
                           match
                             List.find_opt
                               (fun (w' : win) -> w'.wblk = w.wblk)
                               (Window_runs.singles_of env prb mvb)
                           with
                           | Some w' ->
                               let p = joint_one env cur rounds [ (pra, mva, w, va); (prb, mvb, w', vb) ] in
                               if p <> None then Hashtbl.replace t.joined (j, w.wblk) ();
                               p
                           | None -> None)
                       | _ -> None)
                   | _ -> None)
              (List.find_opt (fun (i', _, _) -> i' = i) t.fused)
          else if t.tb == b then
            Some (fun (w : win) -> if Hashtbl.mem t.joined (i, w.wblk) then Some Skip else None)
          else None)
        twins
    in
    (* the window groups first (in order), so every moved merge knows its record bits before any reader is cut *)
    let emitted = ref [] in
    List.iter
      (fun (b, (v, l, h, pl)) ->
        Array.iteri
          (fun i g ->
            match pl.per.(i) with
            | Some x ->
                let joined =
                  List.exists
                    (fun (t : twin) ->
                      (t.ta == b && List.exists (fun (i', _, _) -> i' = i) t.fused)
                      || (t.tb == b && List.exists (fun (_, j', _) -> j' = i) t.fused))
                    twins
                in
                emitted := ((b, i), emit ?joint:(joint_at b i) ~joined ~moved env cur v l h g x) :: !emitted
            | None -> ())
          pl.gs)
      (List.rev !plans);
    (* by the loop body's identity: two equal loops of one unit are two places *)
    let emitted_of b i = snd (List.find (fun ((b', i'), _) -> b' == b && i' = i) !emitted) in
    let render b v l h (pl : plan) = function
      | PWin i -> emitted_of b i
      | PRun (i, j) -> cut_reader v l h (List.concat (List.init (j - i) (fun d -> pl.gs.(i + d).items))) moved
    in
    let rec rw (p : prog) : prog =
      match p with
      | Seq (a, b) -> Seq (rw a, rw b)
      | Guard (ss, b) -> Guard (ss, rw b)
      | ForRange (v, lo, hi, b) -> (
          match List.assq_opt b !plans with
          | Some (_, l, h, pl) when Array.exists Option.is_some pl.per ->
              seq (pl.pre @ List.map (render b v l h pl) (pieces_of env v l h pl))
          | _ -> (
              let b = rw b in
              match (lit lo, lit hi) with
              | Some l, Some h -> cut_reader v l h (flatten b) moved
              | _ -> ForRange (v, lo, hi, b)))
      | p -> p
    in
    (* a pair of loops side by side: the allocations of both, then the pieces in the pair's order *)
    let side_by_side (t : twin) =
      match (List.assq_opt t.ta !plans, List.assq_opt t.tb !plans) with
      | Some (va, la, ha, pa), Some (vb, lb, hb, pb) ->
          seq
            (pa.pre @ pb.pre
            @ List.map
                (fun (second, piece) ->
                  if second then render t.tb vb lb hb pb piece else render t.ta va la ha pa piece)
                t.torder)
      | _ -> failwith "surgery-windows: a loop of a pair has no plan"
    in
    let out =
      if twins = [] then rw body
      else
        let rec tops = function
          | ForRange (_, _, _, b) :: _ :: rest when List.exists (fun (t : twin) -> t.ta == b) twins ->
              side_by_side (List.find (fun (t : twin) -> t.ta == b) twins) :: tops rest
          | x :: rest -> rw x :: tops rest
          | [] -> []
        in
        seq (tops (flatten body))
    in
    Some
      ( out,
        {
          phys = cur.phys - start.phys;
          syn = cur.syn - start.syn;
          recs = cur.recs - start.recs;
          logi = cur.logi - start.logi;
        } )
  end

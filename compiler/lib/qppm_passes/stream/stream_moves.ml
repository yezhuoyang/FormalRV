(* `stream-z`, moves of a cold wire for reads in a general basis. *)

open Gexpr
open Qppm_ast
open Stream_accesses
open Stream_windows

(* General-basis move (extends P4; docs/design/YOKED_COLD_STORAGE_PROPOSAL.md section 5).

   A cold logical c that is used in arbitrary bases (X, Y, Z, a rotation, a measurement) by a span of
   statements of one sequence is moved to a hot scratch wire h, the span runs on h, and c comes back
   unless it is consumed:

       move_out c -> h ;  SPAN with c replaced by h ;  [ move_back h -> c ]

   move_out c -> h  =  split_z c -> h ; erase_z_branch (measure X_c, correct Z_h)        3 records
   move_back h -> c =  split_z h -> c ; erase_z_branch (measure X_h, correct Z_c)        3 records

   The teleport is the two existing compositions of `Ppm_transfer`, no new statement: the ZZ merge of
   c and h, the X measurement of c, and the frame correction on h.  A call of the span that touches c
   is relocated into h's family (its base formal is shifted, as for a call window), so it stays
   family-monomorphic.  The span is the first to the last statement of the sequence that touches c;
   statements inside it that do not touch c are left as they are.

   Consumed.  c is consumed by the span when (a) the span's last statement ends with a Z measurement
   of c, (b) no later statement of the sequence may touch c, and (c) c is strictly monotone in every
   enclosing loop (no later trip reaches it).  A consumed c is not moved back: after the span it is
   the dead wire of a measured qubit.  The compiler does not see the callers of the unit: that no
   caller reads c again is logged as the obligation of the move.  Otherwise c is moved back, and the
   span is exactly the original (the move pair preserves the state of c).

   Soundness: `FormalRV/Compile/Passes/MoveSound.lean`, `move_span_back` and
   `move_span_consumed`. *)

(* how an access relates to the cold wire [c]: provably the same wire, provably another, or unknown *)
let rel_wire loops (binders : (string * gexpr * gexpr) list) a c =
  let all = binders @ binders_of loops in
  let eq =
    Code_layout.by_trip_facts_rn ~binders:all (fun ~hyps ~rn ->
        let a' = rn a and c' = rn c in
        Nat_inequality.le ~hyps ~monus:true a' c' && Nat_inequality.le ~hyps ~monus:true c' a')
  in
  if eq then `Same
  else
    let diff =
      Code_layout.by_trip_facts_rn ~binders:all (fun ~hyps ~rn ->
          let a' = rn a and c' = rn c in
          Nat_inequality.le ~hyps ~monus:true (Add (a', Lit 1)) c'
          || Nat_inequality.le ~hyps ~monus:true (Add (c', Lit 1)) a')
    in
    if diff then `Diff else `Unk

(* c strictly monotone in the loop variable of [l] (every trip another wire) *)
let monotone_in (l : loop) c =
  mentions l.v c
  &&
  let c2 = folded (subst_g [ (l.v, Add (Var l.v, Lit 1)) ] c) in
  let hyps = [ (l.lo, Var l.v); (Add (Var l.v, Lit 2), l.hi) ] @ !Code_layout.facts in
  try
    Nat_inequality.le ~hyps ~monus:true (Add (c, Lit 1)) c2
    || Nat_inequality.le ~hyps ~monus:true (Add (c2, Lit 1)) c
  with _ -> false

let rec last_stmt = function App (_, b) -> last_stmt b | p -> p

type move_plan = { mfirst : int; mlast : int; mfam : string; mwire : gexpr }

(* Rewrite one statement of the span: every access to c goes to [h]; a call that touches c is
   relocated into h's family.  [Stop] when something touching c cannot be rewritten. *)
let rewrite_span st ~home loops ~(cold : gexpr) ~(scratch : scratch) (s : ast) : ast =
  let mentions_any_binder _ = false in
  let same_wire binders w = rel_wire loops binders w cold = `Same in
  let slo = folded scratch.slo in
  let rec rw binders p =
    match p with
    | App (a, b) -> App (rw binders a, rw binders b)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, rw ((v, folded lo, folded hi) :: binders) b)
    | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, rw ((v, Lit 0, folded hi) :: binders) b)
    | ForRangeH _ -> stop "a headfirst loop in the span"
    | Ite (c, a, b) -> Ite (c, rw binders a, rw binders b)
    | Cond (c, b) -> Cond (c, rw binders b)
    | Embed _ -> stop "an embedding in the span"
    | Call (h, args, MapId) -> (
        match Hashtbl.find_opt st.sm.table h with
        | Some g when List.length g.gparams = List.length args ->
            let accs =
              try summary st.sm [] h with Unsummarizable m -> stop "the callee `%s` is not analysed: %s" h m
            in
            let env = List.combine g.gparams args in
            let inst (a : access) =
              {
                a with
                wire = folded (subst_g env a.wire);
                binders =
                  List.map
                    (fun (v, lo, hi) -> (v, folded (subst_g env lo), folded (subst_g env hi)))
                    a.binders;
              }
            in
            let rels =
              List.map
                (fun a ->
                  let ia = inst a in
                  (a, ia, rel_wire loops (binders @ ia.binders) ia.wire cold))
                accs
            in
            if List.exists (fun (_, _, r) -> r = `Unk) rels then
              stop "the call `%s` has a wire that may or may not be the moved cold wire" h;
            let touching = List.filter (fun (_, _, r) -> r = `Same) rels in
            if touching = [] then p
            else if List.length touching <> List.length rels then
              stop "the call `%s` touches the moved cold wire and other wires" h
            else begin
              (* every access of the call is the moved wire: the formals that are only additive bases of
                  its wires are set to 0 and the call is shifted to the scratch wire, so the callee's
                  wire is the scratch wire whatever the cold wire was (no natural subtraction of a
                  base) *)
              let bases =
                List.filter
                  (fun q ->
                    List.exists (fun (a, _, _) -> mentions q a.wire) touching && base_only st.sm [] h q)
                  g.gparams
              in
              if bases = [] then stop "no base formal of `%s` carries its cold wire" h;
              let zero = List.map (fun q -> (q, Lit 0)) bases in
              let w0s =
                List.sort_uniq compare (List.map (fun (a, _, _) -> folded (subst_g zero a.wire)) touching)
              in
              let w0 =
                match w0s with
                | [ w ] -> w
                | _ -> stop "the call `%s` reads the moved wire through several forms" h
              in
              if mentions_any_binder w0 then stop "the moved wire of `%s` depends on a loop of the callee" h;
              need st ~home loops w0 slo;
              let args' =
                List.map (fun q -> if List.mem_assoc q zero then Lit 0 else List.assoc q env) g.gparams
              in
              Call (h, args', MapShift (folded (Sub (slo, w0))))
            end
        | _ -> p)
    | Call (_, _, MapShift _) -> p
    | _ ->
        (* a leaf: its factors on c go to h *)
        let touched = ref false in
        let f (x : pfactor) =
          if x.reg = Q && same_wire binders x.qubit then (
            touched := true;
            { x with qubit = scratch.slo })
          else x
        in
        let r =
          match p with
          | MeasP (fs, d) -> MeasP (List.map f fs, d)
          | FrameP fs -> FrameP (List.map f fs)
          | PpmRot r -> PpmRot { r with paxis = List.map f r.paxis }
          | Meas (q, d) ->
              if same_wire binders q then (
                touched := true;
                Meas (scratch.slo, d))
              else p
          | FrameC fs ->
              if List.exists (fun (x : pfactor) -> x.reg = Q && same_wire binders x.qubit) fs then
                stop "a FrameC on the moved wire"
              else p
          | Gate _ | Rot _ -> p
          | _ -> p
        in
        (match p with
        | Gate (GateX a) when same_wire binders a -> stop "a gate on the moved wire"
        | Gate (GateCX (a, b)) when same_wire binders a || same_wire binders b ->
            stop "a gate on the moved wire"
        | Gate (GateCCX (a, b, c)) when same_wire binders a || same_wire binders b || same_wire binders c ->
            stop "a gate on the moved wire"
        | Rot r when List.exists (fun (x : pfactor) -> x.reg = Q && same_wire binders x.qubit) r.raxis ->
            stop "a rotation on the moved wire"
        | _ -> ());
        ignore !touched;
        r
  in
  rw [] s

(* Plan and rewrite the moves of one statement sequence.  Returns the new statements. *)
let move_sequence ~mode st ~home where loops (stmts : ast array) : ast array * bool =
  let n = Array.length stmts in
  let accs =
    Array.map
      (fun s ->
        if List.memq s st.generated then Some []
        else if
          pure s
          || match s with Call _ | ForRange _ | ForRangeDown _ | Cond _ | Ite _ | App _ -> true | _ -> false
        then
          try
            Some
              (let out = ref [] in
               collect st.sm [] (Lit 0) [] s out;
               List.rev !out)
          with Unsummarizable _ -> None
        else Some [])
      stmts
  in
  let cold_of (a : access) =
    match family_of st (a.binders @ binders_of loops) (folded a.wire) with
    | Ok name when is_cold st name -> `Cold name
    | Ok _ -> `Hot
    | Error _ -> `Unknown
  in
  (* the candidate cold wires: a non-Z use of a binder-free cold wire *)
  (* only a call that uses the wire in a non-Z basis starts a move: a leaf reading it as X or Y beside
     hot operands keeps its own handling (the window pass, which refuses it) *)
  let rec has_call = function
    | Call _ -> true
    | App (a, b) | Ite (_, a, b) -> has_call a || has_call b
    | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) | Embed (_, b) ->
        has_call b
    | _ -> false
  in
  let keys = ref [] in
  Array.iteri
    (fun i -> function
      | None -> ()
      | Some _ when not (has_call stmts.(i)) -> ()
      | Some l ->
          List.iter
            (fun (a : access) ->
              match cold_of a with
              | `Cold name
                when a.kind <> Z && not (List.exists (fun (v, _, _) -> mentions v a.wire) a.binders) ->
                  let k = (name, folded a.wire) in
                  if
                    not
                      (List.exists (fun (n', w') -> n' = name && rel_wire loops [] w' (snd k) = `Same) !keys)
                  then keys := !keys @ [ k ]
              | _ -> ())
            l)
    accs;
  let result = ref stmts in
  let progressed =
    List.exists
      (fun (fam, cold) ->
        let what = Printf.sprintf "%s%s: cold %s wire %s" where (pp_loops loops) fam (pp cold) in
        let keep why =
          let line = Printf.sprintf "candidate %s: kept: %s" what why in
          if not (List.mem line st.report.log) then begin
            st.report.kept <- st.report.kept + 1;
            note st "%s" line
          end;
          false
        in
        (* which statements touch c, and does anything else touch it unseen *)
        let touching = Array.make n false and unclear = ref None in
        Array.iteri
          (fun i -> function
            | None -> unclear := Some "a statement is not analysed (an unsummarisable call)"
            | Some l ->
                List.iter
                  (fun (a : access) ->
                    match cold_of a with
                    | `Hot -> ()
                    | `Cold _ | `Unknown -> (
                        match rel_wire loops a.binders (folded a.wire) cold with
                        | `Same -> touching.(i) <- true
                        | `Diff -> ()
                        | `Unk ->
                            unclear :=
                              Some (Printf.sprintf "a wire (%s) may or may not be %s" (pp a.wire) (pp cold))))
                  l)
          accs;
        let first = ref (-1) and last = ref (-1) in
        Array.iteri
          (fun i t ->
            if t then (
              if !first < 0 then first := i;
              last := i))
          touching;
        let hot_in_span = ref false in
        if !first >= 0 then
          for i = !first to !last do
            match accs.(i) with
            | Some l -> List.iter (fun (a : access) -> if cold_of a = `Hot then hot_in_span := true) l
            | None -> ()
          done;
        if !first < 0 then false
        else if not !hot_in_span then false (* cold only: the layout places it in the cold family *)
        else
          match (!unclear, mode) with
          | Some why, _ -> keep why
          | None, Some why -> keep why
          | None, None -> (
              match loop_problem loops with
              | Some why -> keep why
              | None -> (
                  match st.scratch |> List.assoc_opt fam with
                  | None | Some [] -> keep "no scratch range"
                  | Some (sc :: _) -> (
                      let delta =
                        folded
                          (List.find (fun f -> f.Code_layout.name = sc.sfam.Code_layout.name) st.fs)
                            .Code_layout.lo
                      in
                      try
                        if delta = Lit 0 then stop "the scratch family starts at wire 0";
                        check_scratch st ~home sc;
                        let span = Array.sub stmts !first (!last - !first + 1) in
                        let span' =
                          Array.map (fun s -> rewrite_span st ~home loops ~cold ~scratch:sc s) span
                        in
                        (* consumed? *)
                        let ends_with_measure =
                          let final = last_stmt stmts.(!last) in
                          let z_of_cold binders (x : pfactor) =
                            x.reg = Q && x.kind = Z && rel_wire loops binders x.qubit cold = `Same
                          in
                          match final with
                          | MeasP ([ f ], _) -> z_of_cold [] f
                          | Meas (q, _) -> rel_wire loops [] q cold = `Same
                          | Call (h, args, MapId) -> (
                              match Hashtbl.find_opt st.sm.table h with
                              | Some g when List.length g.gparams = List.length args -> (
                                  let env = List.combine g.gparams args in
                                  match last_stmt g.gbody with
                                  | MeasP ([ f ], _) ->
                                      z_of_cold [] { f with qubit = folded (subst_g env f.qubit) }
                                  | Meas (q, _) -> rel_wire loops [] (folded (subst_g env q)) cold = `Same
                                  | _ -> false)
                              | _ -> false)
                          | _ -> false
                        in
                        let later_clear =
                          let ok = ref true in
                          for i = !last + 1 to n - 1 do
                            match accs.(i) with
                            | Some l ->
                                List.iter
                                  (fun (a : access) ->
                                    match cold_of a with
                                    | `Hot -> ()
                                    | _ ->
                                        if rel_wire loops a.binders (folded a.wire) cold <> `Diff then
                                          ok := false)
                                  l
                            | None -> ok := false
                          done;
                          !ok
                        in
                        let monotone = List.for_all (fun l -> monotone_in l cold) loops in
                        let consumed = ends_with_measure && later_clear && monotone in
                        let per = if consumed then 3 else 6 in
                        let count, trip = trips loops in
                        let base = idx (Add (st.next, Mul (Lit per, trip))) in
                        let scratch = folded sc.slo in
                        let move_out =
                          seq_all
                            [
                              Ppm_transfer.split_z_at ~source:cold ~destination:scratch ~record:base;
                              Ppm_transfer.erase_z_branch_at ~source:scratch ~destination:cold
                                ~record:(idx (Add (base, Lit 2)));
                            ]
                        in
                        let move_back =
                          seq_all
                            [
                              Ppm_transfer.split_z_at ~source:scratch ~destination:cold
                                ~record:(idx (Add (base, Lit 3)));
                              Ppm_transfer.erase_z_branch_at ~source:cold ~destination:scratch
                                ~record:(idx (Add (base, Lit 5)));
                            ]
                        in
                        let replacement =
                          flatten move_out @ Array.to_list span' @ if consumed then [] else flatten move_back
                        in
                        st.generated <-
                          flatten move_out @ (if consumed then [] else flatten move_back) @ st.generated;
                        let added = idx (Mul (Lit per, count)) in
                        (* the program's record count cannot name a gadget's formal: bound it by the
                        largest closed actual over the call sites *)
                        let added =
                          match home with
                          | None -> added
                          | Some g ->
                              let formals = (Hashtbl.find st.sm.table g).gparams in
                              let env =
                                List.filter_map
                                  (fun p ->
                                    if mentions p added then Some (p, Site_facts.formal_max st.file g p)
                                    else None)
                                  formals
                              in
                              if List.exists (fun (_, v) -> v = None) env then
                                stop
                                  "the record count mentions a formal of `%s` with no closed actual at its \
                                   call sites"
                                  g
                              else idx (subst_g (List.map (fun (p, v) -> (p, Lit (Option.get v))) env) added)
                        in
                        st.next <- idx (Add (st.next, added));
                        st.added <- idx (Add (st.added, added));
                        st.report.rewritten <- st.report.rewritten + 1;
                        st.report.records <- st.report.records @ [ added ];
                        note st
                          "candidate %s: moved to scratch wire %s, %d statements, %s, records c[%s .. +%d)%s"
                          what (pp scratch)
                          (!last - !first + 1)
                          (if consumed then "consumed (no move back)" else "moved back")
                          (pp base) per
                          (if loops = [] then "" else " per trip");
                        if consumed then
                          st.report.obligations <-
                            st.report.obligations
                            @ [
                                Printf.sprintf
                                  "cold wire %s is not read after its consumption in %s (callers are not \
                                   checked)"
                                  (pp cold) where;
                              ];
                        (* splice: the span is replaced; later keys see the new statements as untouched *)
                        let before = Array.sub stmts 0 !first
                        and after = Array.sub stmts (!last + 1) (n - !last - 1) in
                        result := Array.concat [ before; Array.of_list replacement; after ];
                        true
                      with Stop why -> keep why))))
      !keys
  in
  (!result, progressed)

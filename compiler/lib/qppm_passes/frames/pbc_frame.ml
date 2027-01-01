(* Compile-time Clifford frames over the existing QPPM syntax. The input is
   produced by P6: the outcome records inside an emitted quarter gadget are
   private allocation records, not observable source outputs. This pass is not
   an admission procedure for arbitrary hand-authored quarter-like text.

   Invariant: original prefix = frame after emitted prefix, modulo the private
   quarter outcomes and global phase. Frames are materialized at an unresolved
   alias, call or structured boundary; they are never silently dropped. The
   signed Pauli arithmetic is the shared Surgery_algebra implementation.
   FrameConjugation.lean proves the matrix identities, not this traversal. *)

open Gexpr
open Qppm_ast
open Frame_quarters
open Frame_choices
open Frame_idioms

(* [import]: the frame a call leaves, newest first, in the caller's terms, for a callee that exports one
   (`frame-contracts`); [export]: receives the body's final frame instead of materializing it. Moving a callee's
   trailing quarters to just after each of its calls is the same program; the quarters are then carried by the
   caller, absorbed into its later measurements or cancelled, and a caller that would materialize one raises
   [Import_failed]. *)
(* [entry] (`frame-entries`): at a call that an incoming frame would otherwise be materialized before, a copy of the
   callee conjugated by that frame, and the frame the call then leaves (the copy's exit frame), or None; [initial]:
   the frame the body starts with (a copy's entry frame, its quarters marked as imported). *)
let apply_generated ?(distinct = []) ?(bounds = []) ?rotation_calls ?call_transport
    ?(discard_final_quantum = false) ?(unroll = 0) ?(import = fun (_ : ast) -> (None : quarter list option))
    ?export ?(entry = fun (_ : ast) (_ : quarter list) -> (None : (ast * quarter list) option))
    ?(initial = []) ?(frame_loops = false) ?(families = false) body =
  let report = ref empty_report in
  (* a copy's pass runs inside its caller's (`frame-entries`): the caller's count resumes after it *)
  let outer_splits = !split_count in
  split_count := 0;
  let boundary name =
    report :=
      {
        !report with
        boundaries =
          (name, 1 + Option.value ~default:0 (List.assoc_opt name !report.boundaries))
          :: List.remove_assoc name !report.boundaries;
      }
  in
  (* A frame of plain quarters as the fewest quarters and Pauli frames (P3's merger); a family as a loop of its
     quarters over its index, a selection as its arms under the selector, each at its own place in time. *)
  let rec flush distinct bounds why frame =
    if frame = [] then Nop
    else if List.for_all plain frame then flush_plain distinct bounds why frame
    else begin
      boundary why;
      let rec segments acc = function
        | [] -> acc
        | q :: _ as frame when plain q ->
            let run, rest =
              let rec go r = function x :: xs when plain x -> go (x :: r) xs | xs -> (List.rev r, xs) in
              go [] frame
            in
            segments (`Plain run :: acc) rest
        | frame ->
            let group, rest = take_group frame in
            segments (`Group group :: acc) rest
      in
      let originals group =
        seq_all
          (List.rev_map
             (fun q ->
               (match imported_from q.original with
               | Some callee -> raise (Import_failed callee)
               | None -> ());
               q.original)
             group)
      in
      let emitted =
        List.map
          (function
            | `Plain run -> flush_plain distinct bounds why run
            | `Group (q :: _ as group) -> (
                report := { !report with materialized = !report.materialized + List.length group };
                match q.ctx with
                | Fam { fv; flo; fhi; _ } -> ForRange (fv, flo, fhi, originals group)
                | Sel { sel; sid; _ } -> (
                    let arm a =
                      List.filter
                        (fun x -> match x.ctx with Sel s -> s.sid = sid && s.arm = a | _ -> false)
                        group
                    in
                    let side a =
                      let quarters = arm a in
                      report := { !report with materialized = !report.materialized - List.length quarters };
                      flush_plain distinct bounds why (List.map (fun x -> { x with ctx = Plain }) quarters)
                    in
                    match sel with
                    | Index g -> Ite (g, side true, side false)
                    | Record c -> seq_all [ cond c (side true); cond_not c (side false) ])
                | Plain -> assert false)
            | `Group [] -> Nop)
          (segments [] frame)
      in
      seq_all emitted
    end
  and flush_plain distinct bounds why frame =
    if frame = [] then Nop
    else begin
      (* Transport can make previously separated quarter rotations adjacent.
         Reuse P3's exact Clifford merger before emitting the boundary: depth
         one is an ordinary Pauli frame and depth zero is only global phase.
         Unmerged quarters keep their original private ancilla/record slots. *)
      let merged =
        match pauli_frame ~distinct ~bounds frame with
        | Some [] -> []
        | Some raxis -> [ { rneg = false; rexp = Lit 1; raxis } ]
        | None -> Ppmc.merge_cliffords distinct (List.rev_map (fun q -> q.rotation) frame)
      in
      let quarters = ref 0 and unused = ref (List.rev frame) in
      let rec consume r = function
        | [] -> refuse "Clifford merger introduced an unknown quarter"
        | q :: rest when q.rotation = r ->
            (match imported_from q.original with
            | Some callee ->
                note ("flush: " ^ callee ^ " at " ^ why);
                raise (Import_failed callee)
            | None -> ());
            (q.original, rest)
        | q :: rest ->
            let original, rest = consume r rest in
            (original, q :: rest)
      in
      let emitted =
        List.map
          (fun r ->
            match r.rexp with
            | Lit 0 -> Nop
            | Lit 1 -> FrameP r.raxis
            | Lit 2 ->
                incr quarters;
                let original, rest = consume r !unused in
                unused := rest;
                original
            | _ -> refuse "Clifford merger left the quarter/Pauli domain")
          merged
      in
      boundary why;
      report :=
        {
          !report with
          materialized = !report.materialized + !quarters;
          cancelled = !report.cancelled + List.length frame - !quarters;
        };
      seq_all emitted
    end
  in
  let rec nested distinct bounds outside in_loop = function
    | Cond (s, b) -> Cond (s, region distinct bounds outside in_loop false b)
    | CondNot (s, b) -> CondNot (s, region distinct bounds outside in_loop false b)
    | Ite (g, a, b) when decided bounds g <> None ->
        region distinct bounds outside in_loop false (if decided bounds g = Some true then a else b)
    | Ite (g, a, b) ->
        Ite
          ( g,
            region distinct (branch_bounds bounds g true) outside in_loop false a,
            region distinct (branch_bounds bounds g false) outside in_loop false b )
    | ForRange (v, l, h, b) ->
        ForRange (v, l, h, region (unshadowed distinct v) (loop_bounds bounds v l h) outside true false b)
    | ForRangeH (v, l, h, b) ->
        ForRangeH (v, l, h, region (unshadowed distinct v) (loop_bounds bounds v l h) outside true false b)
    | ForRangeDown (v, h, b) ->
        ForRangeDown
          (v, h, region (unshadowed distinct v) (loop_bounds bounds v (Lit 0) h) outside true false b)
    | Embed (e, b) -> Embed (e, region distinct bounds outside in_loop false b)
    | p -> p
  and region ?(top = false) ?(init = []) ?exit distinct bounds outside in_loop discard p =
    (* Normalize at the actual scope boundary. Recognizers return suffixes of
       this right-associated spine; rebuilding every suffix retains quadratic
       copies when nested regions keep their surrounding liveness context. *)
    let rec run frame acc p =
      (* Literal private records can be observed by a different branch on a
         later loop trip. This narrow rewrite does not establish loop liveness. *)
      match
        if frame = [] && not in_loop then corrected_x_cx ~distinct ~bounds ~outside:(acc @ outside) p
        else None
      with
      | Some (prefix, rest) ->
          report := { !report with absorbed = !report.absorbed + 3; cancelled = !report.cancelled + 3 };
          run [] (nested distinct bounds ((rest :: acc) @ outside) in_loop prefix :: acc) rest
      | None -> (
          let head, rest = match p with App (a, rest) -> (a, rest) | a -> (a, Nop) in
          match
            match head with
            | Ite (g, a, b) -> Option.map (fun arm -> if arm then a else b) (decided bounds g)
            | _ -> None
          with
          | Some live -> run frame acc (Passes.flat (seq_all [ live; rest ]))
          | None -> (
              match if families then piecewise head else None with
              | Some pieces ->
                  report :=
                    {
                      !report with
                      boundaries =
                        ( "loop split by piece",
                          1
                          + Option.value ~default:0 (List.assoc_opt "loop split by piece" !report.boundaries)
                        )
                        :: List.remove_assoc "loop split by piece" !report.boundaries;
                    };
                  run frame acc (Passes.flat (seq_all (pieces @ [ rest ])))
              | None -> (
                  match if families then family_or_select distinct bounds outside frame head else None with
                  | Some (emitted, after) -> run after (emitted :: acc) rest
                  | None -> (
                      match if frame_loops then loop_or_join distinct bounds outside frame head else None with
                      | Some (emitted, after) -> run after (emitted :: acc) rest
                      | None -> (
                          match unroll_loop unroll head with
                          | Some trips ->
                              report :=
                                {
                                  !report with
                                  boundaries =
                                    ( "loop written out",
                                      1
                                      + Option.value ~default:0
                                          (List.assoc_opt "loop written out" !report.boundaries) )
                                    :: List.remove_assoc "loop written out" !report.boundaries;
                                };
                              run frame acc (Passes.flat (seq_all (trips @ [ rest ])))
                          | None -> (
                              match take_quarter p with
                              | Some (q, rest) ->
                                  report := { !report with absorbed = !report.absorbed + 1 };
                                  let frame = q :: frame in
                                  if identity ~distinct ~bounds frame then begin
                                    report :=
                                      { !report with cancelled = !report.cancelled + List.length frame };
                                    run [] acc rest
                                  end
                                  else run frame acc rest
                              | None -> (
                                  match p with
                                  | Nop ->
                                      let tail =
                                        match exit with
                                        | Some r ->
                                            r := frame;
                                            Nop
                                        | None -> (
                                            if discard then Nop
                                            else
                                              match export with
                                              | Some r when top && not (record_selected frame) ->
                                                  r := frame;
                                                  Nop
                                              | Some r when top -> (
                                                  match export_split distinct bounds frame with
                                                  | Some (emitted, exported) ->
                                                      r := exported;
                                                      emitted
                                                  | None -> flush distinct bounds "region exit" frame)
                                              | _ -> flush distinct bounds "region exit" frame)
                                      in
                                      seq_all (List.rev (tail :: acc))
                                  | App (a, rest) -> step frame acc a rest
                                  | a -> step frame acc a Nop)))))))
    and step frame acc a rest =
      match match a with Call _ -> import a | _ -> None with
      | Some imported -> (
          (* the incoming frame is materialized before the call, as at any call boundary, unless the call
             transports it; the callee's exported frame is newer than it *)
          try
            if frame = [] then raise (Refused "nothing to transport");
            let translated = fixed ?rotation_calls ?call_transport ~distinct ~bounds frame a in
            run (imported @ frame) (translated :: acc) rest
          with Refused why -> (
            match if frame = [] then None else entry a frame with
            | Some (copy, after) -> run after (copy :: acc) rest
            | None ->
                let materialized = flush distinct bounds why frame in
                run imported (a :: materialized :: acc) rest))
      | None -> (
          if frame = [] then run [] (nested distinct bounds ((rest :: acc) @ outside) in_loop a :: acc) rest
          else
            try
              if rewrites_selector bounds frame a then refuse "a selected frame's record is written again";
              let translated = fixed ?rotation_calls ?call_transport ~distinct ~bounds frame a in
              (match a with
              | Meas _ | MeasP _ -> (
                  report := { !report with conjugated_measurements = !report.conjugated_measurements + 1 };
                  match translated with
                  | App _ -> report := { !report with signed_measurements = !report.signed_measurements + 1 }
                  | _ -> ())
              | _ -> ());
              run frame (translated :: acc) rest
            with Refused why -> (
              match match a with Call _ -> entry a frame | _ -> None with
              | Some (copy, after) -> run after (copy :: acc) rest
              | None ->
                  let materialized = flush distinct bounds why frame in
                  run []
                    (nested distinct bounds ((rest :: acc) @ outside) in_loop a :: materialized :: acc)
                    rest))
    in
    run (if top then initial else init) [] (Passes.flat p)
  (* `frame-families` (C-frame).  A loop whose trip leaves a Clifford C(v) on wires b + v of the data register
     (affine in the index, coefficient one), whose trips commute (their wires are disjoint, or every axis is Z) and
     whose other operations commute with the trips before them, carries the product of its trips as one family; the
     loop keeps its other operations.  A join whose arms leave different frames carries them as a selected frame on
     its classical selector (an index predicate, or the record of a `when`).  The incoming frame is first read
     through the head; any refusal leaves the head as without the option. *)
  (* An export whose frame holds record-selected quarters (a call's records are private): those are materialized at
     the exit, each moved before the older quarters that are exported, so conjugated forward through them (O S O^dag,
     read as the frame O^dag); the rest is exported.  None when a conjugation is refused. *)
  and export_split distinct bounds frame =
    let invert l =
      List.rev_map (fun q -> { q with rotation = { q.rotation with rneg = not q.rotation.rneg } }) l
    in
    let record_sel q = match q.ctx with Sel { sel = Record _; _ } -> true | _ -> false in
    try
      let rec go older emitted = function
        | [] -> Some (seq_all (List.rev emitted), older)
        | q :: _ as l when record_sel q ->
            let sid = match q.ctx with Sel x -> x.sid | _ -> -1 in
            let group, rest =
              let rec take acc = function
                | x :: xs when match x.ctx with Sel y -> y.sid = sid | _ -> false -> take (x :: acc) xs
                | xs -> (List.rev acc, xs)
              in
              take [] l
            in
            let through = invert older in
            let moved =
              List.map
                (fun x ->
                  let negative, raxis = conjugate ~distinct ~bounds through x.rotation.raxis in
                  {
                    x with
                    rotation = { x.rotation with raxis; rneg = x.rotation.rneg <> negative };
                    original = fixed ~distinct ~bounds through x.original;
                  })
                group
            in
            (* [group] is oldest first; [flush] reads newest first *)
            go older (flush distinct bounds "record selection at an export" (List.rev moved) :: emitted) rest
        | q :: rest -> go (q :: older) emitted rest
      in
      go [] [] (List.rev frame)
    with Refused _ | Split _ -> None
  and family_or_select distinct bounds outside frame head =
    let saved = !report in
    let refuse_family why =
      note ("family: " ^ why);
      raise Exit
    in
    let sub d b body =
      let r = ref [] in
      let out = region ~exit:r d b outside true false body in
      (out, !r)
    in
    try
      let head =
        if frame = [] then head else fixed ?rotation_calls ?call_transport ~distinct ~bounds frame head
      in
      let family v lo hi body rebuild =
        let d = unshadowed distinct v and b = loop_bounds bounds v lo hi in
        let body', c = sub d b body in
        if c = [] then refuse_family "the trip leaves no frame";
        if not (List.for_all plain c) then refuse_family "the trip leaves a family or a selection";
        let key e = try Some (Gexpr.norm (Gexpr.fold (Gexpr.of_gexpr e))) with Gexpr.Refused _ -> None in
        let affine (f : pfactor) =
          f.reg = Q && f.sel = None && Prog.mentions_e v f.qubit
          &&
          let base = canonical (Grid_layers.subst v (Lit 0) f.qubit) in
          match (key (Add (base, Var v)), key f.qubit) with Some x, Some y -> x = y | _ -> false
        in
        if not (List.for_all (fun q -> List.for_all affine q.rotation.raxis) c) then
          refuse_family "a wire is not b + v";
        let bases = family_bases v c in
        let diagonal =
          List.for_all (fun q -> List.for_all (fun (f : pfactor) -> f.kind = Z) q.rotation.raxis) c
        in
        let le a c' = try Nat_inequality.le ~hyps:b ~monus:true a c' with Gexpr.Refused _ -> false in
        let span = Sub (hi, lo) in
        let disjoint =
          List.for_all
            (fun b1 ->
              List.for_all (fun b2 -> b1 = b2 || le (Add (b1, span)) b2 || le (Add (b2, span)) b1) bases)
            bases
        in
        if not (diagonal || disjoint) then refuse_family "trips neither disjoint nor diagonal";
        (* the trip's other operations, at their facts, commute with every earlier trip *)
        let rec ops bnds = function
          | Nop | ParityC _ | PrepMagic _ -> []
          | App (x, y) -> ops bnds x @ ops bnds y
          | Cond (_, x) | CondNot (_, x) -> ops bnds x
          | Ite (g, x, y) -> ops (branch_bounds bnds g true) x @ ops (branch_bounds bnds g false) y
          | ForRange (w, l, h, x) | ForRangeH (w, l, h, x) ->
              if w = v then raise Exit else ops (loop_bounds bnds w l h) x
          | ForRangeDown (w, h, x) -> if w = v then raise Exit else ops (loop_bounds bnds w (Lit 0) h) x
          | MeasP (fs, _) | FrameP fs | FrameC fs -> List.map (fun f -> (f, bnds)) fs
          | Meas (x, _) -> [ (Ppmc.zq x, bnds) ]
          | PpmRot r -> List.map (fun f -> (f, bnds)) r.paxis
          | Rot r -> List.map (fun f -> (f, bnds)) r.raxis
          | Call _ | Embed _ | Gate _ -> raise Exit
        in
        List.iter
          (fun ((f : pfactor), bnds) ->
            if f.reg = Q then
              List.iter
                (fun base ->
                  match member ~bounds:bnds base lo (Var v) f.qubit with
                  | Out -> ()
                  | _ when diagonal && f.kind = Z -> ()
                  | _ -> refuse_family "an operation of a trip may not commute with the trips before it")
                bases)
          (ops b body');
        let fid = next_group () in
        let fv = Printf.sprintf "pbcFam%d" fid in
        let renamed q =
          {
            rotation =
              { q.rotation with raxis = List.map (Grid_layers.subst_factor v (Var fv)) q.rotation.raxis };
            original = Grid_layers.subst_ast v (Var fv) q.original;
            ctx = Fam { fv; flo = lo; fhi = hi; fid };
          }
        in
        report := { !report with families = !report.families + 1 };
        (* a loop whose every operation joined the family is gone *)
        Some ((if Passes.flat body' = Nop then Nop else rebuild body'), List.map renamed c @ frame)
      in
      let selection sel arm_a arm_b rebuild =
        if arm_a = [] && arm_b = [] then raise Exit;
        if not (List.for_all plain arm_a && List.for_all plain arm_b) then raise Exit;
        let sid = next_group () in
        let tag arm l = List.map (fun q -> { q with ctx = Sel { sel; arm; sid } }) l in
        report := { !report with selections = !report.selections + 1 };
        Some (rebuild, tag true arm_a @ tag false arm_b @ frame)
      in
      match head with
      | ForRange (v, lo, hi, body) -> family v lo hi body (fun b -> ForRange (v, lo, hi, b))
      | ForRangeDown (v, hi, body) -> family v (Lit 0) hi body (fun b -> ForRangeDown (v, hi, b))
      | Ite (g, a, b) ->
          let a', ca = sub distinct (branch_bounds bounds g true) a
          and b', cb = sub distinct (branch_bounds bounds g false) b in
          selection (Index g) ca cb (Ite (g, a', b'))
      | Cond (c, b) ->
          let b', cb = sub distinct bounds b in
          selection (Record c) cb [] (cond c b')
      | CondNot (c, b) ->
          let b', cb = sub distinct bounds b in
          selection (Record c) [] cb (cond_not c b')
      | _ -> None
    with
    | Exit ->
        report := saved;
        None
    | (Refused _ | Import_failed _ | Grid_layers.Unsupported _) as e ->
        note ("family: " ^ Printexc.to_string e);
        report := saved;
        None
  (* `frame-loops` (C-frame).  A loop whose body leaves the frame C (its trailing quarters, which do
     not read the index) of order m modulo nothing (C^m the identity, signed; m <= 8, found by composing) carries the
     frame C^k.F into trip k: the body becomes a choice on (v - lo) mod m, arm r the body conjugated by C^r.F, each
     arm checked to leave C^(r+1).F.  The frame after the loop is C^(n mod m).F when the trip count n is a number,
     its quarters' capsules taken at the first trip's private slots (free once the loop is over); otherwise it is
     materialized by a choice on n mod m.  A join whose arms leave the same frame carries it past the join; arms
     that differ each materialize their own.  Any refusal leaves the loop or the join as without the option. *)
  and loop_or_join distinct bounds outside frame head =
    let saved = !report in
    let inverse l =
      List.rev_map (fun q -> { q with rotation = { q.rotation with rneg = not q.rotation.rneg } }) l
    in
    let same a b = identity ~distinct ~bounds (inverse b @ a) in
    let power c k = List.concat (List.init k (fun _ -> c)) in
    let chain sel arms =
      let rec go r = function
        | [] -> Nop
        | [ a ] -> a
        | a :: more -> Ite (PIsZero (if r = 0 then sel else Sub (sel, Lit r)), a, go (r + 1) more)
      in
      go 0 arms
    in
    let marked l = List.map (fun q -> { q with original = import_marker "frame-loop" }) l in
    let sub ?(init = []) d b body =
      let r = ref [] in
      let out = region ~init ~exit:r d b outside true false body in
      (out, !r)
    in
    try
      match head with
      | ForRange (v, lo, hi, body) -> (
          if List.exists (fun q -> List.exists (fun f -> Prog.mentions_e v f.qubit) q.rotation.raxis) frame
          then raise Exit;
          let d = unshadowed distinct v and b = loop_bounds bounds v lo hi in
          let _, c = sub d b body in
          if
            c = []
            || List.exists (fun q -> List.exists (fun f -> Prog.mentions_e v f.qubit) q.rotation.raxis) c
          then raise Exit;
          let rec order k =
            if k > 8 then raise Exit else if identity ~distinct ~bounds (power c k) then k else order (k + 1)
          in
          let m = order 1 in
          if m = 1 then raise Exit;
          (* the pass that found C counted nothing that stays *)
          report := saved;
          let arms =
            List.init m (fun r ->
                let out, leaves = sub ~init:(marked (power c r @ frame)) d b body in
                if not (same leaves (power c (r + 1) @ frame)) then raise Exit;
                out)
          in
          let loop = ForRange (v, lo, hi, chain (Mod (Sub (Var v, lo), Lit m)) arms) in
          let first = List.map (fun q -> { q with original = Grid_layers.subst_ast v lo q.original }) c in
          report :=
            {
              !report with
              boundaries =
                ( "loop frame carried",
                  1 + Option.value ~default:0 (List.assoc_opt "loop frame carried" !report.boundaries) )
                :: List.remove_assoc "loop frame carried" !report.boundaries;
            };
          match canonical (Sub (hi, lo)) with
          | Lit n -> Some (loop, power first (n mod m) @ frame)
          | n ->
              let exits = List.init m (fun r -> flush distinct bounds "loop exit" (power first r @ frame)) in
              Some (seq_all [ loop; chain (Mod (n, Lit m)) exits ], []))
      | Ite (g, a, b) ->
          let a', ea = sub ~init:frame distinct (branch_bounds bounds g true) a
          and b', eb = sub ~init:frame distinct (branch_bounds bounds g false) b in
          if ea = [] && eb = [] && frame = [] then (
            report := saved;
            raise Exit);
          if same ea eb then Some (Ite (g, a', b'), ea)
          else (
            report := saved;
            let a' = region ~init:frame distinct (branch_bounds bounds g true) outside false false a
            and b' = region ~init:frame distinct (branch_bounds bounds g false) outside false false b in
            Some (Ite (g, a', b'), []))
      | Cond (sc, b) | CondNot (sc, b) ->
          let b', eb = sub ~init:frame distinct bounds b in
          let rebuild x = match head with Cond _ -> Cond (sc, x) | _ -> CondNot (sc, x) in
          if eb = [] && frame = [] then (
            report := saved;
            raise Exit);
          if same eb frame then Some (rebuild b', frame)
          else (
            report := saved;
            raise Exit)
      | _ -> None
    with Exit | Refused _ | Import_failed _ | Grid_layers.Unsupported _ ->
      report := saved;
      None
  in
  let outer_prune = !prune_dead in
  prune_dead := families;
  let result =
    Fun.protect
      ~finally:(fun () ->
        split_count := outer_splits + !split_count;
        prune_dead := outer_prune)
      (fun () ->
        let result = region ~top:true distinct bounds [] false discard_final_quantum body in
        (result, { !report with splits = !split_count }))
  in
  result

(* This is a syntactic remainder inventory, not a gate-count estimate. A strict
   PSSPC consumer must refuse any data quarter that remains, including adaptive
   corrections. The default retains the existing all-Q scope; include_mixed
   also counts Q/Anc axes touching data, never pure ancilla synthesis. *)
let data_quarters ?(include_mixed = false) body =
  let rec count body = spine (Passes.flat body)
  and spine body =
    match take_quarter ~data_only:(not include_mixed) body with
    | Some (q, rest) -> (if List.exists (fun f -> f.reg = Q) q.rotation.raxis then 1 else 0) + spine rest
    | None -> (
        match body with
        | App (a, b) -> count a + spine b
        | Ite (_, a, b) -> count a + count b
        | Cond (_, b)
        | CondNot (_, b)
        | ForRange (_, _, _, b)
        | ForRangeH (_, _, _, b)
        | ForRangeDown (_, _, b)
        | Embed (_, b) ->
            count b
        | _ -> 0)
  in
  count body

(* Frames across gadgets (`frame-contracts`, `frame-entries`), one implementation for every user of this pass

   [frame-contracts]: every gadget tries to export the frame it leaves; a caller reads it after the call, through the
   call's arguments, instead of the gadget materializing it at its exit.  A callee whose frame a caller would have to
   materialize stops exporting ([Import_failed]), and so does one whose exported frame has no fixed point within
   eight passes (a recursion that keeps widening it).  The pass kept is one whose imports are exactly the frames its
   exporters leave.  [frame-entries]: a gadget called under an incoming frame F gets a copy conjugated by F, keyed by
   F pulled back to its formals (a wire that is exactly one argument as the call maps it; a family's base and range
   likewise), at most [entry_cap] copies a gadget; the copy starts with F, marked as imported, and exports its exit
   frame, which the call then leaves.  A copy that would materialize F, a frame that does not pull back, a callee
   past its cap, or a copy already being built (a recursion) is refused: F is materialized before the call. *)

(* What one body's pass reads to carry frames across its calls. *)
type crossing = {
  import : ast -> quarter list option;
  entry : ast -> quarter list -> (ast * quarter list) option;
}

type across_result = {
  bodies : ast list; (* the bodies given, in order *)
  copies : gadget list; (* `frame-entries` copies, in the order made *)
  exports : (string * int) list; (* gadgets exporting their exit frame, its quarters *)
  copy_of : (string * string) list; (* each copy and the gadget it conjugates *)
}

(* A frame's key for the copy table: its rotations and contexts with family binders and group ids numbered in order *)
let frame_key (frame : quarter list) =
  let ids = Hashtbl.create 4 in
  let id k =
    match Hashtbl.find_opt ids k with
    | Some n -> n
    | None ->
        let n = Hashtbl.length ids in
        Hashtbl.add ids k n;
        n
  in
  Marshal.to_string
    (List.map
       (fun q ->
         match q.ctx with
         | Plain -> (q.rotation, `Plain)
         | Fam f ->
             let n = id (`F f.fid) in
             ( {
                 q.rotation with
                 raxis =
                   List.map (Grid_layers.subst_factor f.fv (Var ("f" ^ string_of_int n))) q.rotation.raxis;
               },
               `Fam (n, f.flo, f.fhi) )
         | Sel s -> (q.rotation, `Sel (id (`S s.sid), s.arm, s.sel)))
       frame)
    []

let across ~contracts ~entries ?(entry_cap = 4) ~(gadgets : gadget list)
    ~(pass :
       name:string ->
       copy:bool ->
       crossing:crossing option ->
       export:quarter list ref option ->
       initial:quarter list ->
       ast ->
       ast) (bodies : (string * ast) list) : across_result =
  let entries = ref entries in
  let formals = List.map (fun g -> (g.gname, g.gparams)) gadgets in
  let body_of n = List.find_opt (fun g -> g.gname = n) gadgets in
  let exports : (string, quarter list) Hashtbl.t = Hashtbl.create 8
  and exporting : (string, unit) Hashtbl.t = Hashtbl.create 8
  and produced : (string, quarter list) Hashtbl.t = Hashtbl.create 8
  and copies : (string * string, string * quarter list) Hashtbl.t = Hashtbl.create 8
  and copy_count : (string, int) Hashtbl.t = Hashtbl.create 8
  and building : (string * string, unit) Hashtbl.t = Hashtbl.create 8
  and copy_gadgets = ref [] in
  (* copies whose exit frame a caller had to materialize: not made again *)
  let refused : (string * string, unit) Hashtbl.t = Hashtbl.create 8 in
  let shift m e = match m with MapId -> e | MapShift d -> Add (e, d) in
  let import = function
    | Call (n, args, m) when Hashtbl.mem exports n ->
        let ps = List.assoc n formals in
        if List.length ps <> List.length args then None
        else
          let at e = List.fold_left2 (fun e p a -> Grid_layers.subst p a e) e ps args in
          Some
            (List.map
               (fun q ->
                 { (map_quarter ~wire:(fun e -> shift m (at e)) ~index:at q) with original = import_marker n })
               (Hashtbl.find exports n))
    | _ -> None
  in
  let rec entry a (frame : quarter list) =
    if (not (contracts && !entries)) || record_selected frame then None
    else
      match a with
      | Call (n, args, m) -> (
          match body_of n with
          | None -> None
          | Some g when List.length g.gparams <> List.length args -> None
          | Some g -> (
              let pairs = List.combine g.gparams args in
              let same a b =
                try Gexpr.(fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0)
                with Gexpr.Refused _ -> false
              in
              (* an expression of the caller as one of the callee's formals, or a number *)
              let index e =
                if Prog.closed_e e then Some e
                else
                  match List.filter (fun (_, a) -> same e a) pairs with
                  | (p, _) :: _ -> Some (Var p)
                  | [] -> None
              in
              (* a data wire as the callee names it: one of its arguments, or under the identity map a number, which
              names the same qubit in the callee *)
              let literal e = m = MapId && Prog.closed_e e in
              let wire fv e =
                match List.filter (fun (_, a) -> same e (shift m a)) pairs with
                | (p, _) :: _ -> Some (Var p)
                | [] when literal e -> Some e
                | [] -> (
                    match fv with
                    | Some v when Prog.mentions_e v e -> (
                        let base = canonical (Grid_layers.subst v (Lit 0) e) in
                        if not (same e (Add (base, Var v))) then None
                        else if literal base then Some e
                        else
                          match List.filter (fun (_, a) -> same base (shift m a)) pairs with
                          | (p, _) :: _ -> Some (Add (Var p, Var v))
                          | _ -> None)
                    | _ -> None)
              in
              let pull q =
                let fv = match q.ctx with Fam f -> Some f.fv | _ -> None in
                let axis =
                  List.map
                    (fun (f : pfactor) ->
                      if f.reg <> Q || f.sel <> None then None
                      else Option.map (fun qubit -> { f with qubit }) (wire fv f.qubit))
                    q.rotation.raxis
                in
                if List.mem None axis then None
                else
                  let ctx =
                    match q.ctx with
                    | Plain -> Some Plain
                    | Fam f -> (
                        match (index f.flo, index f.fhi) with
                        | Some flo, Some fhi -> Some (Fam { f with flo; fhi })
                        | _ -> None)
                    | Sel ({ sel = Index g; _ } as x) ->
                        let p =
                          match g with
                          | PIsZero e -> Option.map (fun e -> PIsZero e) (index e)
                          | PNonzero e -> Option.map (fun e -> PNonzero e) (index e)
                          | PTestBit (a, b) -> (
                              match (index a, index b) with
                              | Some a, Some b -> Some (PTestBit (a, b))
                              | _ -> None)
                        in
                        Option.map (fun g -> Sel { x with sel = Index g }) p
                    | Sel _ -> None
                  in
                  Option.map
                    (fun ctx ->
                      {
                        rotation = { q.rotation with raxis = List.map Option.get axis };
                        original = import_marker ("entry:" ^ n);
                        ctx;
                      })
                    ctx
              in
              let pulled = List.map pull frame in
              if List.mem None pulled then None
              else
                let pulled = List.map Option.get pulled in
                let key = frame_key pulled in
                let at e = List.fold_left2 (fun e p a -> Grid_layers.subst p a e) e g.gparams args in
                let back copy exit =
                  List.map
                    (fun q ->
                      {
                        (map_quarter ~wire:(fun e -> shift m (at e)) ~index:at q) with
                        original = import_marker copy;
                      })
                    exit
                in
                if Hashtbl.mem refused (n, key) then None
                else
                  match Hashtbl.find_opt copies (n, key) with
                  | Some (copy, exit) -> Some (Call (copy, args, m), back copy exit)
                  | None ->
                      let made = Option.value ~default:0 (Hashtbl.find_opt copy_count n) in
                      if made >= entry_cap || Hashtbl.mem building (n, key) then None
                      else begin
                        Hashtbl.replace building (n, key) ();
                        let exit = ref [] in
                        let result =
                          try
                            Some
                              (pass ~name:n ~copy:true
                                 ~crossing:(Some { import; entry })
                                 ~export:(Some exit) ~initial:pulled g.gbody)
                          with Import_failed _ | Refused _ -> None
                        in
                        Hashtbl.remove building (n, key);
                        match result with
                        | None -> None
                        | Some out ->
                            let copy = Printf.sprintf "%s__frame%d" n (made + 1) in
                            Hashtbl.replace copy_count n (made + 1);
                            Hashtbl.replace copies (n, key) (copy, !exit);
                            copy_gadgets :=
                              { gname = copy; gparams = g.gparams; gbody = out } :: !copy_gadgets;
                            Some (Call (copy, args, m), back copy !exit)
                      end))
      | _ -> None
  in
  let crossing = if contracts then Some { import; entry } else None in
  let run () =
    Hashtbl.reset produced;
    Hashtbl.reset copies;
    Hashtbl.reset copy_count;
    copy_gadgets := [];
    let out =
      List.map
        (fun (name, body) ->
          let export = if contracts && Hashtbl.mem exporting name then Some (ref []) else None in
          let b = pass ~name ~copy:false ~crossing ~export ~initial:[] body in
          (match export with Some r -> Hashtbl.replace produced name !r | None -> ());
          b)
        bodies
    in
    (out, List.rev !copy_gadgets)
  in
  let bodies, copy_list =
    if not contracts then run ()
    else begin
      List.iter (fun (n, _) -> Hashtbl.replace exporting n ()) formals;
      let rounds = ref 0 in
      let rec settle tries =
        incr rounds;
        (* a bound on the rounds, past which no copy is made and no gadget exports *)
        if !rounds > 64 then (
          entries := false;
          Hashtbl.reset exporting;
          Hashtbl.reset exports);
        match run () with
        | exception Import_failed callee when Hashtbl.mem exporting callee ->
            note ("across: a caller materializes " ^ callee);
            Hashtbl.remove exporting callee;
            Hashtbl.remove exports callee;
            settle tries
        | exception Import_failed callee ->
            note ("across: a caller materializes " ^ callee);
            (* a copy's exit frame: that copy is not made again *)
            (match
               Hashtbl.fold
                 (fun k (c, _) acc -> if "entry:" ^ c = callee || c = callee then Some k else acc)
                 copies None
             with
            | Some k -> Hashtbl.replace refused k ()
            | None -> entries := false);
            settle tries
        | result ->
            let changed =
              Hashtbl.fold
                (fun n () acc ->
                  let now = Option.value ~default:[] (Hashtbl.find_opt produced n) in
                  let before = Option.value ~default:[] (Hashtbl.find_opt exports n) in
                  if
                    List.map (fun q -> (q.rotation, q.ctx)) now
                    = List.map (fun q -> (q.rotation, q.ctx)) before
                  then acc
                  else n :: acc)
                exporting []
            in
            if changed = [] then result
            else if tries >= 8 then (
              List.iter
                (fun n ->
                  Hashtbl.remove exporting n;
                  Hashtbl.remove exports n)
                changed;
              settle 0)
            else (
              List.iter
                (fun n ->
                  match Hashtbl.find_opt produced n with
                  | Some (_ :: _ as f) -> Hashtbl.replace exports n f
                  | _ -> Hashtbl.remove exports n)
                changed;
              settle (tries + 1))
      in
      settle 0
    end
  in
  {
    bodies;
    copies = copy_list;
    exports = Hashtbl.fold (fun n f acc -> if f = [] then acc else (n, List.length f) :: acc) exports [];
    copy_of = Hashtbl.fold (fun (n, _) (copy, _) acc -> (copy, n) :: acc) copies [];
  }

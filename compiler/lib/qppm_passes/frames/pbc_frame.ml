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
open Frame_scope

let conjugated_measurement out report =
  let signed = match out with App _ -> 1 | _ -> 0 in
  {
    report with
    conjugated_measurements = report.conjugated_measurements + 1;
    signed_measurements = report.signed_measurements + signed;
  }

(* A body read with an empty frame at each of its inner regions, which materialize what they leave. *)
let rec nested scope = function
  | Cond (c, b) -> Cond (c, closed scope b)
  | CondNot (c, b) -> CondNot (c, closed scope b)
  | Ite (g, a, b) -> (
      match decided scope.bounds g with
      | Some holds -> closed scope (if holds then a else b)
      | None -> Ite (g, closed (in_arm scope g true) a, closed (in_arm scope g false) b))
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, closed (in_trip scope v lo hi) b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, closed (in_trip scope v lo hi) b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, closed (in_trip scope v (Lit 0) hi) b)
  | Embed (e, b) -> Embed (e, closed scope b)
  | p -> p

and closed scope body = region ~leave:(Frame_flush.flush scope "region exit") scope [] body

(* A region's statements are read in order; [emitted] holds what became of those read, newest first. The body is
   flattened once at the region's start: the recognizers return suffixes of this right-associated spine, and
   flattening every suffix would copy it again for each statement. *)
and region ~leave scope frame body =
  let { pass; distinct; bounds; outside; in_loop } = scope in
  let count change = pass.report <- change pass.report in
  let rec run frame emitted p =
    (* A private record can be read by another branch on a later trip, so the rewrite is not made in a loop: it does
       not establish which records the loop keeps. *)
    match
      if frame = [] && not in_loop then corrected_x_cx ~distinct ~bounds ~outside:(emitted @ outside) p
      else None
    with
    | Some (prefix, rest) ->
        count (fun r -> { r with absorbed = r.absorbed + 3; cancelled = r.cancelled + 3 });
        run [] (nested (beside emitted rest) prefix :: emitted) rest
    | None -> statement frame emitted p
  and beside emitted rest = { scope with outside = (rest :: emitted) @ outside }
  and statement frame emitted p =
    let head, rest = match p with App (head, rest) -> (head, rest) | head -> (head, Nop) in
    let instead parts = run frame emitted (Passes.flat (seq_all (parts @ [ rest ]))) in
    match live_arm head with
    | Some arm -> instead [ arm ]
    | None -> (
        match if pass.families then piecewise head else None with
        | Some pieces ->
            boundary scope "loop split by piece";
            instead pieces
        | None -> (
            match carried frame head with
            | Some (out, after) -> run after (out :: emitted) rest
            | None -> (
                match unroll_loop pass.unroll head with
                | Some trips ->
                    boundary scope "loop written out";
                    instead trips
                | None -> (
                    match take_quarter p with
                    | Some (q, rest) -> absorb (q :: frame) emitted rest
                    | None when p = Nop ->
                        let tail = leave frame in
                        seq_all (List.rev (tail :: emitted))
                    | None -> operation frame emitted head rest))))
  and live_arm = function
    | Ite (g, a, b) -> Option.map (fun holds -> if holds then a else b) (decided bounds g)
    | _ -> None
  and carried frame head =
    match if pass.families then Frame_family.carried region scope frame head else None with
    | None when pass.frame_loops -> Frame_loop.carried region scope frame head
    | found -> found
  and absorb frame emitted rest =
    count (fun r -> { r with absorbed = r.absorbed + 1 });
    if is_identity scope frame then begin
      count (fun r -> { r with cancelled = r.cancelled + List.length frame });
      run [] emitted rest
    end
    else run frame emitted rest
  and operation frame emitted p rest =
    let is_call = match p with Call _ -> true | _ -> false in
    let left_by_call = if is_call then pass.import p else None in
    (* The frame does not pass [p]: a copy of the callee takes it, or it is materialized before [p]. *)
    let blocked why =
      match if is_call && frame <> [] then pass.entry p frame else None with
      | Some (copy, after) -> run after (copy :: emitted) rest
      | None ->
          let before = if frame = [] then emitted else Frame_flush.flush scope why frame :: emitted in
          run (Option.value ~default:[] left_by_call) (nested (beside emitted rest) p :: before) rest
    in
    let translate () =
      if left_by_call = None && rewrites_selector bounds frame p then
        refuse "a selected frame's record is written again";
      through scope frame p
    in
    if frame = [] then blocked "no frame"
    else
      match translate () with
      | exception Refused why -> blocked why
      | out ->
          (match p with Meas _ | MeasP _ -> count (conjugated_measurement out) | _ -> ());
          (* what the callee leaves is newer than the frame *)
          run (Option.value ~default:[] left_by_call @ frame) (out :: emitted) rest
  in
  run frame [] (Passes.flat body)

(** [body] with its unconditional quarter rotations read into later operations, and the report of the pass.

    [import] (`frame-contracts`): the frame a call leaves, newest first, in the caller's terms. Moving a
    callee's trailing quarters to just after each of its calls is the same program; the caller then carries
    them, absorbs them into its later measurements or cancels them, and raises [Import_failed] where it would
    materialize one. [export] receives the body's final frame instead of materializing it. [entry]
    (`frame-entries`): at a call that an incoming frame would otherwise be materialized before, a copy of the
    callee conjugated by that frame, and the frame the call then leaves (the copy's exit frame). [initial]:
    the frame the body starts with (a copy's entry frame, its quarters marked as imported). *)
let apply_generated ?(distinct = []) ?(bounds = []) ?rotation_calls ?call_transport
    ?(discard_final_quantum = false) ?(unroll = 0) ?(import = fun (_ : ast) -> (None : quarter list option))
    ?export ?(entry = fun (_ : ast) (_ : quarter list) -> (None : (ast * quarter list) option))
    ?(initial = []) ?(frame_loops = false) ?(families = false) body =
  let pass =
    { rotation_calls; call_transport; import; entry; unroll; families; frame_loops; report = empty_report }
  in
  let scope = { pass; distinct; bounds; outside = []; in_loop = false } in
  let materialize = Frame_flush.flush scope "region exit" in
  let leave frame =
    match export with
    | _ when discard_final_quantum -> Nop
    | None -> materialize frame
    | Some exported when not (record_selected frame) ->
        exported := frame;
        Nop
    | Some exported -> (
        match Frame_flush.split_export scope frame with
        | Some (emitted, rest) ->
            exported := rest;
            emitted
        | None -> materialize frame)
  in
  (* a copy's pass runs inside its caller's (`frame-entries`): the caller's count resumes after it *)
  let outer_splits = !split_count and outer_prune = !prune_dead in
  split_count := 0;
  prune_dead := families;
  Fun.protect
    ~finally:(fun () ->
      split_count := outer_splits + !split_count;
      prune_dead := outer_prune)
    (fun () ->
      let out = region ~leave scope initial body in
      (out, { pass.report with splits = !split_count }))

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

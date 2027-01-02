(* A frame materialized as operations, where the pass cannot carry it further. *)

open Gexpr
open Qppm_ast
open Frame_quarters
open Frame_choices
open Frame_scope

let materialized scope n =
  let report = scope.pass.report in
  scope.pass.report <- { report with materialized = report.materialized + n }

(* The source operations of a quarter; an imported one has none in this body. *)
let source_of q =
  match imported_from q.original with Some callee -> raise (Import_failed callee) | None -> q.original

(* Transport can make previously separated quarter rotations adjacent. P3's exact Clifford merger runs before the
   boundary is emitted: depth one is an ordinary Pauli frame and depth zero is only global phase. Unmerged quarters
   keep their original private ancilla and record slots. *)
let plain_quarters scope why frame =
  let { distinct; bounds; _ } = scope in
  let merged =
    match pauli_frame ~distinct ~bounds frame with
    | Some [] -> []
    | Some raxis -> [ { rneg = false; rexp = Lit 1; raxis } ]
    | None -> Ppmc.merge_cliffords distinct (List.rev_map (fun q -> q.rotation) frame)
  in
  let quarters = ref 0 and unused = ref (List.rev frame) in
  let rec take rotation = function
    | [] -> refuse "Clifford merger introduced an unknown quarter"
    | q :: rest when q.rotation = rotation -> (q, rest)
    | q :: rest ->
        let found, rest = take rotation rest in
        (found, q :: rest)
  in
  let emit r =
    match r.rexp with
    | Lit 0 -> Nop
    | Lit 1 -> FrameP r.raxis
    | Lit 2 -> (
        let q, rest = take r !unused in
        incr quarters;
        unused := rest;
        try source_of q
        with Import_failed callee as failed ->
          note ("flush: " ^ callee ^ " at " ^ why);
          raise failed)
    | _ -> refuse "Clifford merger left the quarter/Pauli domain"
  in
  let emitted = List.map emit merged in
  boundary scope why;
  materialized scope !quarters;
  let report = scope.pass.report in
  scope.pass.report <- { report with cancelled = report.cancelled + List.length frame - !quarters };
  seq_all emitted

(* The runs that a frame is emitted in, oldest first: plain quarters together, a family or a selection alone. *)
let rec runs emitted = function
  | [] -> emitted
  | q :: _ as frame ->
      let run, rest =
        if plain q then (List.take_while plain frame, List.drop_while plain frame) else take_group frame
      in
      runs (run :: emitted) rest

(** A frame of plain quarters as the fewest quarters and Pauli frames (P3's merger); a family as a loop of its
    quarters over its index, a selection as its arms under the selector, each at its own place in time. *)
let flush scope why frame =
  let emit = function
    | [] -> Nop
    | q :: _ as run -> (
        match q.ctx with
        | Plain -> plain_quarters scope why run
        | Fam { fv; flo; fhi; _ } ->
            materialized scope (List.length run);
            ForRange (fv, flo, fhi, seq_all (List.rev_map source_of run))
        | Sel { sel; sid; _ } -> (
            let side arm =
              match resolve_selection sid arm run with
              | [] -> Nop
              | quarters -> plain_quarters scope why quarters
            in
            match sel with
            | Index g -> Ite (g, side true, side false)
            | Record c -> seq_all [ cond c (side true); cond_not c (side false) ]))
  in
  if frame = [] then Nop
  else if List.for_all plain frame then plain_quarters scope why frame
  else begin
    boundary scope why;
    seq_all (List.map emit (runs [] frame))
  end

let inverse frame =
  List.rev_map (fun q -> { q with rotation = { q.rotation with rneg = not q.rotation.rneg } }) frame

(** An export whose frame holds record-selected quarters (a call's records are private): those are
    materialized at the exit, each moved before the older quarters that are exported, so conjugated forward
    through them (O S O^dag, read as the frame O^dag); the rest is exported. None when a conjugation is
    refused. *)
let split_export scope frame =
  let { distinct; bounds; _ } = scope in
  let selection q = match q.ctx with Sel { sel = Record _; sid; _ } -> Some sid | _ -> None in
  let moved_before older =
    let older = inverse older in
    fun q ->
      let negative, raxis = conjugate ~distinct ~bounds older q.rotation.raxis in
      {
        q with
        rotation = { q.rotation with raxis; rneg = q.rotation.rneg <> negative };
        original = fixed ~distinct ~bounds older q.original;
      }
  in
  (* oldest first; [older] is newest first, as [flush] reads a frame *)
  let rec go older emitted = function
    | [] -> Some (seq_all (List.rev emitted), older)
    | q :: rest as quarters -> (
        match selection q with
        | None -> go (q :: older) emitted rest
        | sid ->
            let same x = selection x = sid in
            let moved = List.map (moved_before older) (List.take_while same quarters) in
            let out = flush scope "record selection at an export" (List.rev moved) in
            go older (out :: emitted) (List.drop_while same quarters))
  in
  try go [] [] (List.rev frame) with Refused _ | Split _ -> None

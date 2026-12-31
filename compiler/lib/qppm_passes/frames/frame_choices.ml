(* Clifford frames, a branch or a family read as a classical choice. *)

open Gexpr
open Qppm_ast
open Frame_quarters

(* Fixed conjugation preserves an incoming frame through a branch. Quarters in
   a record-conditioned body remain executed, hence no runtime Clifford frame
   is invented. Calls without a known semantic interface remain boundaries. *)
type rotation_calls = { describe : ast -> rot_sym option; emit : rot_sym -> ast }

let unshadowed distinct variable =
  List.filter (fun (a, b) -> not (Prog.mentions_e variable a || Prog.mentions_e variable b)) distinct

(* Bounds are facts about the active source branch, not sampled values. A
   shadowing loop removes every outer fact that mentions its binder; if a loop
   header itself mentions that name, its old and new values cannot be identified. *)
let loop_bounds bounds variable lo hi =
  let outer = unshadowed bounds variable in
  if Prog.mentions_e variable lo || Prog.mentions_e variable hi then outer
  else (lo, Var variable) :: (Add (Var variable, Lit 1), hi) :: outer

let branch_bounds bounds predicate positive =
  match (predicate, positive) with
  | PIsZero e, true | PNonzero e, false -> (e, Lit 0) :: bounds
  | PIsZero e, false | PNonzero e, true -> (Lit 1, e) :: bounds
  | PTestBit _, _ -> bounds

(* `frame-families`: a join one of whose arms contradicts the facts (a piece of a split loop, a selection read where
   its selector is decided) keeps only the other arm.  Read in a dead arm, a frame could pair wires its contradictory
   facts call apart, which the lowering, rightly, refuses as an alias. *)
let prune_dead = ref false

let decided bounds predicate =
  let le a c = try Nat_inequality.le ~hyps:bounds ~monus:true a c with Gexpr.Refused _ -> false in
  if not !prune_dead then None
  else
    match predicate with
    | PIsZero e -> if le (Lit 1) e then Some false else if le e (Lit 0) then Some true else None
    | PNonzero e -> if le e (Lit 0) then Some false else if le (Lit 1) e then Some true else None
    | PTestBit _ -> None

(* A caller may describe another known operation by transporting its Pauli
   operands. The callback receives the current branch/loop facts, never facts
   captured outside a shadowing binder. Unknown calls must return None. *)
type call_transport =
  distinct:Ppmc.dwires ->
  bounds:(gexpr * gexpr) list ->
  conjugate:(pfactor list -> bool * pfactor list) ->
  ast ->
  ast option

(* Whether a frame element's selector or family range reads [variable]. *)
let ctx_mentions variable q =
  let m = Prog.mentions_e variable in
  match q.ctx with
  | Plain -> false
  | Fam { flo; fhi; _ } -> m flo || m fhi
  | Sel { sel = Record c; _ } -> m c.cidx
  | Sel { sel = Index (PIsZero e | PNonzero e); _ } -> m e
  | Sel { sel = Index (PTestBit (a, b)); _ } -> m a || m b

(* PBC_FAMILY_TRACE=1: why a family, a flush or an export was given up, on stderr *)
let note = if Sys.getenv_opt "PBC_FAMILY_TRACE" <> None then fun s -> prerr_endline ("pbc " ^ s) else ignore

(* `frame-families`: the leaves read as a classical choice, at most [split_limit] in one pass. *)
let split_count = ref 0
let split_limit = 4096

(* fresh family binders and group ids, unique in the process, since a family can be exported to another body *)
let fresh_group = ref 0

let next_group () =
  incr fresh_group;
  !fresh_group

(* The quarters of [frame] with selection [sid] resolved to [arm]. *)
let resolve_selection sid arm frame =
  List.filter_map
    (fun q ->
      match q.ctx with
      | Sel s when s.sid = sid -> if s.arm = arm then Some { q with ctx = Plain } else None
      | _ -> Some q)
    frame

(* A leaf as the classical choice [s] asks for; [translate frame bounds] reads it under one arm. *)
let split_leaf ~bounds frame translate s =
  incr split_count;
  if !split_count > split_limit then refuse "too many operations read as a classical choice";
  match s with
  | Choose (Index g, sid) when decided bounds g <> None ->
      let arm = decided bounds g = Some true in
      translate (resolve_selection sid arm frame) (branch_bounds bounds g arm)
  | Choose (Index g, sid) ->
      Ite
        ( g,
          translate (resolve_selection sid true frame) (branch_bounds bounds g true),
          translate (resolve_selection sid false frame) (branch_bounds bounds g false) )
  | Choose (Record c, sid) ->
      seq_all
        [
          cond c (translate (resolve_selection sid true frame) bounds);
          cond_not c (translate (resolve_selection sid false frame) bounds);
        ]
  | Range (g, b, lo, hi) ->
      (* g < b + lo, then g < b + hi, else beyond: each a monus that is nonzero exactly when it holds *)
      let low = Add (b, lo) and high = Add (b, hi) in
      Ite
        ( PNonzero (Sub (low, g)),
          translate frame ((Add (g, Lit 1), low) :: bounds),
          Ite
            ( PNonzero (Sub (high, g)),
              translate frame ((low, g) :: (Add (g, Lit 1), high) :: bounds),
              translate frame ((low, g) :: (high, g) :: bounds) ) )

let rec fixed ?rotation_calls ?call_transport ~distinct ?(bounds = []) frame p =
  let axis fs = conjugate ~distinct ~bounds frame fs in
  let go = fixed ?rotation_calls ?call_transport ~distinct ~bounds frame in
  let leaf f =
    try f ()
    with Split s ->
      split_leaf ~bounds frame
        (fun frame bounds -> fixed ?rotation_calls ?call_transport ~distinct ~bounds frame p)
        s
  in
  let loop variable lo hi body =
    if
      List.exists
        (fun q ->
          List.exists (fun f -> Prog.mentions_e variable f.qubit) q.rotation.raxis || ctx_mentions variable q)
        frame
    then refuse "loop binder shadows incoming frame support";
    fixed ?rotation_calls ?call_transport ~distinct:(unshadowed distinct variable)
      ~bounds:(loop_bounds bounds variable lo hi) frame body
  in
  match p with
  | Nop | ParityC _ -> p
  | App (a, b) -> App (go a, go b)
  | MeasP (fs, dst) ->
      leaf (fun () ->
          let n, fs = axis fs in
          signed_measure n fs dst)
  | Meas (q, c) ->
      leaf (fun () ->
          let n, fs = axis [ Ppmc.zq q ] in
          signed_measure n fs { creg = C; cidx = c })
  | FrameP fs ->
      leaf (fun () ->
          let _, fs = axis fs in
          if fs = [] then Nop else FrameP fs)
  | PpmRot r ->
      leaf (fun () ->
          let n, fs = axis r.paxis in
          PpmRot { r with pneg = r.pneg <> n; paxis = fs })
  | Rot r ->
      leaf (fun () ->
          let n, fs = axis r.raxis in
          Rot { r with rneg = r.rneg <> n; raxis = fs })
  | PrepMagic _ -> p
  | Cond (s, b) -> Cond (s, go b)
  | CondNot (s, b) -> CondNot (s, go b)
  | Ite (g, a, b) when decided bounds g <> None ->
      let arm = decided bounds g = Some true in
      fixed ?rotation_calls ?call_transport ~distinct ~bounds:(branch_bounds bounds g arm) frame
        (if arm then a else b)
  | Ite (g, a, b) ->
      Ite
        ( g,
          fixed ?rotation_calls ?call_transport ~distinct ~bounds:(branch_bounds bounds g true) frame a,
          fixed ?rotation_calls ?call_transport ~distinct ~bounds:(branch_bounds bounds g false) frame b )
  | ForRange (v, l, h, b) -> ForRange (v, l, h, loop v l h b)
  | ForRangeH (v, l, h, b) -> ForRangeH (v, l, h, loop v l h b)
  | ForRangeDown (v, h, b) -> ForRangeDown (v, h, loop v (Lit 0) h b)
  | Embed _ -> refuse "placement boundary"
  | Call _ ->
      leaf (fun () ->
          let transported =
            match rotation_calls with
            | Some calls -> (
                match calls.describe p with
                | Some r ->
                    let sign, raxis = axis r.raxis in
                    Some (calls.emit { r with raxis; rneg = r.rneg <> sign })
                | None -> None)
            | None -> None
          in
          match transported with
          | Some p -> p
          | None -> (
              match
                Option.bind call_transport (fun transport -> transport ~distinct ~bounds ~conjugate:axis p)
              with
              | Some p -> p
              | None -> refuse "call boundary"))
  | FrameC _ -> refuse "unsigned FrameC has no executable rotation angle"
  | Gate _ ->
      refuse "a gate is not a rotation: it goes through the gate passes (dictionary P3 to allocation P6)"

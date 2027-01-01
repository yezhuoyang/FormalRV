(* R1, a Toffoli that ppmc wrote as seven rotations (`fuse-toffoli`). *)

open Gexpr
open Qppm_ast
open Measurement_lowering
open Fused_two_qubit
open Fused_ccz

(* Opt-in Toffoli fusion (FORMALRV_FUSE_TOFFOLI=1).
   Conjugating the CCZ-state protocol by H_t is CCX(a, b, t) itself:
   the target couples through M(X_t Z_z), its frames become X_t^sz and
   X_t^(ma mb), and the corrections CZ_bt^ma, CZ_at^mb become CNOT(b, t)^ma,
   CNOT(a, t)^mb.  All corrections still commute and no Hadamard is emitted.
   ppmc merges commuting same-axis rotations across gates, so CCX reaches R1 as
     [Q(Z_t)]  Q(X_t)  frame Z_t  CCZ(a, b, t)  Q(X_t)  [Q(Z_t)]
   where a bracketed quarter may have been absorbed by a neighbouring gate.  In
   time order Q(X_t) Z_t CCZ Q(X_t) = Q(Z_t)^-1 CCX Q(Z_t)^-1: a present outer
   quarter cancels, an absent one leaves a negative quarter on Z_t, written on
   the consumed Q(X_t)'s own port and record slots. *)
let fuse_toffoli_enabled = Optional_passes.fuse_toffoli.cell
let fused_toffoli_count = ref 0

let take_quarter (f : pfactor) p =
  match spine_take 5 p with
  | Some (items, rest) when quarter_items [ f ] false items -> Some (items, rest)
  | _ -> None

let negative_quarter (f : pfactor) (items : ast list) : ast =
  let item = function
    | MeasP ([ _; port ], r) -> MeasP ([ f; port ], r)
    | Cond (s, FrameP _) -> Cond (s, FrameP [ f ])
    | x -> x
  in
  List.fold_right (fun x acc -> App (x, acc)) (List.map item items @ [ FrameP [ f ] ]) Nop

let match_toffoli (p : ast) : (pfactor * pfactor * pfactor * ast option * ast option * ast) option =
  let key f = norm (fold (of_gexpr f.qubit)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f = key g in
  let core (t : pfactor) p =
    let xt = { t with kind = X } in
    match take_quarter xt p with
    | None -> None
    | Some (first, p) -> (
        match spine_take 1 p with
        | Some ([ FrameP [ f ] ], p) when same f t -> (
            match match_ccz p with
            | Some (a, b, c, p) when key c = key t ->
                Option.map (fun (second, p) -> (a, b, first, second, p)) (take_quarter xt p)
            | _ -> None)
        | _ -> None)
  in
  let finish t pre (a, b, _, second, p) =
    match take_quarter t p with
    | Some (_, rest) -> Some (a, b, t, pre, None, rest)
    | None -> Some (a, b, t, pre, Some (negative_quarter t second), p)
  in
  match spine_take 5 p with
  | Some (PrepMagic (YPlus, _) :: MeasP ([ f; _ ], _) :: _, _) when f.reg = Q ->
      if f.kind = Z then
        Option.bind (take_quarter f p) (fun (_, rest) -> Option.bind (core f rest) (finish f None))
      else if f.kind = X then
        let t = { f with kind = Z } in
        Option.bind (core t p) (fun ((_, _, first, _, _) as m) ->
            finish t (Some (negative_quarter t first)) m)
      else None
  | _ -> None

let fusable_cx p =
  if not (!fuse_cx_enabled || !fuse_cz_enabled) then None
  else
    match spine_take 17 p with
    | None -> None
    | Some (items, rest) -> (
        let key f = norm (fold (of_gexpr f.qubit)) in
        let positive = function Lit n -> n > 0 | _ -> false in
        match match_fused items with
        | Some (FusedCX, ctrl, targ) when !fuse_cx_enabled ->
            if not (check_pauli_factors "fused CX" [ ctrl; targ ]) then incr fused_cx_obligations;
            incr fused_cx_count;
            Some (ctrl, targ, rest)
        | Some (FusedCZ, a, b) when !fuse_cz_enabled && key a <> key b ->
            if not (positive (fold (Sub (key a, key b))) || positive (fold (Sub (key b, key a)))) then
              incr fused_cx_obligations;
            incr fused_cz_count;
            Some (a, b, rest)
        | _ -> None)

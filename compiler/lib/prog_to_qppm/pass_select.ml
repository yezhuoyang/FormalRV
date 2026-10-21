(* ────────────────────────────────────────────────────────────────────────────
   pass_select.ml — P5, INSTRUCTION SELECTION:  rotation IR -> template IR.

   Judgement  ⊢ r ⇒S t,  decided by the rotation's depth VALUE (not constructor:
   `rzRotSym` builds `k+1`, so a Clifford can arrive as an `Add`):

     [S-Phase]   e = 0                 ⊢ (s,e,P) ⇒S Phase        exp(∓iπP) = −I, global
     [S-Pauli]   e = 1                 ⊢ (s,e,P) ⇒S Frame P      the Pauli itself
     [S-Quarter] e = 2                 ⊢ (s,e,P) ⇒S Quarter      |Y+⟩ teleportation
     [S-T]       e = 3                 ⊢ (s,e,P) ⇒S Inject       |T⟩ injection + S repair
     [S-Synth]   e ≥ 4, or not closed  ⊢ (s,e,P) ⇒S Synth        opaque, error synthEps[e]

   A template names NO resource site.  Its DEMAND (how many ancilla sites and
   outcome records one instance consumes) is a function of the template alone —
   that is what makes the allocator (P6) independent of rotations.

   ★ SEMANTIC CONTRACT (per template, independent of placement): on fresh, clean
     resource sites, the instantiated template realises its rotation up to junk
     on those sites — exactly for Phase/Frame/Quarter/Inject, within synthEps[e]
     for Synth.  Lean: `GenericQuarterCapsule`, `GenericTCapsule`, `Synthesis`.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Prog
open Qppm_ast

type tmpl =
  | Phase
  | Frame of pfactor list
  | Quarter of rot_sym
  | Inject of rot_sym
  | Synth of rot_sym
  | CczTel of gexpr * gexpr * gexpr
  | CcxTel of gexpr * gexpr * gexpr
  | AutoCcx of gexpr * gexpr * gexpr

type block = tmpl list

type tmpl_ir = block Pass_ir.prog

let select (r : rot_sym) : tmpl =
  if closed_e r.rexp then
    match eval0 r.rexp with
    | 0 -> Phase
    | 1 -> Frame r.raxis
    | 2 -> Quarter r
    | 3 -> Inject r
    | _ -> Synth r
  else Synth r

(** Ancilla sites one instance consumes.  An injection needs three: the |T⟩, and
    one |Y+⟩ for each S-correction it may run. *)
let anc_demand : tmpl -> int = function
  | Quarter _ -> 1
  | Inject _ -> 3
  | CczTel _ -> 12
  | CcxTel _ -> 12
  | AutoCcx _ -> 9
  | _ -> 0

(** Outcome records one instance writes.  A π/4 writes two; a π/8 writes two plus
    two per S-correction it may run (the negative one runs two). *)
let rec_demand : tmpl -> int = function
  | Quarter _ -> 2
  | Inject r -> if r.rneg then 6 else 4
  | CczTel _ -> 24
  | CcxTel _ -> 24
  | AutoCcx _ -> 18
  | _ -> 0

(* ── The optional window rule S-CCZ (docs/design/CCZ_SELECTION_PASS.md). ──────

     ccz ∈ opts     d ⊢ a≠b, a≠c, b≠c     d ⊢ rs ⇒S* ts
     ────────────────────────────────────────────────────── [S-CCZ]
     d ⊢ ccz(a,b,c) ++ rs ⇒S* CczTel(a,b,c) :: ts

   `ccz(a,b,c)` is the dictionary's seven depth-3 rotations (`Ppmc.ccz_rots_sym`).  P4 never
   merges at depth 3, so the group a Toffoli contributes reaches P5 contiguous.  The rule is
   leftmost-greedy; where it does not fire, [S-One] selects rotation by rotation, so a run
   compiles with the option exactly when it compiles without it. *)

(** Whether S-CCZ is in the option set of the unit being compiled. *)
let ccz_enabled = ref false

let plain_z (f : pfactor) : gexpr option =
  if f.kind = Z && f.reg = Q && f.sel = None then Some f.qubit else None

(** The window: seven rotations that are `ccz(a,b,c)`, on wires the run declares distinct. *)
let match_ccz (dist : Ppmc.dwires) (rs : rot_sym list) :
    ((gexpr * gexpr * gexpr) * rot_sym list) option =
  match rs with
  | ({ raxis = [ fa ]; _ } as r1) :: ({ raxis = [ fb ]; _ } as r2) :: ({ raxis = [ fc ]; _ } as r3)
    :: r4 :: r5 :: r6 :: r7 :: rest -> (
      match (plain_z fa, plain_z fb, plain_z fc) with
      | Some a, Some b, Some c
        when [ r1; r2; r3; r4; r5; r6; r7 ] = Ppmc.ccz_rots_sym a b c
             && Ppmc.known_distinct dist a b && Ppmc.known_distinct dist a c
             && Ppmc.known_distinct dist b c ->
          Some ((a, b, c), rest)
      | _ -> None)
  | _ -> None

(* -- The optional window rule S-CCX (user decision 2026-10-06): the whole Toffoli through one
   plain |CCZ>, the target coupled through X_t (R1's `lower_ccz ~toffoli:true` form).

     d |- a<>b, a<>c, b<>c     d |- rs =>S* ts
     ------------------------------------------------------------------------ [S-CCX]
     d |- Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t) ++ rs =>S* CcxTel(a,b,t) :: ts

   Q is a positive pi/4 rotation (all four), as R1's Toffoli fusion and Lean's
   `ToffoliAlgebra.quarter_ccz`; in time order the six steps are CCX(a,b,t) up to a global
   phase (Lean `CczTeleport.denote_ccxWindow`).

   The rule S-ACCX matches the same window and emits the whole Toffoli through one |AutoCCZ>
   state instead (R1's `lower_autoccz ~toffoli:true` form; `Ppmc.auto_ccx`):

     d |- Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t) ++ rs =>S* AutoCcx(a,b,t) :: ts   [S-ACCX]

   Which of the two fires is ONE option, the Toffoli form (user decision 2026-10-06): `TofOff`
   (neither), `TofPlain` (S-CCX) or `TofAuto` (S-ACCX).

   `TofAutoOpen` and `TofPlainOpen` are S-ACCX and S-CCX that also take the OPEN window, whose
   closing Q(Z_t) P4 merged into a later rotation on t (a CX(t, u) after the Toffoli starts with
   Q(-Z_t), which cancels it).  The template realises the whole window, so the rule gives Q(-Z_t)
   back to the run; Q(Z_t) Q(-Z_t) is the identity (Lean `idealRotations_unQuarterZ`):

     d |- Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) ++ rs =>S* AutoCcx(a,b,t) :: ts
       where d |- Q(-Z_t) :: rs =>S* ts, and rs does not start with Q(Z_t)     [S-ACCX-OPEN]

   and the same with CcxTel(a,b,t) [S-CCX-OPEN]. *)

type tof_form = TofOff | TofPlain | TofAuto | TofAutoOpen | TofPlainOpen

let tof_form : tof_form ref = ref TofOff

let is_depth (k : int) (r : rot_sym) = closed_e r.rexp && eval0 r.rexp = k

let one_on (kind : pkind) (t : gexpr) (r : rot_sym) =
  is_depth 2 r && not r.rneg
  && (match r.raxis with
      | [ f ] -> f.kind = kind && f.reg = Q && f.sel = None && f.qubit = t
      | _ -> false)

(** Q(-Z_t), the inverse of the window's closing quarter (Lean `unQuarterZ`). *)
let un_quarter_z (t : gexpr) : rot_sym = { rneg = true; rexp = Lit 2; raxis = [ Ppmc.zq t ] }

(** The window's close after Q(X_t) (Lean `closeCcx`): its Q(Z_t); or, when [opn], none, and
    the rest starts with Q(-Z_t). *)
let close_ccx (opn : bool) (abt : gexpr * gexpr * gexpr) (t : gexpr) (rs : rot_sym list) :
    ((gexpr * gexpr * gexpr) * rot_sym list) option =
  match rs with
  | qz2 :: rest when one_on Z t qz2 -> Some (abt, rest)
  | _ when opn -> Some (abt, un_quarter_z t :: rs)
  | _ -> None

let match_ccx ?(opn = false) (dist : Ppmc.dwires) (rs : rot_sym list) :
    ((gexpr * gexpr * gexpr) * rot_sym list) option =
  match rs with
  | qz1 :: qx1 :: fz :: rest -> (
      match qz1.raxis with
      | [ ({ kind = Z; reg = Q; sel = None; qubit = t } : pfactor) ]
        when one_on Z t qz1 && one_on X t qx1 && is_depth 1 fz
             && (match fz.raxis with
                 | [ f ] -> f.kind = Z && f.reg = Q && f.sel = None && f.qubit = t
                 | _ -> false) -> (
          match match_ccz dist rest with
          | Some ((a, b, c), qx2 :: rest') when c = t && one_on X t qx2 ->
              close_ccx opn (a, b, t) t rest'
          | _ -> None)
      | _ -> None)
  | _ -> None

let rec select_run (dist : Ppmc.dwires) (rs : rot_sym list) : block =
  match rs with
  | [] -> []
  | r :: rest -> (
      match
        if !tof_form <> TofOff then
          match_ccx ~opn:(!tof_form = TofAutoOpen || !tof_form = TofPlainOpen) dist rs
        else None
      with
      | Some ((a, b, t), rest') ->
          (if !tof_form = TofAuto || !tof_form = TofAutoOpen then AutoCcx (a, b, t)
           else CcxTel (a, b, t))
          :: select_run dist rest'
      | None ->
      match if !ccz_enabled then match_ccz dist rs else None with
      | Some ((a, b, c), rest') -> CczTel (a, b, c) :: select_run dist rest'
      | None -> select r :: select_run dist rest)

let run (p : Pass_dict.rot_ir) : tmpl_ir =
  Pass_ir.map_leaves (fun (r : Pass_dict.run) -> select_run r.dist r.rots) p

(* ── Printing ─────────────────────────────────────────────────────────────── *)

let tmpl_pretty : tmpl -> string = function
  | Phase -> "phase"
  | Frame ax -> "frame " ^ Ppmc.axis_of ax
  | Quarter r -> "quarter " ^ Ppmc.rot_of r ^ "   [anc 1, rec 2]"
  | Inject r ->
      "inject " ^ Ppmc.rot_of r ^ "   [anc 3, rec " ^ string_of_int (rec_demand (Inject r)) ^ "]"
  | Synth r -> "synth " ^ Ppmc.rot_of r ^ "   [scoped band]"
  | CczTel (a, b, c) ->
      "ccz-teleport " ^ pretty a ^ ", " ^ pretty b ^ ", " ^ pretty c ^ "   [anc 12, rec 24]"
  | CcxTel (a, b, t) ->
      "ccz-toffoli " ^ pretty a ^ ", " ^ pretty b ^ ", " ^ pretty t ^ "   [anc 12, rec 24]"
  | AutoCcx (a, b, t) ->
      "autoccz-toffoli " ^ pretty a ^ ", " ^ pretty b ^ ", " ^ pretty t ^ "   [anc 9, rec 18]"

let render (p : tmpl_ir) : string list =
  Pass_ir.render (fun i b -> List.map (fun t -> Pass_ir.ind i ^ tmpl_pretty t) b) 2 p

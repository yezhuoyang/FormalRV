(* ────────────────────────────────────────────────────────────────────────────
   pass_select.ml — P5, instruction selection:  rotation IR -> template IR.

   Judgement  ⊢ r ⇒S t,  decided by the rotation's depth VALUE (not constructor:
   `rzRotSym` builds `k+1`, so a Clifford can arrive as an `Add`):

     [S-Phase]   e = 0                 ⊢ (s,e,P) ⇒S Phase        exp(∓iπP) = −I, global
     [S-Pauli]   e = 1                 ⊢ (s,e,P) ⇒S Frame P      the Pauli itself
     [S-Quarter] e = 2                 ⊢ (s,e,P) ⇒S Quarter      |Y+⟩ teleportation
     [S-T]       e = 3                 ⊢ (s,e,P) ⇒S Inject       |T⟩ injection + S repair
     [S-Synth]   e ≥ 4, or not closed  ⊢ (s,e,P) ⇒S Synth        opaque, error synthEps[e]

   A template names no resource site.  Its DEMAND (how many ancilla sites and
   outcome records one instance consumes) is a function of the template alone —
   that is what makes the allocator (P6) independent of rotations.

   Semantic contract (per template, independent of placement): on fresh, clean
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
  | QuarterX of rot_sym
  | Inject of rot_sym
  | Synth of rot_sym
  | CczTel of gexpr * gexpr * gexpr
  | CcxTel of gexpr * gexpr * gexpr
  | AutoCcx of gexpr * gexpr * gexpr
  | AndTel of gexpr * gexpr * gexpr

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
  | Quarter _ | QuarterX _ -> 1
  | Inject _ -> 3
  | CczTel _ -> 12
  | CcxTel _ -> 12
  | AutoCcx _ -> 9
  | AndTel _ -> 12
  | _ -> 0

(** Outcome records one instance writes.  A π/4 writes two; a π/8 writes two plus
    two per S-correction it may run (the negative one runs two). *)
let rec_demand : tmpl -> int = function
  | Quarter _ | QuarterX _ -> 2
  | Inject r -> if r.rneg then 6 else 4
  | CczTel _ -> 24
  | CcxTel _ -> 24
  | AutoCcx _ -> 18
  | AndTel _ -> 24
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

   and the same with CcxTel(a,b,t) [S-CCX-OPEN].

   `TofAndOpen` matches the same windows, closed and open, and emits AndTel(a,b,t) (rules S-AND
   and S-AND-OPEN; `Ppmc.and_tel`): the AND of a and b written to t.  It is the window's CCX only
   where t is |0>, which the rule does not check: the option is for a source whose every Toffoli
   computes an AND into a clean qubit and uncomputes it by measurement, and a test of the source
   on a state vector is what shows it (compiler/test/and_form.ml).

   Under `TofAndOpen` a Hadamard outside a Toffoli window has its X quarter through
   `Ppmc.quarter_rot_x` (rule S-HX), so that no product has an X letter beside a Z letter.  The
   window is the Hadamard's first two quarters, Q(Z_t) Q(X_t): P4 may have merged its closing
   Q(Z_t) into a later rotation.  The rule holds for every state of t.  It leaves a whole
   Hadamard that ends its run right before the measurement of t as it is ([read]): the encoded
   stage reads that pair as one X readout (`reset-read`).

     d |- rs =>S* ts     rs is not [Q(Z_t)] before a measurement of t
     ------------------------------------------------------------------- [S-HX]
     d |- Q(Z_t) Q(X_t) ++ rs =>S* Quarter(Z_t) :: QuarterX(X_t) :: ts *)

type tof_form = TofOff | TofPlain | TofAuto | TofAutoOpen | TofPlainOpen | TofAndOpen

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

(** The first two quarters of a Hadamard on one wire, Q(Z_t) Q(X_t), and what follows them. *)
let match_h (rs : rot_sym list) : (gexpr * rot_sym * rot_sym * rot_sym list) option =
  match rs with
  | qz :: qx :: rest -> (
      match qz.raxis with
      | [ ({ kind = Z; reg = Q; sel = None; qubit = t } : pfactor) ]
        when one_on Z t qz && one_on X t qx -> Some (t, qz, qx, rest)
      | _ -> None)
  | _ -> None

(** Two CNOTs from one control, CX(c,t) CX(c,u), as P4 leaves them: their two Q(-Z_c) merged
    into the Pauli Z_c.  Under `TofAndOpen` the six quarters are selected again (rule S-CXCX: the
    merge is an equality), so that the encoded stage reads each CNOT by itself. *)
let match_cx_pair (rs : rot_sym list) : (rot_sym list * rot_sym list) option =
  match rs with
  | r1 :: z :: r3 :: r4 :: r5 :: rest -> (
      match r1.raxis, r4.raxis with
      | [ ({ kind = Z; reg = Q; sel = None; qubit = c } : pfactor); ({ kind = X; reg = Q; sel = None; qubit = t } : pfactor) ],
        [ ({ kind = Z; reg = Q; sel = None; qubit = c' } : pfactor); ({ kind = X; reg = Q; sel = None; qubit = u } : pfactor) ]
        when c = c' && t <> u -> (
          match Ppmc.cx_rots_sym c t, Ppmc.cx_rots_sym c u with
          | [ a1; _; a3 ] as first, ([ b1; _; b3 ] as second)
            when r1 = a1 && r3 = a3 && r4 = b1 && r5 = b3 && is_depth 1 z && z.raxis = [ Ppmc.zq c ] ->
              Some (first @ second, rest)
          | _ -> None)
      | _ -> None)
  | _ -> None

(** [read]: the wire the statement after the run measures, if it is a measurement. *)
let rec select_run ?(read : gexpr option) (dist : Ppmc.dwires) (rs : rot_sym list) : block =
  match rs with
  | [] -> []
  | r :: rest -> (
      match
        if !tof_form <> TofOff then
          match_ccx ~opn:(!tof_form = TofAutoOpen || !tof_form = TofPlainOpen || !tof_form = TofAndOpen) dist rs
        else None
      with
      | Some ((a, b, t), rest') ->
          (if !tof_form = TofAuto || !tof_form = TofAutoOpen then AutoCcx (a, b, t)
           else if !tof_form = TofAndOpen then AndTel (a, b, t)
           else CcxTel (a, b, t))
          :: select_run ?read dist rest'
      | None ->
      match if !ccz_enabled then match_ccz dist rs else None with
      | Some ((a, b, c), rest') -> CczTel (a, b, c) :: select_run ?read dist rest'
      | None ->
      match if !tof_form = TofAndOpen then match_h rs else None with
      | Some (t, qz, qx, rest')
        when not (read = Some t && (match rest' with [ close ] -> one_on Z t close | _ -> false)) ->
          Quarter qz :: QuarterX qx :: select_run ?read dist rest'
      | _ ->
      match if !tof_form = TofAndOpen then match_cx_pair rs else None with
      | Some (six, rest') -> List.map select six @ select_run ?read dist rest'
      | None -> select r :: select_run ?read dist rest)

let rec run (p : Pass_dict.rot_ir) : tmpl_ir =
  match p with
  | [] -> []
  | Pass_ir.Leaf (r : Pass_dict.run) :: (Pass_ir.Meas (q, _) :: _ as rest) ->
      Pass_ir.Leaf (select_run ~read:q r.dist r.rots) :: run rest
  | Pass_ir.Leaf r :: rest -> Pass_ir.Leaf (select_run r.dist r.rots) :: run rest
  | Pass_ir.Meas (q, c) :: rest -> Pass_ir.Meas (q, c) :: run rest
  | Pass_ir.Cond (c, b) :: rest -> Pass_ir.Cond (c, run b) :: run rest
  | Pass_ir.CondPar (v, n, c, m, b) :: rest -> Pass_ir.CondPar (v, n, c, m, run b) :: run rest
  | Pass_ir.Embed (o, b) :: rest -> Pass_ir.Embed (o, run b) :: run rest
  | Pass_ir.Loop (k, v, lo, hi, b) :: rest -> Pass_ir.Loop (k, v, lo, hi, run b) :: run rest
  | Pass_ir.Ite (c, x, y) :: rest -> Pass_ir.Ite (c, run x, run y) :: run rest
  | Pass_ir.Call (n, a, m) :: rest -> Pass_ir.Call (n, a, m) :: run rest

(* ── Printing ─────────────────────────────────────────────────────────────── *)

let tmpl_pretty : tmpl -> string = function
  | Phase -> "phase"
  | Frame ax -> "frame " ^ Ppmc.axis_of ax
  | Quarter r -> "quarter " ^ Ppmc.rot_of r ^ "   [anc 1, rec 2]"
  | QuarterX r -> "quarter-x " ^ Ppmc.rot_of r ^ "   [anc 1, rec 2]"
  | Inject r ->
      "inject " ^ Ppmc.rot_of r ^ "   [anc 3, rec " ^ string_of_int (rec_demand (Inject r)) ^ "]"
  | Synth r -> "synth " ^ Ppmc.rot_of r ^ "   [scoped band]"
  | CczTel (a, b, c) ->
      "ccz-teleport " ^ pretty a ^ ", " ^ pretty b ^ ", " ^ pretty c ^ "   [anc 12, rec 24]"
  | CcxTel (a, b, t) ->
      "ccz-toffoli " ^ pretty a ^ ", " ^ pretty b ^ ", " ^ pretty t ^ "   [anc 12, rec 24]"
  | AutoCcx (a, b, t) ->
      "autoccz-toffoli " ^ pretty a ^ ", " ^ pretty b ^ ", " ^ pretty t ^ "   [anc 9, rec 18]"
  | AndTel (a, b, t) ->
      "ccz-and " ^ pretty a ^ ", " ^ pretty b ^ ", " ^ pretty t ^ "   [anc 12, rec 24]"

let render (p : tmpl_ir) : string list =
  Pass_ir.render (fun i b -> List.map (fun t -> Pass_ir.ind i ^ tmpl_pretty t) b) 2 p

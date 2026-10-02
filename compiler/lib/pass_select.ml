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
let anc_demand : tmpl -> int = function Quarter _ -> 1 | Inject _ -> 3 | _ -> 0

(** Outcome records one instance writes.  A π/4 writes two; a π/8 writes two plus
    two per S-correction it may run (the negative one runs two). *)
let rec_demand : tmpl -> int = function
  | Quarter _ -> 2
  | Inject r -> if r.rneg then 6 else 4
  | _ -> 0

let run (p : Pass_dict.rot_ir) : tmpl_ir =
  Pass_ir.map_leaves (fun (r : Pass_dict.run) -> List.map select r.rots) p

(* ── Printing ─────────────────────────────────────────────────────────────── *)

let tmpl_pretty : tmpl -> string = function
  | Phase -> "phase"
  | Frame ax -> "frame " ^ Ppmc.axis_of ax
  | Quarter r -> "quarter " ^ Ppmc.rot_of r ^ "   [anc 1, rec 2]"
  | Inject r ->
      "inject " ^ Ppmc.rot_of r ^ "   [anc 3, rec " ^ string_of_int (rec_demand (Inject r)) ^ "]"
  | Synth r -> "synth " ^ Ppmc.rot_of r ^ "   [scoped band]"

let render (p : tmpl_ir) : string list =
  Pass_ir.render (fun i b -> List.map (fun t -> Pass_ir.ind i ^ tmpl_pretty t) b) 2 p

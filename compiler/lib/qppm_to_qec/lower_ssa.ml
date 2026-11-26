(* VQECᴿ: VQEC in SSA form, between resolution (S6, Lower_resolve) and allocation (S7,
   Lower_alloc).  docs/design/QPPM_TO_QEC_PASSES.md §8.3.

   A record read names the definition that reaches it, never a source slot and never a band.
   A port operand names the logical-ancilla block its reaching preparation defines.  Nothing
   here names a cursor: allocation interprets every definition by replaying, on bands, exactly
   the operations the resolution applied to it (`Lower_alloc.band_of`).

   Refusals are data, as in VQEC.  Resolution never raises: a refused read, operand, leaf or
   node carries the exception R1's walk would raise there, and allocation raises it when its
   walk reaches that position.  A read that needs the source record register while the register
   is off is also data (`Need`): allocation requests the register and refuses, as R1 does, only
   when it reaches the read. *)

open Gexpr

(** A definition.  [Leaf l] is the value leaf [l] of this unit wrote; every other constructor is
    one operation R1 applies to an outcome's band as the outcome moves through the program. *)
type def =
  | Leaf of int                              (* measurement or parity leaf [l] *)
  | Lift of int * bool * def                 (* out of loop [l]; [true]: its final trip only *)
  | At of (string * idx) list * def          (* a loop export read at a solved trip *)
  | Rename of (string * idx) list * def      (* an export binder renamed before a call binds it *)
  | Via of int * def                         (* a callee's definition, through call site [k] *)

(** A logical-ancilla block: block [i] of preparation [l], or a callee's block through call [k]. *)
type pdef =
  | PLeaf of int * int
  | PVia of int * pdef

type read =
  | Def of def
  | Src of Qppm_ast.creg * idx               (* the cell of a kept register *)
  | Need of Qppm_ast.creg * string           (* the cell of a register not kept: request it *)
  | Fail of exn                              (* refused while resolving the read *)

type operand =
  | Data of Qec_ast.lfactor * read option    (* mapped by L4; the factor's record selector *)
  | Port of pdef * Qppm_ast.pkind * read option
  | Bad of read                              (* refused while resolving it: [Need] or [Fail] *)

(* A destination's slot, converted for its binding and store, or the refusal R1 raises when it
   binds the slot: after the template is placed. *)
type slot = (idx, exn) result

type leaf =
  | Measure of
      { label : int; operands : operand list; dst : Qppm_ast.csite; slot : slot
      ; store : bool; commuting : bool; mixed : bool }
  | Prepare of { label : int; species : Qppm_ast.magic_species; slot : idx }
  | Rotate of
      { neg : bool; axis : operand list; commuting : bool; exp : idx; magic : idx
      ; anc_lo : idx; anc_hi : idx; c_lo : idx; c_hi : idx }
  | Frame of operand list
  | BlockFrame of bool * operand list           (* `block-frames`: a quarter into its block's frame *)
  | CondFrame of read * operand list
  | CondFrameNot of read * operand list        (* the frame when the read is 0 *)
  | Readout of
      { label : int; operand : operand; dst : Qppm_ast.csite; slot : slot; store : bool
      ; width : int; reset : bool }
  | Fused of { gate : Lower_ir.gate; ctrl : operand; targs : operand list }
  | Had of { targ : operand }
  | Ccz of { za : operand; zb : operand; zc : operand }
  | Fan of
      { ctrl : operand; binder : string; lo : idx; hi : idx; mask : idx; targ : operand }
  (* `record-fanout` (Lower_ir.RowFan): the parity loop resolved, or the copied record's read and the
     copy's bracket *)
  | RowFan of
      { ctrl : operand; binder : string; lo : idx; hi : idx; targ : operand
      ; parity : prog option; copy : (read * (idx, exn) result) option }
  | Parity of
      { label : int; binder : string; count : idx; src : read; src_site : Qppm_ast.csite
      ; mask : (idx, exn) result; dst : Qppm_ast.csite; slot : slot; store : bool }
  | Refused of exn * operand list            (* raised after resolving the operands, in order *)

and prog =
  | Skip
  | Leaf of leaf
  | Seq of prog * prog
  | For of { label : int; v : string; lo : idx; hi : idx; body : prog }
  | ForDown of { label : int; v : string; hi : idx; body : prog }
  | If of idx * prog * prog                  (* the folded bracket; a literal keeps one arm *)
  | Dead
  | When of read * prog
  | WhenNot of read * prog                   (* the body when the read is 0 *)
  | Call of { label : int; name : string; args : idx list; data_base : idx }
  | Stop of exn                              (* a refused node: raised when reached *)

(** What resolution knows of a lowered gadget: the outcomes and ports it exports, in its own
    names and definitions (R1's [lcmap], [lamap]). *)
type export =
  { esrc : idx; esrc_reg : Qppm_ast.creg; emaybe_written : bool; eopaque : bool
  ; eunsupported_escape : string option; ebnd : (string * idx * idx) option; edef : def
  ; eouter : (string * idx * idx) list
    (* the loops the export left after [ebnd]'s, outermost first: the ranges its slot is read over
       when an alias is decided (`Lower_resolve.may_alias`) *) }

type port_export =
  | PreparedPort of idx * pdef
  | UncertainPort of idx option * string

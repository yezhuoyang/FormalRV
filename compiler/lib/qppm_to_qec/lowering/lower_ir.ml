(* VQEC: the intermediate language between instruction selection (L4, Lower_select) and
   layout (L5, Lower_resolve and Lower_alloc).  docs/design/QPPM_TO_QEC_PASSES.md §2.1.

   The control skeleton is the target's.  A leaf is a protocol request: which template, on
   which logical operands, writing which source record slot.  Nothing here names a concrete
   resource.  Data operands are already mapped to `family[block][logical]`; ancilla operands
   and classical sites keep their source names, because resolving them is data flow (L5).

   Refusals are data.  R1 raises a refusal at the node its walk reaches, and never reaches the
   dead arm of a literal `if`.  Selection therefore never raises: a refused operand, leaf or
   structural node is recorded here and raised by L5 at the same position. *)

open Gexpr

(* A factor's record selector (`P^c[e]`) is a source slot, resolved by L5 before the factor's
   port, as R1's [of_factor] does. *)
type operand =
  | Data of Qec_ast.lfactor * Qppm_ast.csite option (* a data factor, mapped by L4 *)
  | Port of idx * Qppm_ast.pkind * Qppm_ast.csite option (* source slot anc[e], resolved by L5 *)
  | Unmapped of string * Qppm_ast.csite option (* L4 could not map the factor's wire *)
  | Bad of string (* L4 could not convert the factor's index *)

(* The gate a fused pattern implements: `CX`, or `CZ` (the target coupled in `Z`). *)
type gate = CX | CZ

type leaf =
  | Measure of { operands : operand list; dst : Qppm_ast.csite; commuting : bool; mixed : bool }
  | Prepare of { species : Qppm_ast.magic_species; slot : idx }
  | Rotate of {
      neg : bool;
      axis : operand list;
      commuting : bool;
      exp : idx;
      magic : idx;
      anc_lo : idx;
      anc_hi : idx;
      c_lo : idx;
      c_hi : idx;
    }
  | Frame of operand list
  | CondFrame of Qppm_ast.csite * operand list
  (* `when !r: frame P` (S-ACCX, docs/design/CCZ_SELECTION_PASS.md §8): the frame when the
     record is 0.  Lowered to `condFrame [¬r] P`, R1's form. *)
  | CondFrameNot of Qppm_ast.csite * operand list
  (* A measurement of one port factor read out destructively (`dead-port-read`, Lower_readout):
     its source meaning is the measurement's; [width] is the readout band's.
     With [reset] (`reset-read`, Lower_fuse.match_reset): the operand is the X factor of a data
     qubit; the leaf stands for ppmc's `H` on it, `measure Z q -> dst` and the flip `frame X q`
     that ends the guard `when dst`, and is laid out as the transversal X readout of the qubit's
     block followed by its preparation in |0> (R1's reset read). *)
  | Readout of { operand : operand; dst : Qppm_ast.csite; width : int; reset : bool }
  (* ppmc's seventeen-leaf CX pattern, or its CZ variant, fused (`fuse-cx`, `fuse-cz`,
     Lower_fuse).  Its source meaning is the seventeen leaves'; its layout is R1's
     lattice-surgery CNOT or CZ (`Fused_two_qubit.lower_fused`).  [ports] are the pattern's three port
     slots and [records] its six record slots: the fused layout binds none of them. *)
  | Fused of { gate : gate; ctrl : operand; targ : operand; ports : idx list; records : Qppm_ast.csite list }
  (* ppmc's quarter rotation (`|Y+>` port, M(P Z_port), M(X_port), the two frames P, a negative one's third)
     whose data factors are all on one block (`block-frames`, Lower_fuse): composed into the block's run-time
     Clifford frame, laid out as `frame clifford` (Qec_ast.CliffordFrame).  [ports] and [records] are the
     quarter's, which the layout binds none of. *)
  | BlockFrame of { neg : bool; axis : operand list; ports : idx list; records : Qppm_ast.csite list }
  (* ppmc's `CX(c,t) CX(c,u)` with its two `Z_c` quarters merged into one `Z_c` frame, fused
     (`fuse-cx-pair`, Lower_fuse): one CNOT from [ctrl] onto the product `X_t X_u`.  Its
     layout is R1's `lower_fused ~more:[u]`; [ports] and [records] are the four quarters'. *)
  | FusedPair of {
      ctrl : operand;
      targ : operand;
      targ2 : operand;
      ports : idx list;
      records : Qppm_ast.csite list;
    }
  (* ppmc's `H` on one qubit, three same-sign quarters on `Z_q X_q Z_q` or `X_q Z_q X_q`, fused
     (`fuse-h`, Lower_fuse).  [targ] is the qubit's `Z` factor; the quarters are [ports] and
     [records], which the layout binds none of.  Its layout is R1's `lower_h` with each parity
     correction written as two frames (a selector list is a conjunction). *)
  | Had of { targ : operand; ports : idx list; records : Qppm_ast.csite list }
  (* ppmc's CCZ(a,b,c) fused (`fuse-ccz`, Lower_fuse): seven `|T>` injections on `Z_a`, `Z_b`,
     `Z_c`, `Z_a Z_b`, `Z_a Z_c`, `Z_b Z_c` (negative) and `Z_a Z_b Z_c`, each with the quarter
     its first outcome guards, a negative one followed by a quarter and its frame.  Its layout is
     R1's `lower_ccz`: one `|CCZ>` teleported onto the data, with guarded `CZ` fix-ups.
     [ports] and [records] are the pattern's, which the layout binds none of. *)
  | Ccz of { za : operand; zb : operand; zc : operand; ports : idx list; records : Qppm_ast.csite list }
  (* The loop `for binder in [lo, hi): if mask: <ppmc's CX(ctrl, targ)>` fused (`fuse-fanout`,
     Lower_fuse): one CNOT from [ctrl], which does not mention [binder], onto the product of
     [targ] over the trips where [mask] is 1.  Its source meaning is the loop's; its layout is
     R1's `lower_fanout`, one merge over the family (`Qec_ast.fan`), which binds none of the
     loop's record slots and ports. *)
  | Fan of { ctrl : operand; binder : string; lo : idx; hi : idx; mask : idx; targ : operand }
  (* The loop `for binder in [lo, hi): parity r(binder) <- ...; when r(binder): <ppmc's CX or CZ(ctrl, targ)>`
     fused (`record-fanout`, Lower_fuse.match_row): the row's parities, then one product over the row whose
     member v is present when its parity reads 1.  The parities are the loop of the row's own parity
     ([parity], the source loop with that statement alone) or, for a guard on an earlier record, one
     bit per trip copied from it ([copy]: the record read and the trips that copy it).  Its source
     meaning is the loop's; its layout is R1's `record-fanout` rule: the parities, then
     `lower_fanout ~select` (`mask=record`). *)
  | RowFan of {
      ctrl : operand;
      binder : string;
      lo : idx;
      hi : idx;
      targ : operand;
      parity : prog option;
      copy : (Qppm_ast.csite * Gexpr.gpred) option;
    }
  (* Record parity keeps its source expressions: R1 converts them only after resolving the
     family read, and the order of those refusals is observable. *)
  | Parity of {
      binder : string;
      count : Gexpr.gexpr;
      src : Qppm_ast.csite;
      mask : Gexpr.gpred;
      dst : Qppm_ast.csite;
    }
  (* Raised by L5 after resolving [after] in order, exactly where R1 would raise. *)
  | Refused of { message : string; after : operand list }

and prog =
  | Skip
  | Leaf of leaf
  | Seq of prog * prog
  (* A loop keeps its desugared source body: loop entry invalidates the bindings that body
     may overwrite, and R1 reads those write effects off the source (Qppm_effects.body). *)
  | For of string * idx * idx * prog * Qppm_ast.ast
  | ForDown of string * idx * prog * Qppm_ast.ast
  (* The folded Iverson bracket.  When it is a literal, the arm it never selects is [Dead]. *)
  | If of idx * prog * prog
  | Dead
  | When of Qppm_ast.csite * prog
  (* `when !r: body`: the body when the record is 0, a guard on the negated selector. *)
  | WhenNot of Qppm_ast.csite * prog
  | Call of string * idx list * idx (* converted arguments, data base *)
  | Stop of string (* a refused structural node *)

(** Callees on executed paths. L2 orders gadgets by these edges only: a call in the dead arm of a literal `if`
    is never lowered, so it never delays its caller. *)
let rec live_callees (p : prog) : string list =
  match p with
  | Skip | Leaf _ | Dead | Stop _ -> []
  | Seq (a, b) | If (_, a, b) -> live_callees a @ live_callees b
  | For (_, _, _, b, _) | ForDown (_, _, b, _) | When (_, b) | WhenNot (_, b) -> live_callees b
  | Call (name, _, _) -> [ name ]

type gadget = { name : string; body : prog; source : Qppm_ast.gadget }

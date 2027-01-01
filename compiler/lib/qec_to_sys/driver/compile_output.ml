(* What a compile returns. *)

open Sysc_ir
open Stage_trace
open Listing_report

(* What `derive-contracts` derived (docs/design/QEC_TO_SYS_PASSES.md): every printed value, and
   every place where a value is a fallback instead of a bound the compiler computed. *)
type contract_summary =
  { c_gadgets : (string * (string * int) list) list   (* gadget -> field -> printed value *)
  ; c_program : (string * int) list
  ; c_unreached : string list                          (* gadgets no counted call reaches: no spec *)
  ; c_fallback : (string * string * string) list       (* unit, service, why: printed at capacity *)
  ; c_at_machine : (string * string) list              (* `qubits` printed at the machine's value, and why *)
  ; c_qubits_rule : string                             (* the footprint rule of `qubits` *)
  ; c_per_instance : (string * int * int) list         (* region rule: gadget, printed, per instance, where they differ *)
  ; c_round_room : int option                          (* check ancillas a round may hold at once *)
  ; c_required_inputs : string list                    (* `spec inputs.<contract>` blocks the VM requires in the machine file *)
  ; c_budgets : int                                    (* user budgets the derived contracts were checked against *)
  (* service, the root figure (the program's part and the background maintenance), capacity,
     whether the figure is exact, and what it is made of *)
  ; c_root : (string * int * int * bool * string) list }

type output =
  { file : Sys_ast.sys_file
  ; dumps : stage_dump list
  ; report : string list
  ; vsc : unit_ list
  ; checked : listing_inputs
  ; layout : Sys_ast.spec_layout option   (* `derive-contracts`: where each spec is printed *)
  ; contracts : contract_summary option } (* `derive-contracts`: what was derived, for the report *)

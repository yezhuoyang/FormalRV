(* Pure local lowering. Emission, reservations and returned bindings are projections
    of one plan. Source lookup/admission and control-flow state stay in Rules1. *)
(** After code admission and operand resolution, before choosing any allocation bases. Exact parent demand and
    conservative reservation stay distinct. *)
type measurement_protocol = private {
  target : Qec_ast.ltarget;
  rounds : Gexpr.idx;
  parent_width : Gexpr.idx;
  reserved : Gexpr.idx;
  outcome_width : Gexpr.idx;
  commuting : bool;
  merged_type : string;
  phase : string option;
  codes : (string * Code.block) list;
}

val band : Gexpr.idx -> Gexpr.idx -> Qec_ast.band
val measurement_protocol : code:Code.block -> commuting:bool -> Qec_ast.ltarget -> measurement_protocol

val measurement_protocol_for_families :
  code_of:(string -> Code.block) -> commuting:bool -> Qec_ast.ltarget -> measurement_protocol

val measurement_resources : measurement_protocol -> Resource_frame.t

(** Checked native body and its result selector, using the same coordinate origin and record depth. A
    source-cell result is stored by the body; a private result names its actual decoded measurement band. *)
type measurement_implementation = {
  resources : Resource_frame.t;
  body : start:Resource_frame.t -> depth:int -> Qec_ast.prog;
  binding : start:Resource_frame.t -> depth:int -> Qec_ast.csel;
}

(** Scoped provider selection before native allocation and source resolution. Kept source-register reads use
    source cells throughout this scope. Both policies are restored on every exit; ordinary lowering is
    unchanged. [internal] provides the compiler's own measurements (omitted: none does). *)
val with_measurement_provider :
  ?internal:(measurement_protocol -> string -> measurement_implementation option) ->
  (measurement_protocol -> string -> Qppm_ast.csite -> source_store:bool -> measurement_implementation option) ->
  (unit -> 'a) ->
  'a

val uses_source_bindings : unit -> bool

(** The loops around the measurement being placed, innermost first (binder, lower bound, upper bound), as
    native allocation enters them: a provider may read the trips its target ranges over. *)
val loops_around : (string * Gexpr.idx * Gexpr.idx) list ref

type measurement

(** Placement consumes the manifest; it cannot choose another code or target. Omit [source_store] for
    anonymous internal measurements. Real source leaves pass whether their destination register is kept,
    including explicit false. *)
val place_measurement :
  ?source_store:bool ->
  start:Resource_frame.t ->
  block_name:string ->
  destination:Qppm_ast.csite ->
  measurement_protocol ->
  measurement

val measurement_body : ?depth:int -> measurement -> Qec_ast.prog
val measurement_finish : measurement -> Resource_frame.t
val measurement_binding : depth:int -> measurement -> Qppm_ast.csite * Qec_ast.csel

type preparation

val preparation : start:Resource_frame.t -> source:Gexpr.idx -> Qppm_ast.magic_species -> preparation
val preparation_body : preparation -> Qec_ast.prog
val preparation_finish : preparation -> Resource_frame.t

(** Source slot and allocated logical block, in preparation order. CCZ has three. *)
val preparation_bindings : preparation -> (Gexpr.idx * Gexpr.idx) list

(** Scratch (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B): commuting products measured
    as one `mergebatch`, each with its own helper, check slice and outcome slice. *)
type batch

val place_batch :
  start:Resource_frame.t ->
  block_name:string ->
  code:Code.block ->
  commuting:bool ->
  Qec_ast.ltarget list ->
  batch

val batch_body : batch -> Qec_ast.prog
val batch_finish : batch -> Resource_frame.t
val batch_binding : depth:int -> batch -> int -> Qec_ast.csel

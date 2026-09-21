(** Pure local lowering. Emission, reservations and returned bindings are projections
    of one plan. Source lookup/admission and control-flow state stay in Rules1. *)
(** After code admission and operand resolution, before choosing any allocation
    bases. Exact parent demand and conservative reservation stay distinct. *)
type measurement_protocol

val measurement_protocol : code:Code.block -> commuting:bool ->
  Qec_ast.ltarget -> measurement_protocol
val measurement_protocol_for_families : code_of:(string -> Code.block) -> commuting:bool ->
  Qec_ast.ltarget -> measurement_protocol
val measurement_resources : measurement_protocol -> Resource_frame.t

type measurement

(** Placement consumes the manifest; it cannot choose another code or target. *)
val place_measurement : start:Resource_frame.t -> block_name:string ->
  destination:Qppm_ast.csite -> measurement_protocol -> measurement
val measurement_body : measurement -> Qec_ast.prog
val measurement_finish : measurement -> Resource_frame.t
val measurement_binding : depth:int -> measurement -> Qppm_ast.csite * Qec_ast.csel

type preparation

val preparation : start:Resource_frame.t -> source:Gexpr.idx ->
  Qppm_ast.magic_species -> preparation
val preparation_body : preparation -> Qec_ast.prog
val preparation_finish : preparation -> Resource_frame.t

(** Source slot and allocated logical block, in preparation order. CCZ has three. *)
val preparation_bindings : preparation -> (Gexpr.idx * Gexpr.idx) list

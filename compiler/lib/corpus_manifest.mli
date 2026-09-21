(** Explicit release expectations. Loading checks the complete source inventory before
    any artifact can be written; filenames do not waive errors in manifest mode. *)
type expected = Compile | Control | Refuse of string
type stage = Qec | System | Fixture
type format = Raw | Census
type entry = { path : string; expected : expected; stage : stage; format : format }
type t
val load : root:string -> sources:string list -> string -> t
val find : t -> string -> entry
val positive_sources : t -> string list -> string list
val system_sources : t -> string list -> string list
val canonical_text : entry -> raw:string -> census:string -> string

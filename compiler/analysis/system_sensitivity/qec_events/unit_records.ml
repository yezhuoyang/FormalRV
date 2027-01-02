(* The records of one .qec unit: a number for each record an event reads or writes, and what the record stands for. *)

open Formalrv_compile
open Event_index

(* What a record stands for, for a caller composing units: the Pauli frame of a wire of this extraction, a source cell,
   or, in a run of statements, bits [lo, hi) of a band of the run's call frame.  Records not named live inside the
   unit. *)
type name =
  | Frame of int
  | Source of bool * bool * int (* register c, origin-relative, index *)
  | Cell of bool * (int * int) list * int
    (* a source cell that moves with the unit's placement: register c, the coefficient of each placement, the index at
         placements 0 ([Moved]) *)
  | Band_read of Qec_ast.creg * int * int (* read before the run writes it *)
  | Band_write of Qec_ast.creg * int * int (* written by an event of the run *)
  | All_sources (* every source cell at once: a wide parity's read (`walk wide-parities`) *)

type t = {
  mutable last : int;
  numbers : (name, int) Hashtbl.t; (* of frames and source cells: one record for each *)
  names : (int, name) Hashtbl.t option; (* receives the names of the records that other units may access *)
  cells : (int, unit) Hashtbl.t; (* the source cells among the records *)
  mutable relative : bool option; (* whether the unit's source cells are relative to the record origin *)
  needs : form list ref option; (* receives the needs of the moved source cells *)
  needs_seen : unit Form_set.t Lazy.t; (* the needs already there, of earlier extractions of the unit *)
}

let create ?names ?needs () : t =
  let needs_seen =
    lazy
      (let seen = Form_set.create 16 in
       Option.iter (fun t -> List.iter (fun n -> Form_set.replace seen n ()) !t) needs;
       seen)
  in
  {
    last = 0;
    numbers = Hashtbl.create 1024;
    names;
    cells = Hashtbl.create 64;
    relative = None;
    needs;
    needs_seen;
  }

(* a record of this unit alone *)
let fresh (t : t) : int =
  t.last <- t.last + 1;
  t.last

let named (t : t) (name : name) : int =
  let i = fresh t in
  Option.iter (fun names -> Hashtbl.replace names i name) t.names;
  i

let intern (t : t) (name : name) : int =
  match Hashtbl.find_opt t.numbers name with
  | Some i -> i
  | None ->
      let i = named t name in
      Hashtbl.add t.numbers name i;
      i

let frame (t : t) (wire : int) : int = intern t (Frame wire)
let is_source_cell (t : t) (record : int) : bool = Hashtbl.mem t.cells record

(* whether a list of records has the one that stands for every source cell *)
let reads_all_sources (t : t) (reads : int list) : bool =
  match Hashtbl.find_opt t.numbers All_sources with Some all -> List.mem all reads | None -> false

(* The source cell [reg] at the value [v] of its index. *)
let source_cell (t : t) (reg : Qppm_ast.creg) ~(index : Gexpr.idx) (v : value) : int =
  (match t.relative with
  | None -> t.relative <- Some v.origin
  | Some o when o <> v.origin -> refuse "QEC macro mixes origin-relative and absolute records"
  | Some _ -> ());
  let c = reg = Qppm_ast.C in
  let name =
    match v.rel with
    | Fixed -> Source (c, v.origin, v.base)
    | Moved (coefficients, zero, needs) ->
        (match t.needs with
        | Some known -> add_needs (Lazy.force t.needs_seen) known needs
        | None -> if needs <> [] then refuse "a source cell's index may truncate at another record placement");
        Cell (c, coefficients, zero)
    | Unmovable ->
        refuse "a source cell's index (%s) does not move with its record placement" (Gexpr.pp index)
  in
  let i = intern t name in
  Hashtbl.replace t.cells i ();
  i

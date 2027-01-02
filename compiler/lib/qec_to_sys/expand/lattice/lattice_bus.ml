(* The round units of a bus: one segment a block, and past the last one a column more. A unit's blocks are on one segment. *)

open Sysc_ir
open Lattice_records

type t = {
  e : Expand_env.env;
  merge : string;
  surgery : Seam_surgery.t;
  segment : int;  (** the qubits of a segment *)
  past : int;  (** the qubits past the last segment *)
  segments : int;
}

let make (e : Expand_env.env) ~(merge : string) (surgery : Seam_surgery.t) (bus : Seam_surgery.bus) : t =
  let segment = bus.depth * (bus.gap + surgery.w) and past = bus.depth * bus.gap in
  { e; merge; surgery; segment; past; segments = bus.segs }

(* The unit of some parts on a segment. [width]: the qubits of its part of the bus, if not the segment's. [home]: its block
   and whether that is an encoded ancilla, where it reaches one. [separate_own]: the block's own rows, which are the first,
   are in a band of their own. *)
let unit_of (x : t) ?(width = x.segment) ?(separate_own = false) ?home ~(segment : int) ~(tag : string)
    (surgery : Seam_surgery.t) (parts : Seam_surgery.part list) : round_unit =
  let rows = Lattice_unit.rows_of surgery parts in
  if rows = [] then refuse "%s: a lattice block without rows" x.e.unit_name;
  let first = segment * x.segment in
  let own = List.filter (function Seam_surgery.Own _ -> true | _ -> false) parts in
  let bands =
    let count = List.length rows and own = List.length (Lattice_unit.rows_of surgery own) in
    if separate_own then [ ("cbase", own); ("cbase2", count - own) ] else [ ("cbase", count) ]
  in
  let port = Option.fold ~none:false ~some:snd home in
  let name digest =
    Printf.sprintf "busRound_%s_%s_%s%s_%s" surgery.codes.(0).name (Code.pauli_pretty surgery.letter) tag
      (if port then "_port" else "")
      digest
  in
  Lattice_unit.use x.e ~merge:x.merge surgery
    {
      homes = Option.to_list home;
      own = own <> [];
      part = (Seam_surgery.anc_base surgery + first, width);
      segment = first;
      bands;
      rows;
      name;
    }

(* The units of block [b]: its own checks (the declared band), and its faces with the bus and its segment's faces (the
   invented band). [last]: the last fixed block of a bus without a family takes the faces past the last segment too. *)
let of_block (x : t) (f : Qec_ast.lfactor) ~(last : bool) (b : int) =
  let home = (Lattice_unit.home x.surgery b, Expand_operands.is_port f) in
  let faces = [ Seam_surgery.Face b; Seam_surgery.Seg b ] @ if last then [ Seam_surgery.Tail ] else [] in
  let width = if last then x.segment + x.past else x.segment in
  let own = lazy (unit_of x ~home ~segment:b ~tag:"own" x.surgery [ Own b ]) in
  let faces_alone = lazy (unit_of x ~width ~home ~segment:b ~tag:"faces" x.surgery faces) in
  let merged =
    lazy (unit_of x ~width ~separate_own:true ~home ~segment:b ~tag:"block" x.surgery (Own b :: faces))
  in
  ([ (Own b, own); (Faces b, faces_alone) ], merged)

(* The units of the members, which are those of every representative one. [unread]: the construction with no member read. *)
let of_members (x : t) ~(fixed : int) ~(port : bool) (unread : Seam_surgery.t) : member_units =
  let of_member b : member_units =
    let home = (Lattice_unit.home x.surgery b, port) in
    let unread = unit_of x ~segment:b ~tag:"edge" unread [ Edge b; Seg b ] in
    let read = unit_of x ~home ~segment:b ~tag:"faces" x.surgery [ Face b; Seg b ] in
    let own = unit_of x ~home ~segment:b ~tag:"own" x.surgery [ Own b ] in
    { own; read; unread }
  in
  let first = of_member fixed in
  for b = fixed + 1 to fixed + Lattice_choice.representatives - 1 do
    if of_member b <> first then refuse "%s: a family's members differ in their lattice units" x.e.unit_name
  done;
  first

let units (x : t) (fixed : Qec_ast.lfactor array) (family : (Qec_ast.fan * Seam_surgery.t) option) :
    Lattice_records.units =
  let count = Array.length fixed in
  let blocks = Array.mapi (fun b f -> of_block x f ~last:(family = None && b = count - 1) b) fixed in
  let of_family ((fan : Qec_ast.fan), unread) =
    of_members x ~fixed:count ~port:(Expand_operands.is_port fan.ffactor) unread
  in
  let members = Option.map of_family family in
  let tail () =
    if Lattice_unit.rows_of x.surgery [ Tail ] = [] then None
    else Some (unit_of x ~width:x.past ~segment:x.segments ~tag:"tail" x.surgery [ Tail ])
  in
  {
    separate = List.concat_map fst (Array.to_list blocks);
    merged = Array.map (fun (_, merged) -> Some merged) blocks;
    pair = None;
    members;
    tail = (if family = None then None else tail ());
  }

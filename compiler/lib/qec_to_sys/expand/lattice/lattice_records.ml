(* Lattice surgery (`lattice-surgery`), what the expansion keeps of an open merge.

   A canonical merge of logicals 0 of planar blocks of one code, X or Z, is measured by lattice surgery. `Seam_surgery`
   builds the merged code from the declarations and certifies it: the rows commute, they measure the product and nothing
   else, the merged code keeps the other logicals, the byproducts are right. The `.qec` is unchanged; this is its lowering.

   - One block or two: the seam strip. Of two blocks with different letters B is turned by H on every qubit around the
     merge, its code then the Hadamard view of A's (`Seam_surgery.hadamard`), so the product is of one letter.
   - Three or more, or a family: the bus, w rows deep along every block, one segment a block; a factor of the other letter
     is turned as above. The members of a family are the segments after the fixed factors', each read or not as its mask
     says: a member not read is left alone, and the bus keeps its own near edge along it. As in the canonical extraction, a
     member's slots are decoded whether or not it is read (L3's masked slots: decoded, never written); the product reads
     only the slots written.

   The ladder or cat of the canonical product spreads one fault along the logical (Stim: circuit distance 1); these checks
   are low weight and measured every round (distance d, docs/design/STIM_LER_EXPORT.md, "Lattice surgery").

   - The merge (`Lattice_merges`) prepares the strip or bus and turns the blocks of the other letter.
   - The extraction (`Lattice_extraction`) runs the merged rounds: the blocks' own rows into the declared syndrome band,
     slot by slot as the canonical extraction lays it out, the other units' rows into an invented band. Each round writes
     its product's parity to the even bit of the outcome band and the helper's X (|+>: 0) to its odd bit, so the last two
     bits read the product, as the canonical merge's do.
   - The split (`Lattice_split`) reads the strip or bus in Z, decodes it, reads the helper in Z as the canonical split does,
     turns the blocks back and applies each byproduct on the parity of its line. *)

open Gexpr
open Sysc_ir

(* A round unit (`Lattice_unit`): one call measures its rows once. *)
type round_unit = {
  name : string;
  rows : int;
  product : int list;  (** its rows that the product reads *)
  bridges : int list;
      (** the qubits of the strip or bus that it reaches beyond its own part, as offsets from its segment's
          first *)
  bands : (string * int) list;
      (** the bands that its rows are written to, in the order of the rows: all to `cbase`; or a block's own
          checks to `cbase` (declared) and its faces to `cbase2` (invented); or A's own to `cbase`, B's to
          `cbaseB` and both blocks' faces to `cbase2` *)
}

(** Where a band starts among the rows of a unit, and how many rows it has: 0 where the unit has no such band.
*)
let band_at (u : round_unit) (band : string) : int * int =
  let rec from k = function
    | [] -> (k, 0)
    | (name, count) :: rest -> if name = band then (k, count) else from (k + count) rest
  in
  from 0 u.bands

(* The units of a member of a family: its own checks (one loop over the members, as the declared band lays out their
   slots); where it is read, its faces with the bus and its segment's faces; where it is not, its near edge and its
   segment's faces *)
type member_units = { own : round_unit; read : round_unit; unread : round_unit }

(* What a unit of fixed block b measures: its own checks (into the declared band), or its faces with the strip or bus and,
   on a bus, the faces of its segment (into an invented band) *)
type role = Own of int | Faces of int

(* The units of a merge. Those of the fixed blocks are registered when they are called. *)
type units = {
  separate : (role * round_unit Lazy.t) list;
  merged : round_unit Lazy.t option array;
      (** a fixed block's own checks and faces in one unit, for a slot that is surely present *)
  pair : round_unit Lazy.t option;
      (** the two blocks of a strip, their own checks and faces in one unit, where both slots are surely
          present *)
  members : member_units option;
  tail : round_unit option;  (** the faces past the last segment of a family's bus *)
}

(* An open merge *)
type merge = {
  construction : Seam_surgery.t;  (** a family's with its representative members *)
  fixed : Qec_ast.lfactor array;  (** block b is factor b *)
  fan : Qec_ast.fan option;  (** a family, whose members are the later segments of the bus *)
  turned : bool array;  (** a fixed factor of the other letter: H on every qubit around the merge *)
  group : string;  (** the strip or bus *)
  size : idx;  (** its qubits *)
  segment : int;  (** the qubits of a segment of a bus; 0 on a strip *)
  units : units;
  outcome : Qec_ast.band;  (** two bits a round *)
  folded : band list;  (** the conditions of held frames that flip its product *)
  mutable syndrome : (string * idx * Qec_ast.band) option;
      (** once extracted: the invented band, the rounds, and the declared band *)
  mutable raw : (string * idx) option;
      (** with [folded]: the band of the rounds' raw products, and the rounds *)
  mutable decodes : prog list;
      (** The decodes of the invented band, held from the extraction to the split, which emits them after its
          readout: a decode is classical, so the strip is read right after the last merged round, not a
          decoder latency later (a loop of decodes is a barrier of P6). *)
}

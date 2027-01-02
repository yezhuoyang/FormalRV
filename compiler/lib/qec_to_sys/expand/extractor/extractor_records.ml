(* Merges measured by the canonical extractor of a code (`extractors`, with `layered-windows`; off unless named).

   A `mask=input` family merge whose members are literal blocks and labels (the table write of a lookup: X on an ancilla
   and on the bits of a word that a table's entry selects) is measured by the merged code of its code's canonical
   extractor (`Lp_extractor`; Zheng, Zheng, Jiang and Xu, arXiv:2607.28605v2), not through a cat state. Every block of
   the product is a slot: its copy of the extractor's graph on edge qubits, joined to the next slot's by one bridge qubit
   on the two bridging vertices (the paper's section on bridging: its reference's adapter at one edge).

   - `Extractor_opening`, the merge: the edge and bridge qubits; the guards' cells of the members; the helper's own check.
   - `Extractor_rounds`, its extraction: in each round one call of a round unit (`Extractor_round_unit`) for each slot.
   - `Extractor_readout`, its split: every edge and bridge qubit read in Z, and the corrections.

   What checks them: `Lp_extractor.certify` on the rows, once for each code and letter; C2 on each round unit and on the
   merge as emitted (`Extractor_templates`). *)

open Sysc_ir

(* `extractors` *)
let enabled = ref false

type slot = {
  factor : Qec_ast.lfactor;  (** its block; logical 0 *)
  labels : (int * band option) list;  (** its labels in the product: always, or under a source cell *)
  block : int option;  (** a slot of members: its block *)
  round : string;  (** its round unit *)
  guards : int;  (** a slot of members: the first of its guards' cells *)
}

(* Slots of members on consecutive blocks with one set of labels, where the source cell of each label moves by [step]
   from a slot to the next *)
type run = { first : int; length : int; step : int }

(* A merge as emitted *)
type merge = {
  of_unit : string;
  name : string;
  extractor : Lp_extractor.t;
  slots : slot array;
  edges : string;  (** the group of the edge qubits, slot by slot, then of the bridges *)
  cells : string;  (** the guards' cells *)
  rounds : int;
  outcome : Qec_ast.band;  (** two bits a round *)
  round : string;  (** the binder of its rounds in the opening and in the outcome's parities *)
  runs : run list;
  opening : prog;
  mutable extraction : prog;  (** `Skip` until it is extracted *)
  mutable readout : prog;  (** `Skip` until it is split *)
  mutable round_binders : string list;  (** the binders of its loops over the rounds *)
}

let merges : merge list ref = ref []

(** The merge [name] of a unit that is not split yet. *)
let open_merge ~(of_unit : string) (name : string) : merge option =
  match List.find_opt (fun (m : merge) -> m.of_unit = of_unit && m.name = name) !merges with
  | Some m when m.readout = Skip -> Some m
  | _ -> None

(* A row of a round unit: its check qubit, its sites, those under a guard, and its outcome *)
type row = { check : qubit; sites : (qubit * Code.pauli) list; guarded : (qubit * int) list; outcome : band }

(* A round unit, as C2 reads it (`Extractor_unit_check`) *)
type certificate = {
  unit_name : string;
  extractor : Lp_extractor.t;
  fixed : int list option;  (** a slot of fixed factors: its labels *)
  rows : row array;
  cell : int -> band;  (** a guard's cell in the unit *)
}

let certificates : certificate list ref = ref []

let reset () =
  enabled := false;
  merges := [];
  certificates := []

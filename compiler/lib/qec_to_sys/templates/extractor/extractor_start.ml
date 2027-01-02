(* The state that a merge starts from, at one pattern of its source cells: the slots' blocks in the +1 eigenstate
   of every logical and check of the other letter, with the checks of the product's letter measured. *)

open Sysc_ir
open Fragment_simulation
module T = Sysc_stab
module Run = Extractor_run
module Slots = Extractor_slots

type t = {
  run : Run.t;
  selected : bool array array; (* of each slot run: its labels in the product *)
  first : (int * int, T.aff) Hashtbl.t; (* of (slot, check): the first value, for the product's letter *)
}

(* Two kinds of source cell values, then random ones. *)
let patterns = [ 0; 1; 2; 3 ]
let cell_value st = function 0 -> false | 1 -> true | _ -> Random.State.bool st

let block_sites (slots : Slots.t) qubits s sites =
  List.map (fun (i, pauli) -> (Hashtbl.find qubits (Slots.data slots s i), pauli)) sites

(* The qubits of the slots run, and the bridges between them and to the first slot left out. *)
let number_qubits (slots : Slots.t) : (string, int) Hashtbl.t =
  let qubits = Hashtbl.create 4096 in
  let add key =
    if Hashtbl.mem qubits key then mismatch "%s: two of its qubits are one (%s)" slots.what key;
    Hashtbl.replace qubits key (Hashtbl.length qubits)
  in
  for s = 0 to slots.run - 1 do
    for i = 0 to slots.extractor.code.n - 1 do
      add (Slots.data slots s i)
    done;
    for e = 0 to Array.length slots.extractor.edges - 1 do
      add (Slots.edge slots s e)
    done
  done;
  for b = 0 to (if Slots.all_run slots then slots.run - 1 else slots.run) - 1 do
    add (Slots.bridge slots b)
  done;
  qubits

let prepare_blocks (slots : Slots.t) state qubits =
  let { code; letter; _ } : Lp_extractor.t = slots.extractor in
  let letter = Surgery_algebra.code_pauli letter in
  let first = Hashtbl.create 1024 in
  for s = 0 to slots.run - 1 do
    if letter <> Code.PX then
      for i = 0 to code.n - 1 do
        T.h state (Hashtbl.find qubits (Slots.data slots s i))
      done;
    List.iteri
      (fun c (check : Code.oper) ->
        if Code.uniform_kind check = Some letter then
          Hashtbl.replace first (s, c)
            (T.measure state ~negative:check.negative (block_sites slots qubits s check.sites)))
      code.stabs
  done;
  first

(* The values of the source cells, and the labels of each slot that they select. *)
let select_labels (slots : Slots.t) pattern =
  let st = Random.State.make [| 20261113; pattern |] in
  let known = Hashtbl.create 1024 in
  let of_slot s =
    let mask = Array.make slots.extractor.labels false in
    List.iter
      (fun (label, cell) ->
        let value = Option.fold ~none:true ~some:(fun _ -> cell_value st pattern) cell in
        Option.iter (fun band -> Hashtbl.replace known (Extractor_names.cell [] band 0) value) cell;
        mask.(label) <- value)
      slots.merge.xm_slots.(s).xs_labels;
    mask
  in
  let selected = Array.init slots.run of_slot in
  (known, selected)

(* A wide product has thousands of guard cells on the slots left out. *)
let cells_left_out (slots : Slots.t) =
  let cells = Hashtbl.create 1024 in
  for s = slots.run to Slots.count slots - 1 do
    let slot = slots.merge.xm_slots.(s) in
    if slot.xs_block <> None then
      for g = 0 to Array.length slots.extractor.guards - 1 do
        let band = BI (slots.merge.xm_cells, Lit (slot.xs_guards + g), Lit 1) in
        Hashtbl.replace cells (Extractor_names.cell [] band 0) ()
      done
  done;
  cells

(* The selected rows of every slot, where a qubit in two of them cancels. *)
let product (slots : Slots.t) qubits selected : Run.operator =
  let { code; letter; _ } : Lp_extractor.t = slots.extractor in
  let sites = Hashtbl.create 64 in
  let toggle (q, pauli) =
    if Hashtbl.mem sites q then Hashtbl.remove sites q else Hashtbl.replace sites q pauli
  in
  Array.iteri
    (fun s mask ->
      Array.iteri
        (fun label on ->
          if on then
            List.iter toggle
              (block_sites slots qubits s (Surgery_algebra.logical_row code letter label).sites))
        mask)
    selected;
  if not (Slots.all_run slots) then toggle (Hashtbl.find qubits (Slots.bridge slots (slots.run - 1)), Code.PX);
  List.sort compare (List.of_seq (Hashtbl.to_seq sites))

let prepare (slots : Slots.t) pattern : t =
  let { code; letter; _ } : Lp_extractor.t = slots.extractor in
  let qubits = number_qubits slots in
  let state = T.create (Hashtbl.length qubits) in
  let first = prepare_blocks slots state qubits in
  let known, selected = select_labels slots pattern in
  let frame port = (Expand_ladders.frame_name ?tag:(Expand_env.code_tag code) letter ~port [], port) in
  let run : Run.t =
    {
      slots;
      state;
      qubits;
      product = product slots qubits selected;
      known;
      measured = Hashtbl.create 4096;
      readouts = Hashtbl.create 1024;
      left_out = cells_left_out slots;
      frames = [ frame false; frame true ];
      value = None;
      missing = 0;
      flip = Extractor_plant.planted Flipped_cell;
    }
  in
  { run; selected; first }

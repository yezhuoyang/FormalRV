(* The merge of a product that an extractor measures: the edge and bridge qubits, in |0>; for a slot of members the guards'
   cells (a slot of fixed factors has its rows resolved in its round unit); and the helper's own X check in each round, which
   is outcome bit 1 of the round. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks

(* A product that an extractor measures *)
type product = {
  extractor : Lp_extractor.t;
  fan : Qec_ast.fan;
  source : idx;  (** the source cell of the member [first] *)
  first : int;
  members : (int * int * int) list;  (** each with its index, block and label *)
  fixed : (Qec_ast.lfactor * int) list;  (** the factors outside the family, with their labels *)
}

let literal (i : idx) : int option = match fold i with Lit n -> Some n | _ -> None

(* A labelled factor on an encoded ancilla *)
let fixed_factor letter (f : Qec_ast.lfactor) : (Qec_ast.lfactor * int) option =
  if f.lkind = letter && f.lsel = None && is_port f then
    Option.map (fun label -> (f, label)) (literal f.logical)
  else None

let product_of (e : env) (target : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : product option =
  let ( let* ) = Option.bind in
  let only_if holds = if holds then Some () else None in
  let* () = only_if (!Extractor_records.enabled && !Window_slots.layered_windows && e.families = None) in
  let* fan = m.mfan in
  let letter = fan.ffactor.lkind in
  let* () = only_if (fan.finput && fan.frec = None && letter <> Qppm_ast.Y && not (is_port fan.ffactor)) in
  let* members = labelled_members fan in
  let* source = fan.fsrc in
  let* first = literal fan.flo in
  let fixed = List.filter_map (fixed_factor letter) target in
  let* () = only_if (List.compare_lengths fixed target = 0) in
  let* extractor = Code_extractor.find e letter in
  let labels = List.map (fun (_, _, label) -> label) members @ List.map snd fixed in
  let* () = only_if (List.for_all (fun label -> label < extractor.labels) labels) in
  Some { extractor; fan; source; first; members; fixed }

(* The fixed factors by block, in the product's order: a block's first factor and its labels *)
let by_block (fixed : (Qec_ast.lfactor * int) list) : (Qec_ast.lfactor * int list) list =
  let key (f : Qec_ast.lfactor) = Polynomial_forms.canon_key f.patch in
  let add groups (f, label) =
    let same (g, _) = key g = key f in
    if List.exists same groups then
      List.map (fun (g, labels) -> (g, if same (g, labels) then labels @ [ label ] else labels)) groups
    else groups @ [ (f, [ label ]) ]
  in
  List.fold_left add [] fixed

(* The slots: the fixed factors' blocks in the product's order, then the members' blocks upwards *)
let slots_of (e : env) (p : product) (blocks : int list) : Extractor_records.slot array =
  let x = p.extractor and fixed = by_block p.fixed in
  let before = List.length fixed in
  let count = before + List.length blocks in
  let unit_of ~port ~fixed s =
    Extractor_round_unit.use x { port; fixed; left = s > 0; right = s < count - 1 }
  in
  let of_block i block : Extractor_records.slot =
    let source v = BS (Qppm_ast.C, fold (Add (p.source, Lit (v - p.first)))) in
    let label (v, b, label) = if b = block then Some (label, Some (source v)) else None in
    {
      factor = { p.fan.ffactor with patch = Lit block; logical = Lit 0 };
      labels = List.filter_map label p.members;
      block = Some block;
      round = unit_of ~port:false ~fixed:None (before + i);
      guards = i * Array.length x.guards;
    }
  in
  let of_fixed s ((f : Qec_ast.lfactor), labels) : Extractor_records.slot =
    let labels = List.sort_uniq compare labels in
    {
      factor = { f with logical = Lit 0 };
      labels = List.map (fun label -> (label, None)) labels;
      block = None;
      round = unit_of ~port:true ~fixed:(Some labels) s;
      guards = 0;
    }
  in
  let members = List.mapi of_block blocks in
  let slots = Array.of_list (List.mapi of_fixed fixed @ members) in
  Array.iter
    (fun (s : Extractor_records.slot) ->
      if List.mem_assoc s.round e.qec_gadgets then
        refuse "gadget `%s` shadows an extractor's round unit" s.round)
    slots;
  slots

let emit (e : env) (target : Qec_ast.ltarget) (m : Qec_ast.merged_blk) (p : product) : prog =
  let x = p.extractor in
  let blocks = List.sort_uniq compare (List.map (fun (_, block, _) -> block) p.members) in
  let slots = slots_of e p blocks in
  let count = Array.length slots and words = List.length blocks in
  let edges = fresh e "ext" in
  let cells = fresh e "extg" in
  let bands = Merge_bands.read e m ~rounds:(rounds_of e) in
  let words_of =
    Array.of_list (List.map (fun b -> (b, Guard_cells.word_of p.members ~first:p.first b)) blocks)
  in
  (* no bridge comes before the first slot of the product, so its unit is another one *)
  let runs = Guard_cells.runs ~alone:(count = words) words_of in
  let guards = Guard_cells.write e x ~source:p.source ~cells words_of runs in
  Merge_bands.open_seam e target m ~helper:bands.helper ~rounds:bands.rounds;
  let edge_qubits = (count * Array.length x.edges) + count - 1 in
  let opening =
    seq_all
      (List.concat
         [
           [ Def (edges, Lit edge_qubits, GPhys); IDef (cells, Lit (words * Array.length x.guards), Rec) ];
           guards;
           [ Merge_bands.(in_rounds bands (helper_check bands)) ];
         ])
  in
  let in_product (r : Extractor_records.run) = { r with first = count - words + r.first } in
  let merge : Extractor_records.merge =
    {
      of_unit = e.unit_name;
      name = m.mname;
      extractor = x;
      slots;
      edges;
      cells;
      rounds = bands.rounds;
      outcome = m.mout;
      round = bands.round;
      runs = List.map in_product runs;
      opening;
      extraction = Skip;
      readout = Skip;
      round_binders = [ bands.round ];
    }
  in
  Extractor_records.(merges := merge :: !merges);
  opening

(** The merge, where the option is on and the product is one that an extractor measures. *)
let expand (e : env) (target : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog option =
  Option.map (emit e target m) (product_of e target m)

(* The split of a merge that an extractor measures: every edge and bridge qubit is read in Z and decoded, then the
   corrections (`Lp_extractor`, "what the readout of the edges corrects"). For each logical of a slot and each site that
   its conjugate meets: the logical's row of the product's letter, under that site's guard and the parity of the readouts
   on the path from the first slot's bridging vertex. That path is the bridges before the slot, then the path inside it: a
   record for each slot has the parity of the first part, a record for each slot and vertex that of the second, and the row
   is met once under each of the two. A run of slots is one loop, a trip a slot: its trips are on different blocks and write
   records that lie together. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks

type readout = {
  merge : Extractor_records.merge;
  read : string;  (** the readouts, in the order of the qubits *)
  before : string;  (** for each slot, the parity of the bridges before it *)
  inside : string;  (** for each slot and vertex of [vertices], the parity of the path inside the slot *)
  paths : int list array;
  sites : (int * int) list array;
      (** for each logical, the sites that its conjugate meets: a vertex and a guard *)
  vertices : int list;  (** the vertices of the sites that the slot's first vertex is not *)
}

let count (r : readout) = Array.length r.merge.slots
let edges (r : readout) = Array.length r.merge.extractor.edges
let vertex_count (r : readout) = max 1 (List.length r.vertices)

(* The record of the path to vertex [v] inside the slot at [slot] *)
let inside_record (r : readout) (slot : idx) (v : int) : band =
  let index = Option.get (List.find_index (Int.equal v) r.vertices) in
  BI (r.inside, fold (Add (Mul (slot, Lit (vertex_count r)), Lit index)), Lit 1)

let before_records (e : env) (r : readout) : prog list =
  if count r < 2 then []
  else begin
    let slot = fresh e "rv_slot" in
    Hashtbl.replace independent_binders slot ();
    let bridges = BI (r.read, Lit (count r * edges r), Var slot) in
    let parity =
      Parity (fresh e "rv_parity", Lit 1, Lit 1, [ bridges ], BI (r.before, Var slot, Lit 1), Var slot)
    in
    [ For (slot, Lit 1, Lit (count r), Op parity) ]
  end

(* The row of logical [i] on the block of [factor], under [records] *)
let correction (e : env) (r : readout) (factor : Qec_ast.lfactor) (i : int) (records : band list) : prog =
  let letter = r.merge.extractor.letter in
  let factor = { factor with logical = Lit i; lkind = letter } in
  check_family e factor;
  let port = is_port factor and code = factor_code e factor in
  let helper = frame_name ?tag:(code_tag code) letter ~port [] in
  need_helper (lazy (frame_helper code letter ~port [])) helper;
  Guard (records, Call (helper, [ Lit i; block_base e factor ]))

(* The corrections of the slot at [slot]. [guard]: the cells under which a guard's sites are connected, or None where they
   are not. *)
let of_slot (e : env) (r : readout) ~(slot : idx) ~(guard : int -> band list option)
    (factor : Qec_ast.lfactor) : prog list =
  let path v =
    let at k length = BI (r.read, fold (Add (Mul (slot, Lit (edges r)), k)), length) in
    Window_parities.parity_of_bits ~sparse:true e ~at r.paths.(v) (inside_record r slot v)
  in
  let inside = List.map path r.vertices in
  let first = fold slot = Lit 0 in
  let of_site i (v, g) =
    match guard g with
    | None -> []
    | Some cells ->
        let along_path = if r.paths.(v) = [] then [] else [ inside_record r slot v ] in
        let before = if first then [] else [ BI (r.before, slot, Lit 1) ] in
        List.map (fun record -> correction e r factor i (record :: cells)) (along_path @ before)
  in
  let of_logical i sites = List.concat_map (of_site i) sites in
  inside @ List.concat (Array.to_list (Array.mapi of_logical r.sites))

(* A slot of fixed factors: its guards have known values. *)
let of_fixed (e : env) (r : readout) (s : int) (slot : Extractor_records.slot) : prog list =
  let x = r.merge.extractor in
  if slot.block <> None then []
  else
    let connected =
      Lp_extractor.guard_values x (Array.init x.labels (fun i -> List.mem_assoc i slot.labels))
    in
    of_slot e r ~slot:(Lit s) ~guard:(fun g -> if connected.(g) then Some [] else None) slot.factor

let of_run (e : env) (r : readout) ({ first; length; _ } : Extractor_records.run) : prog list =
  let slot = r.merge.slots.(first) in
  let guard cell g = Some [ BI (r.merge.cells, cell (slot.guards + g), Lit 1) ] in
  if length = 1 then of_slot e r ~slot:(Lit first) ~guard:(guard (fun cell -> Lit cell)) slot.factor
  else begin
    let t = fresh e "rv_slot" in
    Hashtbl.replace independent_binders t ();
    let guards = Array.length r.merge.extractor.guards in
    let cell c = fold (Add (Lit c, Mul (Lit guards, Var t))) in
    let factor = { slot.factor with patch = fold (Add (slot.factor.patch, Var t)) } in
    let outer = e.loops in
    e.loops <- (t, Lit 0, Lit length) :: outer;
    let trip =
      Fun.protect ~finally:(fun () -> e.loops <- outer) @@ fun () ->
      of_slot e r ~slot:(Add (Lit first, Var t)) ~guard:(guard cell) factor
    in
    [ For (t, Lit 0, Lit length, seq_all trip) ]
  end

let emit (e : env) (merge : Extractor_records.merge) : prog =
  let x = merge.extractor in
  let paths = Lp_extractor.paths x ~root:Extractor_round_unit.bridge_vertex in
  let sites = Lp_extractor.conjugate_sites x in
  let reached = List.concat_map (List.map fst) (Array.to_list sites) in
  let vertices = List.sort_uniq compare (List.filter (fun v -> paths.(v) <> []) reached) in
  let read = fresh e "extr" in
  let before = fresh e "extb" in
  let inside = fresh e "extt" in
  let qubit = fresh e "rv_read" in
  let r = { merge; read; before; inside; paths; sites; vertices } in
  let slots = count r in
  let width = Lit ((slots * edges r) + slots - 1) in
  let before_slots = before_records e r in
  let fixed = List.concat (Array.to_list (Array.mapi (of_fixed e r) merge.slots)) in
  let members = List.concat_map (of_run e r) merge.runs in
  (* The two groups of parities are defined before the readouts, so that they lie below them: a parity over a path reads the
     readouts by offsets of a listing table, a read whose upper end the scheduler does not evaluate, and it would follow
     every write above the readouts' base. *)
  seq_all
    (List.concat
       [
         (if slots < 2 then [] else [ IDef (before, Lit slots, Rec) ]);
         [
           IDef (inside, Lit (slots * vertex_count r), Rec);
           IDef (read, width, Rec);
           For
             ( qubit,
               Lit 0,
               width,
               Op (Meas (Sys_ast.BZ, QG (merge.edges, Var qubit), BI (read, Var qubit, Lit 1))) );
           Op (Decode (Lit 1, [ BI (read, Lit 0, width) ], None));
         ];
         before_slots;
         fixed;
         members;
       ])

(** The corrections of the split of the merge [name], where an extractor measured it; otherwise nothing. *)
let expand (e : env) (name : string option) : prog =
  match Option.bind name (Extractor_records.open_merge ~of_unit:e.unit_name) with
  | None -> Skip
  | Some merge ->
      if merge.extraction = Skip then
        refuse "%s: the merge `%s` is split before its extraction" e.unit_name merge.name;
      merge.readout <- emit e merge;
      merge.readout

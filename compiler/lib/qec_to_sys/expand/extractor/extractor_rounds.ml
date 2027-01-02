(* The extraction of a merge that an extractor measures. In each round every slot's round unit is called once: the block's
   checks, the deformed ones with their connected edges, at the block's place in the declared syndrome band; the vertex
   checks and the flux rows in a band of this unit. Then that band is decoded, a slot a job, and bit 0 of each round's
   outcome is the parity of the round's vertex checks of every slot. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

(* The blocks that the extraction covers: its parents, each with its presence and its place, then the members' blocks *)
type cover = {
  parents : (Qec_ast.lfactor * idx * idx) list;
  places : int;  (** the places of the parents *)
  first : int;  (** the first block of the range *)
  blocks : int;
}

let range_of (e : env) (fan : Qec_ast.fan) (site : Qec_ast.extract_site) : int * int =
  match site.erange with
  | Some (family, range) when family = fan.ffactor.lfam -> (
      match (fold range.lo, fold range.hi) with
      | Lit lo, Lit hi when hi > lo -> (lo, hi - lo)
      | _ ->
          refuse
            "%s: the extraction of a merge measured by an extractor names its members' blocks by a literal \
             range"
            e.unit_name)
  | _ ->
      refuse "%s: the extraction of a merge measured by an extractor is `over` its members' blocks"
        e.unit_name

let cover_of (e : env) (name : string) (target : Qec_ast.ltarget) (fan : Qec_ast.fan)
    (site : Qec_ast.extract_site) : cover =
  let parents, places =
    match
      Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name:(Some name)
        ~last_parents:(Some target) (Some site)
    with
    | Ok plan -> Qec_extraction_targets.slots plan
    | Error why -> refuse "%s" why
  in
  let first, blocks = range_of e fan site in
  match fold places with
  | Lit places -> { parents; places; first; blocks }
  | _ -> refuse "%s: the extraction's parent blocks are not a literal count" e.unit_name

(* The place of a slot's block in the declared band *)
let place_of (e : env) (c : cover) (slot : Extractor_records.slot) : int =
  match slot.block with
  | Some b when b >= c.first && b < c.first + c.blocks -> c.places + (b - c.first)
  | Some b -> refuse "%s: block %d of the product is outside the extraction's range" e.unit_name b
  | None -> (
      let key (f : Qec_ast.lfactor) = (is_port f, Polynomial_forms.canon_key f.patch) in
      match List.find_opt (fun (f, _, _) -> key f = key slot.factor) c.parents with
      | None -> refuse "%s: a fixed factor's block is no parent of the extraction" e.unit_name
      | Some (_, present, place) -> (
          match (fold present, fold place) with
          | Lit 1, Lit place -> place
          | _ -> refuse "%s: a fixed factor's block is not a present parent of the extraction" e.unit_name))

(* Where the rounds write *)
type bands = {
  work : string;  (** the check qubits of the blocks that are no slot *)
  syndrome : idx;  (** the first bit of the declared band *)
  rows : string;  (** the outcomes of the vertex checks and the flux rows *)
  round : string;
}

(* The blocks that are no slot: their own rounds *)
let other_rounds (e : env) (fan : Qec_ast.fan) (c : cover) (b : bands) ~(syndrome_at : int -> idx)
    ~(taken : int list) : prog list =
  let checks = per_round e in
  let plain (f : Qec_ast.lfactor) place =
    let helper = Expand_env.round_helper_name ~port:(is_port f) None in
    Round_helpers.use_helper e helper;
    let before = Add (Mul (Var b.round, Lit (c.places + c.blocks)), Lit place) in
    let qubits = fold (Add (Var (base_var b.work), Mul (before, Lit checks))) in
    Call (helper, [ block_base e f; qubits; syndrome_at place ])
  in
  let of_block i =
    let place = c.places + i in
    if List.mem place taken then None
    else Some (plain { fan.ffactor with patch = Lit (c.first + i); logical = Lit 0 } place)
  in
  let of_parent (f, present, place) =
    match (fold present, fold place) with
    | Lit 1, Lit place when not (List.mem place taken) -> Some (plain f place)
    | Lit 1, Lit _ | Lit 0, _ -> None
    | _ -> refuse "%s: a parent block of the extraction is present under a condition" e.unit_name
  in
  let blocks = List.filter_map of_block (List.init c.blocks Fun.id) in
  List.filter_map of_parent c.parents @ blocks

(* The rows of a slot in a round: its vertex checks, then its flux rows *)
let rows_of_slot (x : Lp_extractor.t) : int = Lp_extractor.vertices x + Array.length x.flux

(* The call of slot [s]; the bridges lie after the edges of every slot. *)
let call (e : env) (merge : Extractor_records.merge) (b : bands) ~(syndrome : idx) (s : int) : prog =
  let x = merge.extractor and slot = merge.slots.(s) in
  let count = Array.length merge.slots and edges = Array.length x.edges and rows = rows_of_slot x in
  let edge i = fold (Add (Var (base_var merge.edges), Lit i)) in
  let bridge i = edge ((count * edges) + i) in
  let rows_at = Add (Lit (s * merge.rounds * rows), Mul (Var b.round, Lit rows)) in
  Call
    ( slot.round,
      List.concat
        [
          [ block_base e slot.factor; edge (s * edges); syndrome; bridge (count - 1) ];
          (if s > 0 then [ bridge (s - 1) ] else []);
          (if s < count - 1 then [ bridge s ] else []);
          [ fold (Add (Var (base_var b.rows), rows_at)) ];
          (if slot.block <> None then [ fold (Add (Var (base_var merge.cells), Lit slot.guards)) ] else []);
        ] )

(* The decode of the rows, a slot a job, then bit 0 of each round's outcome *)
let outcomes (e : env) (merge : Extractor_records.merge) (b : bands) : prog list =
  let x = merge.extractor and r = merge.rounds and count = Array.length merge.slots in
  let rows = rows_of_slot x and vertices = Lp_extractor.vertices x in
  let slot = fresh e "rv_extp" in
  let decode s = Op (Decode (Lit r, [ BI (b.rows, Lit (s * r * rows), Lit (r * rows)) ], None)) in
  let vertex_rows = fold (Add (Mul (Var slot, Lit (r * rows)), Mul (Var merge.round, Lit rows))) in
  let into = BQ (Rec, fold (Add (merge.outcome.lo, Mul (Var merge.round, Lit 2))), Lit 1) in
  let product =
    Parity (slot, Lit count, Lit 1, [ BI (b.rows, vertex_rows, Lit vertices) ], into, Lit (count * vertices))
  in
  List.init count decode @ [ For (merge.round, Lit 0, Lit r, Op product) ]

(* Two neighbouring slots' units both hold their bridge in the round's route, so one follows the other. The even slots are
   called first and the odd ones after them, so no slot waits for more than its neighbours. *)
let even_then_odd (calls : prog list) : prog list =
  let of_parity k = List.filteri (fun s _ -> s mod 2 = k) calls in
  of_parity 0 @ of_parity 1

let emit (e : env) (merge : Extractor_records.merge) target fan (site : Qec_ast.extract_site) : prog =
  let c = cover_of e merge.name target fan site in
  let r = merge.rounds and checks = per_round e in
  let size = Lit ((c.places + c.blocks) * r * checks) in
  require_width "extraction syndrome band" site.edst size;
  let work = fresh e "w" in
  Option.iter (fun band -> require_width "extraction workspace band" band size) site.eanc;
  let width = Option.fold ~none:size ~some:width_of site.eanc in
  let syndrome = fold (Add (qframe e Syn, site.edst.lo)) in
  let rows = fresh e "exts" in
  let round = fresh e "rv_r" in
  let b = { work; syndrome; rows; round } in
  let syndrome_at place =
    fold (Add (syndrome, Add (Lit (place * r * checks), Mul (Var round, Lit checks))))
  in
  let places = Array.to_list (Array.map (place_of e c) merge.slots) in
  let others = other_rounds e fan c b ~syndrome_at ~taken:places in
  let calls = List.mapi (fun s place -> call e merge b ~syndrome:(syndrome_at place) s) places in
  merge.round_binders <- round :: merge.round_binders;
  let row_count = Array.length merge.slots * r * rows_of_slot merge.extractor in
  seq_all
    (Def (work, width, GFrame)
    :: IDef (rows, Lit row_count, Rec)
    :: For (round, Lit 0, Lit r, seq_all (even_then_odd calls @ others))
    :: outcomes e merge b)

let extract (e : env) (merge : Extractor_records.merge) target fan (rounds : idx)
    (site : Qec_ast.extract_site) : prog =
  if merge.extraction <> Skip then refuse "%s: the merge `%s` is extracted twice" e.unit_name merge.name;
  let rounds = fold rounds in
  if rounds <> Lit merge.rounds then
    refuse "%s: the merge `%s` is extracted over %s rounds, measured over %d" e.unit_name merge.name
      (pp rounds) merge.rounds;
  if site.ephase <> None then
    refuse "%s: a check phase on the extraction of a merge measured by an extractor" e.unit_name;
  merge.extraction <- emit e merge target fan site;
  merge.extraction

(** The extraction, where it is that of a merge measured by an extractor. *)
let expand (e : env) (rounds : idx) (site : Qec_ast.extract_site) : prog option =
  match e.seam with
  | Some { mname = Some name; fan = Some fan; target; _ } when site.eblk.fam = name ->
      let of_merge merge = extract e merge target fan rounds site in
      Option.map of_merge (Extractor_records.open_merge ~of_unit:e.unit_name name)
  | _ -> None

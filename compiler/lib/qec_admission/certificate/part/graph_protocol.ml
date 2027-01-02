(* The graph protocol of an extraction: the merged window of a part also measures the cycles of its graph. It is
   selected by the larger check band that the program declares, never by the name of a code or a part; a band of
   the base and new checks alone keeps the ordinary protocol.

   It covers one connected, positive graph measurement with distinct data vertices and no system bridges: every
   new check is a vertex with one data letter, every ancilla an edge between two vertices. *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal

type descriptor = {
  gd_base : Code.oper array;
  gd_new : Code.oper array;
  gd_cycles : Code.oper array;
  gd_recovery : Code.oper array; (* of each edge: the correction when its readout is 1 *)
}

(* A part as a graph. *)
type graph = {
  rows : Part_rows.t;
  target : ps; (* the measured product, on the data qubits *)
  vertices : Code.oper array; (* the data letter of each new check *)
  edges : (int * int) list; (* of each ancilla: the two vertices that share it *)
}

let has_flux (part : surgery_part) = List.exists (function PrFlux _ -> true | _ -> false) part.prows
let distinct l = List.length (List.sort_uniq compare l) = List.length l

let all_some l =
  let named = List.filter_map Fun.id l in
  if List.length named = List.length l then Some named else None

let read_graph (rows : Part_rows.t) : graph option =
  let { part; code; news; _ } : Part_rows.t = rows in
  let width = Array.length news in
  let sites = all_some (List.map (fun (c : Part_rows.new_check) -> c.site) (Array.to_list news)) in
  let plain (c : Part_rows.new_check) = (not c.negative) && distinct c.anc in
  let target =
    match
      List.filter_map
        (function PrGives (_, neg, ops, ns, bs) -> Some (neg, ops, ns, bs) | _ -> None)
        part.prows
    with
    | [ (false, ops, ns, []) ] when List.sort compare ns = List.init width Fun.id ->
        Some (product_of_rows code.n code ops)
    | _ -> None
  in
  let edge k =
    match List.filter (fun i -> List.mem k news.(i).anc) (List.init width Fun.id) with
    | [ x; y ] -> Some (x, y)
    | _ -> None
  in
  match (sites, target, all_some (List.init part.pancilla edge)) with
  | Some sites, Some target, Some edges
    when width >= 2 && distinct (List.map snd sites) && Array.for_all plain news ->
      let vertex (l, q) = Code.uniform (code_pauli l) [ q ] in
      Some { rows; target; vertices = Array.of_list (List.map vertex sites); edges }
  | _ -> None

(* The logical frame of the measurement; none when the graph is not connected. *)
let frame { rows; target; vertices; edges } : graph_frame option =
  let target = oper_of_ps rows.code.n target in
  match graph_frame ~code:rows.code ~target ~vertex_data:vertices ~edges with
  | frame -> Some frame
  | exception Invalid_argument m when m = "disconnected graph recovery" -> None
  | exception Invalid_argument m -> refuse_part rows.part "%s" m

let descriptor { rows; vertices; _ } (frame : graph_frame) : descriptor =
  let { part; code; gained; _ } : Part_rows.t = rows in
  let on_ancilla letter (o : Code.oper) ks =
    { o with sites = List.sort compare (o.sites @ List.map (fun k -> (code.n + k, letter)) ks) }
  in
  let cycle edges = Code.uniform Code.PZ (List.map (( + ) code.n) (ones part.pancilla edges)) in
  {
    gd_base = Array.of_list (List.mapi (fun i o -> on_ancilla Code.PZ o gained.(i)) code.stabs);
    gd_new = Array.mapi (fun i o -> on_ancilla Code.PX o rows.news.(i).anc) vertices;
    gd_cycles = Array.of_list (List.map cycle (null_space part.pancilla (Array.to_list rows.incidence)));
    gd_recovery = Array.of_list (List.map (oper_of_ps code.n) frame.corrections);
  }

(* The merged checks are independent enough and consistent, and commute with the cycles. Gives them as strings. *)
let check_merged { rows; _ } (d : descriptor) : ps list =
  let { part; code; width; _ } : Part_rows.t = rows in
  if Array.length d.gd_cycles <> part.pcokernel then refuse_part part "graph cycle count mismatch";
  let checks = Array.to_list d.gd_base @ Array.to_list d.gd_new @ Array.to_list d.gd_cycles in
  let merged_rank, consistent = Code.symplectic_analysis width checks in
  if (not consistent) || merged_rank <> width - code.k + 1 then
    refuse_part part "graph merged rank or signs are invalid";
  let checks = List.map (of_oper width) checks in
  Array.iter
    (fun cycle ->
      if not (List.for_all (commute (of_oper width cycle)) checks) then
        refuse_part part "graph cycle does not commute")
    d.gd_cycles;
  checks

(* The frame keeps every logical operator but the measured one, and each, with its readout, commutes with the
   merged checks. *)
let check_frame { rows; _ } (frame : graph_frame) ~parent ~merged =
  let { part; code; width; _ } : Part_rows.t = rows in
  let n = code.n in
  if List.length frame.preserved <> (2 * code.k) - 1 then
    refuse_part part "graph target is not one logical measurement";
  let full_rank = rank (List.map (row_bits n) (parent @ frame.preserved)) (2 * n) in
  if full_rank <> n + code.k - 1 then refuse_part part "graph logical centralizer is incomplete";
  List.iter2
    (fun row mask ->
      let lift = of_oper width (oper_of_ps n row) in
      List.iter (fun k -> add_letter lift (n + k) Code.PZ) mask;
      if not (List.for_all (commute lift) merged) then refuse_part part "graph logical lift does not commute")
    frame.preserved frame.readout_masks

(* The corrections keep the measured product. The vertices span every edge readout that the cycles allow: on
   each, the correction restores the signs of the parent checks and of every kept logical operator. *)
let check_recovery { rows; target; vertices; _ } (frame : graph_frame) ~parent =
  let { part; code; news; _ } : Part_rows.t = rows in
  if not (List.for_all (commute target) frame.corrections) then
    refuse_part part "graph recovery flips measured target";
  Array.iteri
    (fun i vertex ->
      let word = news.(i).anc in
      let correction = mk code.n in
      List.iter (fun k -> mul_into correction (List.nth frame.corrections k)) word;
      let letter = of_oper code.n vertex in
      if not (List.for_all (fun p -> commute correction p = commute letter p) parent) then
        refuse_part part "graph recovery does not restore parent signs";
      List.iter2
        (fun row mask ->
          let sign = List.fold_left (fun b k -> b <> List.mem k mask) false word in
          if (not (commute row correction)) <> sign then
            refuse_part part "graph recovery has the wrong logical sign")
        frame.preserved frame.readout_masks)
    vertices

let certified graph frame : descriptor =
  let d = descriptor graph frame in
  let merged = check_merged graph d in
  let parent = List.map (of_oper graph.rows.code.n) graph.rows.code.stabs in
  check_frame graph frame ~parent ~merged;
  check_recovery graph frame ~parent;
  d

(* The protocol of a part, certified; none when the part is not such a measurement. *)
let of_part ?(syms = []) codes (part : surgery_part) : descriptor option =
  if part.pfamily <> None || part.pcokernel <= 0 || has_flux part then None
  else
    Option.bind (read_graph (Surgery_parts.check_part ~syms codes part).rows) (fun graph ->
        Option.map (certified graph) (frame graph))

(* The merged rows of one round of the ordinary protocol. *)
let ordinary_rows codes parts (system : surgery_system) =
  let count f l = List.length (List.filter f l) in
  let rows_of (p : surgery_part) =
    match Part_rows.code_named codes p.pcode with
    | Some c -> List.length c.stabs + count (function PrNew _ | PrFlux _ -> true | _ -> false) p.prows
    | None -> refuse "graph protocol names undeclared code `%s`" p.pcode
  in
  List.fold_left (fun sum p -> sum + rows_of p) 0 parts
  + count (function SrFlux _ -> true | _ -> false) system.srows

(* One slot of one part, and one product of one of its gives. *)
let binds_one_product (part : surgery_part) (system : surgery_system) =
  let rows = List.sort compare system.srows in
  system.sbridges = 0 && system.smeasures = 1 && system.sfamily = None
  && List.exists
       (function
         | PrGives (g, _, _, _, _) ->
             rows = List.sort compare [ SrSlot (0, 1, part.pname); SrProduct (0, [ (0, g) ]) ]
         | _ -> false)
       part.prows

(* The protocol that a check band of [check_rows] rows selects: none for the ordinary one. *)
let select ?(syms = []) ~codes ~parts ~(system : surgery_system) ~check_rows () : descriptor option =
  let ordinary = ordinary_rows codes parts system in
  if check_rows = ordinary then None
  else
    let protocol =
      match parts with [ part ] when binds_one_product part system -> of_part ~syms codes part | _ -> None
    in
    match protocol with
    | Some graph when check_rows = ordinary + Array.length graph.gd_cycles -> Some graph
    | _ ->
        refuse "system `%s`: check width %d selects neither legacy rows nor a supported graph protocol"
          system.sname check_rows

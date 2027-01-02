(* A round unit of lattice surgery: some rows of the merged code, measured in one layered round (as the round helper's and
   `layered-windows`').

   Its blocks are at `dbase` (a pair's second at `dbase2`), its part of the strip or bus at `pbase`, and the ancilla qubits
   that it reaches beyond them are its bridges, as in a round unit of a surgery window; C2 checks each row's circuit as a
   window row's (`Window_templates.check_window`). For a Z product the ancilla is turned by H into the windows' convention:
   prepared in |0>, its letters exchanged, read in Z. *)

open Gexpr
open Sysc_ir
open Expand_env
open Lattice_records

(* The units that measure blocks' own checks (deformed where they meet the ancilla), with whether each block is an encoded
   ancilla: L2 counts a call as a round of each. *)
let block_units : (string, bool list) Hashtbl.t = Hashtbl.create 4

(* Every unit is one layered round, routed as one (P4, `route-rounds`). *)
let units : (string, unit) Hashtbl.t = Hashtbl.create 4
let is_unit name = Hashtbl.mem units name

(* What a unit is asked for *)
type request = {
  homes : (int array * bool) list;
      (** its blocks: the merged code's qubits in the block's order, and whether the block is an encoded
          ancilla *)
  own : bool;  (** whether it measures a block's own checks *)
  part : int * int;  (** the first qubit of its part of the strip or bus, and how many *)
  segment : int;  (** the first qubit of its segment, from the ancilla's first *)
  bands : (string * int) list;
  rows : (Code.oper * bool) list;  (** each with whether the product reads it *)
  name : string -> string;  (** from a digest of its rows *)
}

(** The rows of some parts of the merged code, part by part. *)
let rows_of (t : Seam_surgery.t) (parts : Seam_surgery.part list) : (Code.oper * bool) list =
  let indices = List.init (Array.length t.rows) Fun.id in
  let of_part part =
    List.filter_map
      (fun i -> if t.part.(i) = part then Some (t.rows.(i), List.mem i t.product) else None)
      indices
  in
  List.concat_map of_part parts

(** The qubits of block [b] in the merged code. *)
let home (t : Seam_surgery.t) (b : int) : int array =
  let n = t.codes.(0).n in
  Array.init n (fun q -> (b * n) + q)

(* The unit's own numbering of the qubits: its blocks', its part of the ancilla, its bridges *)
type places = {
  blocks : int array list;
  ports : bool list;
  starts : int list;  (** the first number of each block *)
  data : int;  (** the qubits of the blocks *)
  ancilla : int;  (** of its part *)
  reached : int list;  (** the merged code's qubits that are the bridges *)
  number : (int, int) Hashtbl.t;
}

let places_of (e : env) (t : Seam_surgery.t) (r : request) : places =
  let blocks, ports = List.split (List.filter (fun (qubits, _) -> qubits <> [||]) r.homes) in
  let data, starts = List.fold_left_map (fun k qubits -> (k + Array.length qubits, k)) 0 blocks in
  let number = Hashtbl.create 64 in
  let set k q = Hashtbl.replace number q k in
  List.iter2 (fun qubits start -> Array.iteri (fun j -> set (start + j)) qubits) blocks starts;
  let first, ancilla = r.part in
  for a = 0 to ancilla - 1 do
    set (data + a) (first + a)
  done;
  let sites = List.concat_map (fun ((row : Code.oper), _) -> List.map fst row.sites) r.rows in
  let reached = List.sort_uniq compare (List.filter (fun q -> not (Hashtbl.mem number q)) sites) in
  if List.exists (fun q -> q < Seam_surgery.anc_base t) reached then
    refuse "%s: a lattice round unit reaches another block's data" e.unit_name;
  List.iteri (fun j -> set (data + ancilla + j)) reached;
  { blocks; ports; starts; data; ancilla; reached; number }

let renumber (t : Seam_surgery.t) (p : places) (row : Code.oper) : Code.oper =
  let turned q = q >= Seam_surgery.anc_base t && t.letter = Code.PZ in
  let site (q, letter) = (Hashtbl.find p.number q, if turned q then Seam_surgery.swap letter else letter) in
  { row with sites = List.map site row.sites }

(* The bridges as offsets from the first qubit of the unit's segment *)
let bridge_offsets (t : Seam_surgery.t) (r : request) (p : places) : int list =
  List.map (fun q -> q - Seam_surgery.anc_base t - r.segment) p.reached

(* Two units of one name have the same rows on the same shape. *)
let name_of (r : request) (p : places) (rows : Code.oper list) : string =
  let bridges = List.length p.reached in
  let one_block bands =
    Printf.sprintf "%d/%d/%d/%b/%s" p.data p.ancilla bridges (List.mem true p.ports) bands
  in
  let shape =
    match (p.blocks, r.bands) with
    | ([] | [ _ ]), [ _ ] -> one_block "-"
    | ([] | [ _ ]), [ (_, own); _ ] -> one_block (string_of_int own)
    | _ ->
        let homes =
          List.map2 (fun qubits port -> Printf.sprintf "%d%b" (Array.length qubits) port) p.blocks p.ports
        in
        let bands = List.map (fun (band, rows) -> Printf.sprintf "%s%d" band rows) r.bands in
        Printf.sprintf "%s/%d/%d/%s" (String.concat "," homes) p.ancilla bridges (String.concat "," bands)
  in
  let site (q, letter) = Printf.sprintf "%s%d" (Code.pauli_pretty letter) q in
  let row (row : Code.oper) = String.concat "" (List.map site row.sites) in
  let digest = Digest.to_hex (Digest.string (String.concat "|" (shape :: List.map row rows))) in
  r.name (String.sub digest 0 8)

let bases = [ "dbase"; "dbase2" ]

let qubit (p : places) (i : int) : qubit =
  let from base k = fold (Add (Var base, Lit k)) in
  let rec in_block starts ports bases =
    match (starts, ports, bases) with
    | _ :: (next :: _ as starts), _ :: ports, _ :: bases when i >= next -> in_block starts ports bases
    | start :: _, port :: _, base :: _ ->
        if port then QP (from base (i - start)) else QD (from base (i - start))
    | _ -> assert false
  in
  if i < p.data then in_block p.starts p.ports bases
  else if i < p.data + p.ancilla then QP (from "pbase" (i - p.data))
  else QP (Var (Window_slots.bq_formal (i - p.data - p.ancilla)))

let check_qubits = "sw"
let check_qubit j = QG (check_qubits, Lit j)

(* The band of row [j], and its place there *)
let band_of ~unit_name (bands : (string * int) list) (j : int) : string * int =
  let rec from k = function
    | [] -> refuse "%s: a lattice unit row past its bands" unit_name
    | (band, count) :: rest -> if j < k + count then (band, j - k) else from (k + count) rest
  in
  from 0 bands

(* The preparations, the ladders by step, the measurements. A row of three or four sites keeps its last pair together: the
   hook that it was ordered for. The measurements are band by band, the blocks' own rows first: where no call shows the
   invented band above the declared one (`order_facts`), P6 keeps the bands apart in time but still runs each band's
   measurements together. *)
let body (r : request) ~(band_of : int -> string * int) (rows : Code.oper array)
    (circuits : Check_circuit.t array) : prog =
  let last_pair j =
    let count = List.length rows.(j).sites in
    if count >= 3 then Some (count - 2) else None
  in
  let declared = List.init (Array.length rows) Fun.id in
  let orders = Layered_round.orders rows ~given:declared declared in
  let order, gates = Layered_round.place ~split:last_pair orders (fun j -> circuits.(j).ladder) in
  let in_band (band, _) = List.filter (fun j -> fst (band_of j) = band) order in
  seq_all
    (List.concat
       [
         [ Def (check_qubits, Lit (Array.length rows), GPhys) ];
         List.concat_map (fun j -> circuits.(j).prep) order;
         gates;
         List.concat_map (fun j -> circuits.(j).read) (List.concat_map in_band r.bands);
       ])

(* The second block of a pair, where it is an encoded ancilla: its qubits *)
let second_port (p : places) : int option =
  match (p.blocks, p.ports) with [ _; qubits ], [ _; true ] -> Some (Array.length qubits) | _ -> None

(* The frame facts that every call establishes, which let P6 tell the unit's qubits apart: its part of the ancilla and the
   bridges inside the strip or bus; a bridge before its part (in the column before, on a bus) below it, and one after it
   above it; the bridges in increasing order. Without them two bridges, or a bridge and a qubit of the part, might be one
   qubit, and P6 runs their gates one at a time. *)
let frame_facts (p : places) (bridges : (string * int) list) : (string * string * idx) list =
  let part = Lit p.ancilla in
  let of_bridge j (bridge, offset) =
    let inside = ("wtop", bridge, Lit 1) in
    let beside = if offset < 0 then ("pbase", bridge, Lit 1) else (bridge, "pbase", part) in
    let after = if j = 0 then [] else [ (bridge, Window_slots.bq_formal (j - 1), Lit 1) ] in
    inside :: beside :: after
  in
  List.map (fun qubits -> ("rv_anc", "dbase2", Lit qubits)) (Option.to_list (second_port p))
  @ (("wtop", "pbase", part) :: List.concat (List.mapi of_bridge bridges))

(* Facts kept where every call agrees on them. The invented band is above the declared ones, and a pair's B above A's:
   without it P6 cannot tell a write of one from one of another and runs the measurements one at a time. Inside a gadget
   only `frame-order` shows it, as the bands are at the invented and the `.qec` frame. The frame is above a pair's second
   block that is an encoded ancilla, and that block is below the strip. *)
let order_facts (r : request) (p : places) (bridges : (string * int) list) : (string * string * idx) list =
  let declared = List.filter (fun (band, _) -> band <> "cbase2") r.bands in
  let above_declared (band, rows) = ("cbase2", band, Lit rows) in
  let second qubits =
    let above name = (name, "dbase2", Lit qubits) in
    ("dbase2", "wtop", Lit 0) :: above "pbase" :: List.map (fun (bridge, _) -> above bridge) bridges
  in
  List.concat
    [
      (if List.mem_assoc "cbase2" r.bands then List.map above_declared declared else []);
      (match declared with [ (_, rows); ("cbaseB", _) ] -> [ ("cbaseB", "cbase", Lit rows) ] | _ -> []);
      Option.fold ~none:[] ~some:second (second_port p);
    ]

let register (e : env) ~(merge : string) (t : Seam_surgery.t) (r : request) (p : places) ~(unit_name : string)
    (rows : Code.oper array) : unit =
  let bridge_count = List.length p.reached in
  let part : Qec_ast.surgery_part =
    {
      pname = unit_name;
      pcode = t.codes.(0).name;
      psites = 0;
      pancilla = p.ancilla;
      pcokernel = 0;
      prows = [];
      pfamily = None;
    }
  in
  let first_block = match p.blocks with qubits :: _ -> Array.length qubits | [] -> 0 in
  let port = match p.ports with port :: _ -> port | [] -> false in
  Window_slots.register_window_unit e merge part ~n:first_block ~base:rows ~news:[||] ~unit:unit_name
    ~nb:bridge_count ~port;
  let band_of = band_of ~unit_name r.bands and qubit = qubit p in
  let outcome j =
    let band, k = band_of j in
    BQ (Syn, fold (Add (Var band, Lit k)), Lit 1)
  in
  let circuit j = Check_circuit.of_check ~anc:(check_qubit j) ~dq:qubit ~out:(outcome j) in
  let circuits = Array.mapi circuit rows in
  let certified j (row : Code.oper) =
    let sites = List.map (fun (q, letter) -> (qubit q, letter)) row.sites in
    (Check_circuit.whole circuits.(j), check_qubit j, sites, row.negative)
  in
  let certificate : Window_slots.window_cert =
    {
      wc_unit = unit_name;
      wc_name = merge;
      wc_rows = List.mapi certified (Array.to_list rows);
      wc_layered = true;
    }
  in
  Window_slots.(window_certs := certificate :: !window_certs);
  let body = body r ~band_of rows circuits in
  let bridge_names = List.init bridge_count Window_slots.bq_formal in
  let bridges = List.combine bridge_names (bridge_offsets t r p) in
  let window = Hashtbl.find Window_slots.window_units unit_name in
  (* the VM reserves the qubits of every block: a pair's second counts in its `qubits` *)
  window.wu_more <- p.data - first_block;
  window.wu_bands <- (match r.bands with [ _ ] -> [] | bands -> bands);
  window.wu_optional <- order_facts r p bridges;
  window.wu_facts <- frame_facts p bridges;
  let formals =
    List.concat
      [
        [ "dbase"; "pbase"; "cbase"; "wtop" ];
        List.map fst (List.tl r.bands);
        (if List.length p.blocks > 1 then [ "dbase2" ] else []);
        bridge_names;
      ]
  in
  Hashtbl.replace dispatch_units unit_name
    { uname = unit_name; uformals = formals; ubody = body; uprogram = false };
  Hashtbl.replace units unit_name ();
  if r.own then Hashtbl.replace block_units unit_name p.ports

(** The unit, registered at its first use. [merge]: the merge, for messages. *)
let use (e : env) ~(merge : string) (t : Seam_surgery.t) (r : request) : round_unit =
  let places = places_of e t r in
  let rows = List.map (fun (row, _) -> renumber t places row) r.rows in
  let name = name_of r places rows in
  if not (Hashtbl.mem dispatch_units name) then
    register e ~merge t r places ~unit_name:name (Array.of_list rows);
  let read = List.filteri (fun _ (_, read) -> read) (List.mapi (fun k (_, read) -> (k, read)) r.rows) in
  {
    name;
    rows = List.length rows;
    product = List.map fst read;
    bridges = bridge_offsets t r places;
    bands = r.bands;
  }

(** A call of a unit on segment [seg] of the merge's bus (on a strip: 0). [more]: its bands after the first.
*)
let call ?(more : idx list = []) ?(dbase2 : idx option) (m : merge) (u : round_unit) ~(dbase : idx)
    ~(seg : idx) ~(cbase : idx) : prog =
  if List.compare_lengths more u.bands <> -1 then invalid_arg "Lattice_unit.call: a unit's bands";
  let ancilla = Var (base_var m.group) in
  let first = fold (Add (ancilla, Mul (seg, Lit m.segment))) in
  (* a bridge before the segment is below the segment's first qubit *)
  let bridge k = fold (if k >= 0 then Add (first, Lit k) else Sub (first, Lit (-k))) in
  let operands = [ dbase; first; cbase; fold (Add (ancilla, m.size)) ] in
  Call (u.name, List.concat [ operands; more; Option.to_list dbase2; List.map bridge u.bridges ])

let reset () =
  Hashtbl.reset block_units;
  Hashtbl.reset units

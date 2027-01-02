(* The round unit of a slot of an extractor's merge: the block's checks (deformed), the vertex checks and the flux rows, as
   one layered round. *)

open Gexpr
open Sysc_ir
open Expand_env

type shape = {
  port : bool;
  fixed : int list option;
      (** the labels of a slot of fixed factors, whose connected sites are resolved; otherwise the gate of a
          connected site runs under its guard's cell *)
  left : bool;  (** the bridge to the slot before it *)
  right : bool;  (** the bridge to the slot after it *)
}

(* The vertex of a slot's graph that carries its bridges *)
let bridge_vertex = 0
let bridges (shape : shape) : int = Bool.to_int shape.left + Bool.to_int shape.right

let name_of (x : Lp_extractor.t) (shape : shape) : string =
  let bridge_suffix =
    match (shape.left, shape.right) with
    | false, false -> ""
    | true, false -> "_bl"
    | false, true -> "_br"
    | true, true -> "_blr"
  in
  String.concat ""
    [
      "extractorRound";
      Qppm_ast.pkind_pretty x.letter;
      (match code_tag x.code with Some tag -> "_" ^ tag | None -> "");
      (if shape.port then "_port" else "");
      (match shape.fixed with
      | None -> ""
      | Some labels -> "_l" ^ String.concat "l" (List.map string_of_int labels));
      bridge_suffix;
    ]

(* The unit's rows: first the block's checks, then the vertex checks, then the flux rows. *)
type rows = { all : Lp_extractor.row array; checks : int; vertices : int }

let is_vertex (rows : rows) j = j >= rows.checks && j < rows.checks + rows.vertices

(* The qubits of a row are numbered: the block's, the edges, the bridges. *)
let rows_of (x : Lp_extractor.t) (shape : shape) : rows =
  let checks, vertices, flux = Lp_extractor.rows x in
  let resolve labels =
    let selected = Array.init x.labels (fun i -> List.mem i labels) in
    fun row : Lp_extractor.row -> { sites = (Lp_extractor.resolved x selected row).sites; guarded = [] }
  in
  let all = Array.concat [ checks; vertices; flux ] in
  let all = match shape.fixed with None -> all | Some labels -> Array.map (resolve labels) all in
  let first_bridge = x.code.n + Array.length x.edges in
  let u = Array.length checks + bridge_vertex in
  let joined = List.init (bridges shape) (fun j -> (first_bridge + j, Code.PX)) in
  all.(u) <- { (all.(u)) with sites = all.(u).sites @ joined };
  { all; checks = Array.length checks; vertices = Array.length vertices }

let qubit (x : Lp_extractor.t) (shape : shape) (i : int) : qubit =
  let n = x.code.n and edges = Array.length x.edges in
  let from base k = fold (Add (Var base, Lit k)) in
  if i < n then if shape.port then QP (from "dbase" i) else QD (from "dbase" i)
  else if i < n + edges then QP (from "pbase" (i - n))
  else QP (Var (Window_slots.bq_formal (i - n - edges)))

let check_qubits = "sw"
let check_qubit j = QG (check_qubits, Lit j)

(* The outcomes of the block's checks are syndrome bits; those of the vertex and flux rows are records of the caller's. *)
let outcome (rows : rows) (j : int) : band =
  if j < rows.checks then BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1)
  else BQ (Rec, fold (Add (Var "xbase", Lit (j - rows.checks))), Lit 1)

let guard_cell (g : int) : band = BQ (Rec, fold (Add (Var "gbase", Lit g)), Lit 1)

(* A guard ends a route (P4, C4, the VM's protocol rule), so a gate under a guard is routed on its own and is kept out of
   the round's one run: the vertex checks' data gates come before the run and the deformed checks' edge gates after it.
   The round is then its rows one after another with the vertex checks first: on a data site its vertex check precedes
   every check of the other letter, on an edge the two vertex checks precede the flux rows and the deformed checks; the
   run's order (`Layered_round`) places the vertex checks first. C2 reads the order from the body. *)
let body ~(unit_name : string) (rows : rows) (qubit : int -> qubit) : prog =
  let operators =
    Array.map (fun (r : Lp_extractor.row) : Code.oper -> { negative = false; sites = r.sites }) rows.all
  in
  let circuits =
    Array.mapi
      (fun j -> Check_circuit.of_check ~anc:(check_qubit j) ~dq:qubit ~out:(outcome rows j))
      operators
  in
  let guard_of j (site, _, _) = List.assoc_opt site rows.all.(j).guarded in
  let free j = List.filter (fun gate -> guard_of j gate = None) circuits.(j).ladder in
  let guarded j =
    List.filter_map
      (fun ((_, _, op) as gate) -> Option.map (fun g -> Guard ([ guard_cell g ], op)) (guard_of j gate))
      circuits.(j).ladder
  in
  let indices = List.init (Array.length rows.all) Fun.id in
  let vertices, others = List.partition (is_vertex rows) indices in
  let checks, flux = List.partition (fun j -> j < rows.checks) others in
  if List.exists (fun j -> rows.all.(j).guarded <> []) flux then
    refuse "%s: a flux row under a guard" unit_name;
  let orders =
    List.map (fun order -> vertices @ order) (Layered_round.orders operators ~given:others others)
  in
  let order, gates = Layered_round.place orders free in
  seq_all
    (List.concat
       [
         [ Def (check_qubits, Lit (Array.length rows.all), GPhys) ];
         List.concat_map (fun j -> circuits.(j).prep) order;
         List.concat_map guarded vertices;
         gates;
         List.concat_map guarded checks;
         List.concat_map (fun j -> circuits.(j).read) order;
       ])

(* What the listing and the scheduler read of the unit *)
let register ~(unit_name : string) (x : Lp_extractor.t) (shape : shape) (rows : rows) (body : prog) : unit =
  let edges = Array.length x.edges and count = Array.length rows.all in
  let bridge_formals = List.init (bridges shape) Window_slots.bq_formal in
  let of_bridge q = [ ("wtop", q, Lit 1); (q, "pbase", Lit edges) ] in
  Hashtbl.replace Window_slots.window_units unit_name
    {
      wu_rows = count;
      wu_n = x.code.n;
      wu_more = 0;
      wu_pancilla = edges;
      wu_bridges = bridges shape;
      wu_port = shape.port;
      wu_bqbase = None;
      wu_bands = [ ("cbase", rows.checks) ];
      wu_facts = ("wtop", "pbase", Lit edges) :: List.concat_map of_bridge bridge_formals;
      wu_optional = [];
    };
  let guards = if shape.fixed = None then [ ("gbase", Array.length x.guards) ] else [] in
  Hashtbl.replace Window_slots.extractor_unit_records unit_name (("xbase", count - rows.checks) :: guards);
  (* a call is a round of its block, for the listing's demand (L2), as a lattice unit's of its blocks *)
  Hashtbl.replace Lattice_templates.lattice_block_units unit_name [ shape.port ];
  let formals = [ "dbase"; "pbase"; "cbase"; "wtop" ] @ bridge_formals @ ("xbase" :: List.map fst guards) in
  Hashtbl.replace dispatch_units unit_name
    { uname = unit_name; uformals = formals; ubody = body; uprogram = false }

let certificate ~(unit_name : string) (x : Lp_extractor.t) (shape : shape) (rows : rows)
    (qubit : int -> qubit) : Extractor_records.certificate =
  let row j (r : Lp_extractor.row) : Extractor_records.row =
    let on_qubit (i, what) = (qubit i, what) in
    {
      check = check_qubit j;
      sites = List.map on_qubit r.sites;
      guarded = List.map on_qubit r.guarded;
      outcome = outcome rows j;
    }
  in
  { unit_name; extractor = x; fixed = shape.fixed; rows = Array.mapi row rows.all; cell = guard_cell }

(** The name of the unit, which is emitted at its first use. *)
let use (x : Lp_extractor.t) (shape : shape) : string =
  let unit_name = name_of x shape in
  if not (Hashtbl.mem dispatch_units unit_name) then begin
    let rows = rows_of x shape and qubit = qubit x shape in
    register ~unit_name x shape rows (body ~unit_name rows qubit);
    Extractor_records.(certificates := certificate ~unit_name x shape rows qubit :: !certificates)
  end;
  unit_name

(* The whole-program plan of a .qec stage for its longest path, read from the
   installed QEC program itself. A call of a unit gadget (a timed source
   macro, or a gadget with no timed macro inside) is one unit, and so is every
   maximal run of statements between calls and loops in the other bodies;
   Longest_path composes the units by per-wire and per-record marks, so no
   operation of the program is left untimed. A value unavailable at the input
   point (an unavailable table or parameter, or a formal that receives one) is
   passed to a unit as withheld. *)
open Formalrv_compile
open Contract_nodes
open Qec_ast
module Names = Walk_costs.Names

let fail s = invalid_arg ("qec plan: " ^ s)

(* The relocation bases `rv_…` decide nothing and are bound to the record base.
   The data base `rv_database` is not one of them: a data block is named by its
   address, so a unit's blocks must be the program's. Bound to the base, a
   gadget's blocks at data base m and the same gadget's at data base 0 would be
   one wire, and a block the program body names directly (an exponent qubit's
   `LogicData[j]`) would not be the block a gadget names as
   `LogicData[rv_database + j]`: their dependencies would be lost. It is keyed by
   its value. *)
let relative x = String.starts_with ~prefix:"rv_" x && x <> "rv_database"

(* [loop_runs] (`walk loop-runs`): a loop whose body makes no call joins the run
   around it, as the PPM planner's runs include loops: a lookup leaf's frame
   updates over the target register are then one unit, not one per bit. The
   run's extraction walks the loop's trips itself, a trip count from an
   unavailable table reserved at its largest value.

   [register key slots run relocation placement] is called for each evaluated
   unit, with the value of each input; a run also gives its name, its bindings
   and its statements, and a run with the relocation [Some (key, low)] is the
   run of any earlier call with the same key on blocks moved by the difference
   of their lowest data blocks [low] (Unit_forms.relabel). It returns the
   charges of the unit: its identifier and its Toffoli requests. *)
type planner = {
  v : prog Unit_variables.t;
  arrays : string -> int -> int option;
  loop_runs : bool;
  register :
    Unit_keys.unit_key ->
    Event_index.slot list ->
    (string * (string * Event_index.slot) list * prog) option ->
    (Unit_keys.relocation_key * int) option ->
    placement ->
    Walk_costs.charge list;
  units : Names.t ref;
  mutable runs : int;
}

(* The inputs of a unit, which this layer never withholds: a unit reads only
   variables with a value. *)
let given name =
  List.map (function
    | Some n -> Event_index.Value n
    | None -> fail ("an input of " ^ name ^ " is unavailable or beyond the machine integers"))

let run ?(guard = false) c ~owner ~scope statements =
  let p = List.fold_left (fun a s -> if a = Skip then s else Seq (a, s)) Skip statements in
  let body = Qec_exprs.body ~unknown_tables:c.v.unknown_tables p in
  let r = Unit_variables.run c.v ~owner ~scope body in
  c.runs <- c.runs + 1;
  let id = c.runs in
  let name = Printf.sprintf "%s#%d" owner id in
  let data = Qec_exprs.block_exprs p in
  let movable = body.binders = [] && data <> [] && Qec_exprs.extracts_own_merges p in
  let variables = List.map (fun x -> Gexpr.Var x) in
  Computed_placed
    ( variables r.known,
      variables r.placed,
      fun values placement ->
        let arguments = given name values @ Unit_variables.unkeyed_arguments r in
        let bindings = Unit_variables.(bindings (run_names r) arguments) in
        let relocation =
          if movable then Unit_variables.relocation c.v ~arrays:c.arrays body ~data bindings else None
        in
        let charges =
          c.register (Unit_segment id) (List.map snd bindings) (Some (name, bindings, p)) relocation placement
        in
        if guard then Unit_plan.as_guard charges else charges )

let unit_call c ~owner ~scope n arguments =
  c.units := Names.add n !(c.units);
  let arguments = Unit_variables.call c.v ~owner ~scope n arguments in
  let vars = List.sort_uniq compare (Unit_variables.call_inputs arguments) in
  Computed_placed
    ( List.map (fun x -> Gexpr.Var x) vars,
      Unit_variables.call_cells arguments,
      fun values placement ->
        let bindings = Unit_variables.bindings vars (given n values) in
        let arguments = Unit_variables.call_arguments c.v ~arrays:c.arrays bindings arguments in
        c.register (Unit_gadget n) (List.map Event_index.argument_slot arguments) None None placement )

(* A loop of at most one trip, read from an unavailable table: the trip is
   reserved as taken, as the walker does for the program body. *)
let reserved_trips c lo hi =
  if lo = Gexpr.Lit 0 && Unit_keys.idx_mentions_tables c.v.unknown_tables hi then
    match Sysc_box.upper [] hi with Some most when most <= 1 -> Some most | _ -> None
  else None

let rec convert c ~owner ~scope p =
  let loose = function
    | Stmt _ -> true
    | ForRange (_, _, _, b) -> c.loop_runs && Qec_exprs.calls b = []
    | Guard (_, b) -> Qec_exprs.calls b = [] && (c.loop_runs || not (Qec_exprs.has_loop b))
    | _ -> false
  in
  let structural = function
    | ForRange (v, lo, hi, b) -> (
        let b = convert c ~owner ~scope:(v :: scope) b in
        match reserved_trips c lo hi with
        | Some most -> Envelope (Zero, Loop (v, lo, Gexpr.Lit most, par_name v, b))
        | None -> Loop (v, norm lo, norm hi, par_name v, b))
    | Guard (sels, b) ->
        Envelope (run ~guard:true c ~owner ~scope [ Guard (sels, Stmt (Frame [])) ], convert c ~owner ~scope b)
    | Call (n, args) when c.v.walked n -> Invoke (n, args)
    | Call (n, args) -> unit_call c ~owner ~scope n args
    | _ -> fail "unexpected QEC structural node"
  in
  Unit_plan.cut ~loose ~run:(run c ~owner ~scope) ~structural (Qec_exprs.statements p)

let program ~unknown_tables (file : qec_file) : prog Formal_roles.program =
  let gadgets = Hashtbl.create 64 in
  let formal = function FIdx x -> Formal_roles.Index x | FFam (_, _, x) -> Family x in
  List.iter
    (fun (g : gadget) ->
      Hashtbl.replace gadgets g.gname
        {
          Formal_roles.formals = List.map formal g.gformals;
          program = g.gbody;
          roles = Qec_exprs.roles ~unknown_tables g.gbody;
          calls = Qec_exprs.calls g.gbody;
        })
    file.gadgets;
  { gadgets; main = file.body; main_calls = Qec_exprs.calls file.body }

let plan ?(decompose = []) ?(loop_runs = false) ?(shared_calls = false) ?(fixed_cells = [])
    ?(no_relocate = []) ~point ~arrays ~unknown_tables ~(timed : string list) (file : qec_file) ~register =
  let unavailable x = List.mem x file.params && not (List.mem_assoc x point) in
  let v =
    Unit_variables.analyse ~relative ~timed ~decompose ~fixed_cells ~point ~unknown_tables ~unavailable
      ~unknown_gadget:(fun n -> fail ("unknown QEC gadget " ^ n))
      (program ~unknown_tables file)
  in
  let c = { v; arrays; loop_runs; register; units = ref Names.empty; runs = 0 } in
  Unit_plan.make ~layer:"QEC" ~tags:[ "qec_toffoli_requests" ] ~share_calls:shared_calls ~no_relocate ~point
    ~arrays ~units:c.units v ~convert:(fun ~owner p -> convert c ~owner ~scope:[] p)

(* kind, code, phase and rounds of a QEC gate name `kind:CODE[/PHASE]:ROUNDS`. *)
let gate_parts gate =
  match String.split_on_char ':' gate with
  | [ kind; cp; r ] ->
      let code, phase =
        match String.index_opt cp '/' with
        | Some i -> (String.sub cp 0 i, Some (String.sub cp (i + 1) (String.length cp - i - 1)))
        | None -> (cp, None)
      in
      (kind, code, phase, int_of_string r)
  | [ kind; r ] -> (kind, "Surface", None, try int_of_string r with _ -> 0)
  | _ -> (gate, "Surface", None, 0)

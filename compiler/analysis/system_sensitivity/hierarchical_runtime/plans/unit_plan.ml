(* The frame of a runtime plan, the same in every language: a body is cut into
   runs and the statements between them, each walked gadget becomes a
   declaration, and the walk of the program orders the units.

   Guards. A guard around a call or a walked loop is, in the plan, an envelope
   whose first part is the guard's own unit (one event under the guard that
   touches no data and reads the guard's records), charged as
   [Unit_keys.guard_tag]: everything cut out from under the guard waits for
   those records, as the events of one run under that guard do. *)
open Walk_costs
open Contract_nodes

type t = { plan : execution_plan; unit_gadgets : string list; interpreted : Walk_costs.result }

(* The statements of a body in order: each maximal run of [loose] ones is one
   unit, and every other statement is a node of its own. *)
let cut ~loose ~run ~structural statements =
  let close acc = function [] -> acc | held -> Sequence (acc, run (List.rev held)) in
  let rec go acc held = function
    | [] -> close acc held
    | x :: rest when loose x -> go acc (x :: held) rest
    | x :: rest ->
        let acc = close acc held in
        go (Sequence (acc, structural x)) [] rest
  in
  go Zero [] statements

(* The charges of a guard's own unit. *)
let as_guard charges =
  List.map (fun c -> if c.tag = Unit_keys.id_tag then { c with tag = Unit_keys.guard_tag } else c) charges

(* The plan of [v]'s program. [convert] gives the node of one body; [offsets]
   are further formals of every walked gadget, with the program's own value;
   [before_walk] runs once all bodies are converted. The units cost nothing in
   this walk: it only orders them (Longest_path times them). *)
let make ~layer ?(tags = []) ?(offsets = []) ?(before_walk = ignore) ~share_calls ~no_relocate ~point ~arrays
    ~(units : Names.t ref) (v : 'p Unit_variables.t) ~convert =
  let fail s = invalid_arg (Printf.sprintf "%s plan: %s" (String.lowercase_ascii layer) s) in
  let program = v.program in
  let decls = Hashtbl.create 64 in
  Hashtbl.iter
    (fun name (g : 'p Formal_roles.gadget) ->
      if v.walked name then
        Layer_walk.add_decl decls name
          (List.map Formal_roles.formal_name g.formals @ List.map fst offsets)
          (convert ~owner:name g.program))
    program.gadgets;
  let root = convert ~owner:Unit_keys.program_name program.main in
  before_walk ();
  let outside _ = fail "a statement outside every unit" in
  let profile =
    {
      name = layer ^ " program units";
      prices = List.map (fun tag -> (tag, Q.zero)) (Unit_keys.id_tag :: Unit_keys.guard_tag :: tags);
      ppm_leaf = outside;
      qec_leaf = (fun _ _ -> outside);
    }
  in
  let interpreted =
    Layer_walk.run ~capture_plan:true ~share_calls ~trip_limit:200_000_000 ~unknown_tables:v.unknown_tables
      ~no_relocate ~point:(offsets @ point) ~arrays ~profile decls root
  in
  match interpreted.plan with
  | Some plan -> { plan; unit_gadgets = Names.elements !units; interpreted }
  | None -> fail "the walk gives no plan"

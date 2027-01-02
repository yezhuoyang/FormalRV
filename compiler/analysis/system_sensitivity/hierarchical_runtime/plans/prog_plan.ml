(* The whole-program plan of a .prog stage for its longest path. A call of a
   timed source macro, or of a gadget with no timed macro inside, is one unit;
   the other gadgets are walked through their loops and calls, and every
   maximal run of call-free statements in them is one unit. A unit too large
   for one event list is walked the same way.

   Wires must be the program's own, so a translation placement on a walked
   call is carried as the extra formal `__off`, and units are extracted inside
   an embedding by it. Memo keys hold the values that decide events and wires;
   a variable that only names a record is bound to one base (merging records
   adds dependencies only; Lean: valid_of_rename). A value beyond the machine
   integers (a 2,048-bit constant) is withheld: its unit reserves both
   alternatives of every bit it decides. *)
open Formalrv_compile
open Contract_nodes
open Prog
module Names = Walk_costs.Names

let fail s = invalid_arg ("prog plan: " ^ s)
let offset_var = "__off"
let off = Gexpr.Var offset_var

(* The offset of a translation placement, or None. *)
let translation m =
  let index e = e = Gexpr.Var idx_var and free e = not (mentions_e idx_var e) in
  match m with
  | MGen e when index e -> Some (Gexpr.Lit 0)
  | MGen (Gexpr.Add (a, b)) when index a && free b -> Some b
  | MGen (Gexpr.Add (a, b)) when free a && index b -> Some a
  | _ -> None

(* A unit: the gadget extracted at offset 0, then moved by [shift] wires.
   [probe]: the unit of a guard, one event on no wire that reads its records. *)
type unit_call = {
  label : string;
  gadget : string;
  arguments : Event_index.argument list;
  shift : int;
  probe : bool;
}

let offset_of name = function
  | Some n :: rest -> (n, rest)
  | _ -> fail ("an unknown translation offset at " ^ name)

(* [split] gives an owner's walked loop depth: its loops down to that depth are
   walked, and the runs inside them are units. [made]: the gadgets made for the
   units, the latest first. *)
type planner = {
  v : circ Unit_variables.t;
  arrays : string -> int -> int option;
  split : (string * int) list;
  register : unit_call -> placement -> Walk_costs.charge list;
  units : Names.t ref;
  mutable made : gadget_decl list;
  wrappers : (string * string * string list * mapx, string) Hashtbl.t;
  wrapper_names : (string, unit) Hashtbl.t;
}

(* A gadget that runs [body] at the offset `__off`. *)
let make_gadget c name params body =
  let none = Gexpr.Lit 0 in
  c.made <-
    { dname = name; dparams = params; dwidth = none; dcwidth = none; dbody = CEmbed (off, body) } :: c.made

let run ?(guard = false) c ~owner ~scope statements =
  let body = List.fold_left (fun a s -> if a = CSkip then s else CSeq (a, s)) CSkip statements in
  let r = Unit_variables.run c.v ~owner ~scope (Prog_exprs.body ~unknown_tables:c.v.unknown_tables body) in
  let name = Printf.sprintf "%s#%d" owner (List.length c.made + 1) in
  make_gadget c name (offset_var :: Unit_variables.run_names r) body;
  let variables = List.map (fun x -> Gexpr.Var x) in
  Computed_placed
    ( off :: variables r.known,
      variables r.placed,
      fun values placement ->
        let shift, values = offset_of name values in
        let arguments = Event_index.Value 0 :: Unit_variables.run_arguments r values in
        let charges = c.register { label = name; gadget = name; arguments; shift; probe = guard } placement in
        if guard then Unit_plan.as_guard charges else charges )

(* The unit of a call: a wrapper that embeds the call by the offset. Its
   arguments are renamed apart from the caller's variables [vars], which the
   placement may name. *)
let wrapper c ~owner raw formals vars placement =
  let actuals = List.mapi (fun k _ -> Printf.sprintf "__a%d" k) formals in
  let params = actuals @ vars in
  let key = (owner, raw, params, placement) in
  match Hashtbl.find_opt c.wrappers key with
  | Some name -> name
  | None ->
      let base = Printf.sprintf "%s@%s" owner raw in
      let name =
        if Hashtbl.mem c.wrapper_names base then Printf.sprintf "%s#%d" base (Hashtbl.length c.wrappers)
        else base
      in
      Hashtbl.replace c.wrapper_names name ();
      Hashtbl.replace c.wrappers key name;
      make_gadget c name params (CCall (raw, List.map (fun x -> Gexpr.Var x) actuals, placement));
      name

let unit_call c ~owner ~scope raw arguments placement =
  let n = callee_of raw in
  c.units := Names.add n !(c.units);
  let arguments = Unit_variables.call c.v ~owner ~scope n arguments in
  let placed_by = List.concat_map Sysc_ir.expr_vars (Prog_exprs.of_placement placement) in
  let vars =
    offset_var
    :: (Unit_variables.call_inputs arguments @ List.filter (( <> ) idx_var) placed_by
       |> List.sort_uniq compare
       |> List.filter (( <> ) offset_var))
  in
  let gadget = wrapper c ~owner raw arguments vars placement in
  Computed_placed
    ( List.map (fun x -> Gexpr.Var x) vars,
      Unit_variables.call_cells arguments,
      fun values placed ->
        let shift, values = offset_of raw values in
        let values = List.map Unit_variables.value (Some 0 :: values) in
        let arguments =
          Unit_variables.call_arguments c.v ~arrays:c.arrays (Unit_variables.bindings vars values) arguments
          @ values
        in
        c.register { label = n; gadget; arguments; shift; probe = false } placed )

let rec convert c ~owner ~scope ~depth p =
  let walked = Option.value ~default:0 (List.assoc_opt owner c.split) in
  let loose p = Prog_exprs.calls p = [] && not (Prog_exprs.has_loop p && depth < walked) in
  let inside v b = convert c ~owner ~scope:(v :: scope) ~depth:(depth + 1) b in
  let structural = function
    | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
        Loop (v, norm lo, norm hi, par_name v, inside v b)
    | CForRangeDown (v, hi, b) -> Loop_down (v, norm hi, par_name v, inside v b)
    | CIte (test, a, b) -> Choice (test, convert c ~owner ~scope ~depth a, convert c ~owner ~scope ~depth b)
    | CCif (s, b) ->
        Envelope (run ~guard:true c ~owner ~scope [ CCif (s, CSkip) ], convert c ~owner ~scope ~depth b)
    | CCall (raw, args, m) when c.v.walked (callee_of raw) && not (is_reversed raw) -> (
        match translation m with
        | Some shift -> Invoke (callee_of raw, args @ [ Gexpr.Add (off, shift) ])
        | None -> fail ("a walked call needs a translation placement: " ^ raw))
    | CCall (raw, args, m) -> unit_call c ~owner ~scope raw args m
    | _ -> fail "unexpected structural node"
  in
  Unit_plan.cut ~loose ~run:(run c ~owner ~scope) ~structural (Prog_exprs.statements p)

let program ~unknown_tables (file : prog_file) : circ Formal_roles.program =
  let gadgets = Hashtbl.create 64 in
  List.iter
    (fun g ->
      Hashtbl.replace gadgets g.dname
        {
          Formal_roles.formals = List.map (fun x -> Formal_roles.Index x) g.dparams;
          program = g.dbody;
          roles = Prog_exprs.roles ~unknown_tables g.dbody;
          calls = Prog_exprs.calls g.dbody;
        })
    file.fgadgets;
  let main = match file.fprograms with [ p ] -> p.pbody | _ -> fail "exactly one program" in
  { gadgets; main; main_calls = Prog_exprs.calls main }

(* [on_segments] receives the gadgets made for the units, which the extractor
   must see before the walk evaluates the first unit. *)
let plan ?(decompose = []) ?(split = []) ?(on_segments = ignore) ?(fixed_cells = []) ?(no_relocate = [])
    ~point ~arrays ~unknown_tables ~(timed : string list) (file : prog_file) ~register =
  let formals = Names.of_list (List.concat_map (fun g -> g.dparams) file.fgadgets) in
  let unavailable x = not (List.mem_assoc x point || Names.mem x formals || x = offset_var) in
  let v =
    Unit_variables.analyse ~timed ~decompose ~fixed_cells ~point ~unknown_tables ~unavailable
      ~unknown_gadget:(fun n -> fail ("unknown gadget " ^ n))
      (program ~unknown_tables file)
  in
  let c =
    {
      v;
      arrays;
      split;
      register;
      units = ref Names.empty;
      made = [];
      wrappers = Hashtbl.create 64;
      wrapper_names = Hashtbl.create 64;
    }
  in
  Unit_plan.make ~layer:"Prog" ~share_calls:true ~no_relocate ~point ~arrays
    ~offsets:[ (offset_var, 0) ]
    ~before_walk:(fun () -> on_segments (List.rev c.made))
    ~units:c.units v
    ~convert:(fun ~owner p -> convert c ~owner ~scope:[] ~depth:0 p)

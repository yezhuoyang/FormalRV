(* The whole-program plan of an installed .qppm program, for the PPM row of the
   runtime hierarchy: a call to a unit gadget (a timed source macro, or a gadget
   with no timed macro inside) is one unit; the other gadgets are walked through
   their loops and calls, and every maximal run of call-free statements in them,
   loops included, is one unit. A unit too large for one checked event list is
   walked the same way. An owner whose runs are too large ([split], with a
   depth k) has its loops down to nesting depth k walked and the runs inside
   them as units: one loop level at a time, so a row of a table write is one
   unit rather than each of its cells.

   Memo keys hold the values of the expressions that decide a unit's events and
   its wires: data operands, ancilla and outcome indices, loop bounds,
   predicates, shifts, parity counts and rotation T counts. A variable that only
   names a source record is bound to one base: two record identities can then
   merge, which adds dependencies and never removes one (the Lean theorem
   FormalRV.Resource.Runtime.valid_of_rename), so a certificate of the merged
   unit certifies every instance. An unavailable value is passed as withheld;
   predicates on it take both alternatives in the extractor.

   A walked call placed by a shift (the textbook program's controlled
   multiplications, `@ shift(m)`) is walked as Prog_plan walks one: the walked
   gadgets take the extra formal `__off`, the program's is 0, a walked call
   passes its caller's plus its shift, and every unit inside is extracted in
   place and moved by it. *)
open Formalrv_compile
open Contract_nodes
open Qppm_ast
module Names = Walk_costs.Names

let fail s = invalid_arg ("qppm plan: " ^ s)
let offset_var = "__off"
let off = Gexpr.Var offset_var

let offset_of name = function
  | Some n :: rest -> (n, rest)
  | _ -> fail ("an unknown placement offset at " ^ name)

(* One unit as the extractor receives it: the gadget to run (a synthetic one
   for a run), its arguments, and a label. The gadget is extracted in place,
   then moved by [shift] qubits. A run with [relocation = Some (key, q)] is the
   run of any earlier call with the same key, moved by the difference of their
   lowest data qubits [q] (Unit_forms.translate; Lean: depsOK_shift). *)
type unit_call = {
  label : string;
  gadget : string;
  arguments : Event_index.argument list;
  shift : int;
  relocation : (Unit_keys.relocation_key * int) option;
}

(* [made]: the gadgets made for the runs, the latest first. *)
type planner = {
  v : ast Unit_variables.t;
  arrays : string -> int -> int option;
  split : (string * int) list;
  one_record : Names.t;
  register : Unit_keys.unit_key -> unit_call -> placement -> Walk_costs.charge list;
  units : Names.t ref;
  mutable made : gadget list;
}

let run ?(guard = false) c ~owner ~scope statements =
  let p = seq_all statements in
  let one_record = Names.mem owner c.one_record in
  let body = Qppm_exprs.body ~one_record ~unknown_tables:c.v.unknown_tables p in
  let r = Unit_variables.run c.v ~owner ~scope body in
  let id = List.length c.made + 1 in
  let name = Printf.sprintf "%s#%d" owner id in
  let names = Unit_variables.run_names r in
  c.made <- { gname = name; gparams = names; gbody = p } :: c.made;
  let data = Qppm_exprs.qubit_exprs p in
  let movable = body.binders = [] && data <> [] && not (Qppm_exprs.has_embed p) in
  let variables = List.map (fun x -> Gexpr.Var x) in
  Computed_placed
    ( off :: variables r.known,
      variables r.placed,
      fun values placement ->
        let shift, values = offset_of name values in
        let arguments = Unit_variables.run_arguments r values in
        let relocation =
          if movable then
            Unit_variables.(relocation c.v ~arrays:c.arrays body ~data (bindings names arguments))
          else None
        in
        let call = { label = name; gadget = name; arguments; shift; relocation } in
        let charges = c.register (Unit_segment id) call placement in
        if guard then Unit_plan.as_guard charges else charges )

(* A shifted call is the callee in place, moved by the shift. *)
let unit_call c ~owner ~scope raw arguments placement =
  let n = Prog.callee_of raw in
  if Prog.is_reversed raw then fail ("reversed PPM call " ^ n);
  c.units := Names.add n !(c.units);
  let arguments = Unit_variables.call c.v ~owner ~scope n arguments in
  let vars =
    Unit_variables.call_inputs arguments
    @ List.concat_map Sysc_ir.expr_vars (Qppm_exprs.of_placement placement)
    |> List.sort_uniq compare
  in
  Computed_placed
    ( off :: List.map (fun x -> Gexpr.Var x) vars,
      Unit_variables.call_cells arguments,
      fun values placed ->
        let offset, values = offset_of n values in
        let bindings = Unit_variables.bindings vars (List.map Unit_variables.value values) in
        let arguments = Unit_variables.call_arguments c.v ~arrays:c.arrays bindings arguments in
        let by =
          match placement with
          | MapId -> 0
          | MapShift e -> (
              try (Event_index.symbolic ~arrays:c.arrays ~unknown:c.v.unknown_tables bindings e).base
              with Event_index.Withheld _ -> fail ("an unknown placement shift on " ^ n))
        in
        c.register (Unit_gadget n)
          { label = n; gadget = n; arguments; shift = offset + by; relocation = None }
          placed )

let rec convert c ~owner ~scope ~depth p =
  let walked = Option.value ~default:0 (List.assoc_opt owner c.split) in
  let loose p = Qppm_exprs.calls p = [] && not (Qppm_exprs.has_loop p && depth < walked) in
  let inside v b = convert c ~owner ~scope:(v :: scope) ~depth:(depth + 1) b in
  let structural = function
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> Loop (v, norm lo, norm hi, par_name v, inside v b)
    | ForRangeDown (v, hi, b) -> Loop_down (v, norm hi, par_name v, inside v b)
    | Ite (test, a, b) -> Choice (test, convert c ~owner ~scope ~depth a, convert c ~owner ~scope ~depth b)
    | Cond (s, b) | CondNot (s, b) ->
        Envelope (run ~guard:true c ~owner ~scope [ Cond (s, FrameP []) ], convert c ~owner ~scope ~depth b)
    | Embed (_, _) -> fail ("an embedding around a call is not a unit boundary in " ^ owner)
    | Call (raw, args, MapId) when c.v.walked (Prog.callee_of raw) ->
        Invoke (Prog.callee_of raw, args @ [ off ])
    | Call (raw, args, MapShift e) when c.v.walked (Prog.callee_of raw) && not (Prog.is_reversed raw) ->
        Invoke (Prog.callee_of raw, args @ [ Gexpr.Add (off, e) ])
    | Call (raw, args, m) -> unit_call c ~owner ~scope raw args m
    | _ -> fail "unexpected PPM structural node"
  in
  Unit_plan.cut ~loose ~run:(run c ~owner ~scope) ~structural (Qppm_exprs.statements p)

let program ~unknown_tables ~one_record (file : qppm_file) : ast Formal_roles.program =
  let gadgets = Hashtbl.create 64 in
  List.iter
    (fun (g : gadget) ->
      Hashtbl.replace gadgets g.gname
        {
          Formal_roles.formals = List.map (fun x -> Formal_roles.Index x) g.gparams;
          program = g.gbody;
          roles = Qppm_exprs.roles ~one_record:(Names.mem g.gname one_record) ~unknown_tables g.gbody;
          calls = Qppm_exprs.calls g.gbody;
        })
    file.gadgets;
  let main = match file.prog_body with Some b -> b | None -> fail "PPM program body absent" in
  { gadgets; main; main_calls = Qppm_exprs.calls main }

(* [one_record] (`walk one-record`, the gadgets of One_record.gadgets): their
   source records are one record, so their record sites place nothing.
   [on_segments] receives the gadgets made for the runs, which the extractor
   must see before the walk evaluates the first unit. *)
let plan ?(decompose = []) ?(split = []) ?(on_segments = ignore) ?(fixed_cells = []) ?(no_relocate = [])
    ?(one_record = Names.empty) ~point ~arrays ~unknown_tables ~(timed : string list) (file : qppm_file)
    ~register =
  let unavailable x = List.mem x file.params && not (List.mem_assoc x point) in
  let v =
    Unit_variables.analyse ~timed ~decompose ~fixed_cells ~point ~unknown_tables ~unavailable
      ~unknown_gadget:(fun n -> fail ("unknown PPM gadget " ^ n))
      (program ~unknown_tables ~one_record file)
  in
  let c = { v; arrays; split; one_record; register; units = ref Names.empty; made = [] } in
  Unit_plan.make ~layer:"PPM" ~share_calls:true ~no_relocate ~point ~arrays
    ~offsets:[ (offset_var, 0) ]
    ~before_walk:(fun () -> on_segments (List.rev c.made))
    ~units:c.units v
    ~convert:(fun ~owner p -> convert c ~owner ~scope:[] ~depth:0 p)

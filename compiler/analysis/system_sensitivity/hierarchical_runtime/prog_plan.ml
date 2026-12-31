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
open Walk_costs
open Contract_nodes
open Layer_walk

let fail s = invalid_arg ("prog plan: " ^ s)

module SS = Set.Make (String)

let offset_var = "__off"
let record_base = 1 lsl 16
let pred_exprs = function Gexpr.PIsZero e | Gexpr.PNonzero e -> [ e ] | Gexpr.PTestBit (a, b) -> [ a; b ]

(* The offset of a translation placement, or None. *)
let value_or_withheld = function Some n -> Event_index.Value n | None -> Event_index.Withheld_argument

let translation (m : Prog.mapx) =
  let index e = e = Gexpr.Var Prog.idx_var and free e = not (Prog.mentions_e Prog.idx_var e) in
  match m with
  | Prog.MGen e when index e -> Some (Gexpr.Lit 0)
  | Prog.MGen (Gexpr.Add (a, b)) when index a && free b -> Some b
  | Prog.MGen (Gexpr.Add (a, b)) when free a && index b -> Some a
  | _ -> None

let rec exprs (p : Prog.circ) =
  match p with
  | Prog.CSkip -> ([], [])
  | CX_ q | CH q -> ([ q ], [])
  | CCXg (a, b) -> ([ a; b ], [])
  | CCCX (a, b, c) -> ([ a; b; c ], [])
  | CRz (q, k) -> ([ q; k ], [])
  | CCtrl (c, b) ->
      let e, bs = exprs b in
      (c :: e, bs)
  | CSeq (a, b) ->
      let ea, ba = exprs a and eb, bb = exprs b in
      (ea @ eb, ba @ bb)
  | CMeasure (q, d) -> ([ q; d ], [])
  | CCif (s, b) ->
      let e, bs = exprs b in
      (s :: e, bs)
  | CCifPar (v, n, s, m, b) ->
      let e, bs = exprs b in
      ((n :: s :: pred_exprs m) @ e, v :: bs)
  | CEmbed (o, b) ->
      let e, bs = exprs b in
      (o :: e, bs)
  | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
      let e, bs = exprs b in
      (lo :: hi :: e, v :: bs)
  | CForRangeDown (v, hi, b) ->
      let e, bs = exprs b in
      (hi :: e, v :: bs)
  | CIte (c, a, b) ->
      let ea, ba = exprs a and eb, bb = exprs b in
      (pred_exprs c @ ea @ eb, ba @ bb)
  | CCall (_, args, m) -> ((args @ match m with Prog.MGen e -> [ e ] | MTable l -> l), [])

(* Everything but record sites decides events or wires. *)
let rec data_exprs (p : Prog.circ) =
  match p with
  | Prog.CSkip -> []
  | CX_ q | CH q -> [ q ]
  | CCXg (a, b) -> [ a; b ]
  | CCCX (a, b, c) -> [ a; b; c ]
  | CRz (q, k) -> [ q; k ]
  | CCtrl (c, b) -> c :: data_exprs b
  | CSeq (a, b) -> data_exprs a @ data_exprs b
  | CMeasure (q, _) -> [ q ]
  | CCif (_, b) -> data_exprs b
  | CCifPar (_, n, _, m, b) -> (n :: pred_exprs m) @ data_exprs b
  | CEmbed (o, b) -> o :: data_exprs b
  | CForRange (_, lo, hi, b) | CForRangeH (_, lo, hi, b) -> lo :: hi :: data_exprs b
  | CForRangeDown (_, hi, b) -> hi :: data_exprs b
  | CIte (c, a, b) -> pred_exprs c @ data_exprs a @ data_exprs b
  | CCall (_, _, m) -> ( match m with Prog.MGen e -> [ e ] | MTable l -> l)

(* The indices of the records a body names (their variables place the records,
   as in Qec_plan.plan); the record base of a gadget's own `c[k]` is no variable. *)
let rec cell_exprs (p : Prog.circ) =
  match p with
  | Prog.CMeasure (_, d) -> [ d ]
  | CCif (s, b) | CCifPar (_, _, s, _, b) -> s :: cell_exprs b
  | CCtrl (_, b) | CEmbed (_, b) | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b)
    ->
      cell_exprs b
  | CSeq (a, b) | CIte (_, a, b) -> cell_exprs a @ cell_exprs b
  | _ -> []

let cell_vars p = List.filter (( <> ) Prog.rec_base_var) (List.concat_map Sysc_ir.expr_vars (cell_exprs p))
let stiff_vars p = List.concat_map Unit_keys.rigid_vars (cell_exprs p)

let rec callees acc (p : Prog.circ) =
  match p with
  | Prog.CCall (n, _, _) -> SS.add (Prog.callee_of n) acc
  | CSeq (a, b) | CIte (_, a, b) -> callees (callees acc a) b
  | CCtrl (_, b)
  | CCif (_, b)
  | CCifPar (_, _, _, _, b)
  | CEmbed (_, b)
  | CForRange (_, _, _, b)
  | CForRangeH (_, _, _, b)
  | CForRangeDown (_, _, b) ->
      callees acc b
  | _ -> acc

let rec has_loop (p : Prog.circ) =
  match p with
  | Prog.CForRange _ | CForRangeH _ | CForRangeDown _ -> true
  | CSeq (a, b) | CIte (_, a, b) -> has_loop a || has_loop b
  | CCtrl (_, b) | CCif (_, b) | CCifPar (_, _, _, _, b) | CEmbed (_, b) -> has_loop b
  | _ -> false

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

exception Unit_too_large of string

type plan = {
  plan : execution_plan;
  unit_gadgets : string list;
  segments : Prog.gadget_decl list;
  interpreted : Walk_costs.result;
}

(* Records and guards are planned as in Qec_plan.plan: a variable that only
   places records is a placement of its unit ([Event_index.Placed], with its
   value at the call given to [register]), unless the unit is in
   [fixed_cells]; every other record base is [Event_index.Rebased]; a guard
   around a call or a walked loop is an envelope whose first part is the
   guard's own unit, charged as [Unit_keys.guard_tag]. *)
let plan ?(decompose = []) ?(split = []) ?(on_segments = fun _ -> ()) ?(fixed_cells = []) ?(no_relocate = [])
    ~point ~arrays ~unknown_tables ~(timed : string list) (file : Prog.prog_file)
    ~(register : unit_call -> Contract_nodes.placement -> Walk_costs.charge list) =
  let gadgets = Hashtbl.create 64 in
  List.iter (fun (g : Prog.gadget_decl) -> Hashtbl.replace gadgets g.dname g) file.fgadgets;
  let contains = Hashtbl.create 64 in
  let rec has_timed name =
    match Hashtbl.find_opt contains name with
    | Some b -> b
    | None ->
        Hashtbl.replace contains name false;
        let b =
          List.mem name timed
          ||
          match Hashtbl.find_opt gadgets name with
          | Some g -> SS.exists has_timed (callees SS.empty g.dbody)
          | None -> false
        in
        Hashtbl.replace contains name b;
        b
  in
  let ancestor name = (has_timed name && not (List.mem name timed)) || List.mem name decompose in
  let params_of name =
    match Hashtbl.find_opt gadgets name with Some g -> g.dparams | None -> fail ("unknown gadget " ^ name)
  in
  let point_names = List.map fst point in
  let body = match file.fprograms with [ p ] -> p.pbody | _ -> fail "exactly one program" in
  let declared = Hashtbl.create 64 in
  List.iter
    (fun (g : Prog.gadget_decl) -> List.iter (fun v -> Hashtbl.replace declared v ()) g.dparams)
    file.fgadgets;
  let unavailable v = (not (List.mem v point_names)) && (not (Hashtbl.mem declared v)) && v <> offset_var in
  (* A walked gadget's formal that is unavailable at one call is unavailable at
     every call, and its units then reserve what it decides, where the gadget
     as one unit is keyed call by call: an over-approximation of the walked
     cut, which only adds events. *)
  let blocked = Hashtbl.create 64 in
  let available ~scope ~formal_blocked e =
    (not (Unit_keys.idx_mentions_tables unknown_tables e))
    && List.for_all
         (fun v -> List.mem v scope || ((not (formal_blocked v)) && not (unavailable v)))
         (Sysc_ir.expr_vars e)
  in
  let rec scan ~scope ~formal_blocked changed (p : Prog.circ) =
    match p with
    | Prog.CSeq (a, b) | CIte (_, a, b) ->
        scan ~scope ~formal_blocked changed a;
        scan ~scope ~formal_blocked changed b
    | CCtrl (_, b) | CCif (_, b) | CCifPar (_, _, _, _, b) | CEmbed (_, b) ->
        scan ~scope ~formal_blocked changed b
    | CForRange (v, _, _, b) | CForRangeH (v, _, _, b) | CForRangeDown (v, _, b) ->
        scan ~scope:(v :: scope) ~formal_blocked changed b
    | CCall (raw, args, _) ->
        let n = Prog.callee_of raw in
        if ancestor n then
          List.iter2
            (fun f a ->
              if (not (available ~scope ~formal_blocked a)) && not (Hashtbl.mem blocked (n, f)) then (
                Hashtbl.replace blocked (n, f) ();
                changed := true))
            (params_of n) args
    | _ -> ()
  in
  let changed = ref true in
  while !changed do
    changed := false;
    scan ~scope:[] ~formal_blocked:(fun _ -> false) changed body;
    Hashtbl.iter
      (fun name (g : Prog.gadget_decl) ->
        if ancestor name then
          scan ~scope:[] ~formal_blocked:(fun x -> Hashtbl.mem blocked (name, x)) changed g.dbody)
      gadgets
  done;
  let relevant = Hashtbl.create 64 in
  let is_relevant g x = Hashtbl.mem relevant (g, x) in
  Hashtbl.iter
    (fun name (g : Prog.gadget_decl) ->
      List.iter
        (fun v -> Hashtbl.replace relevant (name, v) ())
        (List.concat_map (Unit_keys.key_vars unknown_tables) (data_exprs g.dbody)))
    gadgets;
  let rec flows g (p : Prog.circ) =
    match p with
    | Prog.CSeq (a, b) | CIte (_, a, b) ->
        let x = flows g a in
        flows g b || x
    | CCtrl (_, b)
    | CCif (_, b)
    | CCifPar (_, _, _, _, b)
    | CEmbed (_, b)
    | CForRange (_, _, _, b)
    | CForRangeH (_, _, _, b)
    | CForRangeDown (_, _, b) ->
        flows g b
    | CCall (raw, args, _) ->
        let n = Prog.callee_of raw and changed = ref false in
        (match Hashtbl.find_opt gadgets n with
        | Some callee ->
            List.iter2
              (fun f a ->
                if is_relevant n f then
                  List.iter
                    (fun v ->
                      if not (is_relevant g v) then (
                        Hashtbl.replace relevant (g, v) ();
                        changed := true))
                    (Unit_keys.key_vars unknown_tables a))
              callee.dparams args
        | None -> ());
        !changed
    | _ -> false
  in
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter (fun name (g : Prog.gadget_decl) -> if flows name g.dbody then changed := true) gadgets
  done;
  (* Formals that place records, to a fixpoint through calls. *)
  let placing = Hashtbl.create 64 and rigid = Hashtbl.create 64 in
  let places g x = Hashtbl.mem placing (g, x) and is_rigid g x = Hashtbl.mem rigid (g, x) in
  let mark t g changed v =
    if v <> Prog.rec_base_var && not (Hashtbl.mem t (g, v)) then (
      Hashtbl.replace t (g, v) ();
      changed := true)
  in
  Hashtbl.iter
    (fun name (g : Prog.gadget_decl) ->
      List.iter (fun v -> Hashtbl.replace placing (name, v) ()) (cell_vars g.dbody);
      List.iter (fun v -> Hashtbl.replace rigid (name, v) ()) (stiff_vars g.dbody))
    gadgets;
  let rec cell_flows g (p : Prog.circ) =
    match p with
    | Prog.CSeq (a, b) | CIte (_, a, b) ->
        let x = cell_flows g a in
        cell_flows g b || x
    | CCtrl (_, b)
    | CCif (_, b)
    | CCifPar (_, _, _, _, b)
    | CEmbed (_, b)
    | CForRange (_, _, _, b)
    | CForRangeH (_, _, _, b)
    | CForRangeDown (_, _, b) ->
        cell_flows g b
    | CCall (raw, args, _) ->
        let n = Prog.callee_of raw and changed = ref false in
        (match Hashtbl.find_opt gadgets n with
        | Some callee ->
            List.iter2
              (fun f a ->
                if places n f then begin
                  List.iter (mark placing g changed) (Sysc_ir.expr_vars a);
                  List.iter (mark rigid g changed)
                    (if is_rigid n f then Sysc_ir.expr_vars a else Unit_keys.rigid_vars a)
                end)
              callee.dparams args
        | None -> ());
        !changed
    | _ -> false
  in
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter (fun name (g : Prog.gadget_decl) -> if cell_flows name g.dbody then changed := true) gadgets
  done;
  let as_guard cs =
    List.map
      (fun (c : Walk_costs.charge) ->
        if c.tag = Unit_keys.id_tag then { c with tag = Unit_keys.guard_tag } else c)
      cs
  in
  let segments = ref [] and unit_names = ref SS.empty in
  let wrappers = Hashtbl.create 64 and wrapper_names = Hashtbl.create 64 in
  let off = Gexpr.Var offset_var in
  (* [split] gives an owner's walked loop depth: its loops down to that depth
     are walked and the runs inside them are units. *)
  let rec convert ~owner ~scope ~depth (p : Prog.circ) =
    let formal_blocked x = Hashtbl.mem blocked (owner, x) in
    let avail e = available ~scope ~formal_blocked e in
    let rec items acc = function
      | Prog.CSeq (a, b) -> items (items acc a) b
      | Prog.CSkip -> acc
      | p -> p :: acc
    in
    let walked = Option.value ~default:0 (List.assoc_opt owner split) in
    let loose p = SS.is_empty (callees SS.empty p) && not (has_loop p && depth < walked) in
    let segment ?(guard = false) run =
      let body = List.fold_left (fun a s -> if a = Prog.CSkip then s else Prog.CSeq (a, s)) Prog.CSkip run in
      let es, binders = exprs body in
      let vars =
        List.sort_uniq compare (List.concat_map Sysc_ir.expr_vars es)
        |> List.filter (fun v -> not (List.mem v binders))
      in
      let data = List.concat_map (Unit_keys.key_vars unknown_tables) (data_exprs body) in
      let keyed v = List.mem v data in
      (* A program parameter the run names, not shadowed by a formal or a loop
         variable, takes its input value (it names one record either way). *)
      let formals = if owner = "program" then [] else params_of owner in
      let constant v = List.mem v point_names && (not (List.mem v formals)) && not (List.mem v scope) in
      let cells = cell_vars body and stiff = stiff_vars body in
      let keyed v =
        keyed v || constant v || List.mem v stiff || (List.mem owner fixed_cells && List.mem v cells)
      in
      let known = offset_var :: List.filter (fun v -> keyed v && avail (Gexpr.Var v)) vars
      and hidden = List.filter (fun v -> keyed v && not (avail (Gexpr.Var v))) vars
      and placed = List.filter (fun v -> (not (keyed v)) && List.mem v cells) vars
      and rebased = List.filter (fun v -> (not (keyed v)) && not (List.mem v cells)) vars in
      let id = List.length !segments + 1 in
      let name = Printf.sprintf "%s#%d" owner id in
      let g =
        {
          Prog.dname = name;
          dparams = known @ hidden @ placed @ rebased;
          dwidth = Gexpr.Lit 0;
          dcwidth = Gexpr.Lit 0;
          dbody = Prog.CEmbed (off, body);
        }
      in
      segments := g :: !segments;
      Computed_placed
        ( List.map (fun v -> Gexpr.Var v) known,
          List.map (fun v -> Gexpr.Var v) placed,
          fun values placement ->
            let shift, values = offset_of name values in
            let arguments =
              (Event_index.Value 0 :: List.map value_or_withheld values)
              @ List.map (fun _ -> Event_index.Withheld_argument) hidden
              @ List.mapi (fun j _ -> Event_index.Placed (j, record_base)) placed
              @ List.map (fun _ -> Event_index.Rebased record_base) rebased
            in
            let charges =
              register { label = name; gadget = name; arguments; shift; probe = guard } placement
            in
            if guard then as_guard charges else charges )
    in
    let rec go acc run = function
      | [] -> ( match run with [] -> acc | r -> Sequence (acc, segment (List.rev r)))
      | x :: rest when loose x -> go acc (x :: run) rest
      | x :: rest ->
          let acc = match run with [] -> acc | r -> Sequence (acc, segment (List.rev r)) in
          go (Sequence (acc, structural x)) [] rest
    and structural (p : Prog.circ) =
      match p with
      | Prog.CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
          Loop (v, norm lo, norm hi, par_name v, convert ~owner ~scope:(v :: scope) ~depth:(depth + 1) b)
      | CForRangeDown (v, hi, b) ->
          Loop_down (v, norm hi, par_name v, convert ~owner ~scope:(v :: scope) ~depth:(depth + 1) b)
      | CIte (c, a, b) -> Choice (c, convert ~owner ~scope ~depth a, convert ~owner ~scope ~depth b)
      | CCif (s, b) ->
          Envelope (segment ~guard:true [ Prog.CCif (s, Prog.CSkip) ], convert ~owner ~scope ~depth b)
      | CCall (raw, args, m) when ancestor (Prog.callee_of raw) && not (Prog.is_reversed raw) -> (
          match translation m with
          | Some shift -> Invoke (Prog.callee_of raw, args @ [ Gexpr.Add (off, shift) ])
          | None -> fail ("a walked call needs a translation placement: " ^ raw))
      | CCall (raw, args, m) ->
          let n = Prog.callee_of raw in
          unit_names := SS.add n !unit_names;
          let formals = params_of n in
          let pairs = List.combine formals args in
          let keyed f = is_relevant n f || is_rigid n f || (List.mem n fixed_cells && places n f) in
          let cells =
            List.filter_map (fun (f, a) -> if (not (keyed f)) && places n f then Some a else None) pairs
          in
          let placement = match m with Prog.MGen e -> [ e ] | MTable l -> l in
          let place_vars = List.concat_map Sysc_ir.expr_vars placement |> List.filter (( <> ) Prog.idx_var) in
          let vars =
            offset_var
            :: (List.concat_map (fun (f, a) -> if keyed f && avail a then Sysc_ir.expr_vars a else []) pairs
                @ place_vars
               |> List.sort_uniq compare
               |> List.filter (( <> ) offset_var))
          in
          (* The unit: a wrapper that embeds the call by the offset. Its
             arguments are renamed apart from the caller's variables, which
             the placement may name. *)
          let actuals = List.mapi (fun k _ -> Printf.sprintf "__a%d" k) formals in
          let params = actuals @ vars in
          let wrapper =
            match Hashtbl.find_opt wrappers (owner, raw, params, m) with
            | Some w -> w
            | None ->
                let base = Printf.sprintf "%s@%s" owner raw in
                let w =
                  if Hashtbl.mem wrapper_names base then Printf.sprintf "%s#%d" base (Hashtbl.length wrappers)
                  else base
                in
                Hashtbl.replace wrapper_names w ();
                Hashtbl.replace wrappers (owner, raw, params, m) w;
                segments :=
                  {
                    Prog.dname = w;
                    dparams = params;
                    dwidth = Gexpr.Lit 0;
                    dcwidth = Gexpr.Lit 0;
                    dbody = Prog.CEmbed (off, Prog.CCall (raw, List.map (fun f -> Gexpr.Var f) actuals, m));
                  }
                  :: !segments;
                w
          in
          Computed_placed
            ( List.map (fun v -> Gexpr.Var v) vars,
              cells,
              fun values placed ->
                let shift, _ = offset_of raw values in
                let next = ref 0 in
                let values = Some 0 :: List.tl values in
                let env =
                  List.map2
                    (fun v n ->
                      ( v,
                        match n with
                        | Some n -> Event_index.Known (Event_index.const n)
                        | None -> Event_index.Hidden ))
                    vars values
                in
                let eval a = (Event_index.symbolic ~arrays ~unknown:unknown_tables env a).base in
                let arguments =
                  List.map
                    (fun (f, a) ->
                      if keyed f && avail a then
                        match eval a with
                        | v -> Event_index.Value v
                        | exception Event_index.Withheld _ -> Event_index.Withheld_argument
                        | exception Gexpr.Refused m when Event_index.beyond_machine m ->
                            Event_index.Withheld_argument
                      else if keyed f then Event_index.Withheld_argument
                      else if places n f then (
                        let j = !next in
                        incr next;
                        Event_index.Placed (j, record_base))
                      else Event_index.Rebased record_base)
                    pairs
                  @ List.map value_or_withheld values
                in
                register { label = n; gadget = wrapper; arguments; shift; probe = false } placed )
      | _ -> fail "unexpected structural node"
    in
    go Zero [] (List.rev (items [] p))
  in
  let decls = Hashtbl.create 64 in
  Hashtbl.iter
    (fun name (g : Prog.gadget_decl) ->
      if ancestor name then
        add_decl decls name (g.dparams @ [ offset_var ]) (convert ~owner:name ~scope:[] ~depth:0 g.dbody))
    gadgets;
  let root = convert ~owner:"program" ~scope:[] ~depth:0 body in
  on_segments (List.rev !segments);
  let profile : profile =
    {
      name = "Program units";
      prices = [ (Unit_keys.id_tag, Q.zero); (Unit_keys.guard_tag, Q.zero) ];
      ppm_leaf = (fun _ -> fail "Program plan has no PPM leaves");
      qec_leaf = (fun _ _ _ -> fail "Program plan has no QEC leaves");
    }
  in
  let interpreted =
    Layer_walk.run ~capture_plan:true ~share_calls:true ~trip_limit:200000000 ~unknown_tables ~no_relocate
      ~point:((offset_var, 0) :: point) ~arrays ~profile decls root
  in
  let plan = match interpreted.plan with Some p -> p | None -> fail "Program plan missing" in
  { plan; unit_gadgets = SS.elements !unit_names; segments = List.rev !segments; interpreted }

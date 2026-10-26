(* The whole-program plan of an installed .qppm program, for the PPM row of the
   runtime hierarchy. It mirrors Qec_plan.plan on the PPM
   language: a call to a unit gadget (a timed source macro, or a gadget with no
   timed macro inside) is one unit; the other gadgets are walked through their
   loops and calls, and every maximal run of call-free statements in them,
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
open Layer_walk

let fail s = invalid_arg ("qppm plan: "^s)
module SS = Set.Make(String)

let pred_exprs = function
  | Gexpr.PIsZero e | Gexpr.PNonzero e -> [e]
  | Gexpr.PTestBit (a,b) -> [a;b]

(* Every expression a body mentions, and the binders it introduces. *)
let rec exprs (p : Qppm_ast.ast) =
  let open Qppm_ast in
  let fac (f : pfactor) = f.qubit :: (match f.sel with Some s -> [s.cidx] | None -> []) in
  match p with
  | Nop -> [],[]
  | App (a,b) -> let ea,ba=exprs a and eb,bb=exprs b in ea @ eb,ba @ bb
  | ForRange (v,lo,hi,b) | ForRangeH (v,lo,hi,b) -> let e,bs=exprs b in lo::hi::e,v::bs
  | ForRangeDown (v,hi,b) -> let e,bs=exprs b in hi::e,v::bs
  | Ite (c,a,b) -> let ea,ba=exprs a and eb,bb=exprs b in pred_exprs c @ ea @ eb,ba @ bb
  | Cond (s,b) | CondNot (s,b) -> let e,bs=exprs b in s.cidx::e,bs
  | Embed (o,b) -> let e,bs=exprs b in o::e,bs
  | Call (_,args,m) -> args @ (match m with MapShift e -> [e] | MapId -> []),[]
  | MeasP (fs,s) -> List.concat_map fac fs @ [s.cidx],[]
  | ParityC (v,n,src,mask,dst) -> [n;src.cidx;dst.cidx] @ pred_exprs mask,[v]
  | Meas (q,d) -> [q;d],[]
  | PrepMagic (_,s) -> [s],[]
  | PpmRot r -> List.concat_map fac r.paxis @ [r.pmagic;r.anc_lo;r.anc_hi;r.c_lo;r.c_hi],[]
  | FrameP fs | FrameC fs -> List.concat_map fac fs,[]
  | Gate _ | Rot _ -> fail "unlowered circuit primitive in an installed PPM program"

(* The expressions that decide a body's events and wires: everything except
   source-record sites. *)
let rec data_exprs (p : Qppm_ast.ast) =
  let open Qppm_ast in
  let site (s : csite) = match s.creg with M -> [s.cidx] | C -> [] in
  let fac (f : pfactor) = f.qubit :: (match f.sel with Some s -> site s | None -> []) in
  match p with
  | Nop -> []
  | App (a,b) -> data_exprs a @ data_exprs b
  | ForRange (_,lo,hi,b) | ForRangeH (_,lo,hi,b) -> lo::hi::data_exprs b
  | ForRangeDown (_,hi,b) -> hi::data_exprs b
  | Ite (c,a,b) -> pred_exprs c @ data_exprs a @ data_exprs b
  | Cond (s,b) | CondNot (s,b) -> site s @ data_exprs b
  | Embed (o,b) -> o::data_exprs b
  | Call (_,_,MapShift e) -> [e]
  | Call _ -> []
  | MeasP (fs,s) -> List.concat_map fac fs @ site s
  | ParityC (_,n,src,mask,dst) -> n :: pred_exprs mask @ site src @ site dst
  | Meas (q,_) -> [q]
  | PrepMagic (_,s) -> [s]
  | PpmRot r -> List.concat_map fac r.paxis @ [r.pmagic;r.anc_lo;r.anc_hi]
  | FrameP fs | FrameC fs -> List.concat_map fac fs
  | Gate _ | Rot _ -> []

let rec callees acc (p : Qppm_ast.ast) = match p with
  | Qppm_ast.Call (n,_,_) -> SS.add (Prog.callee_of n) acc
  | App (a,b) | Ite (_,a,b) -> callees (callees acc a) b
  | ForRange (_,_,_,b) | ForRangeH (_,_,_,b) | ForRangeDown (_,_,b) | Cond (_,b) | CondNot (_,b)
  | Embed (_,b) -> callees acc b
  | _ -> acc

(* The data-qubit operands of a body: the expressions a translation of its
   unit moves (an `anc` site stays where it is). *)
let rec qubit_exprs (p : Qppm_ast.ast) =
  let open Qppm_ast in
  let fac (f : pfactor) = if f.reg=Q then [f.qubit] else [] in
  match p with
  | App (a,b) | Ite (_,a,b) -> qubit_exprs a @ qubit_exprs b
  | ForRange (_,_,_,b) | ForRangeH (_,_,_,b) | ForRangeDown (_,_,b) | Cond (_,b) | CondNot (_,b)
  | Embed (_,b) -> qubit_exprs b
  | MeasP (fs,_) | FrameP fs | FrameC fs -> List.concat_map fac fs
  | PpmRot r -> List.concat_map fac r.paxis
  | Meas (q,_) -> [q]
  | _ -> []

let rec has_embed (p : Qppm_ast.ast) = match p with
  | Qppm_ast.Embed _ -> true
  | App (a,b) | Ite (_,a,b) -> has_embed a || has_embed b
  | ForRange (_,_,_,b) | ForRangeH (_,_,_,b) | ForRangeDown (_,_,b) | Cond (_,b) | CondNot (_,b) -> has_embed b
  | _ -> false

let rec has_loop (p : Qppm_ast.ast) = match p with
  | Qppm_ast.ForRange _ | ForRangeH _ | ForRangeDown _ -> true
  | App (a,b) | Ite (_,a,b) -> has_loop a || has_loop b
  | Cond (_,b) | CondNot (_,b) | Embed (_,b) -> has_loop b
  | _ -> false

let record_base = 1 lsl 16
let offset_var = "__off"
let off = Gexpr.Var offset_var
let offset_of name = function
  | Some n :: rest -> n,rest
  | _ -> fail ("an unknown placement offset at "^name)

type unit_key = Unit_gadget of string | Unit_segment of int

(* One unit as the extractor receives it: the gadget to run (a synthetic one
   for a segment), its arguments, and a label. *)
(* A unit: the gadget extracted in place, then moved by [shift] qubits. A run
   with [relocation = Some (key,q)] is the run of any earlier call with the
   same key, moved by the difference of their lowest data qubits [q]. *)
type relocation_key = int list * Source_events.slot list
type unit_call = { label : string; gadget : string; arguments : Source_events.argument list; shift : int;
  relocation : (relocation_key * int) option }

exception Unit_too_large of string

type plan = { plan : execution_plan; unit_gadgets : string list; interpreted : Layer_walk.result;
  segments : Qppm_ast.gadget list }

let plan ?(decompose=[]) ?(split=[]) ?(on_segments=fun _ -> ()) ~point ~arrays ~unknown_tables ~(timed:string list)
    (file : Qppm_ast.qppm_file) ~(register:unit_key -> unit_call -> Layer_walk.charge list) =
  let open Qppm_ast in
  let gadgets=Hashtbl.create 64 in
  List.iter (fun (g : gadget) -> Hashtbl.replace gadgets g.gname g) file.gadgets;
  let contains=Hashtbl.create 64 in
  let rec has_timed name =
    match Hashtbl.find_opt contains name with Some b -> b | None ->
    Hashtbl.replace contains name false;
    let b=List.mem name timed || (match Hashtbl.find_opt gadgets name with
      | Some g -> SS.exists has_timed (callees SS.empty g.gbody) | None -> false) in
    Hashtbl.replace contains name b; b in
  (* A timed macro too large for one unit is walked too. *)
  let ancestor name=(has_timed name && not (List.mem name timed)) || List.mem name decompose in
  let params_of name=match Hashtbl.find_opt gadgets name with
    | Some g -> g.gparams | None -> fail ("unknown PPM gadget "^name) in
  (* Unavailable names: program parameters without a value and, to a fixpoint,
     ancestor formals that receive an unavailable value. *)
  let point_names=List.map fst point in
  let unavailable_params=List.filter (fun p -> not (List.mem p point_names)) file.params in
  let blocked=Hashtbl.create 64 in
  (* A name the enclosing gadget binds as a formal is that formal, not the program parameter of the
     same name: it is available unless an unavailable value reaches it (blocked). *)
  let available ?(formals=[]) ~scope ~formal_blocked e =
    not (Unit_keys.idx_mentions_tables unknown_tables e) &&
    List.for_all (fun v -> if List.mem v scope then true
      else if formal_blocked v then false
      else if List.mem v formals then true
      else not (List.mem v unavailable_params)) (Sysc_ir.expr_vars e) in
  let rec scan ?(formals=[]) ~scope ~formal_blocked changed (p : ast) = match p with
    | App (a,b) | Ite (_,a,b) -> scan ~formals ~scope ~formal_blocked changed a; scan ~formals ~scope ~formal_blocked changed b
    | Cond (_,b) | CondNot (_,b) | Embed (_,b) -> scan ~formals ~scope ~formal_blocked changed b
    | ForRange (v,_,_,b) | ForRangeH (v,_,_,b) | ForRangeDown (v,_,b) -> scan ~formals ~scope:(v::scope) ~formal_blocked changed b
    | Call (raw,args,_) ->
        let n=Prog.callee_of raw in
        if ancestor n then
          List.iter2 (fun f a ->
            if not (available ~formals ~scope ~formal_blocked a) && not (Hashtbl.mem blocked (n,f)) then
              (Hashtbl.replace blocked (n,f) (); changed:=true)) (params_of n) args
    | _ -> () in
  let changed=ref true in
  let body=match file.prog_body with Some b -> b | None -> fail "PPM program body absent" in
  while !changed do
    changed:=false;
    scan ~scope:[] ~formal_blocked:(fun _ -> false) changed body;
    Hashtbl.iter (fun name (g : gadget) -> if ancestor name then
      scan ~formals:g.gparams ~scope:[] ~formal_blocked:(fun x -> Hashtbl.mem blocked (name,x)) changed g.gbody) gadgets
  done;
  (* Formals whose value decides events or wires, to a fixpoint through calls. *)
  let relevant=Hashtbl.create 64 in
  let is_relevant g x = Hashtbl.mem relevant (g,x) in
  Hashtbl.iter (fun name (g : gadget) ->
    List.iter (fun v -> Hashtbl.replace relevant (name,v) ())
      (List.concat_map (Unit_keys.key_vars unknown_tables) (data_exprs g.gbody))) gadgets;
  let rec flows g (p : ast) = match p with
    | App (a,b) | Ite (_,a,b) -> let x=flows g a in flows g b || x
    | Cond (_,b) | CondNot (_,b) | Embed (_,b) | ForRange (_,_,_,b) | ForRangeH (_,_,_,b)
    | ForRangeDown (_,_,b) -> flows g b
    | Call (raw,args,_) ->
        let n=Prog.callee_of raw and changed=ref false in
        (match Hashtbl.find_opt gadgets n with
        | Some callee -> List.iter2 (fun f a -> if is_relevant n f then
            List.iter (fun v -> if not (is_relevant g v) then
              (Hashtbl.replace relevant (g,v) (); changed:=true)) (Unit_keys.key_vars unknown_tables a))
            callee.gparams args
        | None -> ());
        !changed
    | _ -> false in
  let changed=ref true in
  while !changed do
    changed:=false;
    Hashtbl.iter (fun name (g : gadget) -> if flows name g.gbody then changed:=true) gadgets
  done;
  let segments=ref [] and unit_names=ref SS.empty in
  let rec convert ~owner ~scope ~depth (p : ast) =
    let formal_blocked x = Hashtbl.mem blocked (owner,x) in
    let avail e = available ~formals:(if owner="program" then [] else params_of owner) ~scope ~formal_blocked e in
    let rec items acc = function App (a,b) -> items (items acc a) b | Nop -> acc | p -> p::acc in
    let walked=Option.value ~default:0 (List.assoc_opt owner split) in
    let loose p = SS.is_empty (callees SS.empty p) && not (has_loop p && depth < walked) in
    let segment run =
      let body=seq_all run in
      let es,binders=exprs body in
      let vars=List.sort_uniq compare (List.concat_map Sysc_ir.expr_vars es)
        |> List.filter (fun v -> not (List.mem v binders)) in
      let data=List.concat_map (Unit_keys.key_vars unknown_tables) (data_exprs body) in
      let keyed v = List.mem v data in
      (* A program parameter the run names, not shadowed by a formal or a loop
         variable, takes its input value (it names one record either way). *)
      let formals=if owner="program" then [] else params_of owner in
      let constant v = List.mem v point_names && not (List.mem v formals) && not (List.mem v scope) in
      let keyed v = keyed v || constant v in
      let known=List.filter (fun v -> keyed v && avail (Gexpr.Var v)) vars
      and hidden=List.filter (fun v -> keyed v && not (avail (Gexpr.Var v))) vars
      and rebased=List.filter (fun v -> not (keyed v)) vars in
      let id=List.length !segments+1 in
      let name=Printf.sprintf "%s#%d" owner id in
      let g={gname=name;gparams=known @ hidden @ rebased;gbody=body} in
      segments:=g :: !segments;
      (* A run without binders is the same unit, moved, wherever its expressions
         agree up to one translation of its data qubits: its key is the value of
         every other expression and of the data qubits relative to the lowest
         (Longest_path.translate; Lean: depsOK_shift). The textbook transform's
         controlled rotations are then extracted once per distance, not once per
         pair of qubits. *)
      let qubits=qubit_exprs body in
      let others=List.filter (fun e -> not (List.memq e qubits)) es in
      let movable=binders=[] && qubits<>[] && not (has_embed body) in
      Computed_opt (off :: List.map (fun v -> Gexpr.Var v) known, fun values ->
        let shift,values=offset_of name values in
        let arguments=List.map (function Some n -> Source_events.Value n | None -> Source_events.Withheld_argument) values
          @ List.map (fun _ -> Source_events.Withheld_argument) hidden
          @ List.map (fun _ -> Source_events.Value record_base) rebased in
        let relocation=if not movable then None else
          try
            let env=List.map2 (fun v n -> v,match n with
                | Some n -> Source_events.Known (Source_events.const n) | None -> Source_events.Hidden) known values
              @ List.map (fun v -> v,Source_events.Hidden) hidden
              @ List.map (fun v -> v,Source_events.Known (Source_events.const record_base)) rebased in
            let slot e = Source_events.known_or_hidden ~arrays ~unknown:unknown_tables env e in
            let qs=List.map (fun e -> match slot e with
              | Source_events.Known v when not v.origin -> v.base
              | _ -> raise Exit) qubits in
            let low=List.fold_left min max_int qs in
            Some ((List.map (fun q -> q-low) qs,List.map slot others),low)
          with Exit | Gexpr.Refused _ | Source_events.Withheld _ -> None in
        register (Unit_segment id) {label=name;gadget=name;arguments;shift;relocation}) in
    let rec go acc run = function
      | [] -> (match run with [] -> acc | r -> Sequence (acc,segment (List.rev r)))
      | x::rest when loose x -> go acc (x::run) rest
      | x::rest ->
          let acc=match run with [] -> acc | r -> Sequence (acc,segment (List.rev r)) in
          go (Sequence (acc,structural x)) [] rest
    and structural (p : ast) = match p with
      | ForRange (v,lo,hi,b) | ForRangeH (v,lo,hi,b) ->
          Loop (v,norm lo,norm hi,par_name v,convert ~owner ~scope:(v::scope) ~depth:(depth+1) b)
      | ForRangeDown (v,hi,b) -> Loop_down (v,norm hi,par_name v,convert ~owner ~scope:(v::scope) ~depth:(depth+1) b)
      | Ite (c,a,b) -> Choice (c,convert ~owner ~scope ~depth a,convert ~owner ~scope ~depth b)
      | Cond (_,b) | CondNot (_,b) -> Envelope (Zero,convert ~owner ~scope ~depth b)
      | Embed (_,_) -> fail ("an embedding around a call is not a unit boundary in "^owner)
      | Call (raw,args,MapId) when ancestor (Prog.callee_of raw) -> Invoke (Prog.callee_of raw,args @ [off])
      | Call (raw,args,MapShift e) when ancestor (Prog.callee_of raw) && not (Prog.is_reversed raw) ->
          Invoke (Prog.callee_of raw,args @ [Gexpr.Add (off,e)])
      | Call (raw,args,placement) ->
          let n=Prog.callee_of raw in
          if Prog.is_reversed raw then fail ("reversed PPM call "^n);
          unit_names:=SS.add n !unit_names;
          let formals=params_of n in
          let pairs=List.combine formals args in
          let keyed f = is_relevant n f in
          let shift=match placement with MapId -> [] | MapShift e -> [e] in
          let vars=List.concat_map (fun (f,a) -> if keyed f && avail a then Sysc_ir.expr_vars a else []) pairs
            @ List.concat_map Sysc_ir.expr_vars shift |> List.sort_uniq compare in
          Computed_opt (off :: List.map (fun v -> Gexpr.Var v) vars, fun values ->
            let offset,values=offset_of n values in
            let env=List.map2 (fun v n -> v,match n with
              | Some n -> Source_events.Known (Source_events.const n)
              | None -> Source_events.Hidden) vars values in
            let eval a = (Source_events.symbolic ~arrays ~unknown:unknown_tables env a).base in
            let arguments=List.map (fun (f,a) ->
              if keyed f && avail a then
                (match eval a with
                | v -> Source_events.Value v
                | exception Source_events.Withheld _ -> Source_events.Withheld_argument
                | exception Gexpr.Refused m when Source_events.beyond_machine m -> Source_events.Withheld_argument)
              else if keyed f then Source_events.Withheld_argument
              else Source_events.Value record_base) pairs in
            (* A shifted call is the callee in place, moved by the shift. *)
            match shift with
            | [] -> register (Unit_gadget n) {label=n;gadget=n;arguments;shift=offset;relocation=None}
            | [e] ->
                let by=try eval e with Source_events.Withheld _ -> fail ("an unknown placement shift on "^n) in
                register (Unit_gadget n) {label=n;gadget=n;arguments;shift=offset+by;relocation=None}
            | _ -> assert false)
      | _ -> fail "unexpected PPM structural node" in
    go Zero [] (List.rev (items [] p)) in
  let decls=Hashtbl.create 64 in
  Hashtbl.iter (fun name (g : gadget) -> if ancestor name then
    add_decl decls name (g.gparams @ [offset_var]) (convert ~owner:name ~scope:[] ~depth:0 g.gbody)) gadgets;
  let root=convert ~owner:"program" ~scope:[] ~depth:0 body in
  (* Segments and shifted calls are synthetic gadgets the extractor must see
     before the walk evaluates the first unit. *)
  on_segments (List.rev !segments);
  let profile : profile = {name="PPM program units";prices=[Unit_keys.id_tag,Q.zero];
    ppm_leaf=(fun _ -> fail "PPM plan charges only its units");
    qec_leaf=(fun _ _ _ -> fail "PPM plan has no QEC leaves")} in
  let interpreted=Layer_walk.run ~capture_plan:true ~share_calls:true ~trip_limit:200000000 ~unknown_tables
    ~point:((offset_var,0)::point) ~arrays ~profile decls root in
  let plan=match interpreted.plan with Some p -> p | None -> fail "PPM plan missing" in
  {plan;unit_gadgets=SS.elements !unit_names;interpreted;segments=List.rev !segments}

(* Census of an installed PPM program by an independent walk: each statement
   kind counted per trip, with undecided alternatives bounded by the larger.
   [free_table_indices] (`walk free-table-indices`): an index into an
   unavailable table keys nothing, as in the count walks of Shot_count. *)
let census ?free_table_indices ~point ~arrays ~unknown_tables (file : Qppm_ast.qppm_file) =
  let open Qppm_ast in
  let leaf = function
    | PrepMagic (TState,_) -> [{tag="prep:T";count=Gexpr.Lit 1}]
    | PrepMagic (CczState,_) -> [{tag="prep:CCZ";count=Gexpr.Lit 1}]
    | PrepMagic (AutoCczState,_) -> [{tag="prep:AutoCCZ";count=Gexpr.Lit 1}]
    | PrepMagic (YPlus,_) -> [{tag="prep:Y";count=Gexpr.Lit 1}]
    | PpmRot r -> [{tag="rot:T";count=r.pmagic}]
    | MeasP (fs,_) -> [{tag=(if List.length fs>1 then "M" else "M1");count=Gexpr.Lit 1}]
    | Meas _ -> [{tag="M1";count=Gexpr.Lit 1}]
    | _ -> [] in
  let profile : profile = {name="PPM census";
    prices=List.map (fun t -> t,Q.zero) ["prep:T";"prep:CCZ";"prep:AutoCCZ";"prep:Y";"rot:T";"M";"M1"];
    ppm_leaf=leaf;qec_leaf=(fun _ _ _ -> [])} in
  (Layer_walk.run_ppm ?free_table_indices ~trip_limit:200000000 ~unknown_tables ~point ~arrays ~profile file).totals.work

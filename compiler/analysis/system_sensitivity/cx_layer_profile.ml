(* Cain--Xu's full-artifact contract analysis.  This module does not manufacture
   a circuit or extrapolate an adder benchmark.  The shared layer walk visits
   the installed program, and the optional rule below admits parallel loop
   trips only after checking their concrete supports at the supplied point.

   Capacity is the Appendix F consumption cap, not a proof that LP24 can
   implement these simultaneous logical measurements. PPM/QEC scalar spans
   keep factory demand separate. Source DAG macros below reuse the paper's
   reservoir replay within explicit empty-stock/final-fixup boundaries. *)

open Formalrv_compile
open Gexpr
open Qppm_ast

let parallelism = 1160
let factory_batch_ns = Q.of_int 240_000_000
let toffoli_layer_ns = Q.of_int 40_000_000
let ppm_layer_ns = Q.make (Z.of_int 40_000_000) (Z.of_int 3)

exception Unsupported_support

module Sites = Set.Make (struct
  type t = int * int
  let compare = compare
end)

type support = { quantum : Sites.t; reads : Sites.t; writes : Sites.t }
let empty_support = { quantum=Sites.empty; reads=Sites.empty; writes=Sites.empty }
let union_support a b =
  { quantum=Sites.union a.quantum b.quantum;
    reads=Sites.union a.reads b.reads; writes=Sites.union a.writes b.writes }

let rec static_expression = function
  | RecBand _ -> false
  | Lit _ | Var _ -> true
  | Add(a,b) | Sub(a,b) | Mul(a,b) | Div(a,b) | Mod(a,b) | Pow(a,b) ->
      static_expression a && static_expression b
  | Arr(_,i) | TableMax(_,i) -> static_expression i
  | IfLt(a,b,c,d) -> List.for_all static_expression [a;b;c;d]
  | Sum(_,n,b) -> static_expression n && static_expression b

(* Calls are deliberately unsupported: their local record/ancilla namespaces
   and shifted operands require the shared walk's call instantiation first. *)
let rec support ~eval ~env body =
  let e x = match eval env x with Some n when n >= 0 -> n | _ -> raise Unsupported_support in
  let c (s:csite) = ((if s.creg=C then 2 else 3),e s.cidx) in
  let read s t = { t with reads=Sites.add (c s) t.reads } in
  let factors fs = List.fold_left (fun t (f:pfactor) ->
    let t = { t with quantum=Sites.add ((if f.reg=Q then 0 else 1),e f.qubit) t.quantum } in
    match f.sel with None -> t | Some s -> read s t) empty_support fs in
  let recurse = support ~eval ~env in
  match body with
  | Nop -> empty_support
  | App (a,b) -> union_support (recurse a) (recurse b)
  | Ite (pred,a,b) ->
      let expressions=match pred with PIsZero x | PNonzero x -> [x] | PTestBit(a,b) -> [a;b] in
      if not (List.for_all static_expression expressions) then raise Unsupported_support;
      let known=match pred with
        | PIsZero x -> Option.map ((=)0) (eval env x)
        | PNonzero x -> Option.map ((<>)0) (eval env x)
        | PTestBit(x,k) -> (match eval env x,eval env k with
            | Some _,Some k when k>=Sys.int_size-1 -> Some false
            | Some x,Some k when k>=0 -> Some ((x lsr k) land 1=1)
            | _ -> None) in
      (match known with Some true -> recurse a | Some false -> recurse b
       | None -> union_support (recurse a) (recurse b))
  | Cond (s,b) | CondNot (s,b) -> read s (recurse b)
  | MeasP (fs,s) -> let t=factors fs in {t with writes=Sites.add (c s) t.writes}
  | FrameP fs | FrameC fs -> factors fs
  | Meas (q,dst) ->
      {empty_support with quantum=Sites.singleton (0,e q); writes=Sites.singleton (2,e dst)}
  | PrepMagic (species,start) ->
      let first=e start in
      let width=match species with CczState -> 3 | TState | YPlus -> 1 | AutoCczState -> raise Unsupported_support in
      if first>max_int-(width-1) then raise Unsupported_support;
      {empty_support with quantum=Sites.of_list (List.init width (fun i -> (1,first+i)))}
  | Gate (GateX q) -> {empty_support with quantum=Sites.singleton (0,e q)}
  | Gate (GateCX (a,b)) -> {empty_support with quantum=Sites.of_list [0,e a;0,e b]}
  | Gate (GateCCX (a,b,c)) -> {empty_support with quantum=Sites.of_list [0,e a;0,e b;0,e c]}
  | Rot r -> factors r.raxis
  | Embed _ | Call _ | ForRange _ | ForRangeH _ | ForRangeDown _ | ParityC _ | PpmRot _ ->
      raise Unsupported_support

let conflict a b =
  not (Sites.is_empty (Sites.inter a.quantum b.quantum)) ||
  not (Sites.is_empty (Sites.inter a.writes (Sites.union b.reads b.writes))) ||
  not (Sites.is_empty (Sites.inter b.writes a.reads))

let disjoint_ppm_loop ~eval ~env ~binder ~lo ~hi ~body =
  if lo < 0 || hi <= lo || hi-lo > 4096 then None else
  try
    let seen=ref empty_support in
    for i=lo to hi-1 do
      let trip=support ~eval ~env:((binder,i)::List.remove_assoc binder env) body in
      if conflict !seen trip then raise Unsupported_support;
      seen:=union_support !seen trip
    done;
    Some parallelism
  with Unsupported_support | Gexpr.Refused _ | Failure _ | Invalid_argument _ -> None

(* The existing scope reader supplies ordinary free names.  Selector reads and
   negated-guard bodies are added explicitly because they also affect support
   admission and therefore the shared walk's memoization key. *)
let rec eligible = function
  | Embed _ | Call _ | ForRange _ | ForRangeH _ | ForRangeDown _ | ParityC _ | PpmRot _ -> false
  | App(a,b) | Ite(_,a,b) -> eligible a && eligible b
  | Cond(_,b) | CondNot(_,b) -> eligible b
  | _ -> true

module Quantum_operands = Set.Make(struct
  type t = int * Gexpr.expr
  let compare = compare
end)

(* These are operands present in every support set the checker can select.
   Sequence takes their union; a static choice takes their intersection.
   Record guards are reserved by support(), so their bodies remain present.
   A binder-independent member establishes a conflict between any two trips
   without evaluating addresses or retaining them in a cost memo key. *)
let rec guaranteed_quantum = function
  | App(a,b) -> Quantum_operands.union (guaranteed_quantum a) (guaranteed_quantum b)
  | Ite(_,a,b) -> Quantum_operands.inter (guaranteed_quantum a) (guaranteed_quantum b)
  | Cond(_,b) | CondNot(_,b) -> guaranteed_quantum b
  | MeasP(fs,_) | FrameP fs | FrameC fs ->
      Quantum_operands.of_list(List.map(fun(f:pfactor)->(if f.reg=Q then 0 else 1),f.qubit)fs)
  | Rot r -> Quantum_operands.of_list(List.map(fun(f:pfactor)->(if f.reg=Q then 0 else 1),f.qubit)r.raxis)
  | Meas(q,_) | Gate(GateX q) -> Quantum_operands.singleton(0,q)
  | Gate(GateCX(a,b)) -> Quantum_operands.of_list[0,a;0,b]
  | Gate(GateCCX(a,b,c)) -> Quantum_operands.of_list[0,a;0,b;0,c]
  | PrepMagic(_,q) -> Quantum_operands.singleton(1,q)
  | Nop | Embed _ | Call _ | ForRange _ | ForRangeH _ | ForRangeDown _
  | ParityC _ | PpmRot _ -> Quantum_operands.empty

let guaranteed_shared_operand ~binder body =
  eligible body && Quantum_operands.exists
    (fun(_,e)->not(List.mem binder (Sysc_ir.expr_vars e))) (guaranteed_quantum body)

(* Translation of one complete record namespace preserves every equality and
   conflict tested above. A subtraction from an additive origin is admitted
   only with a per-trip proof that it does not saturate even at cb=0. Bare
   (cb-k), mixed origins, quantum supports and origin-dependent predicates
   remain outside this translation rule. *)
let record_origin_constraints p =
  if not(eligible p) then None else
  let contains e=List.mem "cb" (Sysc_ir.expr_vars e) in
  let constraints=ref [] in
  let rec coefficient e =
    if not(contains e) then Some 0 else match e with
    | Var "cb" -> Some 1
    | Add(a,b) -> (match coefficient a,coefficient b with
        | Some a,Some b when a+b<=1 -> Some(a+b) | _ -> None)
    | Sub((Add _ as a),b) -> (match coefficient a,coefficient b with
        | Some 1,Some 0 -> constraints:=(a,b)::!constraints;Some 1
        | _ -> None)
    | _ -> None in
  let origins=Hashtbl.create 2 and translated=ref false in
  let record region e = match coefficient e with
    | None -> raise Unsupported_support
    | Some c ->
        (match Hashtbl.find_opt origins region with
        | Some old when old<>c -> raise Unsupported_support
        | _ -> Hashtbl.replace origins region c);
        if c=1 then translated:=true in
  let site (s:csite)=record (if s.creg=C then 2 else 3) s.cidx in
  let quantum e=if contains e then raise Unsupported_support in
  let factors fs=List.iter(fun(f:pfactor)->quantum f.qubit;Option.iter site f.sel)fs in
  let rec visit = function
    | Nop -> ()
    | App(a,b) -> visit a;visit b
    | Ite(pred,a,b) ->
        (match pred with PIsZero e | PNonzero e -> quantum e
        | PTestBit(a,b)->quantum a;quantum b);visit a;visit b
    | Cond(s,b) | CondNot(s,b) -> site s;visit b
    | MeasP(fs,s) -> factors fs;site s
    | FrameP fs | FrameC fs -> factors fs
    | Meas(q,dst) -> quantum q;record 2 dst
    | PrepMagic(_,start) -> quantum start
    | Gate(GateX q) -> quantum q
    | Gate(GateCX(a,b)) -> quantum a;quantum b
    | Gate(GateCCX(a,b,c)) -> quantum a;quantum b;quantum c
    | Rot r -> factors r.raxis
    | _ -> raise Unsupported_support in
  try visit p;if !translated then Some !constraints else None
  with Unsupported_support -> None

let probe_vars p =
  if not (eligible p) then [] else
  let rec extra bound p =
    let from_factors fs = List.concat_map (fun (f:pfactor) ->
      match f.sel with None -> [] | Some s -> Qppm_scope.expr bound s.cidx) fs in
    match p with
    | MeasP (fs,_) | FrameP fs | FrameC fs -> from_factors fs
    | Rot r -> from_factors r.raxis
    | App (a,b) | Ite (_,a,b) -> extra bound a @ extra bound b
    | Cond (_,b) | Embed (_,b) -> extra bound b
    | CondNot (_,b) -> Qppm_scope.free bound b @ extra bound b
    | ForRange (v,_,_,b) | ForRangeH (v,_,_,b) | ForRangeDown (v,_,b) -> extra (v::bound) b
    | _ -> [] in
  let vars=List.sort_uniq String.compare (Qppm_scope.free [] p @ extra [] p) in
  if Option.is_some(record_origin_constraints p) then List.filter ((<>)"cb") vars else vars

let factory_batches count =
  if Z.sign count < 0 then invalid_arg "negative CCZ demand";
  Z.div (Z.add count (Z.of_int (parallelism-1))) (Z.of_int parallelism)

let factory_work_ns count = Q.mul (Q.of_bigint (factory_batches count)) factory_batch_ns

let charge tag count : Layer_walk.charge = {tag;count}
let one tag = charge tag (Lit 1)

let ideal_completion : Layer_profiles.completion =
  {readout_cycles=1;prepare_in_surgery_periods=0}

let synthesis_ppm_charges rneg axis exponent =
  Layer_profiles.synthesis_charges Layer_profiles.GE2021 ideal_completion rneg axis exponent
  |> List.map (fun (c:Layer_walk.charge) ->
      let tag=match c.tag with
        | "joint_ppm" | "logical_readout" -> "ppm_measurements"
        | "t_state" -> "unpriced_t_requests"
        | "stabilizer_preparation" -> "zero_preparation"
        | "feedback" | "guard_read" -> "zero_feedback_guards"
        | "frame" -> "zero_frame_updates"
        | "parity" -> "zero_classical_parities"
        | other -> invalid_arg ("unexpected synthesized-word feature: "^other) in
      {c with tag})

(* Appendix F gives no separate full-IQFT synthesis contract.  The logical
   model explicitly relaxes rotation time.  The PPM model instead expands the
   actual certified synthesis words through the shared implementation. T-state
   production remains an explicit ideal-supply assumption in both models. *)
let ppm_charges ~logical = function
  | PrepMagic(CczState,_) ->
      [one "ccz_requests";one (if logical then "ccz_consumption" else "zero_preparation")]
  | PrepMagic(AutoCczState,_) ->
      invalid_arg "CainXu author profile does not specify AutoCCZ"
  | PrepMagic(TState,_) -> [one "unpriced_t_requests"]
  | PrepMagic(YPlus,_) -> [one "zero_preparation"]
  | MeasP _ | Meas _ -> [one (if logical then "relaxed_measurements" else "ppm_measurements")]
  | PpmRot r ->
      if logical then [one "unpriced_rotation_requests";charge "unpriced_t_requests" r.pmagic]
      else one "expanded_rotation_requests" :: synthesis_ppm_charges r.pneg r.paxis r.pexp
  | FrameP _ | FrameC _ -> [one "zero_frame_updates"]
  | Cond _ | CondNot _ -> [one "zero_feedback_guards"]
  | Gate _ | Rot _ -> invalid_arg "unlowered gate in CainXu PPM profile"
  | ParityC _ -> [one "zero_classical_parities"]
  | _ -> []

let profile ~logical : Layer_walk.profile =
  { name=(if logical then "CainXu full-artifact logical-Toffoli-price relaxation"
      else "CainXu full-artifact explicit-PPM relaxation");
    prices=["ccz_consumption",toffoli_layer_ns;"ppm_measurements",ppm_layer_ns;
      "seven_t_toffolis",(if logical then toffoli_layer_ns else Q.zero);
      "ccz_requests",Q.zero;"zero_preparation",Q.zero;"unpriced_t_requests",Q.zero;
      "unpriced_rotation_requests",Q.zero;"expanded_rotation_requests",Q.zero;"relaxed_measurements",Q.zero;
      "zero_frame_updates",Q.zero;"zero_feedback_guards",Q.zero;"zero_classical_parities",Q.zero];
    ppm_leaf=ppm_charges ~logical;
    qec_leaf=(fun _ _ _ -> invalid_arg "use a concrete QEC profile for the QEC artifact") }

let logical_profile = profile ~logical:true
let explicit_ppm_profile = profile ~logical:false

let concrete_qec_profile : Layer_walk.profile =
  { name="CainXu full concrete-QEC ideal-service contract";
    prices=List.map (fun (tag,_) -> tag,(match tag with
      | "qec_round" -> Q.of_int 1_000_000
      | "joint_ppm" | "logical_readout" -> ppm_layer_ns
      | _ -> Q.zero)) (Layer_profiles.prices Layer_profiles.GE2021 ideal_completion);
    ppm_leaf=(fun _ -> invalid_arg "use a PPM profile for the PPM artifact");
    qec_leaf=Layer_profiles.qec_leaf Layer_profiles.GE2021 ideal_completion }

let rec support_envelope unknown_tables = function
  | Ite(pred,a,b) ->
      let a=support_envelope unknown_tables a and b=support_envelope unknown_tables b in
      let expressions=match pred with PIsZero e | PNonzero e->[e] | PTestBit(a,b)->[a;b] in
      if Layer_walk.unknown_predicate unknown_tables pred &&
         List.for_all static_expression expressions then App(a,b) else Ite(pred,a,b)
  | App(a,b) -> App(support_envelope unknown_tables a,support_envelope unknown_tables b)
  | Cond(s,b) -> Cond(s,support_envelope unknown_tables b)
  | CondNot(s,b) -> CondNot(s,support_envelope unknown_tables b)
  | p -> p

let parallel_rule ~unknown_tables ~eval : Layer_walk.parallel_rule =
  {probe_vars=(fun ~binder p->
      let p=support_envelope unknown_tables p in
      if guaranteed_shared_operand ~binder p then [] else probe_vars p);
   probe=(fun ~env ~binder ~lo ~hi ~body ->
    let body=support_envelope unknown_tables body in
    if guaranteed_shared_operand ~binder body then None else
    match record_origin_constraints body with
    | None -> disjoint_ppm_loop ~eval ~env ~binder ~lo ~hi ~body
    | Some constraints ->
        let origin_env=("cb",0)::List.remove_assoc "cb" env in
        let proved=ref(lo>=0 && hi>lo && hi-lo<=4096) in
        if !proved then for i=lo to hi-1 do
          let env=(binder,i)::List.remove_assoc binder origin_env in
          List.iter(fun(a,b)->match eval env a,eval env b with
            | Some a,Some b when a>=b -> () | _ -> proved:=false)constraints
        done;
        (* A failed proof means serial composition for every absolute origin;
           cb is therefore not needed in the cost memo key. *)
        if not !proved then None else
        let env=if binder="cb" then env else origin_env in
        disjoint_ppm_loop ~eval ~env ~binder ~lo ~hi ~body)}

(* Under the logical profile, an eligible body with only zero-priced leaves
   has zero span under either serial or parallel composition. Work is summed
   in both cases. Its support-only dependencies can therefore be omitted;
   actual charge/count dependencies remain in the shared walk. This does not
   change admission of any loop that can consume a charged CCZ state. *)
let zero_price_logical_body body =
  let rec zero = function
    | App(a,b) | Ite(_,a,b) -> zero a && zero b
    | Cond(_,b) | CondNot(_,b) -> zero b
    | p -> List.for_all (fun (c:Layer_walk.charge) ->
        match List.assoc_opt c.tag logical_profile.prices with
        | Some price -> Q.equal price Q.zero | None -> false)
        (logical_profile.ppm_leaf p) in
  eligible body && (try zero body with Invalid_argument _ -> false)

let logical_parallel_rule ~unknown_tables ~eval : Layer_walk.parallel_rule =
  let base=parallel_rule ~unknown_tables ~eval in
  {probe_vars=(fun ~binder body ->
      if zero_price_logical_body body then [] else base.probe_vars ~binder body);
   probe=(fun ~env ~binder ~lo ~hi ~body ->
      if zero_price_logical_body body then None
      else base.probe ~env ~binder ~lo ~hi ~body)}

type source_event = { gate : string; operands : int list }

(* Check a proposed schedule independently of its producer. The event array is
   the parsed source expansion in source order; a certificate supplies exactly
   one finish layer per event. Zero-duration Cliffords still carry dependencies
   between their operands. Delaying any event is legal if its successors wait. *)
let check_source_layers (events:source_event array) (finishes:int array) =
  let refuse message = invalid_arg ("source layer certificate: " ^ message) in
  if Array.length events <> Array.length finishes then
    refuse "event and finish coverage differs";
  let clocks=Hashtbl.create 16384 and widths=Hashtbl.create 128 in
  let depth=ref 0 in
  Array.iteri (fun index event ->
    let bad message = refuse (Printf.sprintf "event %d: %s" index message) in
    let arity,duration=match event.gate with
      | "X" | "H" -> 1,0
      | "CX" -> 2,0
      | "CCX" -> 3,1
      | _ -> bad "unknown source gate" in
    if List.length event.operands <> arity then bad "incorrect operand arity";
    if List.exists (fun q -> q < 0) event.operands then bad "negative operand";
    if List.length (List.sort_uniq compare event.operands) <> arity then
      bad "gate aliases its operands";
    let finish=finishes.(index) in
    if finish < 0 then bad "negative finish layer";
    if finish > 2_000_000 then bad "finish exceeds the certificate layer limit";
    let predecessor=List.fold_left (fun ready q ->
      max ready (Option.value ~default:0 (Hashtbl.find_opt clocks q))) 0 event.operands in
    if finish < predecessor + duration then bad "gate finishes before its predecessors permit";
    List.iter (fun q -> Hashtbl.replace clocks q finish) event.operands;
    depth:=max !depth finish;
    if duration=1 then
      Hashtbl.replace widths finish
        (1 + Option.value ~default:0 (Hashtbl.find_opt widths finish))) events;
  List.init !depth (fun i -> Option.value ~default:0 (Hashtbl.find_opt widths (i+1)))

type source_dag = {
  widths : int list;
  toffolis : int;
  cliffords : int;
  touched_wires : int;
  calls : int;
  uma_calls : int;
  events : source_event array;
  finishes : int array;
  (* Toffolis executed inside a cuccaroUMA call (the seven-T form). *)
  uma_toffoli : bool array;
}

(* This is the additional semantic operation absent from the scalar layer
   walker: a per-wire dependency schedule, with zero-duration Clifford gates
   still propagating predecessor clocks.  It is deliberately limited to
   exact, unitary X/H/CX/CCX source bodies.  It refuses rotations, runtime
   guards, quantum controls and measurement rather than guessing their DAG.
   A QCLA summary produced here can then be a macro of the full shared walk. *)
let source_dag (file:Prog.prog_file) ~gadget ~arguments =
  let options={Source_events.unitary_options with classify=(fun ~stack gate ->
    if gate="CCX" && List.mem "cuccaroUMA" stack then 1 else 0)} in
  let x=Source_events.extract options ~arrays:(fun _ _->None) file
    ~gadget ~arguments:(List.map (fun n->Source_events.Value n) arguments) in
  let clocks=Hashtbl.create 16384 in
  let toffolis=ref 0 and cliffords=ref 0 in
  let read q=Option.value ~default:0 (Hashtbl.find_opt clocks q) in
  let events=Array.map (fun (e:Source_events.event) ->
    {gate=e.gate;operands=Array.to_list e.quantum}) x.events in
  let finishes=Array.make (Array.length events) 0 in
  Array.iteri (fun i e ->
    let cost=if e.gate="CCX" then 1 else 0 in
    let finish=List.fold_left (fun t q -> max t (read q)) 0 e.operands + cost in
    finishes.(i)<-finish;
    List.iter (fun q -> Hashtbl.replace clocks q finish) e.operands;
    if cost=1 then incr toffolis else incr cliffords) events;
  let widths=check_source_layers events finishes in
  {widths;toffolis= !toffolis;cliffords= !cliffords;touched_wires=Hashtbl.length clocks;
   calls=x.calls;uma_calls=Option.value ~default:0 (List.assoc_opt "cuccaroUMA" x.invocations);
   events;finishes;uma_toffoli=Array.map (fun (e:Source_events.event) -> e.service=1) x.events}

let qcla_source_dag file ~width ~log_width ~data_base ~ancilla_base =
  source_dag file ~gadget:"qclaPieceAdd" ~arguments:[width;log_width;data_base;ancilla_base]

let replay_source_dag dag =
  let timing : Service_model.Cain_xu_replay.timing =
    {parallelism;injection_batches=2;distance=20;cycle_ms=1.} in
  Service_model.Cain_xu_replay.replay timing dag.widths

let source_dag_time_ns dag =
  let replay=replay_source_dag dag in
  Q.add (Q.mul factory_batch_ns (Q.of_int replay.factory_batches))
    (Q.mul ppm_layer_ns (Q.of_int replay.ppm_layers))

(* The lookup's Toffolis all precede its table-controlled Clifford write.
   Splitting the parsed body at that exact call avoids inventing table bits.
   The suffix is checked recursively to contain no non-Clifford source gate;
   measurements and classical control cost zero only at this logical boundary.
   The macro is completed before any subsequent macro starts. *)
let lookup_prefix_file (file:Prog.prog_file) =
  let find name = match List.find_opt (fun (g:Prog.gadget_decl)->g.dname=name) file.fgadgets with
    | Some g -> g | None -> invalid_arg ("missing lookup source gadget: "^name) in
  let rec free fuel = function
    | Prog.CSkip | CX_ _ | CH _ | CCXg _ | CMeasure _ -> true
    | CSeq(a,b) | CIte(_,a,b) -> free fuel a && free fuel b
    | CForRange(_,_,_,p) | CForRangeH(_,_,_,p) | CForRangeDown(_,_,p)
    | CEmbed(_,p) | CCif(_,p) | CCifPar(_,_,_,_,p) -> free fuel p
    | CCall(name,_,_) -> fuel>0 && free (fuel-1) (find (Prog.callee_of name)).dbody
    | CCCX _ | CCtrl _ | CRz _ -> false in
  let rec flatten = function Prog.CSeq(a,b)->flatten a@flatten b | p->[p] in
  let rec split before = function
    | [] -> invalid_arg "lookup write boundary was not found"
    | (Prog.CCall(name,_,_)::_ as suffix) when Prog.callee_of name="decQROMWrite" ->
        List.rev before,suffix
    | p::tail -> split (p::before) tail in
  let original=find "decodedQROMSegCoh" in
  let prefix,suffix=split [] (flatten original.dbody) in
  if not(List.for_all (free 128) suffix) then
    invalid_arg "lookup suffix contains non-Clifford work outside the source DAG";
  let body=List.fold_left (fun a b->Prog.CSeq(a,b)) Prog.CSkip prefix in
  {file with fgadgets=List.map (fun (g:Prog.gadget_decl)->
    if g.dname=original.dname then {g with dbody=body} else g) file.fgadgets}

let lookup_source_dag prefix_file ~address_bits ~address_base ~flag_base ~control_wire =
  source_dag prefix_file ~gadget:"decodedQROMSegCoh"
    ~arguments:[address_bits;0;address_base;flag_base;0;0;0;0;control_wire;0;0;0]

type source_macro = { macro_name:string; source_profile:source_dag;
  source_arguments:int list }

(* This boundary exposes every non-Clifford source primitive that was not
   covered by a parsed-source DAG macro. The exporter must require this count
   to be zero. A quantum control is rejected by the macro callback. *)
let source_node = function
  | Prog.CCCX _ -> Some [one "uncovered_source_toffolis"]
  | _ -> None

let source_leaf ~controls = function
  | Prog.CCCX _ -> [one "uncovered_source_toffolis"]
  | Prog.CCXg _ when controls>0 -> [one "uncovered_source_toffolis"]
  | Prog.CX_ _ when controls>1 -> [one "uncovered_source_toffolis"]
  | Prog.CH _ when controls>0 -> invalid_arg "controlled H has no CainXu logical contract"
  | Prog.CRz _ -> [one "relaxed_source_rotations"]
  | _ -> []

let source_contract (file:Prog.prog_file) =
  let prefix_file=lookup_prefix_file file in
  let macro_names=["qclaPieceAddC";"relocAdder";"decodedQROMSegCoh";"powerProduct"] in
  let find name=match List.find_opt (fun (g:Prog.gadget_decl)->g.dname=name) file.fgadgets with
    | Some g->g | None->invalid_arg ("unresolved source contract call: "^name) in
  let reached=Hashtbl.create 64 in
  let rec check p = match p with
    | Prog.CCall(raw,_,placement) ->
        let name=Prog.callee_of raw in
        let contains=List.mem name macro_names || descend name in
        if contains && (Prog.is_reversed raw || placement<>Prog.map_id) then
          invalid_arg "source DAG macro boundary requires forward identity-mapped calls";
        contains
    | CSeq(a,b) | CIte(_,a,b) -> let a=check a and b=check b in a || b
    | CForRange(_,_,_,p) | CForRangeH(_,_,_,p) | CForRangeDown(_,_,p)
    | CEmbed(_,p) | CCtrl(_,p) | CCif(_,p) | CCifPar(_,_,_,_,p) -> check p
    | _ -> false
  and descend name = match Hashtbl.find_opt reached name with
    | Some v->v | None->
        Hashtbl.add reached name false;
        let value=check (find name).dbody in Hashtbl.replace reached name value;value in
  List.iter (fun (p:Prog.prog_decl)->ignore(check p.pbody)) file.fprograms;
  let cache=Hashtbl.create 32 and records=ref [] in
  let resolve name arguments =
    match Hashtbl.find_opt cache (name,arguments) with Some charges -> charges | None ->
    let dag=match name,arguments with
      | "qclaPieceAddC",[n;lg;acc;add;anc] ->
          if n<=2 || acc+n>add || add+n+1>anc then invalid_arg "QCLA macro registers overlap";
          source_dag file ~gadget:name ~arguments:[n;lg;acc;add;anc]
      | "relocAdder",[n;acc;add] ->
          if n<=0 || acc+n>add then invalid_arg "ripple macro registers overlap";
          source_dag file ~gadget:name ~arguments:[n;acc;add]
      | "decodedQROMSegCoh",[d;addr;flag;ctrl] ->
          if d<=0 || d>16 then invalid_arg "lookup DAG address width is outside the supported range";
          let size=(1 lsl (d+1))-1 in
          if not(addr+d<=flag || flag+size<=addr) ||
             (ctrl>=flag && ctrl<flag+size) || (ctrl>=addr && ctrl<addr+d) then
            invalid_arg "lookup DAG registers overlap";
          lookup_source_dag prefix_file ~address_bits:d ~address_base:addr
            ~flag_base:flag ~control_wire:ctrl
      | "powerProduct",[k;addr;pp] ->
          if k<=0 || k>16 || addr+k>pp then invalid_arg "power-product DAG registers overlap";
          source_dag file ~gadget:name ~arguments:[k;addr;pp]
      | _ -> invalid_arg "unexpected CainXu source macro arguments" in
    let replay=replay_source_dag dag in
    let cs=[one ("macro_"^name);charge "source_toffolis" (Lit dag.toffolis);
      charge "source_uma_toffolis" (Lit dag.uma_calls);
      charge "source_cliffords_inside_macros" (Lit dag.cliffords);
      charge "factory_batches" (Lit replay.factory_batches);
      charge "author_ppm_layers" (Lit replay.ppm_layers)] in
    Hashtbl.add cache (name,arguments) cs;
    records:={macro_name=name;source_profile=dag;source_arguments=arguments}::!records;
    cs in
  let macro_inputs ~controls name args =
    let selected=match name,args with
      | "qclaPieceAddC",[_;_;_;_;_] | "relocAdder",[_;_;_] | "powerProduct",[_;_;_] -> Some args
      | "decodedQROMSegCoh",[d;_;addr;flag;_;_;_;_;ctrl;_;_;_] -> Some [d;addr;flag;ctrl]
      | ("qclaPieceAddC" | "relocAdder" | "powerProduct" | "decodedQROMSegCoh"),_ ->
          invalid_arg "unexpected CainXu source macro arity"
      | _ -> None in
    match selected with None->None | Some inputs ->
      if controls<>0 then invalid_arg "quantum-controlled CainXu source macro lacks an author contract";
      Some(inputs,resolve name) in
  let profile : Layer_walk.profile = {
    name="CainXu full source DAG macros with per-macro empty factory and final fixup flush";
    prices=["factory_batches",factory_batch_ns;"author_ppm_layers",ppm_layer_ns;
      "source_toffolis",Q.zero;"source_uma_toffolis",Q.zero;"source_cliffords_inside_macros",Q.zero;
      "uncovered_source_toffolis",Q.zero;"relaxed_source_rotations",Q.zero;
      "macro_qclaPieceAddC",Q.zero;"macro_relocAdder",Q.zero;
      "macro_decodedQROMSegCoh",Q.zero;"macro_powerProduct",Q.zero];
    ppm_leaf=(fun _->invalid_arg "source DAG contract requires Program input");
    qec_leaf=(fun _ _ _->invalid_arg "source DAG contract requires Program input") } in
  profile,macro_inputs,(fun()->List.rev !records)

(* Certify the entire installed helper against the production source lowering,
   not just its magic-state totals. Clifford merging prevents the plain-CCZ
   selector from taking this UMA window; the seven-T image remains the same
   source Toffoli. The QEC fusion subsequently recognizes that window again. *)
(* The production lowering of one source body under a unit's selectors
   (CainXu2026 unless named), compared with an installed PPM body after
   shared expression normalization and modulo sequence association. *)
let production_lowering ?(unit="CainXu2026") body =
  let saved_ccz= !(Pass_select.ccz_enabled) and saved_tof= !(Pass_select.tof_form) in
  Fun.protect ~finally:(fun()->Pass_select.ccz_enabled:=saved_ccz;Pass_select.tof_form:=saved_tof)
    (fun()->Pass_select.ccz_enabled:=Progc.uses_ccz unit;
      Pass_select.tof_form:=Progc.uses_tof unit;Passes.to_ppm body)
(* Installed and lowered bodies are compared by skeleton (every expression
   replaced by a placeholder, modulo sequence association) and then by
   pairwise expression equality in the shared conservative natural-index
   procedure, so the printer's term order is not mistaken for a different
   circuit. *)
let installed_difference source_body installed_body =
  let skeleton body =
    let xs=ref [] in
    let s=Qppm_ast.map_exprs (fun e -> xs:=e:: !xs; Gexpr.Lit 0) (Passes.flat body) in
    Passes.flat s,List.rev !xs in
  let index e=Gexpr.fold (Gexpr.of_gexpr e) in
  let same a b = Index_equivalence.equal (index a) (index b) in
  let expected,lowered=skeleton (production_lowering source_body)
  and actual,installed=skeleton installed_body in
  let render p=String.concat " " (Ppmc.render_body 0 p) in
  if expected<>actual then begin
    let rec spine = function Qppm_ast.App(a,b) -> spine a @ spine b | Nop -> [] | p -> [p] in
    let rec first i = function
      | x::xs,y::ys when x=y -> first (i+1) (xs,ys)
      | x::_,y::_ -> Some (Printf.sprintf "statement %d: lowering %s / installed %s" i (render x) (render y))
      | _ -> Some (Printf.sprintf "statement %d: different statement counts" i) in
    first 0 (spine expected,spine actual)
  end else
    match List.find_opt (fun (a,b) -> not (try same a b with _ -> a=b))
        (List.combine lowered installed) with
    | None -> None
    | Some (a,b) -> Some ("expression "^Gexpr.pp (index a)^" / installed "^Gexpr.pp (index b))

let installed_matches source_body installed_body =
  installed_difference source_body installed_body=None

let certify_uma ~source ~ppm =
  let src=match List.find_opt(fun(g:Prog.gadget_decl)->g.dname="cuccaroUMA")source.Prog.fgadgets with
    | Some g->g | None->invalid_arg "source UMA helper missing" in
  let dst=match List.find_opt(fun(g:Qppm_ast.gadget)->g.gname="cuccaroUMA")ppm.gadgets with
    | Some g->g | None->invalid_arg "PPM UMA helper missing" in
  if src.dparams<>["a";"b";"cin"] || dst.gparams<>src.dparams then
    invalid_arg "UMA formal interface changed";
  if not(installed_matches src.dbody dst.gbody) then
    invalid_arg "installed UMA differs from complete production lowering";
  let dag=source_dag source ~gadget:"cuccaroUMA" ~arguments:[0;1;2] in
  if dag.toffolis<>1 || dag.cliffords<>2 then invalid_arg "source UMA logical gate contract changed";
  let local={ppm with prog_body=Some(Call("cuccaroUMA",[Lit 0;Lit 1;Lit 2],MapId))} in
  let result=Layer_walk.run_ppm ~point:[] ~arrays:(fun _ _->None) ~profile:logical_profile local in
  let count name=Option.value ~default:Z.zero(List.assoc_opt name result.totals.work) in
  if not(Z.equal(count "ccz_requests")Z.zero && Z.equal(count "unpriced_t_requests")(Z.of_int 7)) then
    invalid_arg "production UMA is not the selected seven-T/zero-CCZ body"

(* The complete installed PPM artifact must be line-identical to the
   production compilation of the current source, printed exactly as
   `progc --check` prints it (canonical spelling through the verified
   normaliser service). Production paths are relative to the repository root. *)
let certify_installed_artifact ~root unit =
  let previous=Sys.getcwd () in
  Fun.protect ~finally:(fun () -> Canon_emit.disable (); Sys.chdir previous) (fun () ->
    Sys.chdir root;
    Canon_emit.enable ();
    let generated=Progc.compile_unit unit in
    let installed=Artifact_io.read_file (Progc.dst_of unit) in
    let lines text=List.map (Prog.replace "" "") (Prog.split_on "
" text) in
    let a=lines generated and b=lines installed in
    if a<>b then begin
      let rec first i = function
        | x::xs,y::ys -> if x=y then first (i+1) (xs,ys) else i
        | _ -> i in
      invalid_arg (Printf.sprintf "installed %s PPM differs from its production compilation at line %d"
        unit (first 1 (a,b)))
    end;
    List.length a-1)

let uma_gadget_charges (g:Qppm_ast.gadget) =
  if g.gname="cuccaroUMA" then [one "seven_t_toffolis"] else []

let provenance = [
  "Library/2603.28627/source/main.tex:763-770,780: P=1160; 240 cycles per factory batch; 40 cycles for three PPM layers; 1ms cycle";
  "Only leaf-only loops with disjoint quantum supports and no cross-trip classical hazards are parallelized; ordinary call/loop order is retained";
  "The PPM walk counts all guarded bodies and takes the envelope over bounded input choices; it is not a measurement-outcome expectation";
  "The logical profile relaxes arbitrary rotation time; the explicit PPM and QEC profiles use existing certified synthesis words. T-state supply, stabilization preparation, feedback and classical parity have ideal zero latency";
  "Concrete QEC extraction pays the artifact's round count at 1ms per round, without decoder queues, routing, or finite service limits. It is not the paper's unspecified d20 high-rate backend";
  "A scalar span and total factory demand are not an exact shared-reservoir Appendix F schedule or a physical LP24 implementation"
]

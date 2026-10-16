(* Conditional logical schedules. Candidate generation and certificate checking
   are separate: the checker accepts any feasible serial service trace, not
   just the generator's greedy choice. No physical code or machine is admitted. *)
open Formalrv_compile
open Layer_walk

type service = { capacity : int; batch_ticks : int; gate_ns : Q.t }
let author_service = {capacity=1160;batch_ticks=6;gate_ns=Q.of_int 40_000_000}

type action = Produce | Execute of int * int | Wait_layer of int
(* service_ticks: time spent in Toffoli groups; equal to groups when every
   group takes one tick (the logical service). *)
type receipt = {
  stock : int; ticks : Z.t; batches : Z.t; groups : Z.t;
  demand : Z.t; calls : Z.t; service_ticks : Z.t;
}
let empty stock = {stock;ticks=Z.zero;batches=Z.zero;groups=Z.zero;
  demand=Z.zero;calls=Z.zero;service_ticks=Z.zero}
let append a b = {stock=b.stock;ticks=Z.add a.ticks b.ticks;
  batches=Z.add a.batches b.batches;groups=Z.add a.groups b.groups;
  demand=Z.add a.demand b.demand;calls=Z.add a.calls b.calls;
  service_ticks=Z.add a.service_ticks b.service_ticks}
let fail s = invalid_arg ("logical schedule: "^s)
let validate_service s stock widths =
  if s.capacity<=0 || s.batch_ticks<=0 || Q.sign s.gate_ns<=0 then fail "invalid service";
  if stock<0 || stock>s.capacity then fail "initial stock outside capacity";
  List.iter (fun n->if n<0 then fail "negative layer width") widths

let propose s ~stock widths =
  validate_service s stock widths;
  let stock=ref stock and actions=ref [] in
  let emit a=actions:=a::!actions in
  List.iteri(fun layer width ->
    if width=0 then emit(Wait_layer layer) else begin
      let remaining=ref width in
      while !remaining>0 do
        if !stock=0 then (emit Produce;stock:=s.capacity);
        let n=min !remaining !stock in
        emit(Execute(layer,n));stock:= !stock-n;remaining:= !remaining-n
      done
    end) widths;
  List.rev !actions

(* durations.(k): ticks taken by each group of layer k (and by an idle layer
   k); every layer takes one tick when omitted. *)
let check ?durations s ~stock widths actions =
  validate_service s stock widths;
  let widths=Array.of_list widths in
  let duration=match durations with
    | None -> (fun _ -> Z.one)
    | Some d ->
        if Array.length d<>Array.length widths then fail "layer duration coverage";
        Array.iter (fun t -> if t<=0 then fail "nonpositive layer duration") d;
        (fun k -> Z.of_int d.(k)) in
  let layer=ref 0 and remaining=ref(if Array.length widths=0 then 0 else widths.(0)) in
  let result=ref(empty stock) in
  let advance () = incr layer;
    remaining:=(if !layer<Array.length widths then widths.(!layer) else 0) in
  List.iter (fun action ->
    if !layer>=Array.length widths then fail "extra service after final layer";
    let r= !result in
    match action with
    | Produce ->
        if r.stock<>0 || !remaining=0 then fail "invalid factory refill";
        result:={r with stock=s.capacity;ticks=Z.add r.ticks (Z.of_int s.batch_ticks);
          batches=Z.succ r.batches}
    | Execute(k,n) ->
        if k<> !layer || n<=0 || n> !remaining || n>s.capacity || n>r.stock then
          fail "dependency, coverage or inventory violation";
        result:={r with stock=r.stock-n;ticks=Z.add r.ticks (duration k);
          groups=Z.succ r.groups;demand=Z.add r.demand (Z.of_int n);
          service_ticks=Z.add r.service_ticks (duration k)};
        remaining:= !remaining-n;
        if !remaining=0 then advance ()
    | Wait_layer k ->
        if k<> !layer || !remaining<>0 then fail "invalid idle layer";
        result:={r with ticks=Z.add r.ticks (duration k)};advance ()) actions;
  if !layer<>Array.length widths then fail "incomplete service certificate";
  {!result with calls=Z.one}

(* Ordered composition of checked macro transitions with a carried service
   state. A macro transition is a deterministic function of its entry state. *)
module type CARRIED = sig
  type state
  type receipt
  val empty : state -> receipt
  val final : receipt -> state
  val append : receipt -> receipt -> receipt
  (* total + cycles*(total-old), ending in total's state. *)
  val skip : cycles:Z.t -> total:receipt -> old:receipt -> receipt
  val describe : receipt -> string
end

let id_tag="checked_source_macro_id"

module Compose (C : CARRIED) = struct
  (* Repeat a deterministic state transition using checked finite-state cycles.
     A cycle can be skipped only when the entry state is identical. *)
  let repeat n transition initial =
    if Z.sign n<0 then fail "negative repetition";
    let seen=Hashtbl.create 32 in
    let rec loop i total =
      if Z.equal i n then total else
      match Hashtbl.find_opt seen (C.final total) with
      | Some(before,old) ->
          let length=Z.sub i before in
          let cycles=Z.div (Z.sub n i) length in
          if Z.sign cycles=0 then loop (Z.succ i) (C.append total (transition (C.final total)))
          else begin
            let skipped=C.skip ~cycles ~total ~old in
            (* Forget old checkpoints after skipping: all future deltas must have
               endpoints on the same explicitly accumulated prefix. *)
            Hashtbl.clear seen;
            loop (Z.add i (Z.mul cycles length)) skipped
          end
      | None ->
          Hashtbl.add seen (C.final total) (i,total);
          loop (Z.succ i) (C.append total (transition (C.final total))) in
    loop Z.zero (C.empty initial)

  (* allowed: tags a plan leaf may carry; unattached: the subset that may be
     nonzero without a macro certificate. With reserve_one_sided, an
     unresolved branch whose other alternative is exactly empty (a runtime
     guard or an undecided predicate) reserves the charged alternative: under
     barrier composition, skipping it at run time leaves an idle interval and
     only advances later service readiness. Two charged alternatives are
     always refused. *)
  let run_plan ?(reserve_one_sided=false) ?(on_reserve=fun () -> ())
      ~allowed ~unattached ~macro initial plan =
    let rec run state = function
      | Plan_empty -> C.empty state
      | Plan_charges charges ->
          List.iter(fun(tag,n)->
            if Z.sign n<0 then fail "negative plan charge";
            if tag<>id_tag && not(List.mem tag allowed) then
              fail ("unsupported plan charge: "^tag)) charges;
          (match List.filter(fun(k,_)->k=id_tag)charges with
          | [] ->
              if List.exists(fun(k,n)->not(List.mem k unattached) && Z.sign n<>0)charges then
                fail "source work without a macro certificate";
              C.empty state
          | [_,id] when Z.fits_int id && Z.sign id>0 -> macro (Z.to_int id) state
          | _ -> fail "invalid or duplicate macro ID")
      | Plan_seq(a,b) -> let a=run state a in C.append a (run (C.final a) b)
      | Plan_repeat(n,body) -> repeat n (fun state->run state body) state
      | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel macro plan requires a global support certificate"
      | Plan_envelope(a,b) ->
          let left=run state a and right=run state b in
          let empty=C.empty state in
          if left=empty && right=empty then empty
          else if reserve_one_sided && (left=empty || right=empty) then
            (on_reserve (); if left=empty then right else left)
          else fail ("unresolved branch cannot determine a stateful inventory ("^
            C.describe left^" / "^C.describe right^")") in
    run initial plan
end

module Stock = Compose (struct
  type state=int
  type nonrec receipt=receipt
  let empty=empty
  let final r=r.stock
  let append=append
  let skip ~cycles ~total ~old =
    let scale field=Z.add (field total) (Z.mul cycles (Z.sub (field total) (field old))) in
    {stock=total.stock;ticks=scale(fun r->r.ticks);
     batches=scale(fun r->r.batches);groups=scale(fun r->r.groups);
     demand=scale(fun r->r.demand);calls=scale(fun r->r.calls);
     service_ticks=scale(fun r->r.service_ticks)}
  let describe r=Printf.sprintf "macro calls %s, Toffolis %s"
    (Z.to_string r.calls)(Z.to_string r.demand)
end)

let repeat=Stock.repeat

let free_tags=["source_toffolis";"source_uma_toffolis";
  "source_cliffords_inside_macros";"relaxed_source_rotations";
  "macro_qclaPieceAddC";"macro_relocAdder";"macro_decodedQROMSegCoh";
  "macro_powerProduct"]

let run_plan ~macro plan =
  Stock.run_plan ~allowed:free_tags ~unattached:["relaxed_source_rotations"] ~macro 0 plan

let z n=`String(Z.to_string n)
let text s=`String s
let receipt_json s r =
  let time ticks=Gap_attribution.quantity(Q.mul (Q.of_bigint ticks) s.gate_ns) in
  `Assoc[
  "runtime",time r.ticks;
  "factory_runtime",time (Z.mul r.batches (Z.of_int s.batch_ticks));
  "toffoli_service_runtime",time r.service_ticks;
  "idle_runtime",time (Z.sub r.ticks (Z.add r.service_ticks (Z.mul (Z.of_int s.batch_ticks) r.batches)));
  "toffolis",z r.demand;"macro_calls",z r.calls;"factory_batches",z r.batches;
  "toffoli_groups",z r.groups;"final_stock",`Int r.stock]

type core = {
  result : receipt;
  certificates : (int, Cx_layer_profile.source_macro) Hashtbl.t;
  transition_count : int;
  interpreted : Layer_walk.result;
}

(* The checked Cain-Xu macro plan. [durations] gives the ticks of each group
   in each source layer of a macro specialization; the logical service uses
   one tick per layer. The service trace (groups, refills, inventory) does
   not depend on durations. *)
let verify_core ?(service=author_service) ?(durations=fun _ _ -> None)
    ~point ~arrays ~unknown_tables source =
  let original,macro_inputs,records=Cx_layer_profile.source_contract source in
  let ids=Hashtbl.create 32 and certificates=Hashtbl.create 32 in
  let register name args callback =
    let charges=callback args in
    let id=match Hashtbl.find_opt ids (name,args) with Some id->id | None->
      let record=match List.find_opt(fun(r:Cx_layer_profile.source_macro)->
        r.macro_name=name && r.source_arguments=args)(records()) with
        | Some r->r | None->fail "macro callback has no source certificate" in
      let dag=record.source_profile in
      let checked=Cx_layer_profile.check_source_layers dag.events dag.finishes in
      if checked<>dag.widths || List.fold_left(+)0 checked<>dag.toffolis then
        fail "source certificate/profile mismatch";
      let id=Hashtbl.length ids+1 in
      Hashtbl.add ids (name,args) id;Hashtbl.add certificates id record;id in
    {tag=id_tag;count=Gexpr.Lit id}::
      List.filter(fun c->c.tag<>"factory_batches" && c.tag<>"author_ppm_layers")charges in
  let profile={original with name="Checked logical macro plan, author primitive services";
    prices=(id_tag,Q.zero)::List.map(fun(k,_)->k,Q.zero)original.prices} in
  let interpreted=Layer_program.run ~capture_plan:true ~trip_limit:200000000 ~point ~arrays
    ~unknown_tables ~profile ~macro:(fun ~controls:_ _ _->None)
    ~macro_node:(fun ~controls name args->
      Option.map(fun(inputs,callback)->Computed(inputs,(fun args->register name args callback)))
        (macro_inputs ~controls name args))
    ~node:(fun _->None) ~leaf:(fun ~controls p->
      (match p with
      | Prog.CRz _ when controls>1 -> fail "multiple controlled rotations lack a service contract"
      | Prog.CMeasure _ when controls>0 -> fail "quantum-controlled measurement is unsupported"
      | _ -> ());
      Cx_layer_profile.source_leaf ~controls p) source in
  let count k=Option.value ~default:Z.zero(List.assoc_opt k interpreted.totals.work) in
  if Z.sign(count "uncovered_source_toffolis")<>0 then fail "uncovered source Toffolis";
  let transitions=Hashtbl.create 4096 in
  let macro id stock = match Hashtbl.find_opt transitions (id,stock) with
    | Some r->r
    | None ->
        let record=match Hashtbl.find_opt certificates id with
          | Some r->r | None->fail "unregistered macro ID" in
        let widths=record.source_profile.widths in
        let witness=propose service ~stock widths in
        let r=check ?durations:(durations id record) service ~stock widths witness in
        Hashtbl.add transitions (id,stock) r;r in
  let plan=match interpreted.plan with Some p->p | None->fail "ordered plan missing" in
  Printf.eprintf "Logical plan: %d unresolved branches, %d parallel loops; checking every retained plan node\n%!"
    interpreted.stats.unknown_branches interpreted.stats.parallel_loops;
  let result=run_plan ~macro plan in
  let expected_calls=List.fold_left(fun n k->Z.add n (count k))Z.zero
    ["macro_qclaPieceAddC";"macro_relocAdder";"macro_decodedQROMSegCoh";"macro_powerProduct"] in
  if not(Z.equal result.demand (count "source_toffolis")) || not(Z.equal result.calls expected_calls) then
    fail "whole-program source coverage mismatch";
  if not(Z.equal (Z.sub (Z.mul result.batches (Z.of_int service.capacity)) result.demand)
      (Z.of_int result.stock)) then fail "global inventory conservation failed";
  {result;certificates;transition_count=Hashtbl.length transitions;interpreted}

let verify ~point ~arrays ~unknown_tables source =
  let {result;certificates;transition_count;interpreted}=
    verify_core ~point ~arrays ~unknown_tables source in
  let macros=Hashtbl.fold(fun id (r:Cx_layer_profile.source_macro) acc->
    let d=r.source_profile in
    (id,`Assoc["id",`Int id;"macro",text r.macro_name;
      "arguments",`List(List.map(fun n->`Int n)r.source_arguments);
      "source_events",`Int(Array.length d.events);"toffolis",`Int d.toffolis;
      "dependency_layers",`Int(List.length d.widths);
      "layer_widths",`List(List.map(fun n->`Int n)d.widths);
      "event_and_finish_md5",text(Digest.to_hex(Digest.string(Marshal.to_string(d.events,d.finishes)[])))])::acc)
    certificates [] |> List.sort(fun(a,_)(b,_)->compare a b) |> List.map snd in
  `Assoc[
    "status",text "OCAML_CHECKED_CONDITIONAL_LOGICAL_SCHEDULE";
    "scope",text "One complete source-program attempt. Feasible serial composition of independently checked source macro DAGs; not an optimal schedule, physical resource admission, Lean timing proof, or expected factoring runtime.";
    "retained_assumptions",`List(List.map text[
      "Each disjoint Toffoli group completes all teleportation and correction in 40 ms; no deferred fixups.";
      "At most 1160 concurrent Toffolis. An empty reservoir is refilled with 1160 CCZ states in 240 ms; initial stock is zero.";
      "One inventory is carried across the complete program. Production and consumption do not overlap.";
      "Cliffords, measurement, rotations and classical response outside the Toffoli service have zero duration. Logical correctness and valid source inputs are premises.";
      "Source-wire dependencies include all zero-duration X/H/CX events inside each unitary macro. Every macro and its checked Toffoli-free suffix complete before the next source operation.";
      "Physical code, factory workspace, routing, qubit placement, failure probabilities and repetition count remain assumptions. This certificate does not verify physical qubit count."]);
    "verified_checks",`List(List.map text[
      "Exact parsed source macro event coverage, arity, distinct nonnegative operands and all per-wire predecessor constraints.";
      "All source Toffolis covered by certified macros; unsupported non-Clifford work and unresolved charged branches refused.";
      "Ordered whole-program call/loop composition, including carried inventory and finite-state repeated transitions.";
      "Every generated service trace checked for layer coverage, concurrency cap, production-before-consumption and inventory capacity.";
      "Unresolved branches are accepted only when both alternatives have zero time, zero macro calls and no inventory effect; charged alternatives are refused.";
      "Whole-program Toffoli and macro-call totals agree with the source interpreter; final inventory conservation checked."]);
    "schedule",receipt_json author_service result;
    "checked_macro_specializations",`Int(Hashtbl.length certificates);
    "checked_inventory_transitions",`Int transition_count;
    "unresolved_zero_service_branches",`Int interpreted.stats.unknown_branches;
    "macro_certificates",`List macros;
    "source_work",`Assoc(List.filter_map(fun(k,v)->if k=id_tag then None else Some(k,z v))interpreted.totals.work)]

(* ------------------------------------------------------------------------ *)
(* Timed logical schedules: every source Toffoli is a timed service request of
   its macro's class, with per-class concurrency caps and continuously running
   single-slot factories carried across the whole program. Macro barriers are
   retained: each selected macro completes before the next source operation.
   Everything outside the Toffoli services has zero duration. *)

type role = Structural | Withheld_offset | Record_base
type timed_macro = { macro : string; roles : role list; toffoli_service : int }
(* An author operation budget: every checked specialization selected by
   [select] (macro name, structural arguments), run [instances] times in
   sequence, must complete within [limit] ticks from every checked entry. *)
type budget = { operation : string; select : string -> int list -> bool;
  instances : int; limit : int }
type timed_paper = {
  paper : string;
  contract : Source_events.contract;
  macros : timed_macro list;
  budgets : budget list;
  retained_assumptions : string list;
  sources : string list;
}

(* Barrier timing of a macro is invariant under a translation of all its wires;
   any other placement, and any reversal, on a path to a macro is refused. *)
let translation_placement placement =
  let index e=e=Gexpr.Var Prog.idx_var and free e=not (Prog.mentions_e Prog.idx_var e) in
  match placement with
  | Prog.MGen e when index e -> true
  | Prog.MGen (Gexpr.Add (a,b)) -> (index a && free b) || (free a && index b)
  | _ -> false

let check_macro_paths (source:Prog.prog_file) macros =
  let declarations=Hashtbl.create 64 in
  List.iter (fun (g:Prog.gadget_decl) -> Hashtbl.replace declarations g.dname g) source.fgadgets;
  let reached=Hashtbl.create 64 in
  let rec check = function
    | Prog.CCall(raw,_,placement) ->
        let name=Prog.callee_of raw in
        let contains=List.mem name macros || descend name in
        if contains && (Prog.is_reversed raw || not (translation_placement placement)) then
          fail ("timed macro paths require forward translation-placed calls: "^name);
        contains
    | CSeq(a,b) | CIte(_,a,b) -> let a=check a and b=check b in a || b
    | CForRange(_,_,_,p) | CForRangeH(_,_,_,p) | CForRangeDown(_,_,p)
    | CEmbed(_,p) | CCtrl(_,p) | CCif(_,p) | CCifPar(_,_,_,_,p) -> check p
    | _ -> false
  and descend name = match Hashtbl.find_opt reached name with
    | Some v -> v
    | None ->
        Hashtbl.add reached name false;
        let g=match Hashtbl.find_opt declarations name with
          | Some g -> g | None -> fail ("unresolved source call: "^name) in
        let v=check g.dbody in Hashtbl.replace reached name v; v in
  List.iter (fun (p:Prog.prog_decl) -> ignore (check p.pbody)) source.fprograms

type timed = { factory : Source_events.state; ticks : Z.t; counts : Z.t Counts.t }
let timed_empty factory = {factory;ticks=Z.zero;counts=Counts.empty}
let timed_append a b = {factory=b.factory;ticks=Z.add a.ticks b.ticks;
  counts=Counts.union (fun _ x y -> Some (Z.add x y)) a.counts b.counts}

module Timed = Compose (struct
  type state=Source_events.state
  type receipt=timed
  let empty=timed_empty
  let final r=r.factory
  let append=timed_append
  let skip ~cycles ~total ~old =
    let scale a b=Z.add a (Z.mul cycles (Z.sub a b)) in
    let old_count k=Option.value ~default:Z.zero (Counts.find_opt k old.counts) in
    {factory=total.factory;ticks=scale total.ticks old.ticks;
     counts=Counts.mapi (fun k v -> scale v (old_count k)) total.counts}
  let describe r=Printf.sprintf "%s ticks, %s macro calls" (Z.to_string r.ticks)
    (Z.to_string (Option.value ~default:Z.zero (Counts.find_opt "macro_calls" r.counts)))
end)

let timed_toffolis="timed_source_toffolis"
let toffoli_count (x:Source_events.extraction) =
  Array.fold_left (fun n (e:Source_events.event) -> if e.gate="CCX" then n+1 else n) 0 x.events

let verify_timed ~point ~arrays ~unknown_tables paper (source:Prog.prog_file) =
  let contract=paper.contract in
  Source_events.validate contract;
  let services=contract.services in
  List.iter (fun m -> if m.toffoli_service<=0 || m.toffoli_service>=Array.length services then
    fail ("undeclared Toffoli service for "^m.macro)) paper.macros;
  check_macro_paths source (List.map (fun m -> m.macro) paper.macros);
  let ids=Hashtbl.create 32 and specializations=Hashtbl.create 32 in
  let macro_tag name="timed_macro_"^name in
  let register (m:timed_macro) values =
    match Hashtbl.find_opt ids (m.macro,values) with Some id -> id | None ->
    let rec arguments roles values = match roles,values with
      | [],[] -> []
      | Structural::roles,v::values -> Source_events.Value v::arguments roles values
      | Withheld_offset::roles,values -> Source_events.Withheld_argument::arguments roles values
      | Record_base::roles,values -> Source_events.Record_origin::arguments roles values
      | _ -> fail ("timed macro argument layout: "^m.macro) in
    let options={Source_events.unknown_tables;unitary_only=false;event_limit=8_000_000;
      classify=(fun ~stack:_ gate -> if gate="CCX" then m.toffoli_service else 0)} in
    let x=Source_events.extract options ~arrays source ~gadget:m.macro
      ~arguments:(arguments m.roles values) in
    let id=Hashtbl.length ids+1 in
    Hashtbl.add ids (m.macro,values) id;
    Hashtbl.add specializations id (m,values,x);
    id in
  let macro_node ~controls name args =
    match List.find_opt (fun m -> m.macro=name) paper.macros with
    | None -> None
    | Some m ->
        if controls<>0 then fail ("quantum-controlled timed macro lacks a contract: "^name);
        if List.length args<>List.length m.roles then fail ("timed macro arity: "^name);
        let inputs=List.filteri (fun i _ -> List.nth m.roles i=Structural) args in
        Some (Computed (inputs,(fun values ->
          let id=register m values in
          let (_,_,x)=Hashtbl.find specializations id in
          [{tag=id_tag;count=Gexpr.Lit id};{tag=timed_toffolis;count=Gexpr.Lit (toffoli_count x)};
           {tag=macro_tag name;count=Gexpr.Lit 1}]))) in
  let tags=timed_toffolis::"uncovered_source_toffolis"::"relaxed_source_rotations"::
    List.map (fun m -> macro_tag m.macro) paper.macros in
  let profile : Layer_walk.profile = {name="Timed logical macro plan: "^paper.paper;
    prices=List.map (fun t -> t,Q.zero) (id_tag::tags);
    ppm_leaf=(fun _ -> fail "timed logical plan requires Program input");
    qec_leaf=(fun _ _ _ -> fail "timed logical plan requires Program input")} in
  let interpreted=Layer_program.run ~capture_plan:true ~trip_limit:200000000 ~point ~arrays
    ~unknown_tables ~profile ~macro:(fun ~controls:_ _ _ -> None) ~macro_node
    ~node:(fun _ -> None) ~leaf:(fun ~controls p ->
      (match p with
      | Prog.CRz _ when controls>1 -> fail "multiple controlled rotations lack a service contract"
      | Prog.CMeasure _ when controls>0 -> fail "quantum-controlled measurement is unsupported"
      | _ -> ());
      Cx_layer_profile.source_leaf ~controls p) source in
  let count k=Option.value ~default:Z.zero (List.assoc_opt k interpreted.totals.work) in
  if Z.sign (count "uncovered_source_toffolis")<>0 then fail "source Toffolis outside timed macros";
  let prepared=Hashtbl.create 32 and transitions=Hashtbl.create 1024 in
  let macro id state =
    let state=Source_events.normalize_state state in
    match Hashtbl.find_opt transitions (id,state) with Some r -> r | None ->
    let (m,_,(x:Source_events.extraction))=match Hashtbl.find_opt specializations id with
      | Some s -> s | None -> fail "unregistered timed macro ID" in
    let start=Source_events.propose contract ~state x.events in
    let r=Source_events.check contract ~state x.events start in
    Hashtbl.replace prepared id
      ((state,r)::Option.value ~default:[] (Hashtbl.find_opt prepared id));
    let counts=ref (Counts.singleton "macro_calls" Z.one) in
    let add k n=if n<>0 then counts:=Counts.update k (fun v ->
      Some (Z.add (Z.of_int n) (Option.value ~default:Z.zero v))) !counts in
    add ("calls:"^m.macro) 1;
    add ("ticks:"^m.macro) r.makespan;
    Array.iteri (fun k (s:Source_events.service) ->
      add ("events:"^s.name) r.service_events.(k);
      add ("busy_ticks:"^s.name) r.service_busy.(k)) services;
    add "ccz_requests" r.ccz_requests;
    add "dependency_only_ticks" r.dependency_makespan;
    let receipt={factory=r.exit_state;ticks=Z.of_int r.makespan;counts= !counts} in
    Hashtbl.add transitions (id,state) receipt; receipt in
  let plan=match interpreted.plan with Some p -> p | None -> fail "ordered plan missing" in
  Printf.eprintf "Timed logical plan (%s): %d unresolved branches, %d specializations; checking every plan node\n%!"
    paper.paper interpreted.stats.unknown_branches (Hashtbl.length specializations);
  let initial=Source_events.initial_state contract in
  let reserved=ref 0 in
  let result=Timed.run_plan ~reserve_one_sided:true ~on_reserve:(fun () -> incr reserved)
    ~allowed:tags ~unattached:["relaxed_source_rotations"] ~macro initial plan in
  let total k=Option.value ~default:Z.zero (Counts.find_opt k result.counts) in
  let toffoli_events=Array.fold_left (fun n (s:Source_events.service) ->
    if s.ccz then Z.add n (total ("events:"^s.name)) else n) Z.zero services in
  let expected_calls=List.fold_left (fun n m -> Z.add n (count (macro_tag m.macro))) Z.zero paper.macros in
  if not (Z.equal toffoli_events (count timed_toffolis)) || not (Z.equal (total "ccz_requests") toffoli_events)
     || not (Z.equal (total "macro_calls") expected_calls) then
    fail "whole-program timed coverage mismatch";
  let ns ticks=Q.mul contract.tick_ns (Q.of_bigint ticks) in
  let quantity=Gap_attribution.quantity in
  let service_json (s:Source_events.service) = `Assoc[
    "name",text s.name;"duration",quantity (Q.mul contract.tick_ns (Q.of_int s.ticks));
    "capacity",(match s.capacity with Some c -> `Int c | None -> `Null);
    "consumes_ccz",`Bool s.ccz] in
  let certificates=Hashtbl.fold (fun id (m,values,(x:Source_events.extraction)) acc ->
    let runs=Option.value ~default:[] (Hashtbl.find_opt prepared id) in
    let makespans=List.map (fun (_,(r:Source_events.receipt)) -> r.makespan) runs in
    let first=match runs with (_,r)::_ -> Some r | [] -> None in
    let gates g=Array.fold_left (fun n (e:Source_events.event) -> if e.gate=g then n+1 else n) 0 x.events in
    (id,`Assoc[
      "id",`Int id;"macro",text m.macro;
      "structural_arguments",`List (List.map (fun n -> `Int n) values);
      "events",`Int (Array.length x.events);"toffolis",`Int (gates "CCX");
      "measurements",`Int (gates "M");
      "guarded_events",`Int x.guarded_events;"undecided_predicate_envelopes",`Int x.envelopes;
      "origin_relative_records",`Bool x.relative_records;"source_calls",`Int x.calls;
      "checked_entry_states",`Int (List.length runs);
      "makespan_range",(match makespans with [] -> `Null | _ ->
        `List [quantity (ns (Z.of_int (List.fold_left min max_int makespans)));
               quantity (ns (Z.of_int (List.fold_left max 0 makespans)))]);
      "dependency_only_makespan",(match first with
        | Some r -> quantity (ns (Z.of_int r.dependency_makespan)) | None -> `Null);
      "peak_concurrency",(match first with
        | Some r -> `Assoc (Array.to_list (Array.mapi (fun k (s:Source_events.service) ->
            s.name,`Int r.peak.(k)) services))
        | None -> `Null);
      "event_md5",text (Digest.to_hex (Digest.string (Marshal.to_string x.events [])))])::acc)
    specializations [] |> List.sort (fun (a,_) (b,_) -> compare a b) |> List.map snd in
  let busy=Array.to_list (Array.map (fun (s:Source_events.service) ->
    s.name,quantity (ns (total ("busy_ticks:"^s.name)))) services) in
  let budget_results=List.map (fun b ->
    let selected=Hashtbl.fold (fun id (m,values,_) acc ->
      if b.select m.macro values then id::acc else acc) specializations [] in
    if selected=[] then fail ("budget selects no checked specialization: "^b.operation);
    let worst=List.fold_left (fun acc id ->
      match Hashtbl.find_opt prepared id with
      | None | Some [] -> fail ("selected specialization was never checked: "^b.operation)
      | Some runs -> List.fold_left (fun acc (_,(r:Source_events.receipt)) -> max acc r.makespan) acc runs)
      0 selected in
    let operation=worst*b.instances in
    operation<=b.limit,`Assoc[
      "operation",text b.operation;"selected_specializations",`Int (List.length selected);
      "sequential_instances",`Int b.instances;
      "worst_checked_operation_time",quantity (ns (Z.of_int operation));
      "author_budget",quantity (ns (Z.of_int b.limit));
      "within_budget",`Bool (operation<=b.limit)]) paper.budgets in
  `Assoc[
    "status",text "OCAML_CHECKED_CONDITIONAL_TIMED_LOGICAL_SCHEDULE";
    "paper",text paper.paper;
    "scope",text "One complete source-program attempt. Feasible barrier composition of independently checked timed source-event schedules of every Toffoli-bearing macro; not an optimal schedule, physical resource admission, Lean timing proof or expected runtime over repetitions.";
    "services",`List (Array.to_list (Array.map service_json services));
    "factory",(match contract.factory with
      | Some f -> `Assoc["factories",`Int f.factories;
          "period",quantity (Q.mul contract.tick_ns (Q.of_int f.period));
          "initial_state",text "all factories empty at program start; one output slot each"]
      | None -> `Null);
    "retained_assumptions",`List (List.map text paper.retained_assumptions);
    "verified_checks",`List (List.map text [
      "Every source event of each selected macro specialization is extracted from the parsed program, including measurements, record guards and table-controlled writes; undecided table predicates take both alternatives and runtime guards are all-taken.";
      "Each start-time certificate is checked independently for per-wire order, record read/write hazards, per-service concurrency caps and single-slot factory supply from the carried entry state.";
      "All source Toffolis lie in timed macros; quantum-controlled macros, multiply controlled rotations and controlled measurements are refused.";
      "Ordered whole-program call/loop composition with macro barriers and the factory state carried across all macros; repeated loops are skipped only over identical entry states.";
      "Whole-program Toffoli, CCZ-request and macro-call totals agree with the source interpreter."]);
    "sources",`List (List.map text paper.sources);
    "schedule",`Assoc [
      "runtime",quantity (ns result.ticks);
      "dependency_only_runtime",quantity (ns (total "dependency_only_ticks"));
      "toffolis",z toffoli_events;"macro_calls",z (total "macro_calls");
      "service_busy_time",`Assoc busy;
      "runtime_by_macro",`Assoc (List.map (fun m -> m.macro,`Assoc[
        "calls",z (total ("calls:"^m.macro));
        "runtime",quantity (ns (total ("ticks:"^m.macro)))]) paper.macros);
      "final_factory_state",`List (Array.to_list (Array.map (fun t -> `Int t) result.factory))];
    "author_budget_tests",`Assoc[
      "all_within_budget",`Bool (List.for_all fst budget_results);
      "tests",`List (List.map snd budget_results);
      "scope",text "Worst checked makespan over every selected specialization and every carried entry state, times the stated number of sequential instances. A budget schedule that reserves these durations is then feasible with the same macro-relative start times, since idle reservation only advances factory readiness."];
    "checked_macro_specializations",`Int (Hashtbl.length specializations);
    "checked_entry_transitions",`Int (Hashtbl.length transitions);
    "unresolved_branches",`Int interpreted.stats.unknown_branches;
    "reserved_one_sided_branch_evaluations",`Int !reserved;
    "branch_policy",text "Unresolved branches with two empty alternatives cost nothing. A runtime-guarded or undecided body whose other alternative is empty is reserved as taken (counted above per explicitly composed evaluation; repeated-loop skipping reuses checked cycles). Two charged alternatives are refused.";
    "macro_certificates",`List certificates;
    "source_work",`Assoc (List.filter_map (fun (k,v) -> if k=id_tag then None else Some (k,z v))
      interpreted.totals.work)]

(* Gidney--Ekera 2021 logical services, from the paper and its estimator. *)
let ge2021_timed ~point =
  let get k=match List.assoc_opt k point with Some v -> v | None -> fail ("missing GE2021 input "^k) in
  let pieces=(get "bits"+get "gSep"-1)/get "gSep" in
  if pieces<=0 then fail "GE2021 runway pieces";
  let prices=Layer_profiles.prices Layer_profiles.GE2021
    {Layer_profiles.readout_cycles=1;prepare_in_surgery_periods=0} in
  let tick_ns=Q.of_int 500 in
  let ticks q=let t=Q.div q tick_ns in
    if not (Z.equal (Q.den t) Z.one) then fail "GE2021 duration is not a whole tick";
    Z.to_int (Q.num t) in
  let distance=Layer_profiles.distance Layer_profiles.GE2021 and ccz_depth=5 in
  let services=[|Source_events.ideal;
    {name="reaction_limited_carry_toffoli";ticks=ticks (List.assoc "program_carry_step" prices);
     capacity=Some pieces;ccz=true};
    {name="double_access_lookup_toffoli";ticks=ticks (List.assoc "program_lookup_step" prices);
     capacity=Some 1;ccz=true}|] in
  let s=Structural in
  {paper="ge2021";
   contract={tick_ns;services;
     factory=Some {factories=14*pieces;period=ticks (Q.of_int (ccz_depth*distance*1000))}};
   macros=[
     {macro="gRunwayAdd";roles=[s;s;s;s;s];toffoli_service=1};
     {macro="relocAdder";roles=[s;s;s];toffoli_service=1};
     {macro="unaryQROMSegCoh";roles=[s;s;s;s;s;s;s;s;s;s;Withheld_offset;Record_base];toffoli_service=2};
     {macro="ge2021Unlookup";roles=[s;s;s;s;s;s;s;s;s;Withheld_offset;Record_base];toffoli_service=2}];
   budgets=[];
   retained_assumptions=[
     "A ripple-carry Toffoli (every Toffoli of relocAdder, including runway pieces, folding and coset preparation) completes in one 10 us reaction time; at most one per runway piece runs at a time.";
     "A lookup or unlookup Toffoli completes in d/2 = 13.5 us (double-access hallway); one runs at a time.";
     "14 CCZ factories per runway piece, each producing one state per 5d = 135 us into one output slot, all empty at program start; every Toffoli consumes one state when it starts.";
     "Measurements, record and parity guards, Cliffords, table-controlled writes and rotations have zero duration. The paper's approximate 1 ms unlookup/rearrangement allowance is replaced by the actual unlookup Toffoli schedule; rearrangement is zero-duration Clifford work.";
     "Each selected macro (lookup, runway addition, unlookup, other ripple adders) completes before the next source operation; overlap across macros is not used.";
     "Unavailable tables and the modulus are not instantiated: table-dependent writes and branches take both alternatives. Logical correctness, physical code, layout, routing and failure probability remain premises."];
   sources=["Library/1905.09749/source/main.tex:799-807,869-875";
     "Library/1905.09749/source/anc/estimate_costs.py:197-242,291-310"]}

(* Gidney 2025 logical services: one lattice-surgery period per consumed CCZ
   state and six cultivation factories. The 2-ms addition/lookup and 1-ms
   phaseup budgets are tested against the checked macro makespans. *)
let gidney2025_timed ~point =
  let get k=match List.assoc_opt k point with Some v -> v | None -> fail ("missing Gidney2025 input "^k) in
  let tick_ns=Q.of_int 1000 in
  let distance=Layer_profiles.distance Layer_profiles.Gidney2025 in
  let s=Structural and ms n=n*1000 in
  let adders=["gidneyAddNoCarry";"gidneyAddMeasured";"gidneyCompare"] in
  let w1=get "w1" and w3=get "w3" and w4=get "w4" in
  let lookup_words=[w1;2*w3;w4] and phaseup_halves=[w4/2;w4-w4/2;w3;w1/2;w1-w1/2] in
  if List.exists (fun k -> List.mem k phaseup_halves) lookup_words then
    fail "Gidney2025 lookup and phaseup power-product sizes are ambiguous";
  let power name args set = name="powerProduct" &&
    (match args with k::_ -> List.mem k set | [] -> false) in
  {paper="gidney2025";
   contract={tick_ns;
     services=[|Source_events.ideal;
       {name="lattice_surgery_toffoli";ticks=distance;capacity=None;ccz=true}|];
     factory=Some {factories=6;period=150}};
   macros=[
     {macro="gidneyAddNoCarry";roles=[s;Record_base];toffoli_service=1};
     {macro="gidneyAddMeasured";roles=[s;Record_base];toffoli_service=1};
     {macro="gidneyCompare";roles=[s;Record_base];toffoli_service=1};
     {macro="lookupPP";roles=[s;s;s;s;s;s;Withheld_offset;Record_base];toffoli_service=1};
     {macro="powerProduct";roles=[s;s;s];toffoli_service=1}];
   budgets=[
     {operation="addition (gidneyAddNoCarry, gidneyAddMeasured, gidneyCompare)";
      select=(fun name _ -> List.mem name adders);instances=1;limit=ms 2000};
     {operation="lookup (lookupPP and inline power-product lookups)";
      select=(fun name args -> name="lookupPP" || power name args lookup_words);
      instances=1;limit=ms 2000};
     {operation="phaseup (two power-product halves)";
      select=(fun name args -> power name args phaseup_halves);instances=2;limit=ms 1000}];
   retained_assumptions=[
     "Each Toffoli occupies one 25 us lattice-surgery period (d = 25 cycles at 1 us), including its reaction; there is no concurrency cap other than CCZ supply.";
     "Six CCZ factories, each producing one state per 150 us into one output slot and empty at program start, give one state per 25 us in aggregate; every Toffoli consumes one state when it starts.";
     "Measurements, measurement-based uncomputation, record and parity guards, Cliffords, table-controlled fanouts, rotations and qubit rearrangement have zero duration at this boundary.";
     "Each selected macro completes before the next source operation; the two power-product halves of a phaseup are therefore sequential.";
     "Unavailable tables and large scalars are not instantiated. Yoked storage, layout, physical code and failure probability remain premises."];
   sources=["Library/2505.15917/source/main.tex:1185-1215"]}

(* ------------------------------------------------------------------------ *)
(* Cain-Xu PPM continuation of the checked logical trace. The same groups,
   refills, inventory and macro barriers are kept; only each group's 40-ms
   Toffoli service becomes the checked makespan of the installed PPM template
   of its Toffolis. Templates are taken from the installed artifact and bound
   to the source by the production-lowering and per-instance checks below. *)

let ppm_tick_ns = Q.make (Z.of_int 40_000_000) (Z.of_int 3)
let ppm_service = {author_service with batch_ticks=18; gate_ns=ppm_tick_ns}
let ppm_contract : Source_events.contract = {tick_ns=ppm_tick_ns;
  services=[|Source_events.ideal;
    {name="pauli_product_measurement";ticks=1;capacity=None;ccz=false}|];
  factory=None}

(* Every Pauli-product measurement takes one PPM layer; with joint_only,
   single-qubit readouts are free (a pricing sensitivity, not a construction). *)
let ppm_events ?skip_guarded ?(joint_only=false) ~unknown_tables ~arrays ppm ~gadget ~arguments =
  Source_events.ppm_extract ?skip_guarded ~unknown_tables ~arrays
    ~classify:(fun gate -> if gate="M" || (gate="M1" && not joint_only) then 1 else 0) ppm ~gadget
    ~arguments:(List.map (fun n -> Source_events.Value n) arguments)

let schedule_ppm events =
  Source_events.check ppm_contract ~state:[||] events
    (Source_events.propose ppm_contract ~state:[||] events)

type template = { label : string; makespan : int; measurements : int;
  peak_measurements : int; no_correction_makespan : int; joint_only_makespan : int;
  event_count : int }

let template label ppm ~gadget ~arguments =
  let none _ _ = None in
  let x=ppm_events ~unknown_tables:[] ~arrays:none ppm ~gadget ~arguments in
  let r=schedule_ppm x.events in
  let r0=schedule_ppm (ppm_events ~skip_guarded:true ~unknown_tables:[] ~arrays:none
    ppm ~gadget ~arguments).events in
  let rj=schedule_ppm (ppm_events ~joint_only:true ~unknown_tables:[] ~arrays:none
    ppm ~gadget ~arguments).events in
  x.events,{label;makespan=r.makespan;measurements=r.service_events.(1);
    peak_measurements=r.peak.(1);no_correction_makespan=r0.makespan;
    joint_only_makespan=rj.makespan;event_count=Array.length x.events}

let verify_cainxu_ppm ~root ~point ~arrays ~unknown_tables ~(source:Prog.prog_file) ~(ppm:Qppm_ast.qppm_file) =
  if not (Q.equal (Q.mul (Q.of_int ppm_service.batch_ticks) ppm_service.gate_ns)
      (Q.mul (Q.of_int author_service.batch_ticks) author_service.gate_ns))
     || ppm_service.capacity<>author_service.capacity then
    fail "PPM refinement must retain the logical factory contract";
  Cx_layer_profile.certify_uma ~source ~ppm;
  let installed_lines=Cx_layer_profile.certify_installed_artifact ~root "CainXu2026" in
  let ccz_events,ccz=template "CCZ teleportation (installed qclaInitG, one instance)"
    ppm ~gadget:"qclaInitG" ~arguments:[1;0;1;3;1] in
  if Array.fold_left (fun n (e:Source_events.event) -> if e.gate="prep:CCZ" then n+1 else n) 0 ccz_events<>1
     || ccz_events.(0).gate<>"prep:CCZ" then fail "canonical CCZ template is not one installed instance";
  let _,uma=template "seven-T UMA (installed cuccaroUMA)" ppm ~gadget:"cuccaroUMA" ~arguments:[0;1;2] in
  Printf.eprintf "PPM templates: installed artifact equals production compilation (%d lines); CCZ %d layers (no correction %d, peak %d measurements); UMA %d layers (no correction %d, peak %d)\n%!"
    installed_lines ccz.makespan ccz.no_correction_makespan ccz.peak_measurements
    uma.makespan uma.no_correction_makespan uma.peak_measurements;
  let k=Array.length ccz_events in
  let canonical=Source_events.signature ccz_events 0 k in
  let durations_memo=Hashtbl.create 1024 and instances=ref 0 and mixed_layers=ref 0 in
  let durations id (record:Cx_layer_profile.source_macro) =
    match Hashtbl.find_opt durations_memo id with Some d -> d | None ->
    let dag=record.source_profile in
    let arguments=match record.macro_name,record.source_arguments with
      | "decodedQROMSegCoh",[d;addr;flag;ctrl] -> [d;0;addr;flag;0;0;0;0;ctrl;0;0;0]
      | _,a -> a in
    let x=ppm_events ~unknown_tables ~arrays ppm ~gadget:record.macro_name ~arguments in
    let preps=ref 0 in
    Array.iteri (fun i (e:Source_events.event) -> if e.gate="prep:CCZ" then begin
      incr preps;
      if i+k>Array.length x.events || Source_events.signature x.events i (i+k)<>canonical then
        fail ("installed CCZ template instance differs in "^record.macro_name) end) x.events;
    let source_uma=Array.fold_left (fun n b -> if b then n+1 else n) 0 dag.uma_toffoli in
    let installed_uma=Option.value ~default:0 (List.assoc_opt "cuccaroUMA" x.invocations) in
    if !preps<>dag.toffolis-source_uma || installed_uma<>source_uma then
      fail ("PPM template count differs from source Toffolis in "^record.macro_name);
    instances:= !instances + !preps + installed_uma;
    let depth=List.length dag.widths in
    let has_ccz=Array.make depth false and has_uma=Array.make depth false in
    Array.iteri (fun i (e:Cx_layer_profile.source_event) -> if e.gate="CCX" then begin
      let layer=dag.finishes.(i)-1 in
      if dag.uma_toffoli.(i) then has_uma.(layer)<-true else has_ccz.(layer)<-true end) dag.events;
    let d=Some (Array.init depth (fun l ->
      match has_ccz.(l),has_uma.(l) with
      | true,false -> ccz.makespan | false,true -> uma.makespan
      | _ -> incr mixed_layers; max ccz.makespan uma.makespan)) in
    Hashtbl.add durations_memo id d; d in
  let logical=verify_core ~point ~arrays ~unknown_tables source in
  let refined=verify_core ~service:ppm_service ~durations ~point ~arrays ~unknown_tables source in
  let a=logical.result and b=refined.result in
  if a.groups<>b.groups || a.batches<>b.batches || a.demand<>b.demand || a.calls<>b.calls || a.stock<>b.stock then
    fail "PPM refinement changed the checked logical service trace";
  let time s ticks=Q.mul (Q.of_bigint ticks) s.gate_ns in
  let logical_ns=time author_service a.ticks and refined_ns=time ppm_service b.ticks in
  (* With no layer mixing the two forms, service ticks = Mccz*g_ccz + Muma*g_uma
     and groups = g_ccz + g_uma determine both group counts exactly. *)
  let decomposition=
    if !mixed_layers<>0 || ccz.makespan=uma.makespan then `Null else begin
      let num=Z.sub b.service_ticks (Z.mul (Z.of_int ccz.makespan) b.groups) in
      let den=Z.of_int (uma.makespan-ccz.makespan) in
      if not (Z.equal (Z.rem num den) Z.zero) then fail "template group decomposition is not integral";
      let g_uma=Z.div num den in
      let g_ccz=Z.sub b.groups g_uma in
      if Z.sign g_uma<0 || Z.sign g_ccz<0 then fail "negative template group count";
      let part g m = Q.mul (Q.of_bigint (Z.mul g (Z.of_int m))) ppm_tick_ns in
      let delta g m = Q.sub (part g m) (Q.mul (Q.of_bigint g) author_service.gate_ns) in
      `Assoc[
        "ccz_template_groups",z g_ccz;"uma_template_groups",z g_uma;
        "ccz_template_increment",Gap_attribution.quantity (delta g_ccz ccz.makespan);
        "uma_template_increment",Gap_attribution.quantity (delta g_uma uma.makespan);
        "scope",text "Exact split of the increment by Toffoli form: each group's checked template makespan minus the retained 40-ms service. Factory time is identical in both schedules."]
    end in
  let template_json t = `Assoc[
    "template",text t.label;"events",`Int t.event_count;"measurements",`Int t.measurements;
    "checked_makespan_ppm_layers",`Int t.makespan;
    "checked_makespan",Gap_attribution.quantity (Q.mul (Q.of_int t.makespan) ppm_tick_ns);
    "within_three_layer_40ms_deadline",`Bool (t.makespan<=3);
    "peak_simultaneous_measurements",`Int t.peak_measurements;
    "no_correction_makespan_ppm_layers",`Int t.no_correction_makespan;
    "joint_measurement_only_makespan_ppm_layers",`Int t.joint_only_makespan] in
  `Assoc[
    "status",text "OCAML_CHECKED_CONDITIONAL_PPM_REFINEMENT_OF_LOGICAL_TRACE";
    "scope",text "One complete source-program attempt. The checked logical service trace (Toffoli groups, refills, inventory, macro barriers) with each group's 40-ms service replaced by the checked makespan of the installed PPM template of its Toffolis. Not an optimal PPM schedule, physical admission, Lean timing proof or expected runtime.";
    "retained_assumptions",`List (List.map text [
      "Every Pauli-product measurement, joint or single-qubit readout, takes one 40/3-ms PPM layer. Preparing |Y+>, |T> and CCZ states and Pauli frame updates take zero time; Pauli frames never delay quantum work.";
      "Measurement-guarded corrections are applied immediately and reserved as taken, so the makespan holds for every outcome; deferred correction is not used.";
      "The logical trace is unchanged: at most 1160 wire-disjoint Toffolis of one source layer per group; 1160 CCZ states per 240-ms refill, only when empty, with no consumption during a refill; empty initial inventory; macro barriers. Each group completes all of its templates before the next group starts.";
      "Each certified seven-T UMA instance still draws one unit from the CCZ inventory, as in the logical contract; its seven T states are ideal.";
      "Clifford rotations outside the Toffoli templates, measurements outside them and classical work keep zero duration, as at the logical layer. Logical correctness, QEC, layout and physical success remain premises."]);
    "verified_checks",`List (List.map text [
      "The complete installed PPM artifact is line-identical to the production compilation of the current source (Progc.compile_unit with the Cain-Xu selectors, printed as progc --check prints it), so every macro body is its production lowering.";
      "Every CCZ preparation in every certified macro specialization starts an event block structurally identical to the canonical installed CCZ template; per specialization, CCZ templates equal non-UMA source Toffolis and cuccaroUMA calls equal UMA Toffolis.";
      "Template makespans are checked independently for wire, record and Pauli-frame hazards.";
      "The refined composition has the same Toffoli groups, refills, demand, final inventory and macro calls as the logical certificate."]);
    "installed_artifact_identity",`Assoc["unit",text "CainXu2026";
      "line_identical_to_production_compilation",`Bool true;"lines",`Int installed_lines];
    "checked_template_instances_in_distinct_specializations",`Int !instances;
    "templates",`List [template_json ccz;template_json uma];
    "logical_schedule",receipt_json author_service a;
    "ppm_refined_schedule",receipt_json ppm_service b;
    "comparison",`Assoc[
      "from_runtime",Gap_attribution.quantity logical_ns;
      "to_runtime",Gap_attribution.quantity refined_ns;
      "increment",Gap_attribution.quantity (Q.sub refined_ns logical_ns);
      "percent_of_logical_runtime",`Float (Gap_attribution.percent ~denominator:logical_ns (Q.sub refined_ns logical_ns));
      "scope",text "Matched: same workload, input, service trace, factory contract, barriers and immediate corrections. Only the Toffoli group service changes from the assumed 40 ms to the checked installed-template makespan.";
      "layers_mixing_template_forms",`Int !mixed_layers;
      "by_toffoli_form",decomposition];
    "checked_inventory_transitions",`Int refined.transition_count]

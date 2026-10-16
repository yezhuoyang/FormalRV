(* Conditional logical schedules. Candidate generation and certificate checking
   are separate: the checker accepts any feasible serial service trace, not
   just the generator's greedy choice. No physical code or machine is admitted. *)
open Formalrv_compile
open Layer_walk

type service = { capacity : int; batch_ticks : int; gate_ns : Z.t }
let author_service = {capacity=1160;batch_ticks=6;gate_ns=Z.of_int 40_000_000}

type action = Produce | Execute of int * int | Wait_layer of int
type receipt = {
  stock : int; ticks : Z.t; batches : Z.t; groups : Z.t;
  demand : Z.t; calls : Z.t;
}
let empty stock = {stock;ticks=Z.zero;batches=Z.zero;groups=Z.zero;
  demand=Z.zero;calls=Z.zero}
let append a b = {stock=b.stock;ticks=Z.add a.ticks b.ticks;
  batches=Z.add a.batches b.batches;groups=Z.add a.groups b.groups;
  demand=Z.add a.demand b.demand;calls=Z.add a.calls b.calls}
let fail s = invalid_arg ("logical schedule: "^s)
let validate_service s stock widths =
  if s.capacity<=0 || s.batch_ticks<=0 || Z.sign s.gate_ns<=0 then fail "invalid service";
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

let check s ~stock widths actions =
  validate_service s stock widths;
  let widths=Array.of_list widths in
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
        result:={r with stock=r.stock-n;ticks=Z.succ r.ticks;
          groups=Z.succ r.groups;demand=Z.add r.demand (Z.of_int n)};
        remaining:= !remaining-n;
        if !remaining=0 then advance ()
    | Wait_layer k ->
        if k<> !layer || !remaining<>0 then fail "invalid idle layer";
        result:={r with ticks=Z.succ r.ticks};advance ()) actions;
  if !layer<>Array.length widths then fail "incomplete service certificate";
  {!result with calls=Z.one}

(* Repeat a deterministic state transition using checked finite-state cycles.
   A cycle can be skipped only when the entry inventory is identical. *)
let repeat n transition initial =
  if Z.sign n<0 then fail "negative repetition";
  let seen=Hashtbl.create 32 in
  let rec loop i total =
    if Z.equal i n then total else
    match Hashtbl.find_opt seen total.stock with
    | Some(before,old) ->
        let length=Z.sub i before in
        let cycles=Z.div (Z.sub n i) length in
        if Z.sign cycles=0 then loop (Z.succ i) (append total (transition total.stock))
        else begin
          let scale field=Z.add (field total) (Z.mul cycles (Z.sub (field total) (field old))) in
          let skipped={stock=total.stock;ticks=scale(fun r->r.ticks);
            batches=scale(fun r->r.batches);groups=scale(fun r->r.groups);
            demand=scale(fun r->r.demand);calls=scale(fun r->r.calls)} in
          (* Forget old checkpoints after skipping: all future deltas must have
             endpoints on the same explicitly accumulated prefix. *)
          Hashtbl.clear seen;
          loop (Z.add i (Z.mul cycles length)) skipped
        end
    | None ->
        Hashtbl.add seen total.stock (i,total);
        loop (Z.succ i) (append total (transition total.stock)) in
  loop Z.zero (empty initial)

let id_tag="checked_source_macro_id"
let free_tags=["source_toffolis";"source_uma_toffolis";
  "source_cliffords_inside_macros";"relaxed_source_rotations";
  "macro_qclaPieceAddC";"macro_relocAdder";"macro_decodedQROMSegCoh";
  "macro_powerProduct"]

let run_plan ~macro plan =
  let rec run stock = function
    | Plan_empty -> empty stock
    | Plan_charges charges ->
        List.iter(fun(tag,n)->
          if Z.sign n<0 then fail "negative plan charge";
          if tag<>id_tag && not(List.mem tag free_tags) then
            fail ("unsupported plan charge: "^tag)) charges;
        (match List.filter(fun(k,_)->k=id_tag)charges with
        | [] ->
            if List.exists(fun(k,n)->k<>"relaxed_source_rotations" && Z.sign n<>0)charges then
              fail "source work without a macro certificate";
            empty stock
        | [_,id] when Z.fits_int id && Z.sign id>0 -> macro (Z.to_int id) stock
        | _ -> fail "invalid or duplicate macro ID")
    | Plan_seq(a,b) -> let a=run stock a in append a (run a.stock b)
    | Plan_repeat(n,body) -> repeat n (fun stock->run stock body) stock
    | Plan_parallel _ | Plan_parallel_repeat _ -> fail "parallel macro plan requires a global support certificate"
    | Plan_envelope(a,b) ->
        let left=run stock a and right=run stock b in
        if left=empty stock && right=empty stock then empty stock
        else fail (Printf.sprintf "unresolved branch cannot determine a stateful inventory (macro calls %s/%s, Toffolis %s/%s)"
          (Z.to_string left.calls)(Z.to_string right.calls)(Z.to_string left.demand)(Z.to_string right.demand)) in
  run 0 plan

let z n=`String(Z.to_string n)
let text s=`String s
let receipt_json s r = `Assoc[
  "runtime",Gap_attribution.quantity(Q.of_bigint(Z.mul r.ticks s.gate_ns));
  "factory_runtime",Gap_attribution.quantity(Q.of_bigint(Z.mul r.batches (Z.mul (Z.of_int s.batch_ticks) s.gate_ns)));
  "toffoli_service_runtime",Gap_attribution.quantity(Q.of_bigint(Z.mul r.groups s.gate_ns));
  "idle_runtime",Gap_attribution.quantity(Q.of_bigint(Z.mul s.gate_ns
    (Z.sub r.ticks (Z.add r.groups (Z.mul (Z.of_int s.batch_ticks) r.batches)))));
  "toffolis",z r.demand;"macro_calls",z r.calls;"factory_batches",z r.batches;
  "toffoli_groups",z r.groups;"final_stock",`Int r.stock]

let verify ~point ~arrays ~unknown_tables source =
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
        let witness=propose author_service ~stock widths in
        let r=check author_service ~stock widths witness in
        Hashtbl.add transitions (id,stock) r;r in
  let plan=match interpreted.plan with Some p->p | None->fail "ordered plan missing" in
  Printf.eprintf "Logical plan: %d unresolved branches, %d parallel loops; checking every retained plan node\n%!"
    interpreted.stats.unknown_branches interpreted.stats.parallel_loops;
  let result=run_plan ~macro plan in
  let expected_calls=List.fold_left(fun n k->Z.add n (count k))Z.zero
    ["macro_qclaPieceAddC";"macro_relocAdder";"macro_decodedQROMSegCoh";"macro_powerProduct"] in
  if not(Z.equal result.demand (count "source_toffolis")) || not(Z.equal result.calls expected_calls) then
    fail "whole-program source coverage mismatch";
  if not(Z.equal (Z.sub (Z.mul result.batches (Z.of_int author_service.capacity)) result.demand)
      (Z.of_int result.stock)) then fail "global inventory conservation failed";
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
    "checked_inventory_transitions",`Int(Hashtbl.length transitions);
    "unresolved_zero_service_branches",`Int interpreted.stats.unknown_branches;
    "macro_certificates",`List macros;
    "source_work",`Assoc(List.filter_map(fun(k,v)->if k=id_tag then None else Some(k,z v))interpreted.totals.work)]

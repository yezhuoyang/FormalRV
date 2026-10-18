(* The public PSSPC circuit transformation is separate from its aggregate
   footprint equations. Run the exact existing-syntax frame pass on the actual
   P6 program and retain a concrete inventory of the uneliminated operations. *)
open Formalrv_compile
open Qppm_ast
open Gexpr

(* Appendix D step 1: phase kickback from an external synthesis qubit. The
   algorithm only sees M(P Z_s) and a Pauli correction. All S corrections are on
   s. Each helper owns five local ancilla slots and ten private M records; the
   normal call allocator supplies fresh instances, just as for existing P6
   gadgets. No global record/ancilla offsets are guessed. *)
let external_t (r : rot_sym) =
  let a i=Lit i and m i=Ppmc.m_at (Lit 0) i in
  let anc kind i={qubit=a i;kind;reg=Anc;sel=None} in
  let synth=[anc Z 0] in
  let quarter negative site record=Ppmc.quarter_rot (a site) (a record)
    {raxis=synth;rneg=negative;rexp=Lit 2} in
  let choice=if r.rneg then CondNot(m 2,quarter true 4 7)
    else Cond(m 2,quarter true 4 7) in
  seq_all [
    PrepMagic(YPlus,a 0);
    quarter true 1 0;
    MeasP(r.raxis@[anc Z 0],m 2);
    Ppmc.inject_t_rot (a 2) (a 3) (a 3) (a 3)
      {raxis=synth;rneg=false;rexp=Lit 3};
    choice;
    MeasP([anc X 0],m 9);
    Cond(m 9,FrameP r.raxis)]

(* The same parity kickback for a symbolic-angle synthesis request. Both
   branches retain the original exponent, magic demand and local service
   bands. Only the rotation sign changes with the parity outcome. The ordinary
   resource counter conservatively adds the mutually exclusive branches; no
   sampled paper trace, concrete synthesis word or service is invented. *)
let external_synthesis = function
  | PpmRot r ->
      let m i=Ppmc.m_at (Lit 0) i in
      let anc kind={qubit=Lit 0;kind;reg=Anc;sel=None} in
      let synth=[anc Z] in
      seq_all [
        PrepMagic(YPlus,Lit 0);
        Ppmc.quarter_rot (Lit 1) (Lit 0) {raxis=synth;rneg=true;rexp=Lit 2};
        MeasP(r.paxis@synth,m 2);
        CondNot(m 2,PpmRot {r with paxis=synth});
        Cond(m 2,PpmRot {r with paxis=synth;pneg=not r.pneg});
        MeasP([anc X],m 3);
        Cond(m 3,FrameP r.paxis)]
  | _ -> invalid_arg "external synthesis requires an existing PpmRot request"

let delegate_synthesis source =
  let generated=ref [] and variants=ref [] and serial=ref 0 and sites=ref 0 in
  let used=Hashtbl.create 32 in
  List.iter(fun g->Hashtbl.replace used g.gname ()) source.gadgets;
  let fresh () =
    let rec go ()=let name="psspcExternalRotation"^string_of_int !serial in incr serial;
      if Hashtbl.mem used name then go () else (Hashtbl.add used name ();name) in go () in
  let emit = function
    | PpmRot r when r.paxis<>[] && List.for_all(fun f->f.reg=Q && f.sel=None) r.paxis ->
        incr sites;
        let kinds=List.map(fun f->f.kind) r.paxis in
        let key=r.pneg,kinds in
        let name=match List.assoc_opt key !variants with Some name->name | None->
          let name=fresh () in
          let wires=List.mapi(fun i _->"psspcWire"^string_of_int i) kinds in
          let scalar_names=["psspcExponent";"psspcMagic";"psspcAncLo";"psspcAncHi";
            "psspcBitsLo";"psspcBitsHi"] in
          let paxis=List.map2(fun kind name->{kind;qubit=Var name;reg=Q;sel=None}) kinds wires in
          let request=PpmRot {pneg=r.pneg;paxis;pexp=Var "psspcExponent";
            pmagic=Var "psspcMagic";anc_lo=Var "psspcAncLo";anc_hi=Var "psspcAncHi";
            c_lo=Var "psspcBitsLo";c_hi=Var "psspcBitsHi"} in
          generated:={gname=name;gparams=wires@scalar_names;
            gbody=external_synthesis request}::!generated;
          variants:=(key,name)::!variants;name in
        Call(name,List.map(fun f->f.qubit) r.paxis @
          [r.pexp;r.pmagic;r.anc_lo;r.anc_hi;r.c_lo;r.c_hi],MapId)
    | p -> p in
  let rec walk = function
    | App(a,b) -> App(walk a,walk b)
    | Cond(s,b) -> Cond(s,walk b) | CondNot(s,b) -> CondNot(s,walk b)
    | Ite(g,a,b) -> Ite(g,walk a,walk b)
    | ForRange(v,l,h,b) -> ForRange(v,l,h,walk b)
    | ForRangeH(v,l,h,b) -> ForRangeH(v,l,h,walk b)
    | ForRangeDown(v,h,b) -> ForRangeDown(v,h,walk b)
    | Embed(e,b) -> Embed(e,walk b)
    | p -> emit p in
  let gadgets=List.map(fun g->{g with gbody=walk g.gbody}) source.gadgets in
  let prog_body=Option.map walk source.prog_body in
  {source with gadgets=gadgets@List.rev !generated;prog_body},!sites

type delegation = {
  delegated : qppm_file;
  calls : Pbc_frame.rotation_calls;
  helpers : unit -> gadget list;
  delegated_sites : int;
}

let delegate_t source =
  let generated=ref [] and described=ref [] and serial=ref 0 and sites=ref 0 in
  let used=Hashtbl.create 32 in
  List.iter (fun g -> Hashtbl.replace used g.gname ()) source.gadgets;
  let fresh () =
    let rec go () = let name="psspcExternalT"^string_of_int !serial in incr serial;
      if Hashtbl.mem used name then go () else (Hashtbl.add used name ();name) in go () in
  let emit (r : rot_sym) =
    if r.rexp<>Lit 3 || not (List.for_all (fun f -> f.reg=Q && f.sel=None) r.raxis)
      || r.raxis=[] then raise (Pbc_frame.Refused "external T helper requires an unselected, nonempty data axis");
    let kinds=List.map (fun f -> f.kind) r.raxis in
    let key=r.rneg,kinds in
    let name,params = match List.find_opt (fun (key',_,_) -> key=key') !described with
      | Some(_,name,params) -> name,params
      | None ->
          let name=fresh () in
          let params=List.mapi (fun i _ -> "psspcWire"^string_of_int i) kinds in
          let raxis=List.map2 (fun kind name -> {kind;qubit=Var name;reg=Q;sel=None}) kinds params in
          generated:={gname=name;gparams=params;gbody=external_t {r with raxis}}::!generated;
          described:=(key,name,params)::!described;
          name,params in
    ignore params;
    Call(name,List.map (fun f -> f.qubit) r.raxis,MapId) in
  let describe = function
    | Call(name,args,MapId) ->
        (match List.find_opt (fun (_,name',_) -> name=name') !described with
         | Some((rneg,kinds),_,params) when List.length args=List.length params ->
             Some {rneg;rexp=Lit 3;raxis=List.map2 (fun kind qubit -> {kind;qubit;reg=Q;sel=None}) kinds args}
         | _ -> None)
    | _ -> None in
  let rec walk p =
    let p=Passes.flat p in
    match Rules1.take_injection p with
    | Some(raxis,rneg,rest) when List.for_all (fun f -> f.reg=Q && f.sel=None) raxis ->
        incr sites;Ppmc.app_s (emit {raxis;rneg;rexp=Lit 3}) (walk rest)
    | _ -> match p with
      | App(a,b) -> App(walk a,walk b)
      | Cond(s,b) -> Cond(s,walk b) | CondNot(s,b) -> CondNot(s,walk b)
      | Ite(g,a,b) -> Ite(g,walk a,walk b)
      | ForRange(v,l,h,b) -> ForRange(v,l,h,walk b)
      | ForRangeH(v,l,h,b) -> ForRangeH(v,l,h,walk b)
      | ForRangeDown(v,h,b) -> ForRangeDown(v,h,walk b)
      | Embed(e,b) -> Embed(e,walk b)
      | p -> p in
  let gadgets=List.map (fun g -> {g with gbody=walk g.gbody}) source.gadgets in
  let prog_body=Option.map walk source.prog_body in
  {delegated={source with gadgets;prog_body};calls={describe;emit};
   helpers=(fun () -> List.rev !generated);delegated_sites= !sites}

type result = {
  source : qppm_file;
  transformed : qppm_file;
  frame_report : Pbc_frame.report;
  remaining : (string * int) list;
  delegated_sites : int;
  precondition_separations : (string * int) list;
  synthesis_sites : int;
  boundaries_by_body : (string * (string * int) list) list;
}

let transform ?(preconditions=[]) source =
  let delegation=delegate_t source in
  let report=ref Pbc_frame.empty_report and remaining=ref [] and boundaries=ref [] in
  let body name p =
    let distinct=Pbc_frame.distinct_from_requires
      (Option.value ~default:[] (List.assoc_opt name preconditions)) in
    let p,r=Pbc_frame.apply_generated ~distinct ~rotation_calls:delegation.calls p in
    report:=Pbc_frame.combine !report r;
    if r.boundaries<>[] then boundaries:=(name,r.boundaries)::!boundaries;
    let count=Pbc_frame.data_quarters p in
    if count>0 then remaining:=(name,count)::!remaining;
    p in
  let gadgets=List.map (fun g -> {g with gbody=body g.gname g.gbody}) delegation.delegated.gadgets in
  let prog_body=Option.map (body "program") delegation.delegated.prog_body in
  let calls=List.fold_left (fun acc g -> Qppm_call_scope.Names.union acc
      (Qppm_call_scope.callees g.gbody))
      (Option.fold ~none:Qppm_call_scope.Names.empty ~some:Qppm_call_scope.callees prog_body) gadgets in
  let helpers=List.filter (fun g -> Qppm_call_scope.Names.mem g.gname calls) (delegation.helpers ()) in
  let transformed,synthesis_sites=delegate_synthesis {source with gadgets=gadgets@helpers;prog_body} in
  {source;transformed;frame_report= !report;synthesis_sites;
   boundaries_by_body=List.rev !boundaries;
   remaining=List.rev !remaining;delegated_sites=delegation.delegated_sites;
   precondition_separations=List.filter_map (fun (name,clauses) ->
     let n=List.length(Pbc_frame.distinct_from_requires clauses) in
     if n=0 then None else Some(name,n)) preconditions}

let remaining_quarters result = List.fold_left (fun n (_,k) -> n+k) 0 result.remaining

let require_eliminated result =
  let n=remaining_quarters result in
  if n>0 then Error (Printf.sprintf
    "PSSPC Clifford elimination is incomplete: %d static data-quarter sites remain across %d bodies"
    n (List.length result.remaining))
  else Ok ()

(* Reuse the ordinary source compiler, specification/resource assembler and
   parser. Only the generated bodies are transformed; authored source is never
   rewritten, and the generated helper contracts stay unspecified. *)
let compile source_path =
  let expanded=Progc.load_prog source_path in
  let generated=Progc.compile_unit source_path in
  let result=transform ~preconditions:(Requires.of_qppm_text generated) (Qppm_parse.parse_file generated) in
  let file=Progc.elaborate (Prog.parse_file expanded) in
  let file={file with Prog.fpreamble=Prog.header_preamble
    (String.split_on_char '\n' (Artifact_io.read_file source_path))} in
  let program=match file.Prog.fprograms with
    | [program] -> program | _ -> failwith "PSSPC preparation requires exactly one program" in
  let gadgets=List.map (fun g -> Progc.{qname=g.gname;qparams=g.gparams;qbody=g.gbody})
    result.transformed.gadgets in
  let body=Option.value ~default:Nop result.transformed.prog_body in
  let contents=Progc.assemble file (String.split_on_char '\n' expanded) gadgets body
    program.pqubits program.precords program.pname in
  ignore (Qppm_parse.parse_file contents);
  if Progc.load_prog source_path<>expanded then failwith "source include closure changed";
  result,contents

let report_json r =
  let frame=r.frame_report in
  let named xs=`Assoc (List.map (fun (name,n) -> name,`Int n) xs) in
  `Assoc [
    "source",`String "https://arxiv.org/html/2211.07629v1#A4";
    "scope",`String "executed compile-time Clifford conjugation on generated program bodies; not full PSSPC, fast-block layout, or VM admission";
    "existing_syntax_only",`Bool true;
    "delegated_static_T_sites",`Int r.delegated_sites;
    "delegated_static_symbolic_rotation_sites",`Int r.synthesis_sites;
    "symbolic_synthesis_resource_contract",`String
      "each exclusive parity branch retains the original exponent, magic demand and local ancilla/record endpoints; the existing counter conservatively adds both branches; no concrete synthesis word or service is supplied";
    "declared_precondition_separations",named r.precondition_separations;
    "absorbed_static_quarters",`Int frame.absorbed;
    "materialized_static_quarters",`Int frame.materialized;
    "cancelled_static_quarters",`Int frame.cancelled;
    "conjugated_measurements",`Int frame.conjugated_measurements;
    "signed_measurements",`Int frame.signed_measurements;
    "materialization_boundaries",named frame.boundaries;
    "materialization_boundaries_by_body",`Assoc(List.map(fun (body,rows)->body,named rows) r.boundaries_by_body);
    "remaining_static_data_quarters",`Int (remaining_quarters r);
    "remaining_by_body",named r.remaining;
    "strict_elimination",(match require_eliminated r with Ok () -> `String "complete"
      | Error message -> `String message);
    "proof_boundary",`String "shared signed Pauli algebra and regression tests; FrameConjugation.lean proves matrix rules, not this OCaml traversal";
    "open_work",`List (List.map (fun s -> `String s) [
      "conditional/noncommuting runtime frames and recursive/parametric boundary transport";
      "concrete external synthesis words/services, external CCZ synthesis and explicit two-tile PSSPC layout/surgery realization";
      "unpublished original Rust/QIR trace and algorithm parameters, not invented by this transformation";
      "decoder, reaction, routing and data-transfer service inputs absent from the selected published hardware point"])]

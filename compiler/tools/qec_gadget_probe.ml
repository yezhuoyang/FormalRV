open Formalrv_compile

(* Read-only diagnostic slice of an actual QEC gadget. This does not generate a
   full-paper artifact or establish resource admission. Dependency-free gadgets
   can be diagnosed without repeatedly lowering unrelated recursive gadgets. *)
let rec mismatch path a b =
  let open Sys_ast in
  if Preparation_outline.same a b then () else match a,b with
  | Seq(a,b),Seq(c,d) -> if Preparation_outline.same a c then mismatch(path^".right")b d
      else mismatch(path^".left")a c
  | ForRange(v,l,h,p,a),ForRange(w,k,j,q,b) ->
      Printf.printf "allocation recognized: expected=%b actual=%b\n%!"
        (Option.is_some(Ancilla_prepare.allocation(ForRange(v,l,h,p,a))))
        (Option.is_some(Ancilla_prepare.allocation(ForRange(w,k,j,q,b))));
      Printf.printf "%s loop binders %s/%s; lo=%b hi=%b period=%b\n%!" path v w
        (Preparation_outline.equal l k)(Preparation_outline.equal h j)(Preparation_outline.equal p q);
      mismatch(path^".body")a b
  | Guard(_,a),Guard(_,b)->mismatch(path^".guard")a b
  | Op a,Op b->Printf.printf "%s op: kind=%b time=%b sites=%b work=%b consumes=%b reads=%b writes=%b\n%!"
      path (Preparation_outline.kind_equal a.kind b.kind)(Preparation_outline.equal a.at b.at)
      (Preparation_outline.list_equal Preparation_outline.site_equal a.sites b.sites)
      (Preparation_outline.list_equal Preparation_outline.site_equal a.work b.work)
      (Preparation_outline.list_equal Preparation_outline.site_equal a.consumes b.consumes)
      (Preparation_outline.list_equal Preparation_outline.band_equal a.reads b.reads)
      (Preparation_outline.list_equal Preparation_outline.band_equal a.writes b.writes);
      List.iter2(fun x y->Printf.printf "  site reg=%b index=%b endpoint=%b pauli=%b\n%!"
        (x.sreg=y.sreg)(Preparation_outline.equal x.sidx y.sidx)
        (Preparation_outline.option_equal Preparation_outline.equal x.shi y.shi)(x.spauli=y.spauli))a.sites b.sites
  | Call(n,args,t),Call(m,bs,u)->Printf.printf "%s call %s/%s; args=%b time=%b\n%!" path n m
      (Preparation_outline.list_equal Preparation_outline.equal args bs)(Preparation_outline.equal t u)
  | _->Printf.printf "%s constructor mismatch\n%!" path

let () = if Array.length Sys.argv=5 && Sys.argv.(1)="--render-part" then begin
  let ch=open_in_bin Sys.argv.(2) in
  let file : Sys_ast.sys_file=Marshal.from_channel ch in close_in ch;
  let file=if List.mem Sys.argv.(4) ["compact-lines";"compact-shape"] then
    (* A rendering diagnostic only: other gadget signatures remain available
       for scope/arity checks, but their bodies are not rendered or emitted. *)
    let zero={Sys_ast.t_data=Gexpr.Lit 0;t_anc=Gexpr.Lit 0;t_c=Gexpr.Lit 0;t_syn=Gexpr.Lit 0} in
    let selected={file with body=Sys_ast.Skip;ftotals=zero;gadgets=List.map(fun(g:Sys_ast.gadget)->
      {g with gtotals=zero;gspan=Gexpr.Lit 0;
        gbody=(if g.gname=Sys.argv.(3) then g.gbody else Sys_ast.Skip)})file.gadgets} in
    Compile_profile.stage "compact selected gadget" (fun ()->
      Sys_expression_sharing.compact selected) else file in
  let g=List.find(fun(g:Sys_ast.gadget)->g.gname=Sys.argv.(3))file.gadgets in
  Sys_ast.with_render_cache(fun ()->
    let size=Compile_profile.stage ("render part " ^ Sys.argv.(4)) (fun ()->match Sys.argv.(4) with
      | "totals"->String.length(Sys_ast.totals_pretty(Sys_ast.gadget_totals_for_export g))
      | "span"->String.length(Sys_ast.pp(Sys_ast.fold_pr g.gspan))
      | "export"->ignore(Sys_ast.gadget_body_for_export ~gadgets:file.gadgets g);0
      | "shape"|"compact-shape"->
          let memo=Sys_scope.Expressions.create 128 in
          let rec count e=match Sys_scope.Expressions.find_opt memo e with
            | Some n->n
            | None->let n=match e with
              | Gexpr.Lit _|Var _->1
              | Arr(_,a)|TableMax(_,a)->min 1000000000000 (1+count a)
              | Add(a,b)|Sub(a,b)|Mul(a,b)|Pow(a,b)|Div(a,b)|Mod(a,b)->
                  min 1000000000000 (1+count a+count b)
              | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e in
              Sys_scope.Expressions.add memo e n;n in
          let largest=ref [] and serial=ref 0 in
          let add label expression=
            largest:=(count expression,label)::!largest |> List.sort(fun(a,_)(b,_)->compare b a)
              |> List.filteri(fun i _->i<10) in
          let rec walk=function
            | Sys_ast.Case(sel,arms)::rest->add "case selector" sel;walk(List.map snd arms@rest)
            | []->()
            | Sys_ast.Skip::rest->walk rest
            | Seq(a,b)::rest->walk(a::b::rest)
            | Op o::rest->incr serial;add("operation "^string_of_int !serial^" time")o.at;walk rest
            | Call(name,args,time)::rest->incr serial;
                add("call "^name^" time")time;
                List.iteri(fun i e->add("call "^name^" argument "^string_of_int i)e)args;walk rest
            | ForRange(name,lo,hi,period,body)::rest->
                add("loop "^name^" lo")lo;add("loop "^name^" hi")hi;
                add("loop "^name^" period")period;walk(body::rest)
            | (Guard(_,body) | GuardNot(_,body))::rest->walk(body::rest) in
          walk[g.gbody];
          List.iter(fun(n,label)->Printf.printf "raw expanded nodes %d: %s\n%!" n label)!largest;
          !serial
      | "lines"|"compact-lines"->let body=Sys_ast.gadget_body_for_export ~gadgets:file.gadgets g in
          List.fold_left(fun n line->n+String.length line)0(Sys_ast.prog_lines 1 body)
      | _->failwith "unknown rendering part") in
    Printf.printf "Saved AST %s %s diagnostic: %d %s; no artifact emitted\n%!" g.gname Sys.argv.(4) size
      (if List.mem Sys.argv.(4) ["shape";"compact-shape"] then "operations/calls" else "rendered bytes"))
end else if (Array.length Sys.argv=3 &&
  List.mem Sys.argv.(1) ["--render-snapshot";"--render-compact"]) ||
  (Array.length Sys.argv=4 && Sys.argv.(1)="--render-compact-min") then begin
  let ch=open_in_bin Sys.argv.(2) in
  let file : Sys_ast.sys_file=Marshal.from_channel ch in close_in ch;
  let file=if Sys.argv.(1)<>"--render-snapshot" then
    Compile_profile.stage "compact saved system expressions" (fun ()->
      Gexpr.with_physical_fold_cache(fun ()->Sys_expression_sharing.compact
        ~minimum_size:(if Array.length Sys.argv=4 then int_of_string Sys.argv.(3) else 1024)
        ~exclude:[Preparation_outline.name] file)) else file in
  let text=Sys_ast.render ~relative_gadgets:[Preparation_outline.name,("prep_abase","prep_sbase")] file in
  Printf.printf "Saved AST render diagnostic: %d bytes; md5=%s; no artifact emitted\n%!"
    (String.length text) (Digest.to_hex(Digest.string text))
end else if Array.length Sys.argv=3 && Sys.argv.(1)="--outline-diff" then begin
  let ch=open_in_bin Sys.argv.(2) in let a,b=Marshal.from_channel ch in close_in ch;
  Gexpr.with_physical_fold_cache(fun ()->mismatch "root" a b)
end else begin
  if Array.length Sys.argv<>5 then
    failwith "usage: qec_gadget_probe source.qec gadget machine sysspec";
  let source=Qec_text_input.parse(Artifact_io.read_file Sys.argv.(1)) in
  let gadget=List.find(fun(g:Qec_ast.gadget)->g.gname=Sys.argv.(2)) source.gadgets in
  let code=List.hd source.codes in
  let mkvs=Machine_decl.required_of_text(Artifact_io.read_file Sys.argv.(3)) in
  let factory=Factory_decl.of_text(Artifact_io.read_file Sys.argv.(3)) in
  let contracts=System_contracts.parse(Artifact_io.read_file Sys.argv.(4))
    |> List.filter_map(fun d->if List.mem d.System_contracts.name
        [gadget.gname;"surfaceRound";"surfaceRoundLogicalAncilla";"prepareYReturn";"program"]
      then Some d.text else None) in
  let source={source with gadgets=[gadget];body=Qec_ast.Skip} in
  let started=Sys.time() in
  let output=Rules2.compile ~m:(Rules2.machine_of_kvs mkvs) ~mkvs ?factory
    ~contracts ~outline_preparations:true ~on_unproved_family_extent:(fun _->Ok()) code source in
  Sys_scope.validate output;
  Printf.printf "Diagnostic gadget %s compiled in %.3fs; not a full-program result\n%!"
    gadget.gname (Sys.time()-.started)
end

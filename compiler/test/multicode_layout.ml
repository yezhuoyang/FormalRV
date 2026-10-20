open Formalrv_compile
open Gexpr
open Qec_ast

let check name yes = if not yes then failwith("multi-code layout: " ^ name)
let rejection_count=ref 0
let source_text = "code steane d=3\nprogram[q: 3, c: 2]:\n  measure X data[0] Z data[2] -> c[0]\n  when c[0]:\n    frame X data[2]\n  for 0 <= i < 2:\n    measure Z data[i] -> c[1]\n"
let layout_text = "Memory steane d=3 wires=[0,2)\nProcessor surface d=5 wires=[2,3)\n"
let source=Qppm_parse.parse_file source_text
let layout=Code_layout.parse ~declared:[] layout_text
let machine_text = "machine { qubits: 2000 total, factories: 1 total, max_parallel_gates: 8 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, reset_ns: 500 ns, route_latency_ns: 500 ns, decoder_latency_ns: 1000 ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 100 ns }\n"
let spec_for names = "spec program:\n  resource { qubits_min: 0 total, qubits: 2000 total, runtime_min: 0 ns, runtime: 1000000000 ns }\n" ^
  String.concat "\n" (List.map (fun name ->
  "spec " ^ name ^ ":\n  resource { qubits: 2000 total, runtime: 1000000000 ns, gates: 8 total, factories: 1 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us }")
  names) ^ "\n"
let spec_text=spec_for ["surfaceRound__Steane";"surfaceRound__Surface";"surfaceRoundLogicalAncilla__Steane"]
let rec statements = function
  | Skip | Call _ -> [] | Stmt s -> [s]
  | Seq(a,b) -> statements a @ statements b
  | ForRange(_,_,_,b) | Guard(_,b) -> statements b
let rejected name f =
  let refused=try f ();false with
    | Code_layout.Invalid _ | Qec_families.Invalid _ | Rules1.Refuse1 _ | Rules2.Refuse2 _ -> true in
  check name refused; incr rejection_count
let rec map_statements f = function
  | Stmt s -> Stmt(f s) | Seq(a,b)->Seq(map_statements f a,map_statements f b)
  | ForRange(v,l,h,b)->ForRange(v,l,h,map_statements f b)
  | Guard(g,b)->Guard(g,map_statements f b) | p->p
(* The .qec stage is printed as prepare_qec prints it; R2 and the .sysprog printer run under
   the canonical spelling, as qec_sys enables it. *)
let canon f = Canon_emit.enable (); Fun.protect ~finally:Canon_emit.disable f

(* Inspect the real source's call-site facts through the same preparation,
   cloning and admission APIs as prepare_qec, without allocating a QEC program. *)
let () =
  let beverland=Array.length Sys.argv=5 && Sys.argv.(1)="--beverland-sites" in
  if beverland || (Array.length Sys.argv = 5 && Sys.argv.(1) = "--pinnacle-sites") ||
     (Array.length Sys.argv = 6 && Sys.argv.(1) = "--pinnacle-footprint") then begin
    let source = Artifact_io.read_file Sys.argv.(2) in
    let source=if beverland then fst(Data_footprint.closed_program source) else source in
    let wrapped = Qppm_entry_contract.wrap source in
    let input, report = Qppm_specialize.apply
      ~bindings:(if beverland then ["bits",2048] else ["w1",7]) wrapped.file in
    Optional_passes.synth_rotations.cell := not beverland;
    Optional_passes.clone_by_value.cell := not beverland;
    let input, synthesis_items = if beverland then input,0 else
      let input,r=Rotation_synthesis.apply input in input,r.items in
    let codes, _ = Qec_text_input.parse_catalog (Artifact_io.read_file Sys.argv.(3)) in
    let declared = List.fold_left (fun acc (code:Code.block) ->
      match List.find_opt (fun (other:Code.block) ->
        String.lowercase_ascii other.name = String.lowercase_ascii code.name) acc with
      | None -> acc @ [code]
      | Some other when other = code -> acc
      | Some _ -> failwith ("conflicting external code declaration: " ^ code.name))
        input.Qppm_ast.codes_decl codes in
    let input = {input with Qppm_ast.codes_decl=declared} in
    let input, split_log = if beverland then input,[] else Split_residues.apply input in
    List.iter (Printf.printf "Split residues: %s\n%!") split_log;
    let layout = Code_layout.parse ~declared (Artifact_io.read_file Sys.argv.(4))
      |> Code_layout.specialize report.specialized in
    let code = if beverland then Code.rotated_surface 13 else (List.hd layout).Code_layout.code in
    let formals = Qec_requires.source_formals wrapped.source in
    Code_layout.requires_source := Code_layout.requires_hook
      ~gadget_bind:(fun g -> List.map (fun (n,v) -> n,Lit v)
        (Option.value ~default:[] (List.assoc_opt g report.specialized_calls)))
      ~params:input.Qppm_ast.params
      ~formals_of:(fun g -> Option.value ~default:[] (List.assoc_opt g formals))
      ~bind:(List.map (fun (n,v) -> n,Lit v) report.specialized)
      (Requires.of_qppm_text wrapped.source);
    Gexpr.with_physical_fold_cache (fun () ->
      if Sys.argv.(1) = "--pinnacle-footprint" then begin
        let name=Sys.argv.(5) in
        let tb=Data_footprint.table input.gadgets in
        let callee=Hashtbl.find tb.Data_footprint.gadgets name in
        let self=Compile_profile.stage ("focused-footprint-self " ^ name)
          (fun () -> Data_footprint.resolves_by_itself layout tb name) in
        Printf.printf "Focused footprint %s self-resolving=%b\n%!" name self;
        let contexts=(match input.prog_body with None->[] | Some b->[None,b]) @
          List.map(fun(g:Qppm_ast.gadget)->Some g.gname,g.gbody)input.gadgets in
        let contexts=List.map(fun(ctx,b)->ctx,Data_footprint.events(Lower_desugar.desugar b))contexts
          |> Data_footprint.reachable_contexts tb input.prog_body in
        (match Data_footprint.footprint tb name with
         | Data_footprint.Unknown reason -> Printf.printf "Unknown footprint: %s\n%!" reason
         | Data_footprint.Known terms ->
             List.iter(fun(ctx,events)->List.iter(function
               | Data_footprint.Site(h,actuals,off,binders) when h=name ->
                   let result=Compile_profile.stage
                     ("focused-footprint-call " ^ Data_footprint.describe_context ctx)
                     (fun () -> Code_layout.with_facts
                       (Data_footprint.site_facts ctx ~callee:name ~formals:callee.gparams ~actuals)
                       (fun () -> Data_footprint.site_family layout ~callee:name
                         ~formals:callee.gparams terms ~actuals ~off ~binders)) in
                   Printf.printf "Call result: %s\n%!" (match result with
                     | Ok f -> f.Code_layout.name | Error _ -> "not placed")
               | _ -> ())events)contexts);
        Printf.printf "Focused source footprint only; no complete bank admission.\n%!";
        exit 0
      end;
      Printf.printf "%s call-site diagnostic: %d source gadgets, %d synthesized items; no QEC allocation\n%!"
        (if beverland then "Beverland" else "Pinnacle") (List.length input.gadgets) synthesis_items;
      let input, clone_log = Clone_by_family.apply layout input in
      List.iter (Printf.printf "Clone by family: %s\n%!") clone_log;
      let selected = Qppm_admission.select code (Qppm_admission.prepare input) in
      let admitted = Qppm_admission.source (Qppm_admission.selected_source selected) in
      if beverland then begin
        let original=admitted and effects=Qppm_effects.infer admitted.gadgets in
        let tb=Data_footprint.table admitted.gadgets in
        let footprint name = match Data_footprint.footprint tb name with
          | Data_footprint.Known terms ->
              Printf.printf "Actual wrapper footprint %s: Known %d terms\n%!" name (List.length terms);
              List.iter(fun term -> Printf.printf "  %s\n%!"
                (Code_layout.pp_term term)) terms;
              terms
          | Data_footprint.Unknown why -> failwith(name ^ ": unknown footprint: " ^ why) in
        List.iter(fun name->ignore(footprint name)) ["geFoldOne";"geUnfoldOne"];
        List.iter(fun(name,descending)->
          let g=Hashtbl.find tb.gadgets name in
          match g.Qppm_ast.gbody,descending with
          | Qppm_ast.ForRange(_,lo,hi,_),false ->
              check "actual forward runway remains a literal empty loop"
                (fold(of_gexpr lo)=Lit 0 && fold(of_gexpr hi)=Lit 0)
          | Qppm_ast.ForRangeDown(_,hi,_),true ->
              check "actual reverse runway remains a literal empty loop" (fold(of_gexpr hi)=Lit 0)
          | _ -> failwith "actual runway source loop shape changed")
          ["geFoldRunways",false;"geUnfoldRunways",true];
        Site_facts.compute layout admitted;
        List.iter(fun name ->
          let facts=Site_facts.facts_of name in
          Printf.printf "Actual wrapper %s inferred %d facts\n%!" name (List.length facts);
          check "actual call-only wrapper has proved wire bounds" (facts<>[]);
          let g=Hashtbl.find tb.gadgets name in
          let calls=Data_footprint.events(Lower_desugar.desugar g.Qppm_ast.gbody)
            |> List.filter_map(function
              | Data_footprint.Site(h,args,off,binders) when h="relocAdder" -> Some(args,off,binders)
              | _ -> None) in
          check "actual wrapper retains its adder call" (List.length calls=1);
          let callee=Hashtbl.find tb.gadgets "relocAdder" in
          let terms=match Data_footprint.footprint tb "relocAdder" with
            | Data_footprint.Known terms->terms | Data_footprint.Unknown why->failwith why in
          List.iter(fun(actuals,off,binders)->
            let result=Code_layout.with_facts
              (Data_footprint.site_facts (Some name) ~callee:"relocAdder"
                ~formals:callee.Qppm_ast.gparams ~actuals)
              (fun()->Data_footprint.site_family layout ~callee:"relocAdder"
                ~formals:callee.gparams terms ~actuals ~off ~binders) in
            match result with Ok family->check "actual adder call places in Data" (family.name="Data")
              | Error why->failwith(name ^ ": " ^ why)) calls)
          ["geFoldOne";"geUnfoldOne"];
        check "actual source and source-write effects are unchanged"
          (admitted=original && Qppm_effects.infer admitted.gadgets=effects);
        Printf.printf "Actual Beverland wrapper placement passed; all source loops/contracts retained; no full QEC, System or VM result.\n%!";
        exit 0
      end;
      let jones = List.filter (fun (g:Qppm_ast.gadget) ->
        Code_layout.origin_of g.gname = "jonesFourT") admitted.gadgets in
      let contexts = (match admitted.prog_body with
        | None -> [] | Some b -> [None,Data_footprint.events (Lower_desugar.desugar b)]) @
        List.map (fun (g:Qppm_ast.gadget) ->
          Some g.gname,Data_footprint.events (Lower_desugar.desugar g.gbody)) admitted.gadgets in
      let contexts = Data_footprint.reachable_contexts
        (Data_footprint.table admitted.gadgets) admitted.prog_body contexts in
      List.iter (fun (ctx,events) ->
        let calls = List.filter_map (function
          | Data_footprint.Site (name,_,_,_)
            when Code_layout.origin_of name = "jonesFourT" -> Some name
          | _ -> None) events in
        if calls <> [] then Printf.printf "Jones callers: %s -> %s\n%!"
          (Data_footprint.describe_context ctx) (String.concat ", " calls)) contexts;
      let snapshot round =
        Printf.printf "Jones bounds after %d rounds:\n%!" round;
        List.iter (fun (g:Qppm_ast.gadget) ->
          let facts = Site_facts.facts_of g.gname in
          Printf.printf "  %s (%d): %s\n%!" g.gname (List.length facts)
            (String.concat "; " (List.map (fun (a,b) -> pp a ^ " <= " ^ pp b) facts))) jones in
      Site_facts.compute layout admitted;
      snapshot 3;
      Printf.printf "Call-site diagnostic complete; no complete-program QEC/System/VM verdict.\n%!");
    exit 0
  end

(* Optional actual-source regression: the complete source precondition must
   retain the geometry-only placement despite unrelated nonlinear facts.
   This checks the real operand and its loop scopes, not full paper lowering. *)
let () =
  if (Array.length Sys.argv >= 3 && Array.length Sys.argv <= 5) &&
     Sys.argv.(1) = "--pinnacle-selector" then begin
    let upper_mask=Array.length Sys.argv=5 in
    if upper_mask then check "source selector fifth argument is --upper-mask"
      (Sys.argv.(4)="--upper-mask");
    let source = Artifact_io.read_file Sys.argv.(2) in
    let wrapped = Qppm_entry_contract.wrap source in
    let file, report = Qppm_specialize.apply ~bindings:["w1",7] wrapped.file in
    let formals = Qec_requires.source_formals wrapped.source in
    let hook = Code_layout.requires_hook
      ~gadget_bind:(fun g -> List.map (fun (n,v) -> n,Lit v)
        (Option.value ~default:[] (List.assoc_opt g report.specialized_calls)))
      ~params:file.Qppm_ast.params
      ~formals_of:(fun g -> Option.value ~default:[] (List.assoc_opt g formals))
      ~bind:["w1",Lit 7] (Requires.of_qppm_text wrapped.source) in
    let minimal = Code_layout.facts_of_requires (Requires.parse
      "24 <= f ∧ 18 <= ell ∧ f + 3 <= D ∧ pnAcc = m ∧ pnD = pnAcc + f ∧ pnR = pnD + D ∧ pnA = pnR + ell ∧ pnB = pnA + D ∧ pnTop = pnB + D + 1") in
    if Array.length Sys.argv >= 4 then begin
      Optional_passes.synth_rotations.cell := true;
      Optional_passes.clone_by_value.cell := true;
      let file,synthesis = Rotation_synthesis.apply file in
      let file,split_log = Split_residues.apply file in
      let file = Qppm_admission.source (Qppm_admission.prepare file) in
      Printf.printf "Source preparation: synthesized_items=%d gadgets=%d; no family cloning or call-site inference\n%!"
        synthesis.items (List.length file.gadgets);
      List.iter (Printf.printf "Split residues: %s\n%!") split_log;
      let g = List.find (fun (g:Qppm_ast.gadget) -> g.gname = Sys.argv.(3)) file.gadgets in
      let jones = List.find (fun (g:Qppm_ast.gadget) -> g.gname = "jonesFourT") file.gadgets in
      let measure ?(required=false) context label prove =
        let started = Sys.time () and allocated = Gc.allocated_bytes () in
        let result = try string_of_bool (prove ()) with Refused why -> "refused: " ^ why in
        Printf.printf "%s %s result=%s cpu=%.6fs allocated=%.0f words\n%!"
          context label result (Sys.time () -. started) ((Gc.allocated_bytes () -. allocated) /. 8.);
        if required then check ("actual source " ^ label) (result="true") in
      let origin = Code_layout.origin_of g.gname in
      check "--upper-mask selects the actual pnAccumulate caller"
        (not upper_mask || origin="pnAccumulate");
      if origin="pnLoop1" then begin
        let rec has_last_bit = function
          | Mod(Div(Var _,Lit 32768),Lit 2) -> true
          | e -> List.exists has_last_bit (Sys_expression_sharing.children e) in
        let rec has_source_index = function
          | Sub(Add(Lit 7,p),Lit 2) when has_last_bit p -> true
          | e -> List.exists has_source_index (Sys_expression_sharing.children e) in
        let candidates=List.filter_map(function
          | Data_footprint.Access(w,binders) when has_source_index w &&
              List.exists(fun(_,lo,hi)->fold lo=Lit 1 && fold hi=Lit 128)binders ->
              Some(w,binders)
          | _ -> None)(Data_footprint.events(Lower_desugar.desugar g.gbody))
          |> List.sort_uniq compare in
        Printf.printf "Source pnLoop1 popcount access: matching_operands=%d expected=1\n%!"
          (List.length candidates);
        check "exact selected popcount source operand" (List.length candidates=1);
        let wire,binders=List.hd candidates in
        let actual=Code_layout.facts_of_requires(hook(Some origin)) in
        Printf.printf "Pinnacle exact source selector: source=%s source_md5=%s gadget=%s\nOperand: %s\nBinders: %s\n%!"
          Sys.argv.(2) (Digest.to_hex(Digest.string source)) g.gname (pp wire)
          (String.concat "; " (List.map(fun(v,lo,hi)->v ^ " in [" ^ pp lo ^ "," ^ pp hi ^ ")")binders));
        Code_layout.with_facts actual(fun () ->
          ignore(Code_layout.by_trip_facts ~binders wire(fun ~hyps w ->
            Printf.printf "Scoped operand: %s\nScoped facts: %d\n%!" (pp w) (List.length hyps);
            List.iter(fun(a,b)->Printf.printf "  %s <= %s\n" (pp a) (pp b))hyps;
            List.iter(fun finite ->
              measure ~required:finite "complete hook" ("popcount lower finite=" ^ string_of_bool finite)
                (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite (Var "m") w);
              measure ~required:finite "complete hook" ("popcount upper finite=" ^ string_of_bool finite)
                (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite (Add(w,Lit 1)) (Var "pnTop")))
              [false;true];
            true)));
        let banks=Code_layout.parse ~declared:[]
          "Memory steane d=3 wires=[0,m)\nProcessing surface d=3 wires=[m,pnTop)\n" in
        Code_layout.with_facts actual(fun () ->
          let family,patch,logical=Code_layout.resolve banks ~binders wire in
          check "source popcount final resolution" (family="Processing");
          let factor : Qppm_ast.pfactor={reg=Qppm_ast.Q;kind=Qppm_ast.X;qubit=wire;sel=None} in
          let ctx={(Rules1.ctx_of_code Code.steane) with Rules1.layout=Some banks;c_binders=binders} in
          let env={(Lower_passes.selection_env ctx ~gadget:false) with Lower_select.binders=binders} in
          (match Lower_select.operand env factor with
           | Lower_ir.Data(f,None) ->
               check "source popcount chain selection"
                 (f.lfam=family && f.patch=patch && f.logical=logical)
           | _ -> failwith "source popcount operand was not selected");
          let f=Rules1.of_factor ctx factor in
          check "source popcount R1 selection"
            (f.lfam=family && f.patch=patch && f.logical=logical);
          let short=List.map(fun(f:Code_layout.family)->
            if f.name="Processing" then {f with hi=Var "pnR"} else f)banks in
          rejected "source popcount cannot use a bank ending before the lookup"
            (fun () -> ignore(Code_layout.resolve short ~binders wire)));
        Code_layout.with_facts [](fun () ->
          rejected "source popcount cannot invent missing geometry"
            (fun () -> ignore(Code_layout.resolve banks ~binders wire)));
        Printf.printf "Exact source operand resolved by both selectors; altered-bank and missing-geometry controls refused. No complete-program QEC/System/VM verdict.\n%!";
        exit 0
      end;
      if origin = "qecEntryContract0" then begin
        (* The program's index-to-wire selector `sel(t)` (t < m: t; else by (t-m) mod 3: pnD, pnA or
           pnB + (t-m)/3) at the gradient register `t = m + 3*i + 1`, i < gradBits: it is pnA + i. *)
        let rec has_mod3 = function
          | Mod (_, Lit 3) -> true
          | e -> List.exists has_mod3 (Sys_expression_sharing.children e) in
        let candidates = List.filter_map (function
          | Data_footprint.Access (w, ([_, lo, hi] as binders))
            when has_mod3 w && mentions "pnA" w && fold lo = Lit 0 && fold hi = Var "gradBits" -> Some (w, binders)
          | _ -> None) (Data_footprint.events (Lower_desugar.desugar g.gbody)) |> List.sort_uniq compare in
        Printf.printf "Source gradient-register operands: gadget=%s matching_operands=%d\n%!" g.gname (List.length candidates);
        check "gradient-register operand found" (candidates <> []);
        let actual = Code_layout.facts_of_requires (hook (Some origin)) in
        let banks = Code_layout.parse ~declared:[]
          "Memory steane d=3 wires=[0,m)\nProcessing surface d=3 wires=[m,pnTop)\n" in
        List.iter (fun (wire, binders) ->
          Printf.printf "Operand: %s\nBinders: %s\n%!" (pp wire)
            (String.concat "; " (List.map (fun (v,lo,hi) -> v ^ " in [" ^ pp lo ^ "," ^ pp hi ^ ")") binders));
          Code_layout.with_facts actual (fun () ->
            ignore (Code_layout.by_trip_facts ~binders wire (fun ~hyps w ->
              List.iter (fun finite ->
                measure ~required:finite "complete hook" ("gradient lower finite=" ^ string_of_bool finite)
                  (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite (Var "m") w);
                measure ~required:finite "complete hook" ("gradient upper finite=" ^ string_of_bool finite)
                  (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite (Add (w, Lit 1)) (Var "pnTop")))
                [false; true];
              true));
            let family, _, _ = Code_layout.resolve banks ~binders wire in
            check "gradient-register operand resolves in Processing" (family = "Processing");
            let short = List.map (fun (f : Code_layout.family) ->
              if f.name = "Processing" then {f with hi = Var "pnA"} else f) banks in
            rejected "gradient-register operand cannot use a bank ending at pnA"
              (fun () -> ignore (Code_layout.resolve short ~binders wire)));
          Code_layout.with_facts [] (fun () ->
            rejected "gradient-register operand cannot invent missing geometry"
              (fun () -> ignore (Code_layout.resolve banks ~binders wire)))) candidates;
        (* every program-body operand resolves under the actual contract (the own-index arm of the
           same selector, `t = mx + my - 1 - v`, lies in Memory) *)
        let unresolved = List.filter_map (function
          | Data_footprint.Access (w, binders) ->
              (match Code_layout.with_facts actual (fun () -> Code_layout.resolve banks ~binders w) with
               | _ -> None
               | exception (Code_layout.Invalid m) -> Some m)
          | _ -> None) (Data_footprint.events (Lower_desugar.desugar g.gbody)) in
        Printf.printf "Program-body operands unresolved: %d\n%!" (List.length unresolved);
        check "every program-body operand resolves" (unresolved = []);
        Printf.printf "Gradient-register and all program-body operands resolved; short-bank and missing-geometry controls refused. No complete-program QEC/System/VM verdict.\n%!";
        exit 0
      end;
      if origin = "powerProductRelease" then begin
        (* The release helper's power-indexed operand `ppBase + v + 2^(k-1-u)` at the actual
           `pnTailPhase` copy: its range follows from the binder ranges and the contract. *)
        let rec has_binder_power = function
          | Pow (Lit 2, e) -> (match fold e with Lit _ -> false | _ -> true)
          | e -> List.exists has_binder_power (Sys_expression_sharing.children e) in
        let candidates = List.filter_map (function
          | Data_footprint.Access (w, binders)
            when mentions "pnB" w && has_binder_power w && List.length binders = 2 -> Some (w, binders)
          | _ -> None) (Data_footprint.events (Lower_desugar.desugar g.gbody)) |> List.sort_uniq compare in
        Printf.printf "Source release operands: gadget=%s matching_operands=%d\n%!" g.gname (List.length candidates);
        check "release operand found" (candidates <> []);
        let actual = Code_layout.facts_of_requires (hook (Some origin)) in
        let banks = Code_layout.parse ~declared:[]
          "Memory steane d=3 wires=[0,m)\nProcessing surface d=3 wires=[m,pnTop)\n" in
        List.iter (fun (wire, binders) ->
          Printf.printf "Operand: %s\nBinders: %s\n%!" (pp wire)
            (String.concat "; " (List.map (fun (v,lo,hi) -> v ^ " in [" ^ pp lo ^ "," ^ pp hi ^ ")") binders));
          Code_layout.with_facts actual (fun () ->
            ignore (Code_layout.by_trip_facts ~binders wire (fun ~hyps w ->
              List.iter (fun finite ->
                measure ~required:finite "complete hook" ("release lower finite=" ^ string_of_bool finite)
                  (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite (Var "m") w);
                measure ~required:finite "complete hook" ("release upper finite=" ^ string_of_bool finite)
                  (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite (Add (w, Lit 1)) (Var "pnTop")))
                [false; true];
              true));
            let family, _, _ = Code_layout.resolve banks ~binders wire in
            check "release operand resolves in Processing" (family = "Processing");
            let short = List.map (fun (f : Code_layout.family) ->
              if f.name = "Processing" then {f with hi = Add (Var "pnB", Lit 8)} else f) banks in
            rejected "release operand cannot use a bank ending inside its range"
              (fun () -> ignore (Code_layout.resolve short ~binders wire)));
          Code_layout.with_facts [] (fun () ->
            rejected "release operand cannot invent missing geometry"
              (fun () -> ignore (Code_layout.resolve banks ~binders wire)))) candidates;
        Printf.printf "Release operands resolved; short-bank and missing-geometry controls refused. No complete-program QEC/System/VM verdict.\n%!";
        exit 0
      end;
      if origin <> "pnReverseStep" then begin
        let accumulation = origin = "pnAccumulate" in
        let lower_accumulation=accumulation && not upper_mask in
        check "requested source selector caller is supported"
          (accumulation || origin = "pnPhase");
        let rec has_accumulator_quotient = function
          | Div(_,Var "f") -> true
          | e -> List.exists has_accumulator_quotient (Sys_expression_sharing.children e) in
        let matches_scope = function
          | [_,lo,hi] when lower_accumulation -> fold lo=Lit 0 && fold hi=Var "f"
          | [_,lo,hi] when upper_mask -> fold lo=Lit 1 && fold hi=Pow(Lit 2,Var "w4")
          | [_,slo,Pow(Lit 2,Var i);j,ilo,hi] when not accumulation ->
              i=j && fold slo=Lit 1 && fold ilo=Lit 1 && mentions "w3" hi &&
              (match hi with Sub(_,Div(_,Lit 2)) -> true | _ -> false)
          | _ -> false in
        let events=Data_footprint.events (Lower_desugar.desugar g.gbody) in
        let candidates = List.concat_map (function
          | Data_footprint.Site(name,args,off,binders)
            when name=jones.gname && fold off=Lit 0 && matches_scope binders ->
              check "source Jones call retains its argument interface"
                (List.length args=List.length jones.gparams);
              let actuals=List.combine jones.gparams args in
              List.filter_map (fun formal ->
                let wire=List.assoc formal actuals in
                let matches_operand = if lower_accumulation then
                    mentions "pnAcc" wire && has_accumulator_quotient wire
                  else mentions "pnA" wire && mentions "pnB" wire in
                if matches_operand then Some(formal,wire,binders) else None)
                (if lower_accumulation then ["jB"] else ["jA";"jTarget"])
          | _ -> []) events in
        let expected_operands=if lower_accumulation then 3 else if upper_mask then 8 else 2 in
        Printf.printf "Observed source selector extraction: gadget=%s matching_operands=%d expected=%d\n%!"
          g.gname (List.length candidates) expected_operands;
        if List.length candidates <> expected_operands then
          List.iter (function
            | Data_footprint.Site(name,args,off,binders) when name=jones.gname ->
                Printf.printf "Observed Jones scope: offset=%s scope_matches=%b binders=%s\n%!"
                  (pp off) (matches_scope binders)
                  (String.concat "; " (List.map(fun(v,lo,hi)->
                    v ^ " in [" ^ pp lo ^ "," ^ pp hi ^ ")")binders));
                List.iter2(fun formal wire -> if List.mem formal ["jA";"jTarget"] then
                  Printf.printf "  %s=%s\n%!" formal (pp wire)) jones.gparams args
            | _ -> ()) events;
        check "observed production selector operand count is retained"
          (List.length candidates = expected_operands);
        let actual=Code_layout.facts_of_requires (hook (Some origin)) in
        Printf.printf "Pinnacle exact source selectors: source=%s source_md5=%s gadget=%s origin=%s callee=%s matching_operands=%d\n%!"
          Sys.argv.(2) (Digest.to_hex (Digest.string source)) g.gname origin jones.gname
          (List.length candidates);
        List.iteri (fun index (formal,wire,binders) ->
          Printf.printf "Source operand %d: formal=%s operand=%s\nSource binders: %s\nContract facts: %d\n%!"
            (index+1) formal (pp wire) (String.concat "; " (List.map (fun(v,lo,hi) ->
              v ^ " in [" ^ pp lo ^ "," ^ pp hi ^ ")") binders)) (List.length actual);
          Code_layout.with_facts actual (fun () ->
            ignore(Code_layout.by_trip_facts ~binders wire (fun ~hyps w ->
              let lo,hi,label = if lower_accumulation then Var "m",w,"m<=" ^ formal
                else Add(w,Lit 1),Var "pnTop",formal ^ "+1<=pnTop" in
              Printf.printf "Scoped operand: %s\nScoped facts: %d\n%!" (pp w) (List.length hyps);
              List.iter(fun(a,b)->Printf.printf "  %s <= %s\n" (pp a) (pp b))hyps;
              List.iter(fun finite -> measure ~required:finite "complete hook"
                (label ^ " finite=" ^ string_of_bool finite)
                (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite lo hi)) [false;true];
              if not accumulation then begin
                let selector,n,d = match w with
                  | Add(Mul(Sub(Lit 1,left),_),Mul((Sub(Lit 1,Div(n,d)) as right),_))
                    when left=right -> right,n,d
                  | _ -> failwith "source phase operand no longer has the observed complementary selector" in
                let selected=fold(Nat_inequality.replace_node selector (Lit 1) w) in
                Printf.printf "Source selector: %s\nSource selected-arm subgoal: %s + 1 <= pnTop\n%!"
                  (pp selector) (pp selected);
                let phase_queries = match n with
                  | Sub(Mul(Lit 2,Var width),half) when width="w3" ->
                      let trip=List.find_map(function
                        | (Add(Var _,Lit 1) as trip),upper when upper=n -> Some trip
                        | _ -> None) hyps |> Option.get in
                      ["half<=w3",half,Var width;
                       "w3<=half",Var width,half;
                       "upper<=w3",n,Var width;
                       "outer trip<=w3",trip,Var width;
                       "source power capacity",Add(Pow(Lit 2,half),Pow(Lit 2,n)),Var "D"]
                  | _ -> failwith "source phase selector no longer uses the observed doubled-width split" in
                List.iter(fun(subgoal,a,b) ->
                  Printf.printf "Source phase subgoal %s: %s <= %s\n%!" subgoal (pp a) (pp b);
                  List.iter(fun finite -> measure "complete hook"
                    (subgoal ^ " finite=" ^ string_of_bool finite)
                    (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite a b)) [false;true])
                  (["selector divisor positive",Lit 1,d;
                    "selector first arm impossible",Add(n,Lit 1),d;
                    "selected source arm",Add(selected,Lit 1),Var "pnTop"] @ phase_queries)
              end;
              true)))) candidates;
        Printf.printf "Exact source call-bound comparison only; no complete-program QEC/System/VM verdict.\n%!";
        exit 0
      end;
      let candidates = List.filter_map (function
        | Data_footprint.Site (name,args,off,([_,lo,hi] as binders))
          when name=jones.gname && fold off=Lit 0 && fold lo=Lit 0 && fold hi=Var "ell" ->
            Some (List.assoc "jTarget" (List.combine jones.gparams args),binders)
        | _ -> None) (Data_footprint.events (Lower_desugar.desugar g.gbody)) in
      check "source pnReverseStep retains all three scoped Jones targets"
        (List.length candidates=3);
      let wire,binders = match candidates with
        | candidate::_ -> candidate
        | [] -> failwith "source pnReverseStep has no Jones target in a single [0,ell) loop" in
      let actual = Code_layout.facts_of_requires (hook (Some g.gname)) in
      Printf.printf "Pinnacle exact source selector: source=%s source_md5=%s gadget=%s origin=%s callee=%s formal=jTarget matching_calls=%d selected_call=1\n%!"
        Sys.argv.(2) (Digest.to_hex (Digest.string source)) g.gname (Code_layout.origin_of g.gname)
        jones.gname (List.length candidates);
      List.iteri (fun i (target,bs) -> Printf.printf "Matching source call %d: target=%s; binders=%s\n%!"
        (i+1) (pp target) (String.concat "; " (List.map (fun (v,lo,hi) ->
          v ^ " in [" ^ pp lo ^ "," ^ pp hi ^ ")") bs))) candidates;
      Printf.printf "Source operand: %s\nSource binders: %s\nContract facts: %d\n%!"
        (pp wire) (String.concat "; " (List.map (fun (v,lo,hi) ->
          v ^ " in [" ^ pp lo ^ "," ^ pp hi ^ ")") binders)) (List.length actual);
      Code_layout.with_facts actual (fun () ->
        ignore (Code_layout.by_trip_facts ~binders wire (fun ~hyps w ->
          Printf.printf "Scoped operand: %s\nScoped facts: %d\n%!" (pp w) (List.length hyps);
          List.iter (fun (a,b) -> Printf.printf "  %s <= %s\n" (pp a) (pp b)) hyps;
          let expected = minimal @ Code_layout.facts_of_requires (Requires.parse
            "2 <= w3 ∧ ell + 4*w3 <= D ∧ 3*ell + 4 <= 2*D") in
          let selected = List.map (fun fact -> match List.find_opt ((=) fact) actual with
            | Some source_fact -> source_fact
            | None -> failwith ("focused residue fact is absent from source: " ^
                pp (fst fact) ^ " <= " ^ pp (snd fact))) expected in
          let scoped_subset = List.filter (fun fact -> not (List.mem fact actual)) hyps @ selected in
          Printf.printf "Focused source subset: %d contract facts, all exact members; %d scoped facts\n%!"
            (List.length selected) (List.length scoped_subset);
          let rec quotients acc expression =
            let acc = match expression with
              | Div(n,d) when (match fold d with Lit _ -> false | _ -> true) &&
                  not (List.mem (n,d) acc) -> (n,d)::acc
              | _ -> acc in
            List.fold_left quotients acc (Sys_expression_sharing.children expression) in
          let divisions = List.rev (quotients [] w) in
          Printf.printf "Unique variable-denominator source quotients: %d\n%!" (List.length divisions);
          List.iter (fun (context,hyps) ->
            List.iteri (fun index (n,d) ->
              Printf.printf "%s quotient %d: n=%s; d=%s\n%!" context (index+1) (pp n) (pp d);
              List.iter (fun (label,a,b) ->
                measure context (label ^ " core-wide") (fun () -> Nat_inequality.le_core ~hyps ~wide:true a b);
                measure context (label ^ " layout-monus") (fun () -> Code_layout.prove_le ~hyps ~monus:true a b);
                if context="complete hook" && label="n+1<=2*d" then
                  measure ~required:true context (label ^ " layout-monus-finite")
                    (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite:true a b))
                ["1<=d",Lit 1,d;"n+1<=d",Add(n,Lit 1),d;
                 "d<=n",d,n;"n+1<=2*d",Add(n,Lit 1),Mul(Lit 2,d)]) divisions;
            List.iter (fun finite -> measure ~required:(finite && context="complete hook") context
              ("m<=jTarget finite=" ^ string_of_bool finite)
              (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite (Var "m") w)) [false;true])
            ["complete hook",hyps;"source focused subset",scoped_subset];
          List.iter(fun (n,d) ->
            let loopvar=List.find_map(function
              | Add(Var name,Lit 1),Var "ell" when mentions name n -> Some(Var name)
              | _ -> None)hyps in
            Option.iter(fun i ->
              Printf.printf "Source numerator bound: %s <= %s\n%!" (pp n) (pp i);
              measure "complete hook" "n<=loopvar core-wide-certificates"
                (fun () -> Nat_inequality.le_core ~hyps ~wide:true ~certificates:true n i);
              measure "complete hook" "n<=loopvar layout-monus-finite"
                (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite:true n i))loopvar;
            List.iter(fun (value,fact) ->
              let selected=fold(Nat_inequality.replace_node (Div(n,d)) (Lit value) w) in
              let branch_hyps=fact::hyps in
              Printf.printf "Conditional source quotient %d upper: %s + 1 <= pnTop; branch fact: %s <= %s\n%!"
                value (pp selected) (pp(fst fact)) (pp(snd fact));
              measure "conditional complete hook"
                (Printf.sprintf "quotient=%d jTarget+1<=pnTop finite=true" value)
                (fun () -> Code_layout.prove_le ~hyps:branch_hyps ~monus:true ~finite:true
                  (Add(selected,Lit 1)) (Var "pnTop")))
              [0,(Add(n,Lit 1),d);1,(d,n)])divisions;
          true)));
      List.iteri(fun index (target,binders) ->
        Code_layout.with_facts actual(fun () ->
          ignore(Code_layout.by_trip_facts ~binders target(fun ~hyps w ->
            measure ~required:true "complete hook"
              (Printf.sprintf "source call %d jTarget+1<=pnTop finite=true" (index+1))
              (fun () -> Code_layout.prove_le ~hyps ~monus:true ~finite:true
                (Add(w,Lit 1)) (Var "pnTop"));
            true)))) candidates;
      Printf.printf "Exact source call-bound comparison only; no complete-program QEC/System/VM verdict.\n%!";
      exit 0
    end;
    let g = List.find (fun (g:Qppm_ast.gadget) -> g.gname = "pnLoop1") file.gadgets in
    let contains text word =
      let rec find i = i + String.length word <= String.length text &&
        (String.sub text i (String.length word) = word || find (i+1)) in find 0 in
    let wire, binders = List.find_map (function
      | Data_footprint.Access (w,bs) when contains (pp w) "65536" && contains (pp w) "pnR" -> Some(w,bs)
      | _ -> None) (Data_footprint.events (Lower_desugar.desugar g.gbody)) |> Option.get in
    let actual = Code_layout.facts_of_requires (hook (Some g.gname)) in
    let banks = Code_layout.parse ~declared:[]
      "Memory steane d=3 wires=[0,m)\nProcessing surface d=3 wires=[m,pnTop)\n" in
    check "source selector retains its three enclosing loops" (List.length binders = 3);
    List.iter (fun (label,hyps,bs) ->
      Code_layout.with_facts hyps (fun () ->
        let lo = Code_layout.by_trip_facts ~binders:bs wire
          (fun ~hyps w -> Code_layout.prove_le ~hyps ~monus:true (Var "m") w) in
        let hi = Code_layout.by_trip_facts ~binders:bs wire
          (fun ~hyps w -> Code_layout.prove_le ~hyps ~monus:true (Add(w,Lit 1)) (Var "pnTop")) in
        let placed = try let name,_,_ = Code_layout.resolve banks ~binders:bs wire in
            name = "Processing" with Code_layout.Invalid _ -> false in
        Printf.printf "Pinnacle selector %s: facts=%d binders=%d lower=%b upper=%b family=%b\n%!"
          label (List.length hyps) (List.length bs) lo hi placed;
        check ("source selector " ^ label) (hi && lo && placed);
        if label="complete hook" then Gexpr.with_physical_fold_cache (fun () ->
          let env = { (Lower_passes.selection_env
              { (Rules1.ctx_of_code Code.steane) with Rules1.layout=Some banks }
              ~gadget:false) with Lower_select.binders=bs } in
          let factor : Qppm_ast.pfactor =
            {reg=Qppm_ast.Q;kind=Qppm_ast.X;qubit=wire;sel=None} in
          (match Lower_select.operand env factor with
           | Lower_ir.Data(f,_) -> check "actual source selection" (f.lfam="Processing")
           | _ -> failwith "actual source operand was not selected");
          let measure label run =
            let started=Sys.time () and allocated=Gc.allocated_bytes () in
            for _=1 to 64 do run () done;
            Printf.printf "Pinnacle source operand %s: 64 repetitions cpu=%.6fs allocated=%.0f words\n%!"
              label (Sys.time () -. started) ((Gc.allocated_bytes () -. allocated) /. 8.) in
          measure "warm selection" (fun () -> ignore(Lower_select.operand env factor));
          measure "admission and folding alone" (fun () ->
            ignore(fold(Add(env.wire_off,of_gexpr factor.qubit)))))))
      ["geometry facts",minimal,binders;
       "complete hook",actual,binders];
    exit 0
  end

let () =
  (* A symbolic width can reach an address only through a callee's loop bound.
     Closed global widths specialize through that chain; caller-local bounds
     must remain local instead of escaping into a new gadget declaration. *)
  let options = [Optional_passes.clone_by_value; Optional_passes.window_copies;
    Optional_passes.split_residues] in
  let saved = List.map (fun (o:Optional_passes.t) -> o, !(o.cell)) options in
  Fun.protect ~finally:(fun () -> List.iter (fun (o,value) -> o.Optional_passes.cell := value) saved)
    (fun () ->
      List.iter (fun (o:Optional_passes.t) -> o.cell := false) options;
      let helpers = "params w\ngadget leaf(a):\n  frame X data[a]\n\
        gadget span(k, base):\n  for 1 <= i < k:\n    leaf(base+i) @ id()\n\
        gadget phase(width):\n  span(width/2, 16) @ id()\n  span(width-width/2, 32) @ id()\n" in
      let src = Qppm_parse.parse_file (helpers ^ "program[q: 64, c: 1]:\n  phase(w) @ id()\n") in
      let same, _ = Split_residues.apply src in
      check "address loop bounds leave disabled passes unchanged" (same == src);
      Optional_passes.clone_by_value.cell := true;
      let rel = Split_residues.relevance src in
      List.iter (fun (g,p) ->
        check ("address loop bound relevance " ^ g ^ "." ^ p)
          (List.mem 0 (List.assoc p (Hashtbl.find rel g)))) ["span","k";"phase","width"];
      let rewritten, _ = Split_residues.apply src in
      let phase = match rewritten.Qppm_ast.prog_body with
        | Some(Qppm_ast.Call(name,[Var "w"],Qppm_ast.MapId)) when name <> "phase" ->
            Option.get (Qppm_ast.find_gadget rewritten name)
        | _ -> failwith "closed symbolic loop width did not specialize its caller" in
      let calls = List.filter_map (function
        | Data_footprint.Site(name,args,off,[]) -> Some(name,args,off)
        | _ -> None) (Data_footprint.events phase.gbody) in
      check "two ordered calls retained for split symbolic widths" (List.length calls = 2);
      List.iter2 (fun (name,args,off) (width,base) ->
        check "loop-bound clone keeps actual arguments and identity mapping"
          (args = [width;Lit base] && off = Lit 0);
        let g = Option.get (Qppm_ast.find_gadget rewritten name) in
        check "closed width replaces callee loop bound"
          (match g.gbody with Qppm_ast.ForRange(_,Lit 1,hi,_) -> fold hi = width | _ -> false))
        calls [fold(Div(Var "w",Lit 2)),16;fold(Sub(Var "w",Div(Var "w",Lit 2))),32];
      let local = Qppm_parse.parse_file (helpers ^
        "program[q: 64, c: 1]:\n  for 0 <= j < w:\n    phase(j) @ id()\n") in
      let local, _ = Split_residues.apply local in
      check "caller-local loop width is not captured by a value clone"
        (match local.prog_body with
         | Some(Qppm_ast.ForRange(v,Lit 0,Var "w",Qppm_ast.Call("phase",[Var a],Qppm_ast.MapId))) -> v=a
         | _ -> false));
  print_endline "clone-by-value: symbolic loop bounds specialize through callers; local binders stay scoped"

let () =
  (* A rotation about a private ancilla (Beverland2022's kickback) stays a retained request under a
     layout without `synth-rotations`; with the pass its word items need a data wire, as before. *)
  let src = Qppm_parse.parse_file ("code steane d=3\nprogram[q: 3, c: 4]:\n" ^
    "  ppmrot(pi/2^3) Z anc[0] with 2 magic states anc[1,3) c[0,4)\n") in
  let cell = Optional_passes.synth_rotations.cell in
  let saved = !cell in
  Fun.protect ~finally:(fun () -> cell := saved) (fun () ->
    cell := false;
    let same, items = Clone_by_family.synth_items layout src in
    check "an ancilla-axis rotation passes a layout without synth-rotations" (same == src && items = []);
    cell := true;
    check "with synth-rotations an ancilla-axis rotation is still refused"
      (match Clone_by_family.synth_items layout src with
       | _ -> false | exception Rotation_synthesis.Unsupported _ -> true));
  print_endline "multi-code synthesis items: an ancilla-axis rotation is retained without the pass, refused with it"

let () =
  (* L4's unit-local memo must never reuse membership across changed contexts.
     Use the real operand selector and membership prover, including refusals. *)
  let make_env () = Lower_passes.selection_env
      { (Rules1.ctx_of_code Code.steane) with Rules1.layout = Some layout } ~gadget:false in
  let env = make_env () in
  let factor qubit : Qppm_ast.pfactor =
    { reg=Qppm_ast.Q; kind=Qppm_ast.X; qubit; sel=None } in
  let data name = function Lower_ir.Data(f,_) -> f.lfam=name | _ -> false in
  let unmapped = function Lower_ir.Unmapped _ -> true | _ -> false in
  let wire = factor (Lit 1) in
  check "memo initial family" (data "Memory" (Lower_select.operand env wire));
  let selector = Some { Qppm_ast.creg=Qppm_ast.C; cidx=Lit 9 } in
  check "memo attaches current axis and selector"
    (match Lower_select.operand env {wire with kind=Qppm_ast.Z; sel=selector} with
     | Lower_ir.Data(f,s) -> f.lfam="Memory" && f.lkind=Qppm_ast.Z && s=selector
     | _ -> false);
  check "repeated membership shares one entry" (Hashtbl.length env.resolution_cache=1);
  check "memo includes embedded absolute offset"
    (data "Processor" (Lower_select.operand {env with wire_off=Lit 1} wire));
  let renamed = List.map (fun (f:Code_layout.family) ->
      {f with name="Other" ^ f.name}) layout in
  check "memo includes changed layout"
    (data "OtherMemory" (Lower_select.operand {env with layout=Some renamed} wire));
  check "a placed environment keeps its own operand map"
    (data "Processor" (Lower_select.operand
      {env with placement=Data_footprint.Placed(List.nth layout 1)} (factor(Lit 2))));
  let symbolic = factor (Var "memo_index") in
  let under facts e = Code_layout.with_facts facts (fun () -> Lower_select.operand e symbolic) in
  check "memo accepts membership justified by current facts"
    (data "Memory" (under [Var "memo_index",Lit 0] env));
  let successes = Hashtbl.length env.resolution_cache in
  check "memo does not retain a success after its facts leave scope"
    (unmapped (Lower_select.operand env symbolic));
  check "membership refusals do not enter the memo"
    (Hashtbl.length env.resolution_cache=successes);
  check "memo uses changed facts for the same symbolic wire"
    (data "Processor" (under [Lit 2,Var "memo_index";Var "memo_index",Lit 2] env));
  let in_loop binders = Lower_select.operand {env with binders} symbolic in
  check "memo uses the active loop bounds"
    (data "Memory" (in_loop ["memo_index",Lit 0,Lit 1]) &&
     data "Processor" (in_loop ["memo_index",Lit 2,Lit 3]));
  check "memo cannot admit a widened loop crossing a family boundary"
    (unmapped (in_loop ["memo_index",Lit 0,Lit 3]));
  check "memo preserves lexical binder order and shadowing"
    (data "Memory" (in_loop ["memo_index",Lit 0,Lit 1;"memo_index",Lit 2,Lit 3]) &&
     data "Processor" (in_loop ["memo_index",Lit 2,Lit 3;"memo_index",Lit 0,Lit 1]));
  check "new units do not inherit resolution entries"
    (Hashtbl.length (make_env ()).resolution_cache=0);
  let raw = factor(Add(Lit 0,Lit 1)) in
  check "distinct raw spelling and changed offset retain their exact mapping"
    (data "Memory" (Lower_select.operand env raw) &&
     data "Processor" (Lower_select.operand {env with wire_off=Lit 1} raw));
  check "a warm index cannot bypass source-index admission"
    (List.for_all (fun unsupported ->
       match Lower_select.operand env (factor(Add(Lit 1,Mul(Lit 0,unsupported)))) with
       | Lower_ir.Bad _ -> true | _ -> false)
       [RecBand(Lit 0,Lit 1,Lit 1);Sum("term",Lit 1,Var "term")]);
  check "a warm index cannot bypass constant-fold overflow refusal"
    (try ignore(Lower_select.operand env
       (factor(Mul(Lit 0,Add(Lit max_int,Lit 1)))));false
     with Gexpr.Refused _ -> true);
  Printf.printf "L4 family-resolution memo: 17 context, refusal and operand controls passed\n%!"

let () =
  let result=Rules1.compile ~layout Code.steane source in
  check "no dropped operations" (result.refusals=[] && drops_lost result.drops=0 && result.unresolved=[]);
  let text=Qec_print.render result.file in
  let parsed=Qec_text_input.parse text in
  check "deterministic text roundtrip" (Qec_print.render parsed=text);
  let fs=Qec_families.admit parsed in
  check "complete disjoint physical footprint" (Qec_families.physical_width fs=Lit 39);
  check "processor follows two seven-qubit memory blocks" ((Qec_families.find fs "Processor").base=Lit 14);
  let first=List.find_map(function MergeOp(t,Some m)->Some(t,m)|_->None) (statements parsed.body) |> Option.get in
  let target,merged=first in
  check "source operands keep different code families" (List.map(fun f->f.lfam) target=["Memory";"Processor"]);
  check "surgery uses maximum participating distance" (merged.mout.hi=Lit 10);
  check "weighted parent checks: (6+24)*5" (List.exists(function
    | Extract(Lit 5,Some s)->fold(Sub(s.edst.hi,s.edst.lo))=Lit 150 | _->false) (statements parsed.body));
  let fields=Machine_decl.required_of_text machine_text in
  let sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text spec_text) Code.steane parsed) in
  check "system data bound retains both widths" (sys.Sys_ast.ftotals.t_data=Lit 39);
  check "both extraction circuits are emitted" (List.for_all(fun name ->
    List.exists(fun g->g.Sys_ast.gname=name) sys.gadgets) ["surfaceRound__Steane";"surfaceRound__Surface"]);
  List.iter(fun text->rejected "invalid layout rejected" (fun()->
    ignore(Code_layout.parse ~declared:[] text)))
    ["A steane d=3 wires=[0,2)\nB surface d=3 wires=[1,3)";
     "A steane d=3 wires=[0,1)\nB surface d=3 wires=[2,3)";
     "A steane d=3 wires=[0,1)\nA surface d=3 wires=[1,3)";
     "LogicalAncilla steane d=3 wires=[0,3)"];
  rejected "layout does not silently resize the source" (fun()->
    ignore(Rules1.compile ~layout Code.steane {source with prog_qubits=Some(Lit 4)}));
  rejected "AST entry point validates mapping ranges" (fun()->
    ignore(Rules1.compile ~layout:[{(List.hd layout) with lo=Lit 1}] Code.steane source));
  rejected "AST entry point refuses an empty mapping" (fun()->
    ignore(Rules1.compile ~layout:[] Code.steane source));
  rejected "a witness is not a family-containment proof" (fun()->
    ignore(Code_layout.resolve layout ~binders:[] (Var "i")));
  rejected "loops crossing family boundaries need specialization" (fun()->
    ignore(Code_layout.resolve layout ~binders:["i",Lit 0,Lit 3] (Var "i")));
  List.iter(fun file->rejected "invalid mapped QEC rejected" (fun()->ignore(Qec_families.admit file)))
    [{parsed with prog_q=Some(Lit 2)};
     {parsed with codes=[Code.steane]};
     {parsed with body=Stmt(Frame[{lfam="Processor";patch=Lit 1;logical=Lit 0;lkind=Qppm_ast.X;bound_depth=0; lsel = None}])};
     {parsed with body=Stmt(Frame[{lfam="Processor";patch=Lit 0;logical=Lit 1;lkind=Qppm_ast.X;bound_depth=0; lsel = None}])}];
  let wrong_width={parsed with body=map_statements(function
    | Extract(r,Some st)->Extract(r,Some{st with edst={st.edst with hi=Add(st.edst.hi,Lit 1)}})
    | s->s) parsed.body} in
  rejected "wrong weighted check workspace refused" (fun()->ignore(Rules2.compile
    ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields ~contracts:(System_contracts.of_text spec_text)
    Code.steane wrong_width));
  let calls_text="code steane d=3\ngadget joint():\n  measure X data[0] Z data[2] -> c[0]\nprogram[q: 3, c: 1]:\n  for 0 <= i < 2:\n    joint()\n" in
  let calls_source=Qppm_parse.parse_file calls_text in
  let calls=Rules1.compile ~layout Code.steane calls_source in
  check "retained fixed-layout gadget compiles" (calls.refusals=[] && calls.unresolved=[]);
  let calls_qec=Qec_text_input.parse(Qec_print.render calls.file) in
  let calls_spec=spec_text ^ "spec joint:\n  resource { qubits: 2000 total, runtime: 1000000000 ns, gates: 8 total, factories: 1 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us }\n" in
  let calls_sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text calls_spec) Code.steane calls_qec) in
  check "retained calls keep the full physical width" (calls_sys.ftotals.t_data=Lit 39);
  let y_text="code steane d=3\nprogram[q: 3, c: 1]:\n  prepare |Y+> -> anc[0]\n  measure Z data[2] Y anc[0] -> c[0]\n" in
  let y=Rules1.compile ~layout Code.steane (Qppm_parse.parse_file y_text) in
  let y_qec=Qec_text_input.parse(Qec_print.render y.file) in
  let y_sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text spec_text) Code.steane y_qec) in
  rejected "generated helper names cannot be shadowed" (fun()->
    let g={grequires=[]; gmagic_in = [];gname="surfaceRound__Steane";gformals=parsed.prog_formals;
      gbody=Skip;gtotals=parsed.ftotals} in
    ignore(Rules2.compile ~m:(Rules2.machine_of_kvs fields) Code.steane
      {parsed with gadgets=[g]}));
  let packed_text="code steane d=3\nprogram[q: 3, c: 1]:\n  measure Y data[0] Z data[1] X data[2] -> c[0]\n" in
  let packed_layout_text="Memory lp2 d=2 wires=[0,2)\nProcessor fivequbit d=3 wires=[2,3)\n" in
  let packed=Rules1.compile ~layout:(Code_layout.parse ~declared:[] packed_layout_text)
    Code.steane (Qppm_parse.parse_file packed_text) in
  let packed_qec=Qec_text_input.parse(Qec_print.render packed.file) in
  check "packed parents are deduplicated with code-specific check widths"
    (List.exists(function Extract(Lit 3,Some s)->fold(Sub(s.edst.hi,s.edst.lo))=Lit 24
      | _->false) (statements packed_qec.body));
  let packed_spec=spec_for
    ["surfaceRound__LP2";"surfaceRound__FiveQubit";"surfaceRoundLogicalAncilla__Steane"] in
  let packed_sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text packed_spec) Code.steane packed_qec) in
  check "packed and non-CSS families keep their actual physical widths"
    (packed_sys.ftotals.t_data=Lit 11);
  let same=Rules1.compile ~layout:(Code_layout.parse ~declared:[]
    "Memory steane d=3 wires=[0,2)\nProcessor steane d=3 wires=[2,3)\n") Code.steane source in
  let same_sys=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text (spec_for
      ["surfaceRound__Steane";"surfaceRoundLogicalAncilla__Steane"])) Code.steane same.file in
  check "same-code named families are also disjoint" (same_sys.ftotals.t_data=Lit 21);
  (* `reset-read` under a layout (2026-10-12): the read qubit's block is of its own family's code.
     ppmc's H on q[2] (three quarters), `measure Z q[2] -> c[0]` and `when c[0]: [frame Z q[0];
     frame X q[2]]` is one transversal X readout of Processor[0], its reset to |0> and the guarded
     body: no surgery; the readout band is the family code's X representative (3 for Steane). *)
  let reset_text =
    let rot k a m = Printf.sprintf
      "  prepare |Y+> -> anc[%d]
  measure %s data[2] Z anc[%d] -> m[%d]
  measure X anc[%d] -> m[%d]
  when m[%d]:
    frame %s data[2]
  when m[%d]:
    frame %s data[2]
"
      a k a m a (m+1) m k (m+1) k in
    "code steane d=3
program[q: 3, c: 1]:
" ^ rot "Z" 0 0 ^ rot "X" 1 2 ^ rot "Z" 2 4
    ^ "  measure Z data[2] -> c[0]
  when c[0]:
    frame Z data[0]
    frame X data[2]
" in
  let reset_layout=Code_layout.parse ~declared:[] "Memory surface d=3 wires=[0,2)
Processor steane d=3 wires=[2,3)
" in
  let reset_source=Qppm_parse.parse_file reset_text in
  let with_reset f =
    Optional_passes.reset_read.cell := true;
    Fun.protect ~finally:(fun () -> Optional_passes.reset_read.cell := false) f in
  let plain=Rules1.compile ~layout:reset_layout Code.steane reset_source in
  check "reset pattern without the pass: surgeries" (List.exists (function MergeOp _ -> true | _ -> false) (statements plain.file.body));
  let reset=with_reset (fun () -> Rules1.compile ~layout:reset_layout Code.steane reset_source) in
  check "reset-read under a layout compiles" (reset.refusals=[] && reset.unresolved=[]);
  let reset_stmts=statements reset.file.body in
  check "reset-read under a layout: no surgery is left" (not (List.exists (function MergeOp _ -> true | _ -> false) reset_stmts));
  check "reset-read under a layout: the X readout of the qubit's own family, at its code's width"
    (List.exists (function
      | MeasLogical (f, b) -> f.lfam="Processor" && f.lkind=Qppm_ast.X && fold (Sub (b.hi, b.lo))=Lit 3
      | _ -> false) reset_stmts);
  check "reset-read under a layout: the block is prepared again in |0>"
    (List.exists (function PrepState (PSZero, PLogical f) -> f.lfam="Processor" | _ -> false) reset_stmts);
  ignore (Qec_families.admit (Qec_text_input.parse (Qec_print.render reset.file)));
  (* the pass chain has the rule too (`Lower_fuse.match_reset`), and prints R1's bytes *)
  let reset_chain=with_reset (fun () ->
    Qec_lowering.compile_with Qec_lowering.Chain ~layout:reset_layout Code.steane reset_source) in
  check "reset-read is the chain's" (with_reset (fun () -> Qec_lowering.lowering_of ~layout:(Some reset_layout)) = Qec_lowering.Chain);
  check "reset-read under a layout: the chain compiles" (reset_chain.refusals=[] && reset_chain.unresolved=[]);
  check "reset-read under a layout: the chain prints R1's bytes"
    (String.equal (Qec_print.render reset_chain.file) (Qec_print.render reset.file));
  (* ── P2 (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3): layouts in the pass chain,
     symbolic family ranges and family-monomorphic shifted calls. ── *)
  check "a layout is routed through the pass chain"
    (Qec_lowering.lowering_of ~layout:(Some layout) = Qec_lowering.Chain);
  (* The test directory: dune runs this from it; the VM harness runs it from the root. *)
  let here = Option.value ~default:"" (List.find_opt (fun prefix ->
    Sys.file_exists (prefix ^ "fixtures/yoked/YokedSurface2D_d3_w4.qec"))
    [ ""; "test/"; "compiler/test/" ]) in
  (* Literal layouts: the chain's bytes are R1's on the authored multicode examples. *)
  List.iter (fun (name, layout_name) ->
    let read file = Artifact_io.read_file (here ^ "../examples/multicode/" ^ file) in
    let src = Qppm_parse.parse_file (read (name ^ ".qppm")) in
    let lay = Code_layout.parse ~declared:src.Qppm_ast.codes_decl (read (layout_name ^ ".layout")) in
    let cname, d = match src.Qppm_ast.code_decl with Some x -> x | None -> ("surface", 3) in
    let code = Code.resolve ~declared:src.Qppm_ast.codes_decl cname d in
    let chain = Qec_print.render (Lower_passes.compile ~layout:lay code src).Rules1.file in
    let r1 = Qec_print.render (Rules1.compile ~layout:lay code src).Rules1.file in
    check ("chain equals R1 on examples/multicode/" ^ name) (chain = r1))
    [ "measurement", "measurement"; "transfer", "transfer"; "streaming", "transfer" ];
  let contains text sub =
    let n = String.length text and m = String.length sub in
    let rec at i = i + m <= n && (String.sub text i m = sub || at (i + 1)) in at 0 in
  let refused_with name sub f =
    match (try f (); None with
      | Code_layout.Invalid m | Qec_families.Invalid m | Rules1.Refuse1 m -> Some m) with
    | Some m when contains m sub -> incr rejection_count
    | Some m -> failwith ("multi-code layout: " ^ name ^ ": unexpected refusal: " ^ m)
    | None -> failwith ("multi-code layout: " ^ name ^ ": accepted") in
  (* A symbolic-width program over two families: Hot, surface d=3, and Cold, the P1 yoked
     fixture (k = 2).  `touch` is called at every Cold wire and calls `inner` at its own
     base, so both are placed in Cold; `hot` is placed in Hot. *)
  let yoked = (Qec_text_input.parse
    (Artifact_io.read_file (here ^ "fixtures/yoked/YokedSurface2D_d3_w4.qec"))).codes in
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let sym_text = "params expBase, top\ncode surface d=3\ngadget inner():\n  measure Z data[0] -> c[0]\n  when c[0]:\n    frame X data[0]\ngadget touch():\n  inner() @ shift(0)\n  measure X data[0] -> c[0]\ngadget hot():\n  measure Z data[0] -> c[0]\nprogram[q: top, c: 1]:\n  for 0 <= i < expBase:\n    hot() @ shift(i)\n  for expBase <= w < top:\n    touch() @ shift(w)\n" in
  let sym_layout_text = "Hot surface d=3 wires=[0, expBase)\nCold YokedSurface2D_d3_w4 d=12 wires=[expBase, top)\n" in
  let sym_src = { (Qppm_parse.parse_file sym_text) with Qppm_ast.codes_decl = yoked } in
  let sym_layout = Code_layout.parse ~declared:yoked sym_layout_text in
  check "symbolic endpoints parse"
    (List.map (fun (f : Code_layout.family) -> f.lo, f.hi) sym_layout
     = [ Lit 0, Var "expBase"; Var "expBase", Var "top" ]);
  check "a symbolic layout is routed through the pass chain"
    (Qec_lowering.lowering_of ~layout:(Some sym_layout) = Qec_lowering.Chain);
  let placements = Data_footprint.assign sym_layout sym_src.gadgets sym_src.prog_body in
  let placed_in name family = match placements name with
    | Data_footprint.Placed f -> f.Code_layout.name = family | _ -> false in
  check "touch and the gadget it calls at its own base are placed in Cold"
    (placed_in "touch" "Cold" && placed_in "inner" "Cold");
  check "hot is placed in Hot" (placed_in "hot" "Hot");
  check "the footprint of touch is its one local wire, through inner"
    (match Data_footprint.footprint (Data_footprint.table sym_src.gadgets) "touch" with
     | Data_footprint.Known [ t ] -> t.Code_layout.tlo = Lit 0 && t.thi = Lit 0
     | _ -> false);
  let sym = Lower_passes.compile ~layout:sym_layout surface sym_src in
  check "the symbolic layout compiles without drops"
    (sym.refusals = [] && drops_lost sym.drops = 0 && sym.unresolved = []);
  let sym_out = Qec_print.render sym.file in
  let sym_qec = Qec_text_input.parse sym_out in
  check "symbolic QEC text round trip" (Qec_print.render sym_qec = sym_out);
  let sfs = Qec_families.admit ~allow_default:false sym_qec in
  check "Hot holds expBase blocks" (Code_layout.same (Qec_families.find sfs "Hot").count (Var "expBase"));
  check "Cold holds (top - expBase + 1)/2 blocks (k = 2)"
    (Code_layout.same (Qec_families.find sfs "Cold").count
       (Div (Add (Sub (Var "top", Var "expBase"), Lit 1), Lit 2)));
  let gadget name = List.find (fun g -> g.gname = name) sym_qec.gadgets in
  let factors_of name = List.concat_map Qec_operand_families.factors (statements (gadget name).gbody) in
  let local = Sub (Var data_base_formal, Var "expBase") in
  check "a placed gadget maps its wires by Cold from its data base and Cold's global LO"
    (List.exists (fun (f : lfactor) -> f.lfam = "Cold"
       && Code_layout.same f.patch (Div (local, Lit 2)) && Code_layout.same f.logical (Mod (local, Lit 2)))
       (factors_of "touch" @ factors_of "inner"));
  check "a gadget placed in Hot maps by Hot (k = 1)"
    (List.exists (fun (f : lfactor) -> f.lfam = "Hot"
       && Code_layout.same f.patch (Sub (Var data_base_formal, Lit 0)) && f.logical = Lit 0) (factors_of "hot"));
  let rec calls = function
    | Call (name, args) -> [ name, args ]
    | Seq (a, b) -> calls a @ calls b
    | ForRange (_, _, _, b) | Guard (_, b) -> calls b
    | _ -> [] in
  check "the call passes the Cold wire as the callee's data base"
    (List.exists (fun (name, args) -> name = "touch" && List.hd args = Var "w") (calls sym_qec.body));
  check "the gadget keeps the global family binding"
    (List.exists (function FFam (_, count, "Cold") -> Code_layout.same count (Qec_families.find sfs "Cold").count
       | _ -> false) (gadget "touch").gformals);
  check "an unprovable nonempty range is an obligation, not a refusal"
    (List.mem "layout: family Hot is nonempty: 0 < expBase" !Code_layout.obligations);
  (* Refusals of symbolic layouts and placed calls. *)
  let program body width = { (Qppm_parse.parse_file
    ("params top\ncode surface d=3\ngadget pair():\n  measure Z data[0] Z data[1] -> c[0]\ngadget single():\n  measure Z data[0] -> c[0]\nprogram[q: " ^ width ^ ", c: 1]:\n" ^ body)) with Qppm_ast.codes_decl = yoked } in
  let two = Code_layout.parse ~declared:yoked
    "Hot surface d=3 wires=[0, 4)\nCold YokedSurface2D_d3_w4 d=12 wires=[4, top + 8)\n" in
  refused_with "a call whose footprint straddles two families" "straddles two code families"
    (fun () -> ignore (Lower_passes.compile ~layout:two surface (program "  pair() @ shift(3)\n" "top + 8")));
  (* 2026-10-04: a gadget two families need used to be refused ("would be compiled for two code
     families"); it is now cloned, one copy per family (Clone_by_family), and lowers *)
  (let r = Lower_passes.compile ~layout:two surface
       (program "  single() @ shift(1)\n  single() @ shift(5)\n" "top + 8") in
   check "a gadget placed in two families is cloned and lowers"
     (r.Rules1.refusals = [] && r.unresolved = []
      && List.exists (fun (g : Qec_ast.gadget) -> g.gname = "single__Hot") r.Rules1.file.gadgets
      && List.exists (fun (g : Qec_ast.gadget) -> g.gname = "single__Cold") r.Rules1.file.gadgets));
  refused_with "a call outside every family" "not provably inside one code family"
    (fun () -> ignore (Lower_passes.compile ~layout:two surface (program "  single() @ shift(top + 8)\n" "top + 8")));
  refused_with "a symbolic width that is not the last HI" "program logical width must equal"
    (fun () -> ignore (Lower_passes.compile ~layout:two surface (program "  single() @ shift(5)\n" "top + 7")));
  refused_with "an endpoint naming no program parameter" "not a declared program parameter"
    (fun () -> ignore (Lower_passes.compile ~layout:(Code_layout.parse ~declared:yoked
       "Hot surface d=3 wires=[0, 4)\nCold YokedSurface2D_d3_w4 d=12 wires=[4, top + 8 + n)\n") surface
       (program "  single() @ shift(5)\n" "top + 8")));
  refused_with "symbolic ranges must be contiguous" "contiguous"
    (fun () -> ignore (Code_layout.parse ~declared:yoked
       "Hot surface d=3 wires=[0, top)\nCold YokedSurface2D_d3_w4 d=12 wires=[top + 1, top + 8)\n"));
  refused_with "R1 still refuses shifted calls under a layout" "shifted calls need specialization"
    (fun () -> ignore (Rules1.compile ~layout:two surface (program "  single() @ shift(5)\n" "top + 8")));
  (* ── 2026-10-03: the layout analysis reads `requires` conjuncts as facts ──
     Hot = [0, n), Cold = [n, top).  Wire n + 1 is in Cold only if n + 2 <= top. *)
  let facts_layout = Code_layout.parse ~declared:yoked
    "Hot surface d=3 wires=[0, n)\nCold YokedSurface2D_d3_w4 d=12 wires=[n, top)\n" in
  let facts_src body = { (Qppm_parse.parse_file
    ("params n, top, m\ncode surface d=3\n" ^ (if String.sub body 2 1 = "g" then "gadget g():\n  measure Z data[n + 1] -> c[0]\n" else "") ^ (if String.length body > 4 && String.sub body 2 2 = "lp" then "gadget lp():\n  for 0 <= b < m:\n    measure Z data[n + b + 1] -> c[0]\n" else "") ^ (if String.sub body 2 2 = "h(" then "gadget h(a):\n  measure Z data[n + a + 1] -> c[0]\n" else "") ^ (if String.sub body 2 2 = "k(" then "gadget k(m):\n  measure Z data[n + m + 1] -> c[0]\n" else "") ^ (if String.length body > 5 && String.sub body 2 3 = "one" then "gadget one():\n  measure Z data[0] -> c[0]\n" else "") ^ "program[q: top, c: 1]:\n" ^ body))
    with Qppm_ast.codes_decl = yoked } in
  let formals_of = function "h" -> [ "a" ] | "k" -> [ "m" ] | _ -> [] in
  let with_requires specs f =
    Code_layout.requires_source := Code_layout.requires_hook ~params:[ "n"; "top"; "m" ] ~formals_of
      ~bind:[] (Requires.of_qppm_text specs);
    Fun.protect ~finally:(fun () -> Code_layout.requires_source := (fun _ -> [])) f in
  let compile_facts body = Lower_passes.compile ~layout:facts_layout surface (facts_src body) in
  let and_ = " \xe2\x88\xa7 " in
  refused_with "a symbolic wire's family needs a fact: none stated" "cannot establish a single code family"
    (fun () -> ignore (compile_facts "  g()\n"));
  with_requires "spec g:\n  requires n + 2 <= top\n" (fun () ->
    let r = compile_facts "  g()\n" in
    check "a gadget's own requires decides its wire's family"
      (r.Rules1.refusals = [] && r.unresolved = [] &&
       List.exists (fun (g : Qec_ast.gadget) -> g.gname = "g" && List.exists (fun (f : lfactor) -> f.lfam = "Cold")
         (List.concat_map Qec_operand_families.factors (statements g.gbody))) r.Rules1.file.gadgets));
  with_requires "spec g:\n  requires n + 1 <= top\n" (fun () ->
    refused_with "a requires that does not imply membership still refuses" "cannot establish a single code family"
      (fun () -> ignore (compile_facts "  g()\n")));
  (* facts combine, with multiplicity: n + 2 <= a and 2a + 1 <= top give n + 2 <= top *)
  with_requires ("spec g:\n  requires n + 2 <= a" ^ and_ ^ "2 * a + 1 <= top\n") (fun () ->
    check "facts combine with multiplicity" ((compile_facts "  g()\n").Rules1.refusals = []));
  (* one fact short of a chain still refuses: nothing links b to top *)
  with_requires ("spec g:\n  requires n + 2 <= a" ^ and_ ^ "a <= b\n") (fun () ->
    refused_with "an incomplete chain still refuses" "cannot establish a single code family"
      (fun () -> ignore (compile_facts "  g()\n")));
  with_requires ("spec g:\n  requires n + 2 <= a" ^ and_ ^ "a <= b" ^ and_ ^ "b + 0 <= top\n") (fun () ->
    check "chained facts decide the family" ((compile_facts "  g()\n").Rules1.refusals = []));
  (* a fact of the PROGRAM decides a shifted call's family *)
  refused_with "a shifted call's family needs a fact: none stated" "not provably inside one code family"
    (fun () -> ignore (compile_facts "  one() @ shift(n + 1)\n"));
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
    let src = facts_src "  one() @ shift(n + 1)\n" in
    let placed = Data_footprint.assign facts_layout src.gadgets src.prog_body in
    check "the program's requires places a shifted call's callee in Cold"
      (match placed "one" with Data_footprint.Placed f -> f.Code_layout.name = "Cold" | _ -> false));
  with_requires "spec program:\n  requires n + 1 <= top\n" (fun () ->
    refused_with "a program requires that does not imply membership still refuses" "not provably inside one code family"
      (fun () -> ignore (compile_facts "  one() @ shift(n + 1)\n")));
  (* the loop bound's name in the fact: the binder b < m is eliminated as b = t, t + 1 = m *)
  with_requires "spec lp:\n  requires n + m + 1 <= top\n" (fun () ->
    check "a loop-bounded wire is decided under a fact over the bound" ((compile_facts "  lp()\n").Rules1.refusals = []));
  with_requires "spec lp:\n  requires n + m <= top\n" (fun () ->
    refused_with "a fact one short of the loop's last wire still refuses" "cannot establish a single code family"
      (fun () -> ignore (compile_facts "  lp()\n")));
  (* OWNER DECISION 2026-10-03: global-only conjuncts of the program's requires reach every gadget *)
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
    let r = compile_facts "  g()\n" in
    check "a global-only program fact decides a gadget's wire (the gadget has no requires)"
      (r.Rules1.refusals = [] && List.exists (fun (g : Qec_ast.gadget) -> g.gname = "g" && List.exists (fun (f : lfactor) -> f.lfam = "Cold")
         (List.concat_map Qec_operand_families.factors (statements g.gbody))) r.Rules1.file.gadgets));
  with_requires "spec program:\n  requires n + m + 1 <= top\n" (fun () ->
    check "a global-only program fact decides a loop-bounded gadget wire"
      ((compile_facts "  lp()\n").Rules1.refusals = []);
    refused_with "a program fact naming a gadget formal (shadowing the global m) is not exported" "cannot establish a single code family"
      (fun () -> ignore (compile_facts "  k(0)\n")));
  with_requires "spec program:\n  requires n + a + 1 <= top\n" (fun () ->
    refused_with "a program fact naming a local (not a parameter) is not exported" "cannot establish a single code family"
      (fun () -> ignore (compile_facts "  h(0)\n")));
  (* ── 2026-10-04: path-sensitive bounds.  A loop bound with a conditional (`min`) is proved by
     cases on its condition, each case adding the branch condition as a fact. ── *)
  let path_layout = Code_layout.parse ~declared:yoked
    "Hot surface d=3 wires=[0, 8)\nCold YokedSurface2D_d3_w4 d=12 wires=[8, 20)\nHot2 surface d=3 wires=[20, 43)\n" in
  let path_src body = { (Qppm_parse.parse_file ("code surface d=3\ngadget gl():\n" ^ body ^ "program[q: 43, c: 1]:\n  gl()\n"))
    with Qppm_ast.codes_decl = yoked } in
  let path_factors body =
    let r = Lower_passes.compile ~layout:path_layout surface (path_src body) in
    check "a path-sensitive loop lowers without drops" (r.Rules1.refusals = [] && r.unresolved = [] && drops_lost r.drops = 0);
    List.concat_map (fun (g : Qec_ast.gadget) -> List.map (fun (f : lfactor) -> f.lfam)
      (List.concat_map Qec_operand_families.factors (statements g.gbody))) r.Rules1.file.gadgets in
  (* wire 40 + i, i < min(3, 12 - 3j), j < 4: the largest i is 2 (j <= 3), so 42 < 43 *)
  let min_loop wire = "  for 0 <= j < 4:\n    for 0 <= i < (if 3 < 12-j*3 then 3 else 12-j*3):\n      measure Z data[" ^ wire ^ "] -> c[0]\n" in
  check "a min-bounded loop's wire is placed in Hot2 by cases on the min"
    (List.mem "Hot2" (path_factors (min_loop "40+i")));
  refused_with "one wire further the min-bounded loop leaves Hot2" "crosses a family boundary"
    (fun () -> ignore (Lower_passes.compile ~layout:path_layout surface (path_src (min_loop "41+i"))));
  (* correlated binders: 8 + 3j + i < 8 + 12 only because i < min(3, 12 - 3j) *)
  check "correlated binders: the cold wires 8 + 3j + i stay in Cold"
    (List.mem "Cold" (path_factors (min_loop "8+3*j+i")));
  refused_with "the same correlated wires one higher leave Cold" "crosses a family boundary"
    (fun () -> ignore (Lower_passes.compile ~layout:path_layout surface (path_src (min_loop "9+3*j+i"))));
  (* Quotient-zero predicates and their complements select exactly one wire.
     Membership must hold in every arm, not merely at a chosen witness. *)
  let quotient_wire last =
    "(1-(1-7/(i+1)))*20 + ((1-7/(i+1))-(1-13/(i+1)))*21 + (1-13/(i+1))*" ^ last in
  let quotient_body last =
    "  for 0 <= i < 17:\n    frame Z data[" ^ quotient_wire last ^ "]\n" in
  check "quotient-selected wires share one code family"
    (List.mem "Hot2" (path_factors (quotient_body "22")));
  refused_with "a quotient-selected arm in another family is refused" "cannot establish a single code family"
    (fun () -> ignore (Lower_passes.compile ~layout:path_layout surface (path_src (quotient_body "19"))));
  (* ── 2026-10-04: a bound the program's requires states, not the naturals *)
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
    check "a program fact still decides a wire (control)" ((compile_facts "  g()\n").Rules1.refusals = []));
  (* ── 2026-10-04: requires_hook survives a conjunct that overflows the naturals once bound ── *)
  let hook_specs = Requires.of_qppm_text
    "spec g:\n  requires n + 2 <= top \xe2\x88\xa7 1 < 2^e \xe2\x88\xa7 n + w <= top\n" in
  let hooked = Code_layout.requires_hook ~gadget_bind:(function "g" -> [ "w", Lit 3 ] | _ -> [])
    ~params:[ "n"; "top"; "e"; "w" ] ~formals_of:(function "g" -> [ "w" ] | _ -> [])
    ~bind:[ "e", Lit 1100 ] hook_specs (Some "g") in
  check "an overflowing conjunct (2^1100) is dropped, the others kept"
    (List.map Requires.clause_text hooked = [ "n + 2 \xe2\x89\xa4 top"; "n + 3 \xe2\x89\xa4 top" ]);
  (* ── 2026-10-04: a gadget over its own formals is placed by its unshifted call sites ── *)
  let site_src text = { (Qppm_parse.parse_file ("params n, top, m\ncode surface d=3\n" ^ text)) with Qppm_ast.codes_decl = yoked } in
  let site_assign text =
    let src = site_src text in
    Data_footprint.assign facts_layout src.gadgets src.prog_body in
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
    let placed_cold name p = (match p name with Data_footprint.Placed f -> f.Code_layout.name = "Cold" | _ -> false) in
    let by_site = site_assign "gadget h(a):\n  measure Z data[a] -> c[0]\nprogram[q: top, c: 1]:\n  h(n + 1) @ id()\n" in
    check "a gadget whose wire is its formal is placed by its one unshifted call site" (placed_cold "h" by_site);
    let two_sites = site_assign "gadget h(a):\n  measure Z data[a] -> c[0]\nprogram[q: top, c: 1]:\n  h(n + 1) @ id()\n  h(0) @ id()\n" in
    check "two unshifted sites in two families leave it Global (the operand refusal stays)"
      (two_sites "h" = Data_footprint.Global);
    let absolute = site_assign "gadget h():\n  measure Z data[n + 1] -> c[0]\nprogram[q: top, c: 1]:\n  h() @ id()\n" in
    check "a gadget that places its own wires stays Global" (absolute "h" = Data_footprint.Global);
    let dead = site_assign "gadget h(a):\n  measure Z data[a] -> c[0]\ngadget dead():\n  h(0) @ id()\nprogram[q: top, c: 1]:\n  h(n + 1) @ id()\n" in
    check "a call in a gadget nothing reaches does not constrain the placement" (placed_cold "h" dead));
  (* -- 2026-10-04: a gadget two families need is cloned, one copy per family (Clone_by_family) -- *)
  let clone_layout = Code_layout.parse ~declared:yoked
    "Hot surface d=3 wires=[0, 4)\nCold YokedSurface2D_d3_w4 d=12 wires=[4, 8)\n" in
  let g_h = "gadget h(a):
  measure Z data[a] -> c[0]
" and g_outer = "gadget outer(a):
  h(a) @ id()
"
  and g_pair = "gadget span(a):
  for 0 <= i < 3:
    measure Z data[a+i] -> c[0]
" in
  let clone_src ?(gadgets = g_h) body = { (Qppm_parse.parse_file ("code surface d=3
" ^ gadgets ^
    "program[q: 8, c: 1]:
" ^ body)) with Qppm_ast.codes_decl = yoked } in
  let cloned_of ?gadgets body = Clone_by_family.apply clone_layout (clone_src ?gadgets body) in
  let names (f : Qppm_ast.qppm_file) = List.map (fun (g : Qppm_ast.gadget) -> g.gname) f.gadgets in
  let one_family = clone_src "  h(1) @ id()\n  h(2) @ id()\n" in
  check "one family per gadget: the source comes back physically unchanged (byte-identical output)"
    (fst (Clone_by_family.apply clone_layout one_family) == one_family && snd (Clone_by_family.apply clone_layout one_family) = []);
  let two, log2 = cloned_of "  h(1) @ id()\n  h(5) @ id()\n" in
  check "a gadget called from two families is cloned once per family"
    (List.mem "h__Hot" (names two) && List.mem "h__Cold" (names two) && log2 <> []);
  check "the clones are renamed legally (letters, digits, underscore)"
    (List.for_all (fun n -> String.for_all (function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false) n) (names two));
  check "a copy has its source's requires facts" (Code_layout.origin_of "h__Cold" = "h");
  let r = Lower_passes.compile ~layout:clone_layout surface (clone_src "  h(1) @ id()\n  h(5) @ id()\n") in
  check "the cloned program lowers without drops" (r.Rules1.refusals = [] && r.unresolved = [] && drops_lost r.drops = 0);
  let fam_of name = List.concat_map (fun (g : Qec_ast.gadget) -> if g.gname = name then
      List.map (fun (f : lfactor) -> f.lfam) (List.concat_map Qec_operand_families.factors (statements g.gbody)) else [])
      r.Rules1.file.gadgets in
  check "each copy is placed in its own family"
    (List.sort_uniq compare (fam_of "h__Hot") = [ "Hot" ] && List.sort_uniq compare (fam_of "h__Cold") = [ "Cold" ]);
  let clone_text = Qec_print.render r.Rules1.file in
  check "the cloned program's .qec round trips" (Qec_print.render (Qec_text_input.parse clone_text) = clone_text);
  (* callees follow: outer calls h, each copy of outer calls its own copy of h *)
  let chain, _ = cloned_of ~gadgets:(g_h ^ g_outer) "  outer(1) @ id()\n  outer(5) @ id()\n" in
  check "the callee of a cloned gadget is cloned in turn"
    (List.for_all (fun n -> List.mem n (names chain)) [ "outer__Hot"; "outer__Cold"; "h__Hot"; "h__Cold" ]);
  (match List.find_opt (fun (g : Qppm_ast.gadget) -> g.gname = "outer__Cold") chain.gadgets with
   | Some g -> check "outer__Cold calls h__Cold" (match Lower_desugar.desugar g.gbody with
       | Qppm_ast.Call ("h__Cold", _, _) -> true | _ -> false)
   | None -> check "outer__Cold exists" false);
  let rc = Lower_passes.compile ~layout:clone_layout surface (clone_src ~gadgets:(g_h ^ g_outer) "  outer(1) @ id()\n  outer(5) @ id()\n") in
  check "the chain lowers without drops" (rc.Rules1.refusals = [] && rc.unresolved = [] && drops_lost rc.drops = 0);
  (* a loop whose wires straddle two families inside ONE call is not cloned and is still refused *)
  let straddle, slog = cloned_of ~gadgets:g_pair "  span(2) @ id()\n" in
  check "a straddling call gets no clone (and a gadget whose operands each place themselves needs none)" (not (List.exists (fun n -> String.length n > 4 && String.sub n 0 4 = "pair" && n <> "pair") (names straddle)) && slog = []);
  (* facts of a gadget's formals at its call sites: pair(1, 5) puts a in Hot and b in Cold at its only site, so
     each operand of the gadget places itself *)
  (let pair_src = clone_src ~gadgets:("gadget pair(a, b):\n  measure Z data[a] Z data[b] -> c[0]\n") "  pair(1, 5) @ id()\n" in
   let rp = Lower_passes.compile ~layout:clone_layout surface pair_src in
   check "site facts place each operand of a gadget over its formals (a in Hot, b in Cold)"
     (rp.Rules1.refusals = [] && (let fams = List.concat_map (fun (g : Qec_ast.gadget) -> if g.gname = "pair" then
        List.map (fun (f : lfactor) -> f.lfam) (List.concat_map Qec_operand_families.factors (statements g.gbody)) else [])
        rp.Rules1.file.gadgets in List.mem "Hot" fams && List.mem "Cold" fams)));
  refused_with "a call whose wires straddle two families is still refused" "cannot establish a single code family"
    (fun () -> ignore (Lower_passes.compile ~layout:clone_layout surface (clone_src ~gadgets:g_pair "  span(2) @ id()\n")));
  let cascade = "gadget cascade(count, cb, tb):\n  for 0 <= i < count:\n    measure Z data[cb+i] Z data[tb+i] -> c[0]\n" in
  let cascade_src body = clone_src ~gadgets:cascade body in
  let safe_cascade = cascade_src "  cascade(2, 0, 4) @ id()\n" in
  Site_facts.compute clone_layout safe_cascade;
  check "a trip-only formal proposes a base-plus-bound fact checked at its call site"
    (List.mem (Add(Var "cb", Var "count"), Lit 4) (Site_facts.facts_of "cascade"));
  let cascaded = Lower_passes.compile ~layout:clone_layout surface safe_cascade in
  let cascade_families = List.concat_map (fun (g : Qec_ast.gadget) ->
    if g.gname <> "cascade" then [] else List.map (fun (f : lfactor) -> f.lfam)
      (List.concat_map Qec_operand_families.factors (statements g.gbody))) cascaded.Rules1.file.gadgets in
  check "bounded cross-bank loops retain each operand's actual family"
    (cascaded.Rules1.refusals=[] && cascaded.unresolved=[] && drops_lost cascaded.drops=0 &&
     List.sort_uniq compare cascade_families=["Cold";"Hot"]);
  refused_with "endpoint candidates do not admit a span one wire past its family" "cannot establish a single code family"
    (fun () -> ignore (Lower_passes.compile ~layout:clone_layout surface
      (cascade_src "  cascade(3, 2, 4) @ id()\n")));
  refused_with "endpoint candidates must hold at every incompatible reachable site" "cannot establish a single code family"
    (fun () -> ignore (Lower_passes.compile ~layout:clone_layout surface
      (cascade_src "  cascade(2, 0, 4) @ id()\n  cascade(2, 4, 0) @ id()\n")));
  let global_span = "gadget globalSpan(count):\n  for 0 <= i < count:\n    measure Z data[n+i] -> c[0]\n" in
  let global_src extra body = site_src (global_span ^ extra ^
    "program[q: top, c: 1]:\n" ^ body) in
  let global_endpoint = fold(Add(Add(Var "n",Sub(Var "count",Lit 1)),Lit 1)),Var "top" in
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
    let src=global_src "" "  globalSpan(2) @ id()\n" in
    Site_facts.compute facts_layout src;
    check "global bank base plus trip-only formal yields a proved endpoint fact"
      (List.mem global_endpoint (Site_facts.facts_of "globalSpan"));
    let lowered=Lower_passes.compile ~layout:facts_layout surface src in
    let families=List.concat_map (fun (g : Qec_ast.gadget) ->
      if g.gname<>"globalSpan" then [] else List.map(fun (f : lfactor)->f.lfam)
        (List.concat_map Qec_operand_families.factors (statements g.gbody))) lowered.Rules1.file.gadgets in
    check "a global bank span lowers without inventing a local base formal"
      (lowered.Rules1.refusals=[] && lowered.unresolved=[] && drops_lost lowered.drops=0 &&
       List.sort_uniq compare families=["Cold"]);
    let invalid=global_src "" "  globalSpan(2) @ id()\n  globalSpan(3) @ id()\n" in
    Site_facts.compute facts_layout invalid;
    check "one unproved call removes the global endpoint candidate"
      (not(List.mem global_endpoint (Site_facts.facts_of "globalSpan")));
    refused_with "a global endpoint must hold at every call" "cannot establish a single code family"
      (fun () -> ignore(Lower_passes.compile ~layout:facts_layout surface invalid));
    List.iter(fun (extra,body) ->
      Site_facts.compute facts_layout (global_src extra body);
      check "standalone endpoint discovery refuses a caller-shadowed global"
        (not(List.mem global_endpoint (Site_facts.facts_of "globalSpan"))))
      ["gadget outer(n):\n  globalSpan(2) @ id()\n", "  outer(0) @ id()\n";
       "", "  for 0 <= n < 2:\n    globalSpan(2) @ id()\n"]);
  check "no stale facts after the tests" (!Code_layout.facts = [] && !Code_layout.requires_source None = []);
  (* ── 2026-10-02: unproved layout obligations as executable `requires` conjuncts ── *)
  let has_clause (g : gadget) text = List.exists (fun c -> Requires.clause_text c = text) g.grequires in
  check "the nonempty obligations are carried as `requires` conjuncts of every gadget"
    (sym_qec.gadgets <> [] && List.for_all (fun g -> has_clause g "0 < expBase" && has_clause g "expBase < top") sym_qec.gadgets);
  check "a placed gadget's block index, proved at its call sites, is not carried"
    (List.for_all (fun g -> List.for_all (fun c -> not (contains (Requires.clause_text c) data_base_formal)) g.grequires)
       sym_qec.gadgets);
  let body_text = "params expBase, top\ncode surface d=3\ngadget g():\n  measure Z data[0] -> c[0]\nprogram[q: top, c: 1]:\n  for expBase <= w < top:\n    measure Z data[w] -> c[0]\n  for 0 <= v < expBase:\n    g() @ shift(v)\n" in
  let body_r = Lower_passes.compile ~layout:sym_layout surface
      { (Qppm_parse.parse_file body_text) with Qppm_ast.codes_decl = yoked } in
  let body_out = Qec_print.render body_r.Rules1.file in
  let body_qec = Qec_text_input.parse body_out in
  check "a carried `requires` reprints byte for byte" (Qec_print.render body_qec = body_out);
  let quantified = "(\xe2\x88\x80 w < top . expBase \xe2\x89\xa4 w \xe2\x86\x92 (w - expBase)/2 < (top - expBase + 1)/2)" in
  Printf.printf "program-body block-index obligation carried as: requires %s\n"
    (Requires.to_string (List.hd body_qec.gadgets).grequires);
  check "a program-body block index is carried, quantified over its loop binder"
    (has_clause (List.hd body_qec.gadgets) quantified);
  check "the staged compiler's fact reader keeps the quantified conjunct"
    (List.length (Sysc_lin.quantified_of (List.hd body_qec.gadgets).grequires) = 1);
  let lone = Lower_passes.compile ~layout:sym_layout surface
      { (Qppm_parse.parse_file "params expBase, top\ncode surface d=3\nprogram[q: top, c: 1]:\n  for expBase <= w < top:\n    measure Z data[w] -> c[0]\n")
        with Qppm_ast.codes_decl = yoked } in
  let lone_c = Qec_families.carry_obligations lone.Rules1.file in
  check "a file with no gadget has nowhere to carry the program's obligations: they are returned as lost"
    (lone_c.Qec_families.placed = [] && List.length lone_c.Qec_families.lost = 3);
  (* literal layouts: nothing to carry, so their bytes are unchanged *)
  List.iter (fun (name, layout_name) ->
    let read file = Artifact_io.read_file (here ^ "../examples/multicode/" ^ file) in
    let src = Qppm_parse.parse_file (read (name ^ ".qppm")) in
    let lay = Code_layout.parse ~declared:src.Qppm_ast.codes_decl (read (layout_name ^ ".layout")) in
    let cname, d = match src.Qppm_ast.code_decl with Some x -> x | None -> ("surface", 3) in
    let code = Code.resolve ~declared:src.Qppm_ast.codes_decl cname d in
    let file = (Lower_passes.compile ~layout:lay code src).Rules1.file in
    check ("a literal layout carries no conjunct: " ^ name) (List.for_all (fun g -> g.grequires = []) file.gadgets);
    (* L4's zeroB: every unshifted call the chain prints for a Global callee has data base `0` *)
    let placements = Data_footprint.assign lay src.Qppm_ast.gadgets src.Qppm_ast.prog_body in
    let global_calls = List.filter (fun (n, _) -> placements n = Data_footprint.Global)
        (calls file.body @ List.concat_map (fun g -> calls g.gbody) file.gadgets) in
    Printf.printf "examples/multicode/%s: %d call(s) to Global gadgets, data bases %s\n" name
      (List.length global_calls) (String.concat ", " (List.map (fun (n, a) -> n ^ ":" ^ pp (List.hd a)) global_calls));
    check ("every Global call prints data base 0: " ^ name)
      (List.for_all (fun (_, args) -> List.hd args = Lit 0) global_calls))
    [ "measurement", "measurement"; "transfer", "transfer"; "streaming", "transfer" ];
  (* ── 2026-10-02: a Free gadget calls only Free gadgets (L4 `callAdm`) ── *)
  let lit_two = Code_layout.parse ~declared:yoked
      "Hot surface d=3 wires=[0, 2)\nCold YokedSurface2D_d3_w4 d=12 wires=[2, 6)\n" in
  let free_src = { (Qppm_parse.parse_file
      "params n\ncode surface d=3\ngadget h():\n  prepare |T> -> ancilla[0]\n  measure Z ancilla[0] -> c[0]\ngadget g():\n  h()\ngadget pair():\n  measure Z data[0] Z data[1] -> c[0]\nprogram[q: 6, c: 1]:\n  g() @ shift(2)\n  h()\n  pair()\n")
      with Qppm_ast.codes_decl = yoked } in
  let free_pl = Data_footprint.assign lit_two free_src.Qppm_ast.gadgets free_src.Qppm_ast.prog_body in
  check "a gadget with no data wire called at a nonzero offset is Free" (free_pl "g" = Data_footprint.Free);
  check "a gadget a Free gadget calls is Free too (it was Global: its other site is unshifted)"
    (free_pl "h" = Data_footprint.Free);
  check "a gadget with data wires called unshifted stays Global" (free_pl "pair" = Data_footprint.Global);
  let free_r = Lower_passes.compile ~layout:lit_two surface free_src in
  check "the Free closure compiles" (free_r.Rules1.refusals = [] && drops_lost free_r.Rules1.drops = 0);
  (* the composition disagrees with the callee's own footprint: a call skipped for its arity *)
  let odd = Qppm_parse.parse_file
      "code surface d=3\ngadget h():\n  measure Z data[0] -> c[0]\ngadget g():\n  h(1)\nprogram[q: 6, c: 1]:\n  g() @ shift(2)\n" in
  (match Data_footprint.assign lit_two odd.Qppm_ast.gadgets odd.Qppm_ast.prog_body "g" with
   | Data_footprint.Refused m when contains m "footprint composition disagrees" ->
       Printf.printf "refused as required: %s\n" m; incr rejection_count
   | _ -> failwith "multi-code layout: a Free gadget reaching a gadget with data wires was not refused");
  (* L4 selection itself: a Free unit refuses a call to a non-Free gadget *)
  let free_env = Lower_passes.selection_env ~placements:(fun _ -> Data_footprint.Global)
      ~placement:Data_footprint.Free { (Rules1.ctx_of_code surface) with Rules1.layout = Some lit_two } ~gadget:true in
  (match Lower_select.select free_env (Qppm_ast.Call ("pair", [], Qppm_ast.MapId)) with
   | Lower_ir.Stop m when contains m "(Free) may call only" -> incr rejection_count
   | _ -> failwith "multi-code layout: L4 admitted a call from a Free unit to a Global gadget");
  (* ── 2026-10-02: an unshifted Global call needs an offset L4's zeroB recognises ── *)
  let zero_src placement = { (Qppm_parse.parse_file
      ("params n\ncode surface d=3\ngadget pair():\n  measure Z data[0] Z data[1] -> c[0]\nprogram[q: 6, c: 1]:\n  pair()"
       ^ placement ^ "\n")) with Qppm_ast.codes_decl = yoked } in
  List.iter (fun placement ->
    let r = Lower_passes.compile ~layout:lit_two surface (zero_src placement) in
    check ("a zeroB offset compiles and prints data base 0:" ^ placement)
      (r.Rules1.refusals = [] && List.exists (fun (n, a) -> n = "pair" && List.hd a = Lit 0) (calls r.Rules1.file.body)))
    [ ""; " @ id()"; " @ shift(0)"; " @ shift(0*n)" ];
  refused_with "an offset that folds to 0 but is not zeroB" "not a syntactic zero"
    (fun () -> ignore (Lower_passes.compile ~layout:lit_two surface (zero_src " @ shift(n - n)")));
  if Array.length Sys.argv=2 then begin
    let path suffix=Filename.concat Sys.argv.(1) ("mixed" ^ suffix) in
    List.iter(fun(suffix,contents)->Artifact_io.write_file (path suffix) contents)
      [".qppm",source_text;".layout",layout_text;".qec",text;
       ".machine",machine_text;".sysspec",spec_text;".sysprog",canon(fun()->Sys_ast.render sys)];
    List.iter(fun(name,qppm,qec,spec,sys)->
      List.iter(fun(ext,contents)->Artifact_io.write_file
        (Filename.concat Sys.argv.(1) (name ^ ext)) contents)
        [".qppm",qppm;".qec",Qec_print.render qec;".layout",layout_text;
         ".machine",machine_text;".sysspec",spec;".sysprog",canon(fun()->Sys_ast.render sys)])
      ["calls",calls_text,calls_qec,calls_spec,calls_sys;"prepared",y_text,y_qec,spec_text,y_sys]
    ; List.iter(fun(ext,contents)->Artifact_io.write_file
        (Filename.concat Sys.argv.(1) ("packed" ^ ext)) contents)
        [".qppm",packed_text;".qec",Qec_print.render packed_qec;".layout",packed_layout_text;
         ".machine",machine_text;".sysspec",packed_spec;".sysprog",canon(fun()->Sys_ast.render packed_sys)]
  end;
  Printf.printf "Multi-code layout: PPM -> typed QEC -> SysProg; mixed widths/checks/distances, packed/non-CSS and same-code families, loops, conditional frames, retained calls, encoded preparation, chain = R1 on literal layouts, symbolic ranges with placed calls and %d refusal controls passed\n" !rejection_count


(* A call-only wrapper remains in both literal-empty runway directions. Its
   wire bounds are proved at all sites, without deleting source effects. *)
let () =
  let saved_requires= !Code_layout.requires_source and saved_site= !Code_layout.site_facts
    and saved_facts= !Code_layout.facts in
  Fun.protect ~finally:(fun()->Code_layout.requires_source:=saved_requires;
    Code_layout.site_facts:=saved_site; Code_layout.facts:=saved_facts) @@ fun()->
  Code_layout.requires_source:=(fun _->[]); Code_layout.facts:=[];
  let layout=Code_layout.parse ~declared:[] "Data surface d=3 wires=[0,4)\n" in
  let code=Code.resolve ~declared:[] "surface" 3 in
  let source gap extra = Qppm_parse.parse_file (
    "params bits, base\ncode surface d=3\ngadget leaf(q):\n  measure Z data[q] -> c[0]\n" ^
    "gadget wrapper(b):\n  leaf(b) @ id()\n" ^
    "gadget runway(n, sep, b):\n  for 0 <= p < (n+sep-1)/sep-1:\n    wrapper(b+p) @ id()\n" ^
    "gadget reverse(n, sep, b):\n  for (n+sep-1)/sep-1 > p >= 0:\n    wrapper(b+p) @ id()\n" ^
    "program[q: 4, c: 1]:\n  leaf(0) @ shift(1)\n  runway(bits," ^ gap ^ ",base) @ id()\n" ^
    "  reverse(bits," ^ gap ^ ",base) @ id()\n" ^ extra) in
  let specialized source=fst(Qppm_specialize.apply ~bindings:["bits",2048] source) in
  let good=specialized(source "bits" "") in
  let original=good and effects=Qppm_effects.infer good.gadgets in
  let gadget file name=List.find(fun(g:Qppm_ast.gadget)->g.gname=name)file.Qppm_ast.gadgets in
  check "specialization retains empty forward runway body"
    (match (gadget good "runway").gbody with Qppm_ast.ForRange(_,lo,hi,b)->
      fold(of_gexpr lo)=Lit 0 && fold(of_gexpr hi)=Lit 0 && b<>Qppm_ast.Nop | _->false);
  check "specialization retains empty reverse runway body"
    (match (gadget good "reverse").gbody with Qppm_ast.ForRangeDown(_,hi,b)->
      fold(of_gexpr hi)=Lit 0 && b<>Qppm_ast.Nop | _->false);
  Site_facts.compute layout good;
  check "empty sites prove call-only wrapper endpoint"
    (Site_facts.facts_of "wrapper" <> []);
  let result=Lower_passes.compile ~layout code good in
  check "empty forward/backward wrappers no longer poison the live shared leaf"
    (result.refusals=[] && result.unresolved=[] && drops_lost result.drops=0);
  check "inference preserves source loops and all record/port effects"
    (good=original && Qppm_effects.infer good.gadgets=effects);
  List.iter(fun(label,bad)->
    Site_facts.compute layout bad;
    check (label ^ ": no unproved wrapper bound") (Site_facts.facts_of "wrapper"=[]);
    rejected label (fun()->ignore(Lower_passes.compile ~layout code bad)))
    ["a nonempty runway still needs placement",specialized(source "1024" "");
     "an additional live unbounded site still needs placement",specialized(source "bits" "  wrapper(base) @ id()\n")];
  Site_facts.compute layout {good with prog_body=None};
  check "libraries infer no call-site facts" (Site_facts.facts_of "wrapper"=[]);
  Site_facts.compute layout {good with prog_body=Some Qppm_ast.Nop};
  check "unreachable wrappers infer no call-site facts" (Site_facts.facts_of "wrapper"=[]);
  let malformed=Qppm_parse.parse_file
    "code surface d=3\ngadget leaf(q):\n  measure Z data[q] -> c[0]\ngadget wrapper(b):\n  leaf(b)\nprogram[q: 4, c: 1]:\n  for 0 <= i < 0:\n    wrapper()\n" in
  Site_facts.compute layout malformed;
  check "empty trips do not waive call arity" (Site_facts.facts_of "wrapper"=[]);
  let captured=Qppm_parse.parse_file
    "params ambient\ncode surface d=3\ngadget leaf(q):\n  measure Z data[q] -> c[0]\ngadget wrapper(b):\n  leaf(b+ambient)\ngadget caller(ambient):\n  for 0 <= i < 0:\n    wrapper(0)\nprogram[q: 4, c: 1]:\n  caller(3)\n" in
  Site_facts.compute layout captured;
  check "empty trips do not waive endpoint ambient-name capture"
    (not(List.exists(fun(a,b)->mentions "ambient" a || mentions "ambient" b)
      (Site_facts.facts_of "wrapper")));
  let recursive=Qppm_parse.parse_file
    "code surface d=3\ngadget leaf(q):\n  measure Z data[q] -> c[0]\ngadget wrapper(b):\n  leaf(b)\n  wrapper(b+1)\nprogram[q: 4, c: 1]:\n  for 0 <= i < 0:\n    wrapper(i)\n" in
  check "recursive changing-argument footprint is unknown"
    (match Data_footprint.footprint (Data_footprint.table recursive.gadgets) "wrapper" with
     | Data_footprint.Unknown _->true | _->false);
  Site_facts.compute layout recursive;
  check "unknown footprint supplies no wrapper candidates" (Site_facts.facts_of "wrapper"=[]);
  let ranged=Qppm_parse.parse_file
    "params base, width\ncode surface d=3\ngadget leaf(q):\n  measure Z data[q] -> c[0]\ngadget wrapper(b,w):\n  for 0 <= j < w:\n    leaf(b+j)\nprogram[q: 4, c: 1]:\n  for 0 <= i < 0:\n    wrapper(base,width)\n" in
  let terms=match Data_footprint.footprint (Data_footprint.table ranged.gadgets) "wrapper" with
    | Data_footprint.Known terms->terms | Data_footprint.Unknown why->failwith why in
  check "transitive wrapper footprint has largest-trip equations"
    (List.exists(fun term->term.Code_layout.eqs<>[])terms);
  Site_facts.compute layout ranged;
  let facts=Site_facts.facts_of "wrapper" in
  check "plain endpoint proposes a proved transitive range bound" (facts<>[]);
  check "private largest-trip names never escape as inferred facts"
    (List.for_all(fun(a,b)->List.for_all(fun name->not(Code_layout.is_fresh name))
      (Qppm_scope.expr [] a @ Qppm_scope.expr [] b))facts);
  print_endline "multi-code empty call sites: preserved forward/reverse loops and effects, transitive endpoints, live/library/arity/capture/recursive controls"

(* Pinnacle's cascade shape: `step(k)` (`pnForwardStep`, which also touches wires of its own, so no
   call-only endpoint is proposed for it) passes `pnR + k*w3` and the width `min(w3, ell - k*w3)` to a
   cascade.  The base's range is the caller's loop range of `k`, which the program contract ties to `ell`
   through `W3b = (ell+w3-1)//w3`; it reaches the cascade's endpoint through a proved `k + 1 <= W3b` at
   every site, one round per wrapper, and lowering then places the cascade inside its register. *)
let () =
  let saved_requires= !Code_layout.requires_source and saved_site= !Code_layout.site_facts
    and saved_facts= !Code_layout.facts in
  Fun.protect ~finally:(fun()->Code_layout.requires_source:=saved_requires;
    Code_layout.site_facts:=saved_site; Code_layout.facts:=saved_facts) @@ fun()->
  Code_layout.facts:=[];
  let params=["ell";"w3";"W3b";"pnR";"top"] in
  let and_ = " \xe2\x88\xa7 " in
  Code_layout.requires_source := Code_layout.requires_hook ~params ~formals_of:(fun _ -> []) ~bind:[]
    (Requires.of_qppm_text ("spec program:\n  requires 2 <= w3" ^ and_ ^ "w3 <= 6" ^ and_ ^ "2*w3 <= ell" ^ and_
      ^ "W3b = (ell+w3-1)//w3" ^ and_ ^ "pnR + ell + 1 <= top\n"));
  check "the program contract reaches the wrapper's facts"
    (let facts = Code_layout.facts_of_unit (Some "step") in
     List.mem (Lit 2, Var "w3") facts && List.mem (Var "w3", Lit 6) facts);
  let layout=Code_layout.parse ~declared:[]
    "Low surface d=3 wires=[0, pnR)\nReg surface d=3 wires=[pnR, pnR + ell)\nHigh surface d=3 wires=[pnR + ell, top)\n" in
  let code=Code.resolve ~declared:[] "surface" 3 in
  let source extra body = Qppm_parse.parse_file (
    "params ell, w3, W3b, pnR, top\ncode surface d=3\n" ^
    "gadget cascade(n, cBase):\n  for 0 <= i < n:\n    measure Z data[cBase+i] -> c[0]\n" ^
    "gadget step(k):\n  measure Z data[top-1] -> c[0]\n  cascade((if w3 < ell-k*w3 then w3 else ell-k*w3), pnR+k*w3) @ id()\n" ^
    extra ^ "program[q: top, c: 1]:\n" ^ body) in
  let ranged = "formal + 1 <= W3b" in
  let has_range ?(formal = "k") name = List.mem (Add (Var formal, Lit 1), Var "W3b") (Site_facts.facts_of name) in
  let families result = List.sort_uniq compare (List.concat_map (fun (g : Qec_ast.gadget) ->
    if g.gname <> "cascade" then [] else List.map (fun (f : Qec_ast.lfactor) -> f.lfam)
      (List.concat_map Qec_operand_families.factors (statements g.gbody))) result.Rules1.file.gadgets) in
  let good = source "gadget mid(k):\n  step(k) @ id()\ngadget half(j):\n  step(j) @ id()\ngadget revRound(j):\n  measure Z data[top-1] -> c[0]\n  half(j) @ id()\n"
    ("  for 0 <= k < W3b:\n    step(k) @ id()\n  for 0 <= x < W3b:\n    step(W3b-1-x) @ id()\n  for 0 <= k < W3b:\n    mid(k) @ id()\n"
     ^ "  for 0 <= x < W3b-2:\n    revRound(W3b-1-x) @ id()\n") in
  Site_facts.compute layout good;
  check ("the wrapper proves " ^ ranged ^ " at forward, reverse and passed-on sites") (has_range "step");
  check ("a passed-on formal proves " ^ ranged ^ " from its own loop") (has_range "mid");
  check ("a reversed actual proves " ^ ranged ^ " from its leading minuend, past a shorter loop, for a formal only passed on by a gadget with wires of its own") (has_range ~formal:"j" "revRound");
  check ("the reversed range is passed down one wrapper per round") (has_range ~formal:"j" "half");
  check "the cascade endpoint is proved inside its register at every site"
    (List.exists (fun (_, hi) -> hi = fold (Add (Var "pnR", Var "ell"))) (Site_facts.facts_of "cascade"));
  let lowered = Lower_passes.compile ~layout code good in
  check "the cascade lowers inside its register"
    (lowered.Rules1.refusals = [] && lowered.unresolved = [] && families lowered = ["Reg"]);
  List.iter (fun (label, bad) ->
    Site_facts.compute layout bad;
    check (label ^ ": no unproved scalar range") (not (has_range "step"));
    rejected label (fun () -> ignore (Lower_passes.compile ~layout code bad)))
    ["a site past the caller range proves no range", source "" "  for 0 <= k < W3b + 1:\n    step(k) @ id()\n";
     "a caller shadowing the bound's global proves no range",
       source "gadget outer(W3b):\n  for 0 <= k < W3b:\n    step(k) @ id()\n" "  outer(W3b + 1) @ id()\n"];
  print_endline "multi-code scalar caller ranges: forward/reverse/passed-on and four-deep reversed wrapper bounds place a scaled cascade; past-range and shadowed-global controls"

(* Beverland's runway shape: a call-only chain `outer -> wrapper` reaches a bounded leaf over its base
   and also a recursive lookup whose changing arguments make the whole footprint unknown.  The bounded
   part still proposes the base's bound, proved at every site; a site past the bound proves nothing. *)
let () =
  let saved_requires= !Code_layout.requires_source and saved_site= !Code_layout.site_facts
    and saved_facts= !Code_layout.facts in
  Fun.protect ~finally:(fun()->Code_layout.requires_source:=saved_requires;
    Code_layout.site_facts:=saved_site; Code_layout.facts:=saved_facts) @@ fun()->
  Code_layout.facts:=[];
  Code_layout.requires_source := Code_layout.requires_hook ~params:["base";"top"] ~formals_of:(fun _ -> []) ~bind:[]
    (Requires.of_qppm_text "spec program:\n  requires base + 1 <= top\n");
  let layout=Code_layout.parse ~declared:[] "Data surface d=3 wires=[0, top)\n" in
  let source body = Qppm_parse.parse_file (
    "params base, top\ncode surface d=3\n" ^
    "gadget leaf(q):\n  measure Z data[q] -> c[0]\n" ^
    "gadget lookup(a):\n  measure Z data[0] -> c[0]\n  lookup(a+1) @ id()\n" ^
    "gadget wrapper(b, a):\n  leaf(b) @ id()\n  lookup(a) @ id()\n" ^
    "gadget outer(b):\n  wrapper(b, 0) @ id()\n" ^
    "program[q: top, c: 1]:\n" ^ body) in
  let good = source "  outer(base) @ id()\n" in
  let tb = Data_footprint.table good.Qppm_ast.gadgets in
  check "a recursive lookup leaves the wrappers' footprint unknown"
    (List.for_all (fun name -> match Data_footprint.footprint tb name with
       | Data_footprint.Unknown _ -> true | Data_footprint.Known _ -> false) ["wrapper"; "outer"]);
  check "the bounded part keeps the leaf's wire over the base"
    (List.exists (fun (t : Code_layout.term) -> t.Code_layout.tlo = Var "b") (Data_footprint.bounded_part tb "outer"));
  let has_bound name = List.mem (Add (Var "b", Lit 1), Var "top") (Site_facts.facts_of name) in
  Site_facts.compute layout good;
  check "the bounded part proposes the base bound, proved at the program's site" (has_bound "outer");
  check "the bound reaches the wrapper one round later" (has_bound "wrapper");
  Site_facts.compute layout (source "  outer(top) @ id()\n");
  check "a site past the bound proves no base bound" (not (has_bound "outer") && not (has_bound "wrapper"));
  print_endline "multi-code bounded parts: an unknown recursive lookup leaves the bounded leaf's base bound proposed and proved; past-bound control"

(* Retention retries repeat resolution/allocation, but reuse layout selection.  The
   uncached entry point below is the same implementation, not a second evaluator. *)
let () =
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let layout = Code_layout.parse ~declared:[]
    "Data surface d=3 wires=[0,2)\nTail surface d=3 wires=[2,top)\n" in
  let source = Qppm_parse.parse_file
    "params top\ncode surface d=3\ngadget emit():\n  measure Z data[0] -> c[0]\n  measure Z data[1] -> m[0]\ngadget observe():\n  when c[0]:\n    frame Z data[0]\n  when m[0]:\n    frame Z data[1]\nprogram[q: top, c: 1]:\n  emit() @ id()\n  observe() @ id()\n" in
  let saved_requires = !Code_layout.requires_source in
  let queries = ref 0 in
  Code_layout.requires_source := (fun _ -> incr queries; []);
  Fun.protect ~finally:(fun () -> Code_layout.requires_source := saved_requires) @@ fun () ->
  let state () =
    (!Code_layout.obligations, !Code_layout.carried, !Code_layout.unreadable,
     List.map (fun name -> name, !Code_layout.site_facts name) ["emit"; "observe"],
     !Code_layout.facts) in
  let run ~cached source =
    queries := 0;
    Lower_fuse.reset_counts ();
    let attempts = ref 0 in
    let outcome = try
      let result = if cached then Lower_passes.compile ~layout surface source else
        Gexpr.with_physical_fold_cache (fun () ->
          let cloned, _ = Clone_by_family.apply layout source in
          let analysis = Qppm_admission.prepare cloned in
          Rules1.with_source_register (fun () ->
            incr attempts;
            try Lower_passes.compile_analyzed ~layout surface analysis with
            | Rules1.Refuse1 why -> Rules1.refuse "%s"
                (Qppm_hygiene.source_diagnostic cloned (Qppm_admission.source analysis) why))) in
      Ok result
    with Rules1.Refuse1 why -> Error why in
    check "retention namespace/demand reset after success or exception"
      (!Rules1.store_regs = [] && !Rules1.store_wanted = []);
    outcome, state (), !attempts, !queries in
  let compare_run label source =
    let expected, before, attempts, uncached_queries = run ~cached:false source in
    let actual, after, _, cached_queries = run ~cached:true source in
    check (label ^ ": real unresolved source outcomes force retries") (attempts >= 2);
    check (label ^ ": final attempt keeps exactly the original layout state") (before = after);
    check (label ^ ": preparation is not repeated on retention retry")
      (cached_queries < uncached_queries);
    (match expected, actual with
     | Ok a, Ok b ->
         check (label ^ ": exact QEC output and complete resource/refusal ledgers")
           (Qec_print.render a.Rules1.file = Qec_print.render b.Rules1.file
            && a.drops = b.drops && a.refusals = b.refusals && a.pitched = b.pitched
            && a.bounds = b.bounds && a.unresolved = b.unresolved
            && a.recursion_contracts = b.recursion_contracts
            && a.recursion_layouts = b.recursion_layouts)
     | Error a, Error b -> check (label ^ ": exact final refusal") (a = b)
     | _ -> check (label ^ ": same acceptance/refusal") false);
    actual in
  let good = compare_run "C and M retention" source in
  (match good with
   | Ok result ->
       check "both source namespaces survive the repeated allocation"
         (List.mem (Qppm_ast.C, Lit 0) (Qec_ast.file_source_reads result.Rules1.file)
          && List.mem (Qppm_ast.M, Lit 0) (Qec_ast.file_source_reads result.file));
       check "symbolic unused-family obligations survive retries"
         (List.mem "layout: family Tail is nonempty: 2 < top" !Code_layout.obligations);
       check "the valid retention fixture has no missing gadgets or producers"
         (result.refusals = [] && result.unresolved = [])
   | Error _ -> check "valid retention fixture lowers" false);
  (* A refused source leaf remains in raw VQEC; it is reached only after the
     record-dependent calls can be allocated.  Failed suffix state is not hidden. *)
  let bad = { source with Qppm_ast.prog_body = Option.map
      (fun body -> Qppm_ast.App (body, Qppm_ast.Gate (Qppm_ast.GateX (Lit 0)))) source.prog_body } in
  (match compare_run "retention followed by refusal" bad with
   | Error _ -> () | Ok _ -> check "unsupported gate is still refused" false);
  let again = compare_run "fresh public invocation after refusal" source in
  (match good, again with
   | Ok a, Ok b -> check "no prepared state escapes one public invocation"
       (Qec_print.render a.Rules1.file = Qec_print.render b.Rules1.file)
   | _ -> check "valid source lowers again after refusal" false);
  (* An ordinary no-retry layout call must retain its original output. *)
  let local = { source with Qppm_ast.gadgets = [List.hd source.gadgets];
    prog_body = Some (Qppm_ast.Call ("emit", [], Qppm_ast.MapId)) } in
  let expected, before, attempts, _ = run ~cached:false local in
  let actual, after, _, _ = run ~cached:true local in
  check "ordinary layout call has one attempt and identical final obligations"
    (attempts = 1 && before = after);
  (match expected, actual with
   | Ok a, Ok b -> check "no-retry output remains exact"
       (Qec_print.render a.Rules1.file = Qec_print.render b.Rules1.file)
   | _ -> check "no-retry source lowers" false);
  print_endline "multi-code retention: exact C/M retry output, obligations, refusal and invocation scope"

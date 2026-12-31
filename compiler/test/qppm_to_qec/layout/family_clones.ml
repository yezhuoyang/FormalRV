(* A gadget two families need is cloned, one copy per family (Clone_by_family); a gadget without data wires is Free. *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Layout_fixtures

let g_outer = "gadget outer(a):\n  h(a) @ id()\n"

let () =
  let cloned_of ?gadgets body = Clone_by_family.apply clone_layout (clone_src ?gadgets body) in
  let names (f : Qppm_ast.qppm_file) = List.map (fun (g : Qppm_ast.gadget) -> g.gname) f.gadgets in
  let one_family = clone_src "  h(1) @ id()\n  h(2) @ id()\n" in
  check "one family per gadget: the source comes back physically unchanged (byte-identical output)"
    (fst (Clone_by_family.apply clone_layout one_family) == one_family
    && snd (Clone_by_family.apply clone_layout one_family) = []);
  let two, log2 = cloned_of "  h(1) @ id()\n  h(5) @ id()\n" in
  check "a gadget called from two families is cloned once per family"
    (List.mem "h__Hot" (names two) && List.mem "h__Cold" (names two) && log2 <> []);
  check "the clones are renamed legally (letters, digits, underscore)"
    (List.for_all
       (fun n ->
         String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) n)
       (names two));
  check "a copy has its source's requires facts" (Code_layout.origin_of "h__Cold" = "h");
  let r = Lower_passes.compile ~layout:clone_layout surface (clone_src "  h(1) @ id()\n  h(5) @ id()\n") in
  check "the cloned program lowers without drops"
    (r.Rules1.refusals = [] && r.unresolved = [] && drops_lost r.drops = 0);
  let fam_of name =
    List.concat_map
      (fun (g : Qec_ast.gadget) ->
        if g.gname = name then
          List.map
            (fun (f : lfactor) -> f.lfam)
            (List.concat_map Qec_operand_families.factors (statements g.gbody))
        else [])
      r.Rules1.file.gadgets
  in
  check "each copy is placed in its own family"
    (List.sort_uniq compare (fam_of "h__Hot") = [ "Hot" ]
    && List.sort_uniq compare (fam_of "h__Cold") = [ "Cold" ]);
  let clone_text = Qec_print.render r.Rules1.file in
  check "the cloned program's .qec round trips"
    (Qec_print.render (Qec_text_input.parse clone_text) = clone_text);
  (* callees follow: outer calls h, each copy of outer calls its own copy of h *)
  let chain, _ = cloned_of ~gadgets:(g_h ^ g_outer) "  outer(1) @ id()\n  outer(5) @ id()\n" in
  check "the callee of a cloned gadget is cloned in turn"
    (List.for_all (fun n -> List.mem n (names chain)) [ "outer__Hot"; "outer__Cold"; "h__Hot"; "h__Cold" ]);
  (match List.find_opt (fun (g : Qppm_ast.gadget) -> g.gname = "outer__Cold") chain.gadgets with
  | Some g ->
      check "outer__Cold calls h__Cold"
        (match Lower_desugar.desugar g.gbody with Qppm_ast.Call ("h__Cold", _, _) -> true | _ -> false)
  | None -> check "outer__Cold exists" false);
  let rc =
    Lower_passes.compile ~layout:clone_layout surface
      (clone_src ~gadgets:(g_h ^ g_outer) "  outer(1) @ id()\n  outer(5) @ id()\n")
  in
  check "the chain lowers without drops"
    (rc.Rules1.refusals = [] && rc.unresolved = [] && drops_lost rc.drops = 0);
  (* a loop whose wires straddle two families inside one call is not cloned and is still refused *)
  let straddle, slog = cloned_of ~gadgets:g_pair "  span(2) @ id()\n" in
  check "a straddling call gets no clone (and a gadget whose operands each place themselves needs none)"
    ((not
        (List.exists
           (fun n -> String.length n > 4 && String.sub n 0 4 = "pair" && n <> "pair")
           (names straddle)))
    && slog = [])

let () =
  (* ── a Free gadget calls only Free gadgets (L4 `callAdm`) ── *)
  let lit_two =
    Code_layout.parse ~declared:yoked
      "Hot surface d=3 wires=[0, 2)\nCold YokedSurface2D_d3_w4 d=12 wires=[2, 6)\n"
  in
  let free_src =
    {
      (Qppm_parse.parse_file
         "params n\n\
          code surface d=3\n\
          gadget h():\n\
         \  prepare |T> -> ancilla[0]\n\
         \  measure Z ancilla[0] -> c[0]\n\
          gadget g():\n\
         \  h()\n\
          gadget pair():\n\
         \  measure Z data[0] Z data[1] -> c[0]\n\
          program[q: 6, c: 1]:\n\
         \  g() @ shift(2)\n\
         \  h()\n\
         \  pair()\n")
      with
      Qppm_ast.codes_decl = yoked;
    }
  in
  let free_pl = Data_footprint.assign lit_two free_src.Qppm_ast.gadgets free_src.Qppm_ast.prog_body in
  check "a gadget with no data wire called at a nonzero offset is Free" (free_pl "g" = Data_footprint.Free);
  check "a gadget a Free gadget calls is Free too (it was Global: its other site is unshifted)"
    (free_pl "h" = Data_footprint.Free);
  check "a gadget with data wires called unshifted stays Global" (free_pl "pair" = Data_footprint.Global);
  let free_r = Lower_passes.compile ~layout:lit_two surface free_src in
  check "the Free closure compiles" (free_r.Rules1.refusals = [] && drops_lost free_r.Rules1.drops = 0);
  (* the composition disagrees with the callee's own footprint: a call skipped for its arity *)
  let odd =
    Qppm_parse.parse_file
      "code surface d=3\n\
       gadget h():\n\
      \  measure Z data[0] -> c[0]\n\
       gadget g():\n\
      \  h(1)\n\
       program[q: 6, c: 1]:\n\
      \  g() @ shift(2)\n"
  in
  (match Data_footprint.assign lit_two odd.Qppm_ast.gadgets odd.Qppm_ast.prog_body "g" with
  | Data_footprint.Refused m when contains m "footprint composition disagrees" ->
      Printf.printf "refused as required: %s\n" m;
      incr refusals
  | _ -> failwith "multi-code layout: a Free gadget reaching a gadget with data wires was not refused");
  (* L4 selection itself: a Free unit refuses a call to a non-Free gadget *)
  let free_env =
    Lower_passes.selection_env
      ~placements:(fun _ -> Data_footprint.Global)
      ~placement:Data_footprint.Free
      { (Lowering_context.ctx_of_code surface) with Lowering_context.layout = Some lit_two }
      ~gadget:true
  in
  (match Lower_select.select free_env (Qppm_ast.Call ("pair", [], Qppm_ast.MapId)) with
  | Lower_ir.Stop m when contains m "(Free) may call only" -> incr refusals
  | _ -> failwith "multi-code layout: L4 admitted a call from a Free unit to a Global gadget");
  (* ── an unshifted Global call needs an offset L4's zeroB recognises ── *)
  let zero_src placement =
    {
      (Qppm_parse.parse_file
         ("params n\n\
           code surface d=3\n\
           gadget pair():\n\
          \  measure Z data[0] Z data[1] -> c[0]\n\
           program[q: 6, c: 1]:\n\
          \  pair()" ^ placement ^ "\n"))
      with
      Qppm_ast.codes_decl = yoked;
    }
  in
  List.iter
    (fun placement ->
      let r = Lower_passes.compile ~layout:lit_two surface (zero_src placement) in
      check
        ("a zeroB offset compiles and prints data base 0:" ^ placement)
        (r.Rules1.refusals = []
        && List.exists (fun (n, a) -> n = "pair" && List.hd a = Lit 0) (calls r.Rules1.file.body)))
    [ ""; " @ id()"; " @ shift(0)"; " @ shift(0*n)" ];
  refused_with "an offset that folds to 0 but is not zeroB" "not a syntactic zero" (fun () ->
      ignore (Lower_passes.compile ~layout:lit_two surface (zero_src " @ shift(n - n)")))

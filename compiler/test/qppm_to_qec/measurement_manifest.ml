open Formalrv_compile
open Gexpr
open Qec_ast

let require label ok = if not ok then failwith ("measurement manifest: " ^ label)

let rec statements = function
  | Stmt s -> [ s ]
  | Seq (a, b) -> statements a @ statements b
  | _ -> failwith "measurement manifest: unexpected control flow"

let factor ?(family = "LogicData") ?(depth = 0) ?(logical = 0) patch =
  { lfam = family; bound_depth = depth; logical = Lit logical; patch; lkind = Qppm_ast.Z; lsel = None }

let values eval (r : Resource_frame.t) = List.map eval [ r.syndrome; r.physical; r.logical; r.records ]

let check code target bindings expected_parents expected_reserved =
  let eval = idx_eval (fun name -> List.assoc name bindings) in
  let protocol = Local_plan.measurement_protocol ~code ~commuting:true target in
  let widths = Local_plan.measurement_resources protocol in
  let checks = code.Code.d * List.length code.stabs in
  require "independent resource counts"
    (values eval widths
    = [ expected_reserved * checks; 1 + (2 * code.d) + (expected_reserved * checks); 0; 2 * code.d ]);
  List.iter
    (fun (s, p, l, r) ->
      let start : Resource_frame.t =
        { syndrome = Lit s; physical = Lit p; logical = Lit l; records = Lit r; source = Lit 0 }
      in
      let destination : Qppm_ast.csite = { cidx = Lit 2; creg = Qppm_ast.C } in
      let plan = Local_plan.place_measurement ~start ~block_name:"Merged" ~destination protocol in
      require "placement adds exactly the manifest"
        (values eval (Local_plan.measurement_finish plan)
        = List.map2 ( + ) [ s; p; l; r ] (values eval widths));
      let band_values b = (eval b.lo, eval b.hi) in
      (match statements (Local_plan.measurement_body plan) with
      | [
       Alloc (APhys, helper);
       PrepPlus prepared;
       Alloc (APhys, merge_checks);
       MergeOp (merged_target, Some merged);
       Extract (rounds, Some ext);
       Decode (parent_rounds, Some (CSyn, syn));
       Decode (outcome_rounds, Some (CRec, outcome));
       Split (Some split);
      ] ->
          require "prepared helper and declared merge bands agree"
            (helper = prepared && helper = merged.manc && merge_checks = merged.mcheck_anc);
          require "protocol preserves all operands"
            (merged_target = target && ext.eparents = Some target && split.yields = target);
          require "all extraction and decoding rounds come from the code"
            (List.map eval [ rounds; parent_rounds; outcome_rounds ] = [ code.d; code.d; code.d ]);
          require "helper, fresh merge checks and outcome bits"
            (band_values helper = (p, p + 1)
            && band_values merge_checks = (p + 1, p + 1 + (2 * code.d))
            && band_values outcome = (r, r + (2 * code.d))
            && outcome = merged.mout);
          require "exact extraction demand, independent of reservation envelope"
            (syn = ext.edst
            && band_values syn = (s, s + (expected_parents * checks))
            && Option.map band_values ext.eanc
               = Some (p + 1 + (2 * code.d), p + 1 + (2 * code.d) + (expected_parents * checks)))
      | _ -> failwith "measurement manifest: missing or reordered protocol instruction");
      match Local_plan.measurement_binding ~depth:3 plan with
      | dst, SelBits (CRec, b, 3) ->
          require "final round result binding"
            (dst = destination && band_values b = (r + (2 * code.d) - 2, r + (2 * code.d)))
      | _ -> failwith "measurement manifest: wrong result binding")
    [ (0, 0, 0, 0); (11, 29, 37, 41) ]

let () =
  let four_two : Code.block =
    {
      name = "FourTwo";
      n = 4;
      k = 2;
      d = 2;
      stabs = [ Code.oper_of_word "XXXX"; Code.oper_of_word "ZZZZ" ];
      log_x = [ Code.oper_of_word "XXII"; Code.oper_of_word "XIXI" ];
      log_z = [ Code.oper_of_word "ZIZI"; Code.oper_of_word "ZZII" ];
      phases = [];
      tgates = [];
    }
  in
  let unchecked_qubits : Code.block =
    {
      name = "Two";
      n = 2;
      k = 2;
      d = 1;
      stabs = [];
      log_x = [ Code.oper_of_word "XI"; Code.oper_of_word "IX" ];
      log_z = [ Code.oper_of_word "ZI"; Code.oper_of_word "IZ" ];
      phases = [];
      tgates = [];
    }
  in
  List.iter
    (fun code ->
      check code [ factor (Lit 0) ] [] 1 1;
      if code.Code.k > 1 then check code [ factor (Lit 0); factor ~logical:1 (Lit 0) ] [] 1 1;
      let symbolic = [ factor (Var "i"); factor (Var "j") ] in
      check code symbolic [ ("i", 2); ("j", 2) ] 1 2;
      check code symbolic [ ("i", 2); ("j", 3) ] 2 2;
      check code
        [ factor ~family:"LogicalAncilla" (Lit 0); factor ~family:"LogicalAncilla" ~depth:1 (Lit 0) ]
        [] 2 2;
      check code [ factor (Lit 0); factor ~family:"LogicalAncilla" (Lit 0) ] [] 2 2)
    [ Code.steane; Code.rotated_surface 3; four_two; unchecked_qubits ];
  print_endline
    "measurement manifest: counts, aliases, allocation scopes, relocation and complete protocol passed"

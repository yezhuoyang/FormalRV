(* The arms of the fan-out ladders (`fan-ladders`, design 4.6b): a controlled row through copies of the control on a
   workspace.  First the rule that reads an arm (Dispatch_templates.fan_arm), on arms written here and one fault in each;
   then the arms the compiler writes for a declared code, simulated on the stabilizers. *)

open Formalrv_compile
open Lp_window_stages

let refused_by f = match f () with exception Fragment_simulation.Mismatch _ -> true | () -> false

let arm_rule () =
  let open Dispatch_templates in
  let row = [ (5, Code.PX); (6, Code.PX); (7, Code.PZ) ] in
  let good =
    [
      FCopy (FCq, FCw 0);
      FCopy (FCw 0, FCw 1);
      FCtrl (FCw 0, (5, Code.PX));
      FCtrl (FCw 1, (6, Code.PX));
      FCtrl (FCw 1, (7, Code.PZ));
      FCopy (FCw 0, FCw 1);
      FCopy (FCq, FCw 0);
    ]
  in
  let without k = List.filteri (fun i _ -> i <> k) good
  and with_at k op = List.concat (List.mapi (fun i x -> if i = k then [ op; x ] else [ x ]) good)
  and at k op = List.mapi (fun i x -> if i = k then op else x) good in
  let reads ?(negative = false) ops () = ignore (fan_arm "arm" row negative ops) in
  let taken what ?negative ops = check ("the arm rule takes " ^ what) (not (refused_by (reads ?negative ops)))
  and refused what ?negative ops =
    check ("the arm rule refuses " ^ what) (refused_by (reads ?negative ops))
  in
  taken "a fanned arm" good;
  taken "the plain ladder from the control"
    [ FCtrl (FCq, (7, Code.PZ)); FCtrl (FCq, (5, Code.PX)); FCtrl (FCq, (6, Code.PX)) ];
  taken "a negative row with its sign on the control" ~negative:true (good @ [ FSign FCq ]);
  refused "a chunk gate before its copy"
    (FCopy (FCq, FCw 0) :: FCtrl (FCw 1, (6, Code.PX)) :: List.tl (without 3));
  refused "a copy that is not undone" (without 5);
  refused "a first copy that is not undone" (without 6);
  refused "a row without one of its sites" (without 2);
  refused "a site twice" (with_at 3 (FCtrl (FCw 0, (5, Code.PX))));
  refused "a site with another Pauli" (at 4 (FCtrl (FCw 1, (7, Code.PX))));
  refused "a copy made twice, its cell back to 0" (with_at 2 (FCopy (FCw 0, FCw 1)));
  refused "the sign on the workspace" ~negative:true (good @ [ FSign (FCw 0) ]);
  (* the cell holds the control there, so this arm is right: the rule is conservative *)
  refused "the sign on a cell that holds the control" ~negative:true (with_at 1 (FSign (FCw 0)));
  refused "a negative row without its sign" ~negative:true good;
  refused "a CNOT onto the control" (good @ [ FCopy (FCw 0, FCq) ]);
  refused "a CNOT from a cell onto itself" (with_at 1 (FCopy (FCw 0, FCw 0)));
  refused "a copy reversed" (at 1 (FCopy (FCw 1, FCw 0)))

(* H on the control, the arm, the control measured in X: this measures the signed row on the block and leaves no ancilla
   entangled *)
let measures_row (row : Code.oper) arm () =
  let open Sysc_ir in
  let cq = QP (Gexpr.Var "cq") in
  let measure = Meas (Sys_ast.BX, cq, BI ("out", Gexpr.Lit 0, Gexpr.Lit 1)) in
  let sim =
    Fragment_simulation.simulate
      ~key:(fun _ q -> qubit_pretty q)
      ~is_data:(String.starts_with ~prefix:"data")
      (List.map (fun o -> (o, [])) ((G1 ("H", cq) :: arm) @ [ measure ]))
  in
  let data q = qubit_pretty (QD (Gexpr.fold (Gexpr.Add (Gexpr.Var "dbase", Gexpr.Lit q)))) in
  Fragment_simulation.against ~what:"arm" sim
    (List.map (fun (q, p) -> (data q, p)) row.Code.sites)
    row.Code.negative
    (List.hd (List.of_seq (Hashtbl.to_seq_values sim.Fragment_simulation.outs)))

(* each row of a kind: its arm is right, and wrong without its last copy *)
let arms_of (code : Code.block) kind =
  let open Sysc_ir in
  let cq = QP (Gexpr.Var "cq") and cw i = QP (Gexpr.fold (Gexpr.Add (Gexpr.Var "cw", Gexpr.Lit i))) in
  let is_copy = function
    | G2 ("CNOT", QP a, QP b) -> a <> Gexpr.Var "cq" && b <> Gexpr.Var "cq"
    | _ -> false
  in
  List.iter
    (fun j ->
      let row = Expand_operands.factor_row code kind j in
      let label = Printf.sprintf "%s, %s row %d" code.Code.name (Qppm_ast.pkind_pretty kind) j in
      let arm =
        List.map
          (function Op o -> o | _ -> failwith (label ^ ": an arm is a list of operations"))
          (items (Expand_ladders.fan_alt code kind ~port:false ~cq ~cw j))
      in
      check (label ^ ": the arm measures the row") (not (refused_by (measures_row row arm)));
      match List.rev (List.filter is_copy arm) with
      | [] -> ()
      | last :: _ ->
          let from_the_end = List.rev arm in
          let rec drop = function [] -> [] | o :: rest -> if o = last then rest else o :: drop rest in
          check
            (label ^ ": the arm without its last copy does not")
            (refused_by (measures_row row (List.rev (drop from_the_end)))))
    (List.init code.Code.k Fun.id)

let () =
  arm_rule ();
  List.iter (arms_of bt) [ Qppm_ast.X; Qppm_ast.Y; Qppm_ast.Z ];
  finish "fan_ladder_arms"

(* The comparison of a windowed stage with its serial stage (Qec_window_trace), on statements written here: on a qubit,
   operations of one letter in any order. *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Qec_shift
open Lp_window_stages

let factor lkind patch = { lfam = "LogicData"; patch; logical = Lit 0; lkind; bound_depth = 0; lsel = None }
let frame l = Stmt (Frame (List.map (fun (letter, q) -> factor letter (Lit q)) l))

let same a b =
  (Qec_window_trace.compare_bodies ~residual:[] ~name:"frames" (Window_operands.seq a) (Window_operands.seq b))
    .Qec_window_trace.result = Ok ()

let frames () =
  let xx = frame [ (Qppm_ast.X, 0); (Qppm_ast.X, 1) ]
  and x0 = frame [ (Qppm_ast.X, 0) ]
  and xz = frame [ (Qppm_ast.X, 0); (Qppm_ast.Z, 1) ] in
  check "the stage comparison: two X frames on one qubit in either order" (same [ xx; x0 ] [ x0; xx ]);
  check
    "the stage comparison: frames with X and with Z on one qubit are not exchanged, though they share \
     another qubit with one letter"
    (not (same [ xx; xz ] [ xz; xx ]));
  check "the stage comparison: an operation between two of one letter keeps its place"
    ((not (same [ xx; frame [ (Qppm_ast.Z, 0) ]; x0 ] [ xx; x0; frame [ (Qppm_ast.Z, 0) ] ]))
    && not (same [ x0; x0; frame [ (Qppm_ast.Z, 0) ] ] [ x0; frame [ (Qppm_ast.Z, 0) ]; x0 ]))

(* fresh blocks on a control every trip measures: block i is created, meets the control (data qubit 0) by Z,
   and its partner block 10 + i, which meets a target of its own (data qubit 1 + i) *)
let fresh i = Stmt (PrepState (PSPlus, PFresh { lo = Lit i; hi = Lit (i + 1) }))
let anc letter i = { (factor letter (Lit i)) with lfam = "LogicalAncilla" }
let control i = Stmt (Frame [ factor Qppm_ast.Z (Lit 0); anc Qppm_ast.Z i ])
let partner i j = Stmt (Frame [ anc Qppm_ast.Z i; anc Qppm_ast.Z (10 + j) ])
let target i = Stmt (Frame [ anc Qppm_ast.X (10 + i); factor Qppm_ast.X (Lit (1 + i)) ])
let made = [ fresh 0; fresh 1; fresh 10; fresh 11 ]

let fresh_blocks () =
  check
    "the stage comparison: two fresh blocks that meet one control are told apart by their partners' targets, \
     whatever the order on the control"
    (same
       (made @ [ control 0; control 1; partner 0 0; partner 1 1; target 0; target 1 ])
       (made @ [ control 1; control 0; partner 0 0; partner 1 1; target 0; target 1 ]));
  (* exchanging the partners of two blocks made the same way is a renaming of them; of a block in |+> and one in
      |0> it is another program *)
  let zero i = Stmt (PrepState (PSZero, PFresh { lo = Lit i; hi = Lit (i + 1) })) in
  let straight = [ control 0; control 1; partner 0 0; partner 1 1; target 0; target 1 ]
  and crossed = [ control 0; control 1; partner 0 1; partner 1 0; target 0; target 1 ] in
  check
    "the stage comparison: the partners of two blocks made alike exchanged is a renaming; of a block in |+> \
     and one in |0>, another program"
    (same (made @ straight) (made @ crossed)
    && not
         (same
            ([ fresh 0; zero 1; fresh 10; fresh 11 ] @ straight)
            ([ fresh 0; zero 1; fresh 10; fresh 11 ] @ crossed)));
  check "the stage comparison: fresh blocks nothing tells apart are numbered as they are created"
    (same [ fresh 0; fresh 1; control 0; control 1 ] [ fresh 0; fresh 1; control 0; control 1 ]
    && not (same [ fresh 0; fresh 1; control 0; control 1 ] [ fresh 0; fresh 1; control 0; control 0 ]))

(* a call's frame bases are where its callee's bands start, which a callee with windows moves *)
let calls () =
  let call first bases =
    Call
      ( "g",
        [ Lit first; Var data_base_formal ]
        @ List.map (fun b -> Lit b) bases
        @ [ Var "LogicData"; Var "LogicalAncilla" ] )
  in
  let called ?frame_bases a b =
    (Qec_window_trace.compare_bodies ?frame_bases ~residual:[] ~name:"calls" a b).Qec_window_trace.result
    = Ok ()
  in
  let frame_bases _ = fun name -> if name = "g" then Some [ 2; 3; 4; 5 ] else None in
  check
    "the stage comparison: two calls of one gadget at other frame bases are the same call; another argument \
     is another call"
    (called ~frame_bases (call 7 [ 100; 5; 200; 300 ]) (call 7 [ 111; 6; 222; 333 ])
    && not (called ~frame_bases (call 7 [ 100; 5; 200; 300 ]) (call 8 [ 100; 5; 200; 300 ])));
  check "the stage comparison: without the callee's formals the arguments before the last four are compared"
    (not (called (call 7 [ 100; 5; 200; 300 ]) (call 7 [ 111; 6; 200; 300 ])))

let () =
  frames ();
  fresh_blocks ();
  calls ();
  finish "window_trace_cases"

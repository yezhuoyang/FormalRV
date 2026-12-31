(* Source programs of the Lean export tests. *)

open Formalrv_compile
open Gexpr

let fail fmt = Printf.ksprintf failwith fmt
let surface = Code.of_name "surface" 3
let factor ?(reg = Qppm_ast.Q) qubit kind : Qppm_ast.pfactor = { qubit; kind; reg; sel = None }
let slot ?(reg = Qppm_ast.C) cidx : Qppm_ast.csite = { cidx; creg = reg }

let file ?(params = []) ?(gadgets = []) ?(width = Lit 3) ?(bits = Lit 8) body : Qppm_ast.qppm_file =
  {
    params;
    gadgets;
    prog_qubits = Some width;
    prog_bits = Some bits;
    prog_body = Some body;
    code_decl = Some ("surface", 3);
    codes_decl = [];
    witness_decl = None;
  }

let measure axis dst = Qppm_ast.MeasP (axis, dst)
let frame dst wire = Qppm_ast.Cond (dst, Qppm_ast.FrameP [ factor wire Qppm_ast.X ])
let z wire = factor wire Qppm_ast.Z

let joint_source =
  file (Qppm_ast.seq_all [ measure [ z (Lit 0); z (Lit 1) ] (slot (Lit 0)); frame (slot (Lit 0)) (Lit 0) ])

let ordinary_source = file (Qppm_ast.seq_all [ Qppm_ast.Meas (Lit 1, Lit 7); frame (slot (Lit 7)) (Lit 1) ])

let mixed_source =
  file
    (measure
       [ factor (Lit 0) Qppm_ast.X; factor (Lit 1) Qppm_ast.Y; z (Lit 2) ]
       (slot ~reg:Qppm_ast.M (Lit 0)))

let duplicate_source = file (measure [ z (Lit 0); z (Lit 0) ] (slot (Lit 0)))

let two_source =
  file
    (Qppm_ast.seq_all
       [
         measure [ z (Lit 0); z (Lit 1) ] (slot (Lit 0));
         measure [ z (Lit 1); z (Lit 2) ] (slot (Lit 1));
         frame (slot (Lit 1)) (Lit 2);
       ])

let two_adaptive_source =
  file ~bits:(Lit 1)
    (Qppm_ast.seq_all
       [
         measure [ z (Lit 0); z (Lit 1) ] (slot (Lit 0));
         frame (slot (Lit 0)) (Lit 0);
         measure [ z (Lit 1); z (Lit 2) ] (slot (Lit 0));
         frame (slot (Lit 0)) (Lit 2);
       ])

let two_calls_source =
  let g : Qppm_ast.gadget =
    { gname = "jointZZ"; gparams = [ "a"; "b" ]; gbody = measure [ z (Var "a"); z (Var "b") ] (slot (Lit 0)) }
  in
  file ~gadgets:[ g ] ~bits:(Lit 1)
    (Qppm_ast.seq_all
       [
         Qppm_ast.Call ("jointZZ", [ Lit 0; Lit 1 ], Qppm_ast.MapId);
         Qppm_ast.Call ("jointZZ", [ Lit 1; Lit 2 ], Qppm_ast.MapId);
         frame (slot (Lit 0)) (Lit 2);
       ])

let reverse_call_source =
  let forward : Qppm_ast.gadget = { gname = "leaf"; gparams = []; gbody = Qppm_ast.Meas (Lit 0, Lit 0) } in
  let reverse : Qppm_ast.gadget =
    {
      gname = "!rev!leaf";
      gparams = [];
      gbody = Qppm_ast.seq_all [ Qppm_ast.Meas (Lit 1, Lit 2); Qppm_ast.Meas (Lit 2, Lit 3) ];
    }
  in
  file ~gadgets:[ forward; reverse ]
    (Qppm_ast.seq_all [ Qppm_ast.Call ("!rev!leaf", [], Qppm_ast.MapId); frame (slot (Lit 3)) (Lit 2) ])

let loop_source =
  let g : Qppm_ast.gadget =
    {
      gname = "resetWire";
      gparams = [ "wire"; "record" ];
      gbody =
        Qppm_ast.seq_all
          [ Qppm_ast.Meas (Var "wire", Var "record"); frame (slot (Var "record")) (Var "wire") ];
    }
  in
  file ~params:[ "n" ] ~gadgets:[ g ] ~width:(Var "n") ~bits:(Var "n")
    (Qppm_ast.ForRange ("i", Lit 0, Var "n", Qppm_ast.Call ("resetWire", [ Var "i"; Var "i" ], Qppm_ast.MapId)))

let nested_loop_source =
  let wire = Add (Mul (Var "m", Var "i"), Var "j") in
  {
    loop_source with
    params = [ "n"; "m" ];
    prog_qubits = Some (Mul (Var "n", Var "m"));
    prog_bits = Some (Mul (Var "n", Var "m"));
    prog_body =
      Some
        (Qppm_ast.ForRange
           ( "i",
             Lit 0,
             Var "n",
             Qppm_ast.ForRange
               ("j", Lit 0, Var "m", Qppm_ast.Call ("resetWire", [ wire; wire ], Qppm_ast.MapId)) ));
  }

let direct_loop_source =
  file ~params:[ "n" ] ~width:(Var "n") ~bits:(Var "n")
    (Qppm_ast.ForRange
       ( "i",
         Lit 0,
         Var "n",
         Qppm_ast.seq_all [ Qppm_ast.Meas (Var "i", Var "i"); frame (slot (Var "i")) (Var "i") ] ))

let descending_loop_source =
  {
    direct_loop_source with
    prog_body =
      Some
        (Qppm_ast.ForRangeDown
           ( "i",
             Var "n",
             Qppm_ast.seq_all [ Qppm_ast.Meas (Var "i", Var "i"); frame (slot (Var "i")) (Var "i") ] ));
  }

let parameter_branch_source pred =
  file ~params:[ "n" ] ~width:(Lit 2) ~bits:(Lit 1)
    (Qppm_ast.Ite
       ( pred,
         Qppm_ast.seq_all [ Qppm_ast.Meas (Lit 0, Lit 0); frame (slot (Lit 0)) (Lit 0) ],
         Qppm_ast.seq_all
           [ measure [ factor (Lit 1) Qppm_ast.X ] (slot (Lit 0)); frame (slot (Lit 0)) (Lit 1) ] ))

let parameter_source = parameter_branch_source (PNonzero (Var "n"))

let registers_source =
  let write : Qppm_ast.gadget = { gname = "writeC"; gparams = []; gbody = Qppm_ast.Meas (Lit 0, Lit 0) } in
  file ~gadgets:[ write ]
    (Qppm_ast.seq_all
       [
         Qppm_ast.Meas (Lit 1, Lit 0);
         measure [ z (Lit 1) ] (slot ~reg:Qppm_ast.M (Lit 0));
         Qppm_ast.Call ("writeC", [], Qppm_ast.MapId);
         frame (slot (Lit 0)) (Lit 0);
         frame (slot ~reg:Qppm_ast.M (Lit 0)) (Lit 1);
       ])

let injection_axis_source negative axis =
  let rotation : Qppm_ast.rot_sym = { rneg = negative; rexp = Lit 3; raxis = axis } in
  file (Ppmc.inject_t_rot (Lit 0) (Lit 1) (Lit 2) (Lit 0) rotation)

let injection_source negative = injection_axis_source negative [ z (Lit 0) ]

let y_source =
  file
    (Qppm_ast.seq_all
       [
         Qppm_ast.PrepMagic (Qppm_ast.YPlus, Lit 7);
         measure [ z (Lit 0); factor ~reg:Qppm_ast.Anc (Lit 7) Qppm_ast.Z ] (slot (Lit 0));
       ])

let magic_port_source =
  file
    (Qppm_ast.seq_all
       [
         Qppm_ast.PrepMagic (Qppm_ast.TState, Lit 7);
         measure [ z (Lit 0); factor ~reg:Qppm_ast.Anc (Lit 7) Qppm_ast.Z ] (slot (Lit 0));
         frame (slot (Lit 0)) (Lit 0);
       ])

let lp2_source =
  {
    (file
       (Qppm_ast.seq_all
          [
            measure [ factor (Lit 0) Qppm_ast.X; factor (Lit 1) Qppm_ast.X ] (slot (Lit 0));
            frame (slot (Lit 0)) (Lit 0);
          ]))
    with
    code_decl = Some ("lp2", 3);
  }

let steane_two_block_source =
  {
    (file
       (Qppm_ast.seq_all
          [ measure [ factor (Lit 0) Qppm_ast.Y; z (Lit 1) ] (slot (Lit 0)); frame (slot (Lit 0)) (Lit 1) ]))
    with
    code_decl = Some ("steane", 3);
  }

let lp2_three_logical_source =
  {
    (file
       (Qppm_ast.seq_all
          [
            measure [ factor (Lit 0) Qppm_ast.X; factor (Lit 1) Qppm_ast.Y; z (Lit 2) ] (slot (Lit 0));
            frame (slot (Lit 0)) (Lit 2);
          ]))
    with
    code_decl = Some ("lp2", 3);
  }

let ccz_port_source =
  file
    (Qppm_ast.seq_all
       [
         Qppm_ast.PrepMagic (Qppm_ast.CczState, Lit 7);
         measure [ z (Lit 0); factor ~reg:Qppm_ast.Anc (Lit 9) Qppm_ast.Z ] (slot (Lit 0));
       ])

let rotation_source =
  file ~params:[ "e"; "cost"; "a"; "c" ]
    (Qppm_ast.PpmRot
       {
         pneg = true;
         paxis = [ z (Lit 0) ];
         pexp = Var "e";
         pmagic = Var "cost";
         anc_lo = Lit 0;
         anc_hi = Var "a";
         c_lo = Lit 0;
         c_hi = Var "c";
       })

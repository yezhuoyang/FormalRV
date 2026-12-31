(* The Toffoli form `TofAndOpen` (rules S-AND and S-AND-OPEN, `Ppmc.and_tel`): the AND of two
   wires written to a clean target through one |CCZ> and three |Y+>, with products of Z letters
   and single-qubit X readouts only.

   On the state vector of the .qppm source, from random product inputs on the controls: the
   template leaves the state that the Toffoli through a plain |CCZ> (`Ppmc.ccx_tel`) leaves, for
   every run's own outcomes; before its two conditional CNOTs it measures products of Z letters
   and single qubits in X only; on a target that is not |0> it is another channel, which is why the form is an
   option of a source whose Toffolis are ANDs into clean qubits.  Then the measured adder of
   FormalRV/Examples/MeasAdder compiled with the form and with |AutoCCZ>: the same sums.  Last,
   rule S-HX: the quarter rotation about an X axis with its ancilla coupled in X, and a program
   whose Hadamard is not read out next; rule M-CxPCx: a Pauli between two equal CNOTs; and rule
   S-CXCX: two CNOTs from one control. *)
open Formalrv_compile
open Qppm_ast
module SV = Qppm_statevector

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let empty : qppm_file = Qppm_parse.parse_file "program[q: 3, c: 1]:\n  measure Z q[0] -> c[0]\n"

let rec leaves = function
  | App (a, b) -> leaves a @ leaves b
  | Cond (_, b) | CondNot (_, b) -> leaves b
  | l -> [ l ]

let () =
  let lit k = Gexpr.Lit k in
  let and_ = Ppmc.and_tel (lit 0) (lit 0) (lit 0) (lit 1) (lit 2) in
  let ccx = Ppmc.ccx_tel (lit 0) (lit 0) (lit 0) (lit 1) (lit 2) in
  let data = List.init 3 (fun i -> (Q, i)) in
  let run ?(target = false) body seed =
    let st = SV.create seed in
    SV.seed_inputs st (if target then data else [ (Q, 0); (Q, 1) ]);
    SV.run st empty [] body;
    SV.reduced st data
  in
  let seeds = List.init 48 Fun.id in
  check "on a clean target the template leaves the Toffoli's state, on 48 runs"
    (List.for_all (fun s -> SV.close (run and_ s) (run ccx s)) seeds);
  check "on a target in another state it does not: the form assumes a clean target"
    (List.exists (fun s -> not (SV.close (run ~target:true and_ s) (run ~target:true ccx s))) seeds);
  let products = List.filter_map (function MeasP (fs, _) -> Some fs | _ -> None) (leaves and_) in
  (* the state's part: everything before the two conditional CNOTs *)
  let site (f : pfactor) = match Gexpr.fold f.qubit with Gexpr.Lit k -> k | _ -> -1 in
  let core =
    List.filter (fun fs -> not (List.exists (fun (f : pfactor) -> f.reg = Anc && site f >= 6) fs)) products
  in
  check "twelve measurements before the fix-ups: five products and seven single-qubit readouts"
    (List.length core = 12 && List.length (List.filter (fun fs -> List.length fs > 1) core) = 5);
  check "each of those products has Z letters only, and each single measurement is an X readout"
    (List.for_all
       (fun fs ->
         match fs with
         | [ (f : pfactor) ] -> f.kind = X
         | fs -> List.for_all (fun (f : pfactor) -> f.kind = Z) fs)
       core);
  check "no factor is under a record"
    (List.for_all (List.for_all (fun (f : pfactor) -> f.sel = None)) products);
  check "the demands of the selection pass are the template's: 12 sites, 24 records"
    (Pass_select.anc_demand (Pass_select.AndTel (lit 0, lit 1, lit 2)) = 12
    && Pass_select.rec_demand (Pass_select.AndTel (lit 0, lit 1, lit 2)) = 24);
  (* the measured adder, every Toffoli of which is an AND into a clean carry *)
  let source = Test_support.repo "FormalRV/Examples/MeasAdder/MeasAdder.prog" in
  let compile form =
    Pass_select.tof_form := form;
    Fun.protect
      ~finally:(fun () -> Pass_select.tof_form := Pass_select.TofOff)
      (fun () -> Qppm_parse.parse_file (Progc.compile_path source))
  in
  let auto = compile Pass_select.TofAutoOpen and anded = compile Pass_select.TofAndOpen in
  let count species (f : qppm_file) =
    let rec go = function
      | App (a, b) -> go a + go b
      | Cond (_, b)
      | CondNot (_, b)
      | ForRange (_, _, _, b)
      | ForRangeH (_, _, _, b)
      | ForRangeDown (_, _, b)
      | Embed (_, b) ->
          go b
      | Ite (_, a, b) -> go a + go b
      | PrepMagic (k, _) when k = species -> 1
      | _ -> 0
    in
    List.fold_left (fun acc (g : gadget) -> acc + go g.gbody) 0 f.gadgets
  in
  check "with the form the adder's source names no |AutoCCZ> and one |CCZ> per Toffoli site"
    (count AutoCczState anded = 0
    && count CczState anded = count AutoCczState auto
    && count CczState anded > 0);
  List.iter
    (fun n ->
      let wires = List.init (3 * n) (fun i -> (Q, i)) in
      let inputs = List.filter (fun (_, i) -> i mod 3 <> 2) wires in
      let run (file : qppm_file) seed =
        let st = SV.create seed in
        SV.seed_inputs st inputs;
        SV.run st file [ ("n", n) ] (Call ("gidneyAddMeasured", [ lit n; lit (3 * n) ], MapId));
        SV.reduced st wires
      in
      check
        (Printf.sprintf
           "the %d-bit measured adder: the same state with the form as with |AutoCCZ>, on 12 runs" n)
        (List.for_all (fun s -> SV.close (run anded s) (run auto s)) (List.init 12 Fun.id)))
    [ 2; 3; 4 ];
  (* rule S-HX: a quarter rotation about an X axis through `X_q X_anc`, and the Hadamard that
     is not read out next *)
  let xq neg = { rneg = neg; rexp = lit 2; raxis = [ { qubit = lit 0; kind = X; reg = Q; sel = None } ] } in
  let quarter body seed =
    let st = SV.create seed in
    SV.seed_inputs st [ (Q, 0); (Q, 1) ];
    SV.run st empty [] body;
    SV.reduced st [ (Q, 0); (Q, 1) ]
  in
  List.iter
    (fun neg ->
      check
        (Printf.sprintf "the X-coupled quarter rotation is the quarter rotation (%s), on 24 runs"
           (if neg then "negative" else "positive"))
        (List.for_all
           (fun s ->
             SV.close
               (quarter (Ppmc.quarter_rot_x (lit 0) (lit 0) (xq neg)) s)
               (quarter (Ppmc.quarter_rot (lit 0) (lit 0) (xq neg)) s))
           (List.init 24 Fun.id)))
    [ false; true ];
  let text =
    "program hx[q: 3, c: 1]:\n\
    \  H(0)\n\
    \  CX(1, 0)\n\
    \  H(2)\n\
    \  measure (2) \xe2\x86\xa6 c[0]\n\
    \  when c[0]:\n\
    \    X(2)\n"
  in
  let lower form =
    let path = Filename.temp_file "formalrv-hx-" ".prog" in
    Fun.protect
      ~finally:(fun () ->
        Sys.remove path;
        Pass_select.tof_form := Pass_select.TofOff)
      (fun () ->
        let out = open_out_bin path in
        output_string out text;
        close_out out;
        Pass_select.tof_form := form;
        Qppm_parse.parse_file (Progc.compile_path path))
  in
  let plain = lower Pass_select.TofOff and cat = lower Pass_select.TofAndOpen in
  let body (f : qppm_file) = match f.prog_body with Some b -> b | None -> failwith "and form: no program" in
  let products (f : qppm_file) =
    List.filter_map (function MeasP (fs, _) -> Some fs | _ -> None) (leaves (body f))
  in
  let mixed fs =
    List.exists (fun (f : pfactor) -> f.kind = X) fs && List.exists (fun (f : pfactor) -> f.kind = Z) fs
  in
  let on wire fs = List.exists (fun (f : pfactor) -> f.reg = Q && Gexpr.fold f.qubit = lit wire) fs in
  (* on wire 0 alone: the X quarter of the Hadamard and the last quarter of the CNOT, which the
     encoded stage fuses with the CNOT's other two *)
  let alone f = List.length (List.filter (fun fs -> mixed fs && on 0 fs && not (on 1 fs)) (products f)) in
  check "without the form the Hadamard on wire 0 measures a product of an X and a Z letter" (alone plain = 2);
  check "with the form it does not, and the Hadamard read out next keeps its text"
    (alone cat = 1 && List.exists (fun fs -> mixed fs && on 2 fs) (products cat));
  let state (f : qppm_file) seed =
    let st = SV.create seed in
    SV.seed_inputs st [ (Q, 0); (Q, 1); (Q, 2) ];
    SV.run st f [] (body f);
    SV.reduced st [ (Q, 0); (Q, 1) ]
  in
  check "the program with the form leaves the state it leaves without, on 24 runs"
    (List.for_all (fun s -> SV.close (state cat s) (state plain s)) (List.init 24 Fun.id));
  (* rule M-CxPCx: a Pauli between two equal CNOTs *)
  let lower_text text form =
    let path = Filename.temp_file "formalrv-cxp-" ".prog" in
    Fun.protect
      ~finally:(fun () ->
        Sys.remove path;
        Pass_select.tof_form := Pass_select.TofOff)
      (fun () ->
        let out = open_out_bin path in
        output_string out text;
        close_out out;
        Pass_select.tof_form := form;
        Qppm_parse.parse_file (Progc.compile_path path))
  in
  List.iter
    (fun (name, gate, moves) ->
      let text = Printf.sprintf "program cxp[q: 2, c: 1]:\n  CX(0, 1)\n  %s\n  CX(0, 1)\n" gate in
      let plain = lower_text text Pass_select.TofOff and cat = lower_text text Pass_select.TofAndOpen in
      let state (f : qppm_file) seed =
        let st = SV.create seed in
        SV.seed_inputs st [ (Q, 0); (Q, 1) ];
        SV.run st f [] (body f);
        SV.reduced st [ (Q, 0); (Q, 1) ]
      in
      check
        (Printf.sprintf "CX %s CX with the form measures nothing and leaves the same state, on 16 runs" name)
        (* a Pauli the CNOT moves leaves four quarter rotations without the form *)
        (products cat = []
        && products plain <> [] = moves
        && List.for_all (fun s -> SV.close (state cat s) (state plain s)) (List.init 16 Fun.id)))
    [
      ("Z on the target", "Z(1)", true);
      ("X on the control", "X(0)", true);
      ("Z on the control", "Z(0)", false);
      ("X on the target", "X(1)", false);
    ];
  (* rule S-CXCX: two CNOTs from one control are selected one by one *)
  let text = "program pair[q: 3, c: 1]:\n  CX(0, 1)\n  CX(0, 2)\n" in
  let plain = lower_text text Pass_select.TofOff and cat = lower_text text Pass_select.TofAndOpen in
  let state (f : qppm_file) seed =
    let st = SV.create seed in
    SV.seed_inputs st [ (Q, 0); (Q, 1); (Q, 2) ];
    SV.run st f [] (body f);
    SV.reduced st [ (Q, 0); (Q, 1); (Q, 2) ]
  in
  let quarters f =
    List.length (List.filter (function PrepMagic (YPlus, _) -> true | _ -> false) (leaves (body f)))
  in
  check
    "two CNOTs from one control: four quarters without the form, the six of two whole CNOTs with it, the \
     same state on 16 runs"
    (quarters plain = 4
    && quarters cat = 6
    && List.for_all (fun s -> SV.close (state cat s) (state plain s)) (List.init 16 Fun.id));
  (* a program compiled with the form: FormalRV/Audit/AliceBob/AliceBob.prog.  Its lowered text
     takes |CCZ> states in four gadgets, the three cells of the adder and the power products of a
     lookup; each leaves the state it leaves through |AutoCCZ> *)
  let compile form =
    Pass_select.tof_form := form;
    Fun.protect
      ~finally:(fun () -> Pass_select.tof_form := Pass_select.TofOff)
      (fun () ->
        Test_support.in_repository (fun () ->
            Qppm_parse.parse_file (Progc.compile_path "FormalRV/Audit/AliceBob/AliceBob.prog")))
  in
  let auto = compile Pass_select.TofAutoOpen and anded = compile Pass_select.TofAndOpen in
  let rec deep = function
    | App (a, b) -> deep a @ deep b
    | Cond (_, b)
    | CondNot (_, b)
    | ForRange (_, _, _, b)
    | ForRangeH (_, _, _, b)
    | ForRangeDown (_, _, b)
    | Embed (_, b) ->
        deep b
    | Ite (_, a, b) -> deep a @ deep b
    | l -> [ l ]
  in
  let takes (g : gadget) =
    List.exists (function PrepMagic (CczState, _) -> true | _ -> false) (deep g.gbody)
  in
  check
    "the audit program's |CCZ> states are taken by gidneyFirst, gidneyInterior, gidneyLast and powerProduct"
    (List.sort compare
       (List.filter_map (fun (g : gadget) -> if takes g then Some g.gname else None) anded.gadgets)
    = [ "gidneyFirst"; "gidneyInterior"; "gidneyLast"; "powerProduct" ]);
  let same name call wires inputs runs =
    let run (file : qppm_file) seed =
      let st = SV.create seed in
      SV.seed_inputs st inputs;
      SV.run st file [] call;
      SV.reduced st wires
    in
    check
      (Printf.sprintf "%s of the audit program: the same state with the form as with |AutoCCZ>, on %d runs"
         name runs)
      (List.for_all (fun s -> SV.close (run anded s) (run auto s)) (List.init runs Fun.id))
  in
  List.iter
    (fun k ->
      let wires = List.init (k + (1 lsl k)) (fun i -> (Q, i)) in
      same
        (Printf.sprintf "powerProduct(%d)" k)
        (Call ("powerProduct", [ lit k; lit 0; lit k ], MapId))
        wires
        (List.init k (fun i -> (Q, i)))
        8)
    [ 2; 3 ];
  List.iter
    (fun n ->
      let wires = List.init (3 * n) (fun i -> (Q, i)) in
      same
        (Printf.sprintf "gidneyAddNoCarry(%d)" n)
        (Call ("gidneyAddNoCarry", [ lit n; lit (3 * n) ], MapId))
        wires
        (List.filter (fun (_, i) -> i mod 3 <> 2) wires)
        8)
    [ 2; 3 ];
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
  else print_endline "and form: all checks pass"

(* The exponent reduction of FormalRV/Audit/AliceBob/AliceBob.prog against Gidney2025.prog's.

   One step of the long division subtracts `modulus * 2^(n - cl)` on n + 1 qubits and adds it back
   on n qubits under the sign.  `Gidney2025.prog`'s loop (`gLoop2`, `gUnloop2`) calls its step
   (`gLoop2Step`, `gUnloop2Step`) over the whole register.  The constant's low n - cl bits are zero,
   so the step on n + 1 qubits is the same step at n = cl, placed n - cl qubits up: the paper's
   window of ell + 1 qubits (arXiv:2610.37839, Lemma `lemma:efficient_modular_reduction`).
   `AliceBob.prog`'s loops (`abReduce`, `abUnreduce`) call Gidney2025.prog's step that way.

   On the state vector of the two .qppm sources, from random product inputs on the register:
   - the step at (n, dlogBase) and the step at (cl, dlogBase + 3 (n - cl)) leave the same state, and
     so do the inverse steps, at n = 3 and cl = 2 with the moduli 2 and 3;
   - `abReduce` leaves the state of `gLoop2` and `abUnreduce` that of `gUnloop2`, at D = 4 and
     cl = 2 with the same moduli.
   The Lean statement of the first is `WindowArith.window_step` and `window_unstep`
   (FormalRV/Audit/AliceBob/Semantic/Reduce/WindowArith.lean). *)
open Formalrv_compile
open Qppm_ast
module SV = Qppm_statevector

let fails = ref 0
let check what ok = if ok then Printf.printf "ok   %s\n" what else (incr fails; Printf.printf "FAIL %s\n" what)

let () =
  let lit k = Gexpr.Lit k in
  (* the headers' `use` lines name files from the repository root *)
  let root = Filename.dirname (SV.repo_path "FormalRV/Audit") |> Filename.dirname in
  let compile path =
    let here = Sys.getcwd () in
    Sys.chdir root;
    Pass_select.tof_form := Pass_select.TofAutoOpen;
    Fun.protect ~finally:(fun () -> Pass_select.tof_form := Pass_select.TofOff; Sys.chdir here)
      (fun () -> Qppm_parse.parse_file (Progc.compile_path path)) in
  let gidney = compile "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  and alicebob = compile "FormalRV/Audit/AliceBob/AliceBob.prog" in
  let cl = 2 in
  (* [positions] of the register: three wires a position, the value on the middle one *)
  let run positions (file : qppm_file) gadget args seed =
    let wires = List.init (3 * positions) (fun i -> (Q, i)) in
    let register = List.filter (fun (_, i) -> i mod 3 = 1) wires in
    let st = SV.create seed in
    SV.seed_inputs st register;
    SV.run st file [] (Call (gadget, List.map lit args, MapId));
    SV.reduced st wires in
  let same what a b = check what (List.for_all (fun s -> SV.close (a s) (b s)) (List.init 4 Fun.id)) in
  (* the step on the window *)
  let n = 3 in
  List.iter (fun step ->
      List.iter (fun modulus ->
          same (Printf.sprintf "%s at n = cl = %d, %d qubits up, is %s at n = %d, modulus %d, on 4 runs"
                  step cl (n - cl) step n modulus)
            (run (n + 2) gidney step [ cl; cl; modulus; 3 * (n - cl); 3 * (n + 2) ])
            (run (n + 2) gidney step [ n; cl; modulus; 0; 3 * (n + 2) ]))
        [ 2; 3 ])
    [ "gLoop2Step"; "gUnloop2Step" ];
  (* the loops *)
  let d = 4 in
  List.iter (fun (theirs, ours) ->
      List.iter (fun modulus ->
          same (Printf.sprintf "%s is %s at D = %d, cl = %d, modulus %d, on 4 runs" ours theirs d cl modulus)
            (run (d + 2) alicebob ours [ d; cl; modulus; 0; 3 * (d + 2) ])
            (run (d + 2) gidney theirs [ d; cl; modulus; 0; 3 * (d + 2) ]))
        [ 2; 3 ])
    [ ("gLoop2", "abReduce"); ("gUnloop2", "abUnreduce") ];
  if !fails > 0 then (Printf.printf "%d checks failed\n" !fails; exit 1)
  else print_endline "alicebob reduce: the step on the window and the two loops leave the states of Gidney2025.prog's"

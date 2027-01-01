(* The one-basis model (Code.with_basis_phases, Code.measure_count, Sysc_machine.check_bases; CainXu2026 F22): one
   ancilla set measures a CSS code's X checks in one round and its Z checks in the next.
   - a code whose checks are all X, then all Z, gets the phases `x` and `z`; its measure qubits are the larger basis;
   - a code in another order, with a mixed or a signed check, or with phases of its own is left as it was;
   - the machine input `check_bases: 1 total` (`spec inputs.maintenance`) is read, and another value refused;
   - a compile under background maintenance on that machine states the model on `spec maintenance`
     (`check_bases: 1 total`), the Z round as `spec maintenance.z` whose period is both rounds, and holds the larger
     basis's measure qubits a block; on the machine without the input the contracts are as before. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let holds = Test_support.contains
let surface = Code.resolve ~declared:[] "surface" 3
let kind h = Code.uniform_kind h

(* the same checks, X first then Z *)
let css =
  {
    surface with
    Code.stabs =
      List.filter (fun h -> kind h = Some Code.PX) surface.Code.stabs
      @ List.filter (fun h -> kind h = Some Code.PZ) surface.Code.stabs;
  }

let nx = List.length (List.filter (fun h -> kind h = Some Code.PX) css.Code.stabs)
let nz = List.length css.Code.stabs - nx

let machine_text inputs =
  "machine { qubits: 100000000 total, decoders: 640 total, factories: 8 total, classical_data_bandwidth: \
   10000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, \
   max_parallel_gates: 1000000 total, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 \
   ns, route_latency_ns: 100 ns, decoder_latency_ns: 20000 ns, magic_state_latency_ns: 135000 ns, \
   pauli_frame_update_ns: 25 ns, decoder_window_rounds: 8 total }\n" ^ inputs

let one_basis_input = "spec inputs.maintenance:\n  resource { check_bases: 1 total }\n"

let source =
  String.concat "\n"
    [ "program[q: 3, c: 40]:"; "  measure Z q[0] Z q[1] -> c[0]"; "  measure X q[1] X q[2] -> c[1]"; "" ]

let listing text =
  Parameter_point.point := Some [];
  let machine = Sysc_machine.of_text text in
  let qec = (Qec_lowering.compile_with Qec_lowering.Chain css (Qppm_parse.parse_file source)).Rules1.file in
  let out =
    Sysc.compile ~maintain:true ~keep_ir:false ~opts:[ "derive-contracts"; "pack-calls" ]
      ~machine_inputs:(Machine_text.machine_inputs text) ~machine ~spec_text:""
      (Qec_text_input.parse (Qec_print.render qec))
  in
  Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file

let () =
  check "the fixture is a CSS code with both bases" (nx > 0 && nz > 0);
  let b = Code.with_basis_phases css in
  check "X first, then Z: two phases x and z of period 1"
    (match b.Code.phases with
    | [ px; pz ] ->
        px.Code.pname = "x" && pz.Code.pname = "z" && px.Code.lo = 0 && px.Code.hi = nx && pz.Code.lo = nx
        && pz.Code.hi = nx + nz
        && Gexpr.fold px.Code.period = Gexpr.Lit 1
        && Gexpr.fold pz.Code.period = Gexpr.Lit 1
    | _ -> false);
  check "the measure qubits: the larger basis under one basis, every check otherwise"
    (Code.measure_count ~one_basis:true b = max nx nz
    && Code.measure_count ~one_basis:false b = nx + nz
    && Code.measure_count ~one_basis:true css = nx + nz);
  let zx = { css with Code.stabs = List.rev css.Code.stabs } in
  check "control: Z checks first leaves the code as it was" ((Code.with_basis_phases zx).Code.phases = []);
  let signed =
    {
      css with
      Code.stabs = (match css.Code.stabs with h :: r -> { h with Code.negative = true } :: r | [] -> []);
    }
  in
  check "control: a signed check leaves the code as it was" ((Code.with_basis_phases signed).Code.phases = []);
  check "control: a code with phases of its own is left as it was" (Code.with_basis_phases b == b);
  check "the machine input is read"
    ((Sysc_machine.of_text (machine_text one_basis_input)).Sysc_machine.check_bases = Some 1
    && (Sysc_machine.of_text (machine_text "")).Sysc_machine.check_bases = None);
  check "control: check_bases 3 is refused"
    (try
       ignore
         (Sysc_machine.of_text
            (machine_text "spec inputs.maintenance:\n  resource { check_bases: 3 total }\n"));
       false
     with _ -> true);
  let one = listing (machine_text one_basis_input) and both = listing (machine_text "") in
  check "on the one-basis machine, spec maintenance states check_bases 1" (holds one "check_bases: 1 total");
  let rx = Test_support.resource one "maintenance" "round"
  and rz = Test_support.resource one "maintenance.z" "round" in
  check "the Z round is spec maintenance.z, its period both rounds"
    (rx > 0 && rz > 0 && Test_support.resource one "maintenance.z" "period" = rx + rz);
  check "a block holds the larger basis's measure qubits"
    (Test_support.resource one "maintenance" "measure_qubits" = nx
    && Test_support.resource one "maintenance.z" "measure_qubits" = nz);
  check "on the committed machine nothing changes: every check each round"
    ((not (holds both "check_bases"))
    && (not (holds both "spec maintenance.z:"))
    && Test_support.resource both "maintenance" "measure_qubits" = nx + nz);
  Printf.printf "rounds: one basis %d + %d ns, both bases %d ns\n" rx rz
    (Test_support.resource both "maintenance" "round");
  if !fails > 0 then (
    Printf.printf "one_basis: %d failures\n" !fails;
    exit 1)
  else print_endline "one_basis: all checks passed"

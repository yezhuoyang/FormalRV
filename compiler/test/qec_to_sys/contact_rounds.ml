(* `contact-rounds` (Round_helpers.contact_trip and contact variants; off by default; GidneyEkera2021 F18, Jacinto2026 F14
   and F17, Gidney2025 F22 and F23).

   A merge of two data qubits, fused with its rounds (`seam-layer`, `seam-rounds`), its cat's contacts with each block
   moved into a variant of the block's round helper.  Checked:
   - C2 on a variant on its own: the base round with its contacts first passes; a contact after a check's operation on
     its qubit, a contact missing, and a contact onto another site are refused;
   - the compiled merge: with the option the rounds are calls of the variants, which name the cat's base, and the C2
     and L1 checks of the compile accept them; without it nothing changes. *)
open Formalrv_compile
open Sysc_ir

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let has = Prog.contains_sub
let surface d = Code.resolve ~declared:[] "surface" d
let code = surface 3
let refused f = match f () with _ -> false | exception Fragment_simulation.Mismatch _ -> true

(* C2 on a variant on its own *)
let () =
  Sysc_expand.reset ();
  let base = Round_helpers.round_helper_named code "surfaceRound" in
  let row = List.hd code.Code.log_z in
  let contacts = List.mapi (fun j (i, _) -> ("CZ", i, j)) row.Code.sites in
  let name = Round_helpers.contact_variant "surfaceRound" contacts in
  let u = Round_helpers.round_helper_named code name in
  check "the variant is the base round's kind" (Expand_env.round_helper_kind name = Some (false, None));
  check "the variant names its cat's base" (u.uformals = base.uformals @ [ "kbase" ]);
  check "C2 accepts the variant: its contacts first, then the base round"
    (Round_templates.check_helper code u = Round_templates.check_helper code base);
  let contact (g, i, j) =
    Op
      (G2
         ( g,
           QP (Gexpr.fold (Gexpr.Add (Gexpr.Var "kbase", Gexpr.Lit j))),
           QD (Gexpr.fold (Gexpr.Add (Gexpr.Var "dbase", Gexpr.Lit i))) ))
  in
  let late =
    {
      u with
      ubody = seq_all (List.map contact (List.tl contacts) @ [ base.ubody; contact (List.hd contacts) ]);
    }
  in
  check "C2 refuses a contact after a check's operation"
    (refused (fun () -> Round_templates.check_helper code late));
  let missing = { u with ubody = seq_all (List.map contact (List.tl contacts) @ [ base.ubody ]) } in
  check "C2 refuses a variant missing a contact"
    (refused (fun () -> Round_templates.check_helper code missing));
  let moved =
    {
      u with
      ubody =
        seq_all
          (List.map contact (List.map (fun (g, i, j) -> (g, (i + 1) mod code.Code.n, j)) contacts)
          @ [ base.ubody ]);
    }
  in
  check "C2 refuses a contact onto another site" (refused (fun () -> Round_templates.check_helper code moved));
  Sysc_expand.reset ()

(* the compiled merge *)
let machine =
  String.concat ""
    [
      "machine { qubits: 100000000 total, factories: 2 total, max_parallel_gates: 100000000 total, decoders: \
       100000 total, ";
      "classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 100000000 qubits/us, \
       ancilla_bandwidth: 100000000 qubits/us, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 475 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, ";
      "decoder_latency_ns: 10000 ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 40 ns }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 100000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

let recipe =
  [
    "pack-calls";
    "pipeline-loops";
    "cat-checks";
    "layered-rounds";
    "route-rounds";
    "colour-rounds";
    "pack-loops";
    "adaptive-pitch";
    "independent-trips";
    "seam-layer";
    "seam-rounds";
  ]

let compile text opts =
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:(recipe @ opts) ~machine:(Sysc_machine.of_text machine)
      ~spec_text (Qec_text_input.parse text)
  in
  Sys_render.render out.Compile_output.file

let () =
  try
    let joint = "program[q: 2, c: 1]:\n  measure Z q[0] Z q[1] -> c[0]\n" in
    let r = Qec_lowering.compile_with Qec_lowering.Chain (surface 5) (Qppm_parse.parse_file joint) in
    let q = Qec_print.render r.Rules1.file in
    let off = compile q [] and on = compile q [ "contact-rounds" ] in
    check "off: no contact round" (not (has "__ct" off));
    check "on: the blocks' rounds are contact rounds, each passed its cat's base"
      (has "gadget surfaceRound__ct" on
      && has "(dbase, abase, cbase, kbase)" on
      && has "call surfaceRound__ct" on);
    check "on: the trip names no contact outside the rounds"
      (not
         (List.exists
            (fun l -> has "CZ  ancilla[" l && has "data[" l && not (has "kbase" l))
            (String.split_on_char '\n' on)))
  with e -> check ("compile: " ^ Printexc.to_string e) false

let () = if !fails > 0 then exit 1

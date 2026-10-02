(* R2 closes a loop whose period reads a table but does not mention its binder.

   With declared steps on (FORMALRV_DECLARED_STEPS=1, docs/design/DECLARED_TRIP_CLOCKS.md),
   `Sys_ast.declared_step` calls every table-reading period a step, while the lowering records a
   start (the origin of the step sum) only for a serial period that moves with its binder.  A 0/1
   guard loop around a table-guarded operation, `if p: if (T[i] >> k) % 2 = 1: CZ`, has a period
   that reads the table and no recorded start, and so does every row trip of the grid-layers
   rewrite of a table-guarded grid (`--opt grid-layers`, the fits test around each pair).  R2 used
   to refuse such a gadget: "cannot bound generated release completion in the gadget's scalar
   scope".
   - `completion_bound` closes such a loop as an ordinary loop: a period that does not mention the
     binder means the same as a step or as `every` (k equal steps sum to k steps);
   - a period that mentions its binder, without a recorded start, is still unbounded;
   - a recorded start still closes a step loop at the start plus the sum of its steps;
   - end to end (R1, the `.qec` text, R2 with declared steps): a nested table guard and a
     table-guarded grid compile, with and without grid layers, and the rewrite has its parallel
     row loop. *)

open Formalrv_compile
open Gexpr

let failures = ref 0
let check name ok = if not ok then (incr failures; Printf.printf "FAIL %s\n%!" name)

let () = Unix.putenv "FORMALRV_DECLARED_STEPS" "1"

let release at =
  Sys_ast.Op (Sys_ast.mk (Sys_ast.ReleaseAncilla (Lit 1)) ~at ~sites:[ Sys_ast.site_at Sys_ast.RAnc (Lit 0) ])

let bound p = Rules2.completion_bound Rules2.default_machine (fun _ _ -> None) p

let () =
  let bit = Mod (Arr ("T", Var "i"), Lit 2) in
  let period = Mul (Lit 25, bit) in
  let guard = Sys_ast.ForRange ("rv_g0", Lit 0, Var "p", period, release (Lit 10)) in
  check "a table-reading period is a declared step" (Sys_ast.declared_step "rv_g0" period);
  (match bound guard with
   | None -> check "a guard loop with a table-reading period and no start is closed" false
   | Some e ->
       check "the bound does not name the loop's binder" (not (mentions "rv_g0" e));
       check "a guard that does not run ends at zero" (fold (subst_idx [ "p", Lit 0 ] e) = Lit 0);
       (match fold (subst_idx [ "p", Lit 1 ] e) with
        | Lit t -> check "a guard that runs ends after its release" (t >= 10)
        | _ -> check "one trip needs no period" false));
  let moving = Sys_ast.ForRange ("j", Lit 0, Var "n", Mul (Lit 25, Mod (Arr ("T", Var "j"), Lit 2)),
                                 release (Lit 10)) in
  check "a period in its binder without a recorded start stays unbounded" (bound moving = None);
  let started = Sys_ast.note_loop_start
      (Sys_ast.ForRange ("j", Lit 0, Var "n", Mul (Lit 25, Mod (Arr ("T", Var "j"), Lit 2)), release (Lit 10)))
      (Lit 100) in
  check "a recorded start closes a step loop" (bound started <> None);
  print_endline "table guard release: completion bounds"

(* The two shapes as ppmc lowers them: a CZ grid under a table bit, and a table guard nested in a
   parameter guard. *)
let qppm = {|code surface d=3

params  n

gadget maskedPhaseFlips(kL, kH, ppLow, ppHigh, tOff):
  for 0 <= mL < 2^(kL):
    for 0 <= mH < 2^(kH):
      if (Tbar[tOff+mL] >> mH) % 2 = 1:
        prepare |Y+> -> anc[mL·(2^(kH)·3)+mH·3]
        measure Z q[ppLow+mL] Z anc[mL·(2^(kH)·3)+mH·3] -> m[mL·(2^(kH)·6)+mH·6]
        measure X anc[mL·(2^(kH)·3)+mH·3] -> m[mL·(2^(kH)·6)+mH·6+1]
        when m[mL·(2^(kH)·6)+mH·6]:
          frame Z q[ppLow+mL]
        when m[mL·(2^(kH)·6)+mH·6+1]:
          frame Z q[ppLow+mL]
        frame Z q[ppLow+mL]
        prepare |Y+> -> anc[mL·(2^(kH)·3)+mH·3+1]
        measure Z q[ppHigh+mH] Z anc[mL·(2^(kH)·3)+mH·3+1] -> m[mL·(2^(kH)·6)+mH·6+2]
        measure X anc[mL·(2^(kH)·3)+mH·3+1] -> m[mL·(2^(kH)·6)+mH·6+3]
        when m[mL·(2^(kH)·6)+mH·6+2]:
          frame Z q[ppHigh+mH]
        when m[mL·(2^(kH)·6)+mH·6+3]:
          frame Z q[ppHigh+mH]
        frame Z q[ppHigh+mH]
        prepare |Y+> -> anc[mL·(2^(kH)·3)+mH·3+2]
        measure Z q[ppLow+mL] Z q[ppHigh+mH] Z anc[mL·(2^(kH)·3)+mH·3+2] -> m[mL·(2^(kH)·6)+mH·6+4]
        measure X anc[mL·(2^(kH)·3)+mH·3+2] -> m[mL·(2^(kH)·6)+mH·6+5]
        when m[mL·(2^(kH)·6)+mH·6+4]:
          frame Z q[ppLow+mL] Z q[ppHigh+mH]
        when m[mL·(2^(kH)·6)+mH·6+5]:
          frame Z q[ppLow+mL] Z q[ppHigh+mH]

gadget tableGuardedPair(s, pa, pb, tOff):
  if s != 0:
    if (Tbar[tOff] >> 0) % 2 = 1:
      prepare |Y+> -> anc[0]
      measure Z q[pa] Z anc[0] -> m[0]
      measure X anc[0] -> m[1]
      when m[0]:
        frame Z q[pa]
      when m[1]:
        frame Z q[pa]
      frame Z q[pa]
      prepare |Y+> -> anc[1]
      measure Z q[pb] Z anc[1] -> m[2]
      measure X anc[1] -> m[3]
      when m[2]:
        frame Z q[pb]
      when m[3]:
        frame Z q[pb]
      frame Z q[pb]
      prepare |Y+> -> anc[2]
      measure Z q[pa] Z q[pb] Z anc[2] -> m[4]
      measure X anc[2] -> m[5]
      when m[4]:
        frame Z q[pa] Z q[pb]
      when m[5]:
        frame Z q[pa] Z q[pb]

program[q: 8, c: 9]:
  maskedPhaseFlips(2, 2, 0, 4, 0) @ id()
  tableGuardedPair(1, 0, 4, 0) @ id()

spec maskedPhaseFlips:
  resource   { meas: 2^(kL)·(2^(kH)·6), frame: 2^(kL)·(2^(kH)·8), magicT: 0, synthEps: 0 }

spec tableGuardedPair:
  resource   { meas: 6, frame: 8, magicT: 0, synthEps: 0 }

spec program:
  requires  8 ≤ dim
  outcomes  none
  resource   { meas: 2^(2)·(2^(2)·6)+6, frame: 2^(2)·(2^(2)·8)+8, magicT: 0, synthEps: 0, bound: upper }
|}

let machine_text =
  "machine { qubits: 100000000 total, factories: 28 total, max_parallel_gates: 100000000 total, decoders: 100000 total, \
   classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
   ancilla_bandwidth: 1000000000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, \
   route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 40 ns }\n\n\
   spec factory:\n  resource { output_qubits: 9 total, workspace_qubits: 2000 total, latency: 135000 ns, gates: 1000 total, \
   decoders: 4 total, classical_data_bandwidth: 1000 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n"

let contains text part =
  let n = String.length part in
  let rec go i = i + n <= String.length text && (String.sub text i n = part || go (i + 1)) in
  go 0

let () =
  List.iter (fun grid ->
      let name = if grid then "with grid layers" else "without grid layers" in
      let input = Qppm_parse.parse_file qppm in
      let input =
        if not grid then input
        else begin
          let input, r = Grid_layers.apply input in
          check (name ^ ": the table-guarded grid is rewritten") (r.grids = 1);
          input
        end in
      let code = Code.resolve ~declared:input.Qppm_ast.codes_decl "surface" 3 in
      let lowered = Rules1.compile code input in
      check (name ^ ": R1 lowers every gadget") (lowered.Rules1.refusals = []);
      let qec = Qec_text_input.parse (Qec_print.render lowered.Rules1.file) in
      let code = List.hd qec.Qec_ast.codes in
      let mkvs = Machine_decl.required_of_text machine_text in
      let m = Rules2.machine_of_kvs mkvs in
      let factory = Factory_decl.of_text machine_text in
      match Rules2.compile ~m ?factory ~mkvs code qec with
      | exception Rules2.Refuse2 why -> check (name ^ ": R2 refused: " ^ why) false
      | output ->
          let text = Sys_ast.render output in
          check (name ^ ": both gadgets are compiled")
            (List.length output.Sys_ast.gadgets >= 2);
          check (name ^ ": the parallel row loop is present") (contains text "__par" = grid))
    [ false; true ];
  print_endline "table guard release: end to end with and without grid layers"

let () =
  if !failures > 0 then (Printf.printf "table guard release: %d failures\n" !failures; exit 1)
  else print_endline "table guard release: all checks passed"

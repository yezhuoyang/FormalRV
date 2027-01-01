(* Two table-guarded shapes through the staged compiler: a CZ grid under a table bit, with and without the
   parallel row loop of `--opt grid-layers`, and a table guard inside a parameter guard. *)
open Formalrv_compile
open Test_support

let check name ok = if not ok then failwith ("table guards: " ^ name)

let qppm =
  {|code surface d=3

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

let () =
  List.iter
    (fun grid ->
      let name = if grid then "with grid layers" else "without grid layers" in
      let input = Qppm_parse.parse_file qppm in
      let input =
        if not grid then input
        else begin
          let input, r = Grid_layers.apply input in
          check (name ^ ": the table-guarded grid is rewritten") (r.grids = 1);
          input
        end
      in
      let code = Code.resolve ~declared:input.Qppm_ast.codes_decl "surface" 3 in
      let lowered = Rules1.compile code input in
      check (name ^ ": R1 lowers every gadget") (lowered.Rules1.refusals = []);
      let qec = Qec_text_input.parse (Qec_print.render lowered.Rules1.file) in
      let machine = Sys_statevector.machine_text (Sys_statevector.factories 9) in
      let output = Sys_statevector.compile ~machine ~opts:[] qec in
      check (name ^ ": both gadgets are compiled") (List.length output.Sys_ast.gadgets >= 2);
      check (name ^ ": the parallel row loop is present") (contains (Sys_render.render output) "__par" = grid))
    [ false; true ];
  print_endline "table guards: end to end with and without grid layers"

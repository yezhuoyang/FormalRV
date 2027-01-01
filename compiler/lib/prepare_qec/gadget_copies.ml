(* Copies of gadgets that make a choice literal: by the residue of an argument (`--opt split-residues`), at the point
   (`window-copies`), and where a condition changes its arm (`split-conditions`). *)

open Stage_log

(* A choice by `e mod k` on a formal becomes a literal at each call, through copies of the gadget and loops unrolled in
   order.  With `window-copies`, the copies are also those with which the surgery-windows pass finds windows of whole
   orbits at the point; the output carries each copy's values as `requires`. *)
let set_window_copies (options : Prepare_options.t) (catalogs : Code_catalogs.t) =
  if !(Optional_passes.window_copies.cell) then begin
    Split_residues.point := Prepare_options.needed_point options "window-copies";
    Split_residues.orbits := Code_catalogs.orbits catalogs options.code;
    if !Split_residues.orbits = None then
      failwith ("--opt window-copies: no `symmetry` of " ^ options.code ^ " in the --codes-from files")
  end

let split_conditions apply file =
  if not (Split_conditions.enabled ()) then file
  else
    let file, log = apply file in
    say_each "Split conditions" log;
    file

let split_residues (options : Prepare_options.t) (before : Qppm_ast.qppm_file) =
  if not (Split_residues.enabled ()) then before
  else begin
    let file, log = Split_residues.apply before in
    say_each "Split residues" log;
    if not options.closed_program then file
    else begin
      (* a gadget whose every call goes to a copy now is no longer called by the program *)
      let file, dropped = Split_residues.close_after ~before file in
      if dropped <> [] then
        say "Closed program: after the copies, removed %d gadget declarations no call reaches: %s"
          (List.length dropped) (String.concat ", " dropped);
      file
    end
  end

(* A formal of a copy that every call passes as one number becomes that number. *)
let propagate_constants (report : Qppm_specialize.report) file =
  if not (Split_conditions.enabled ()) then (file, report)
  else begin
    let file, more = Qppm_specialize.apply ~calls_only:true file in
    if more.specialized_calls <> [] then
      say "Split conditions: constants propagated through %d gadget interfaces after the copies"
        (List.length more.specialized_calls);
    (file, { report with specialized_calls = report.specialized_calls @ more.specialized_calls })
  end

let apply (options : Prepare_options.t) (catalogs : Code_catalogs.t) (report : Qppm_specialize.report)
    (file : Qppm_ast.qppm_file) : Qppm_ast.qppm_file * Qppm_specialize.report =
  set_window_copies options catalogs;
  if !(Optional_passes.clone_fan_widths.cell) then Gexpr.keep_wide_powers := true;
  (* a short loop over a remainder of its binder is unrolled first, so that the copies see the formals' residues alone *)
  let file = split_conditions Split_conditions.unroll_residues file in
  let file = split_residues options file in
  let file, report = propagate_constants report file in
  (split_conditions Split_conditions.apply file, report)

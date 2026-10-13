(* `Reset_read_check`: the side condition of `reset-read`, proved or reported.

   The rule turns `H q; measure Z q -> c; when c: [body; frame X q]` into an X read of q, its
   reset and `when c: body`, when the body does not NAME q.  The check proves, from the gadget's
   carried preconditions, that every data qubit the body names is another qubit than q.

   The gadget of these cases reads q[i] and its guarded body is one frame on another index:
   - `q[i + 1]`: another qubit at every i, proved with no precondition;
   - `q[j]`, j a second formal, no precondition: the rule applies (j is not i by name), and the
     check reports the application: at i = j the body acts on the read qubit;
   - `q[j]` with the precondition `i < j`: proved;
   - `q[j]` with a precondition that does not separate them (`j < 8`): reported. *)
open Formalrv_compile

let check label ok = if not ok then (Printf.printf "FAIL reset read check: %s\n" label; exit 1)

(* ppmc's H on q[i]: three quarter rotations, about Z, X and Z *)
let quarter (axis : string) (a : int) (m : int) : string list =
  [ Printf.sprintf "  prepare |Y+> -> anc[%d]" a
  ; Printf.sprintf "  measure %s q[i] Z anc[%d] -> m[%d]" axis a m
  ; Printf.sprintf "  measure X anc[%d] -> m[%d]" a (m + 1)
  ; Printf.sprintf "  when m[%d]:" m; Printf.sprintf "    frame %s q[i]" axis
  ; Printf.sprintf "  when m[%d]:" (m + 1); Printf.sprintf "    frame %s q[i]" axis ]

let source ~(formals : string) ~(other : string) ~(requires : string option) ~(call : string) : string =
  String.concat "\n"
    ([ "code surface d=3"; Printf.sprintf "gadget g(%s):" formals ]
     @ quarter "Z" 0 0 @ quarter "X" 1 2 @ quarter "Z" 2 4
     @ [ "  measure Z q[i] -> m[6]"; "  when m[6]:"; Printf.sprintf "    frame Z q[%s]" other; "    frame X q[i]" ]
     @ (match requires with Some r -> [ "spec g:"; "  requires " ^ r ] | None -> [])
     @ [ "program[q: 8, c: 1]:"; "  " ^ call; "" ])

(* the applications the lowering recorded for a source, judged from the gadget's carried preconditions *)
let verdicts (text : string) : Reset_read_check.verdict list =
  Optional_passes.reset_read.cell := true;
  Fun.protect ~finally:(fun () -> Optional_passes.reset_read.cell := false) @@ fun () ->
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain surface (Qppm_parse.parse_file text) in
  check "the source lowers" (r.Rules1.refusals = []);
  let file, _ = Qec_requires.attach ~source:text r.Rules1.file in
  Reset_read_check.check
    ~requires:(List.map (fun (g : Qec_ast.gadget) -> (g.Qec_ast.gname, g.Qec_ast.grequires)) file.Qec_ast.gadgets)
    ~fixed:(fun _ -> []) ()

let () =
  let proved v = v.Reset_read_check.not_proved = [] in
  (match verdicts (source ~formals:"i" ~other:"i+1" ~requires:None ~call:"g(2)") with
   | [ v ] -> check "q[i + 1] is another qubit than q[i]: proved with no precondition" (proved v && v.Reset_read_check.proved = 1)
   | l -> check (Printf.sprintf "one application for q[i + 1] (found %d)" (List.length l)) false);
  (match verdicts (source ~formals:"i, j" ~other:"j" ~requires:None ~call:"g(2, 0)") with
   | [ v ] ->
       check "q[j] with no precondition: the rule applies and the check reports it" (not (proved v));
       let lines, ok = Reset_read_check.report [ v ] in
       check "the report names the unit and does not pass" (not ok && List.exists (fun l ->
         String.length l > 21 && String.sub l 0 21 = "reset-read NOT PROVED") lines)
   | l -> check (Printf.sprintf "one application for q[j] (found %d)" (List.length l)) false);
  (match verdicts (source ~formals:"i, j" ~other:"j" ~requires:(Some "i < j") ~call:"g(2, 5)") with
   | [ v ] -> check "q[j] under `i < j`: proved" (proved v)
   | l -> check (Printf.sprintf "one application under i < j (found %d)" (List.length l)) false);
  (match verdicts (source ~formals:"i, j" ~other:"j" ~requires:(Some "j < 8") ~call:"g(2, 5)") with
   | [ v ] -> check "q[j] under `j < 8`, which does not separate them: reported" (not (proved v))
   | l -> check (Printf.sprintf "one application under j < 8 (found %d)" (List.length l)) false);
  print_endline
    "reset read check: a body qubit at a literal offset from the read qubit is proved apart; one under another formal \
     is reported unless a precondition of the gadget separates the two"

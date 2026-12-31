(* The windowed stage of a program, and what the tests ask of it: its admission, the comparison with the serial stage
   (Qec_window_trace), and the staged compiler. *)

open Formalrv_compile
include Lp_window_sources

let failures = ref 0

let check name ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)
  else Printf.printf "ok   %s\n%!" name

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let count s sub =
  let n = String.length sub in
  let rec go i acc =
    if i + n > String.length s then acc else go (i + 1) (if String.sub s i n = sub then acc + 1 else acc)
  in
  go 0 0

(* the first [a] of a text replaced by [b], and every [a] *)
let replace a b text =
  let n = String.length a in
  let rec go i =
    if i + n > String.length text then text
    else if String.sub text i n = a then
      String.sub text 0 i ^ b ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1)
  in
  go 0

let rec replace_all a b text =
  let t = replace a b text in
  if t = text then text else replace_all a b t

let admit text =
  let f = Qec_text_input.parse text in
  match Qec_operand_families.validate f with
  | Error m -> Error ("operand families: " ^ m)
  | Ok () -> (
      match Qec_scalar_scope.validate f with
      | Error m -> Error ("scalar scope: " ^ m)
      | Ok () -> Qec_surgery_certificate.validate f)

(* the windowed stage against its serial stage: every gadget with a window does the same logical operations *)
let trace serial windowed =
  match
    Qec_window_trace.compare_files ~serial:(Qec_text_input.parse serial)
      ~windowed:(Qec_text_input.parse windowed)
  with
  | Error m -> Error m
  | Ok [] -> Error "no gadget with a window"
  | Ok vs -> (
      match List.find_opt (fun (v : Qec_window_trace.verdict) -> v.Qec_window_trace.result <> Ok ()) vs with
      | Some v ->
          Error
            (v.Qec_window_trace.unit_name ^ ": "
            ^ match v.Qec_window_trace.result with Error m -> m | Ok () -> "")
      | None -> Ok ())

let same_trace label serial windowed =
  match trace serial windowed with
  | Ok () -> check (label ^ ": the windowed stage does the serial stage's logical operations") true
  | Error m -> check (label ^ ": the windowed stage does the serial stage's logical operations: " ^ m) false

(* the first [a] of a text replaced by [b] *)
let refused_trace label serial windowed changed =
  check (label ^ " is refused")
    (changed <> windowed && match trace serial changed with Error _ -> true | Ok () -> false)

(* the declaration of a canonical code as a catalog: its rows and its shift symmetry *)
let catalog_text (code : Code.block) sym =
  String.concat "\n"
    (("codes:" :: Qec_print.code_lines code)
    @ Qec_print.surgery_decl_lines (Qec_ast.SSym sym)
    @ [
        "";
        Printf.sprintf "program[LogicData: 1, c: 0, ancilla: 0] (%s[1] LogicData):" code.Code.name;
        "  skip";
        "";
      ])

(* lower [trips] teleports on [code] with the given options on; the rendered stage and the pass's log, or the
   refusal *)
let lower_with ?(source = program) (code : Code.block) sym ~trips options =
  let catalog = Qec_text_input.parse (catalog_text code sym) in
  let source = Qppm_parse.parse_file (source trips) in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let declared = Code.resolve ~declared:source.Qppm_ast.codes_decl code.Code.name code.Code.d in
  let syms = List.filter (function Qec_ast.SSym _ -> true | _ -> false) catalog.Qec_ast.fsurgery in
  let lower ~quiet:_ = Qec_lowering.compile_with (Qec_lowering.R1 "test") declared source in
  let serial = Qec_print.render (lower ~quiet:false).Rules1.file in
  List.iter (fun (o : Optional_passes.t) -> o.Optional_passes.cell := true) options;
  let result =
    Fun.protect
      ~finally:(fun () -> List.iter (fun (o : Optional_passes.t) -> o.Optional_passes.cell := false) options)
      (fun () ->
        try
          let r, log = Surgery_windows_pass.lower_with_windows ~lower ~syms in
          Ok (Qec_print.render r.Rules1.file, log)
        with Lp_merged_codes.Refused m -> Error m)
  in
  (serial, result)

(* [also]: a second gadget of the file, with toyAdd's contract *)
let staged ?also ?(opts = []) label n text =
  let spec_text =
    match also with
    | None -> spec_text
    | Some g ->
        let at =
          let rec go i = if String.sub spec_text i 12 = "spec toyAdd:" then i else go (i + 1) in
          go 0
        in
        let mine = String.sub spec_text at (String.length spec_text - at) in
        spec_text ^ "spec " ^ g ^ String.sub mine 11 (String.length mine - 11)
  in
  match
    Sysc.compile ~maintain:false ~keep_ir:false ~opts
      ~machine:(Sysc_machine.of_text (machine n))
      ~spec_text (Qec_text_input.parse text)
  with
  | out -> out.Compile_output.report
  | exception e ->
      check (label ^ " compiles: " ^ match e with Failure m -> m | e -> Printexc.to_string e) false;
      []

(* the staged compiler's report has the windows as round units *)
let in_round_units = List.exists (fun l -> has l "C2 surgery windows:")

let admitted label out =
  match admit out with Ok () -> check label true | Error m -> check (label ^ ": " ^ m) false

let no_window = function Ok (out, _) -> not (has out " = surgery ") | Error _ -> true

(* [f] on the lowered stage, a refusal of the pass a failure *)
let built label r f =
  match r with Ok (out, log) -> f out log | Error m -> check (label ^ ": the windows are built: " ^ m) false

let switched (o : Optional_passes.t) f =
  o.Optional_passes.cell := true;
  Fun.protect ~finally:(fun () -> o.Optional_passes.cell := false) f

let with_wires_per_block n f =
  Lowering_context.wires_per_block := Some n;
  Fun.protect ~finally:(fun () -> Lowering_context.wires_per_block := None) f

(* the layers of a thickened window and its parallel bridge copies: at 2 the windows have flux rows and bridge
   qubits *)
let set_layers n =
  Unix.putenv "FORMALRV_LP_LAYERS" (string_of_int n);
  Unix.putenv "FORMALRV_LP_COPIES" (string_of_int n)

let windows = [ Optional_passes.surgery_windows; Optional_passes.lp_windows ]

let canonical ?pivots nm =
  match Lp_canonical.canonical ?pivots (Lp_canonical.find_named nm) with Ok c -> c | Error m -> failwith m

(* the [[468, 36, 20]] code: no residual pair, so a window's products are a family over the trips *)
let c36 = canonical ~pivots:[ 0; 1 ] "C36"
let b36 = Lp_canonical.block ~name:"LP36" ~d:20 c36
let s36 = Lp_canonical.symmetry ~name:"sigma" ~code:"LP36" c36

(* the toy code [[100, 26, 4]]: 20 canonical and 6 residual pairs *)
let toy = canonical ~pivots:[ 2; 3 ] "toy"
let bt = Lp_canonical.block ~name:"Toy" ~d:4 toy
let st = Lp_canonical.symmetry ~name:"sigma" ~code:"Toy" toy

let finish name =
  if !failures > 0 then (
    Printf.printf "%d failure(s)\n" !failures;
    exit 1)
  else Printf.printf "%s: all checks passed\n" name

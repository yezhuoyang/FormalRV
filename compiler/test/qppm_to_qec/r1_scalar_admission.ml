open Formalrv_compile

let require label ok = if not ok then failwith ("R1 scalar admission: " ^ label)
let parse body = Qppm_parse.parse_file ("code surface d=1\n" ^ body)

let accepted text =
  let source = parse text in
  let result = Rules1.compile (Code.rotated_surface 1) source in
  require "every returned file passes the shared scalar gate" (Qec_scalar_scope.validate result.file = Ok ())

let refused_source source =
  match Rules1.compile (Code.rotated_surface 1) source with
  | _ -> failwith "R1 returned a file with an undeclared scalar"
  | exception Lowering_context.Refuse1 message ->
      require "specific undeclared-input diagnostic"
        (let needle = "unbound source scalar" in
         let rec contains i =
           i + String.length needle <= String.length message
           && (String.sub message i (String.length needle) = needle || contains (i + 1))
         in
         contains 0)

let refused text = refused_source (parse text)

let () =
  List.iter refused
    [
      "program[q: 1, c: 0]:\n  ppmrot(pi/2^3) Z data[0] with missing magic states anc[0,2) c[0,4)\n";
      "params n\n\
       program[q: 1, c: 0]:\n\
      \  if n != 0:\n\
      \    ppmrot(pi/2^missing) Z data[0] with 2 magic states anc[0,2) c[0,4)\n\
      \  else:\n\
      \    frame Z data[0]\n";
      "program[q: 1, c: 0]:\n  for 0 <= i < missing:\n    frame Z data[0]\n";
      "gadget unused():\n\
      \  ppmrot(pi/2^3) Z data[0] with missing magic states anc[0,2) c[0,4)\n\
       program[q: 1, c: 0]:\n\
      \  frame Z data[0]\n";
    ];
  List.iter accepted
    [
      "params n\n\
       program[q: 1, c: 0]:\n\
      \  if n != 0:\n\
      \    ppmrot(pi/2^3) Z data[0] with n magic states anc[0,2) c[0,4)\n\
      \  else:\n\
      \    frame Z data[0]\n";
      "params n\n\
       gadget use(e):\n\
      \  ppmrot(pi/2^e) Z data[0] with tSynth[e] magic states anc[0,2) c[0,4)\n\
       program[q: 1, c: 0]:\n\
      \  use(n)\n";
      "params n\n\
       program[q: 1, c: 0]:\n\
      \  for n > i >= 0:\n\
      \    ppmrot(pi/2^i) Z data[0] with tSynth[i] magic states anc[0,2) c[0,4)\n";
    ];
  (match Array.to_list Sys.argv with
  | [ _ ] -> ()
  | [ _; "--refuse-source"; path ] -> refused_source (Qppm_parse.parse_file (Artifact_io.read_file path))
  | _ -> invalid_arg "r1_scalar_admission [--refuse-source SOURCE]");
  print_endline "R1 scalar admission: four undeclared-input refusals and three parametric controls passed"

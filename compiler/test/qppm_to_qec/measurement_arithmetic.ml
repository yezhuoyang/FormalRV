open Formalrv_compile

let require label condition = if not condition then failwith ("measurement arithmetic: " ^ label)
let source = Qppm_parse.parse_file "code surface d=3\nprogram[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n"

let symbolic =
  Qppm_parse.parse_file
    "params i,j,k,l\n\
     code surface d=3\n\
     program[q: 4, c: 1]:\n\
    \  measure Z data[i] Z data[j] Z data[k] Z data[l] -> c[0]\n"

let compile code program =
  Rules1.compile code
    { program with Qppm_ast.code_decl = Some (code.Code.name, code.Code.d); codes_decl = [ code ] }

let refused label run =
  let check reason =
    let needle = "overflows: the largest number" in
    let rec contains i =
      i + String.length needle <= String.length reason
      && (String.sub reason i (String.length needle) = needle || contains (i + 1))
    in
    require (label ^ " refused for its arithmetic: " ^ reason) (contains 0)
  in
  match run () with
  | _ -> failwith ("measurement arithmetic: accepted overflowing " ^ label)
  | (exception Gexpr.Refused reason) | (exception Lowering_context.Refuse1 reason) -> check reason

let () =
  let ordinary = Code.of_name "surface" 3 in
  require "ordinary measurement compiles" ((compile ordinary source).refusals = []);
  require "ordinary symbolic parents compile" ((compile ordinary symbolic).refusals = []);
  let large_safe = { ordinary with Code.d = max_int / 16 } in
  require "large representable measurement compiles" ((compile large_safe source).refusals = []);
  let overflowing = { ordinary with Code.d = (max_int / 4) + 1 } in
  require "the code structure itself is valid" (Code.check_wf overflowing).wf_ok;
  let reservation_overflow = { ordinary with Code.d = (max_int / 16) + 1 } in
  refused "symbolic parent reservation" (fun () -> compile reservation_overflow symbolic);
  refused "parent syndrome width" (fun () -> compile overflowing source);
  print_endline "measurement arithmetic: checked natural widths"

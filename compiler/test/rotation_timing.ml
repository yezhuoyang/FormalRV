open Formalrv_compile
open Gexpr

let operation = Sys_ast.PpmRotate
  {pneg=false;pexp=Lit 5;pmagic=Lit 5;prounds=Lit 3;pbits=Lit 120}
let extreme = {Rules2.default_machine with magic_state_latency_ns=max_int;
  decoder_latency_ns=1}

let () =
  begin
    (match Rules2.hold_of extreme operation with
     | _ -> failwith "rotation duration overflow was accepted"
     | exception Gexpr.Refused _ -> ());
    let near = {extreme with decoder_latency_ns=0} in
    if Rules2.hold_of near operation <> max_int then failwith "exact boundary changed";
    let normal = Rules2.default_machine in
    if Rules2.hold_of normal operation <>
        normal.magic_state_latency_ns + normal.decoder_latency_ns then
      failwith "normal rotation duration changed";
    let code=Code.of_name "surface" 3 in
    let source=Qppm_parse.parse_file
      "code surface d=3\nprogram[q: 1, c: 0]:\n  ppmrot(pi/2^5) Z q[0] with 5 magic states anc[0,2) c[0,4)\n" in
    let target=(Rules1.compile code source).file in
    (match Rules2.compile ~m:extreme code target with
     | _ -> failwith "public lowering accepted an unrepresentable rotation duration"
     | exception Gexpr.Refused _ -> ());
    let negative={normal with magic_state_latency_ns = -1} in
    (match Rules2.hold_of negative operation with
     | _ -> failwith "negative rotation service latency accepted"
     | exception Gexpr.Refused _ -> ());
    print_endline "rotation timing: exact normal/boundary durations and overflow refusal passed"
  end

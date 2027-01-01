(* factory_rate LISTING.sysprog --machine TRUE.machine --inputs POINT: the factory rate check (Factory_rate).
   The machine is the one with the factories' true latencies, not a buffered one.  Exit 0 on PASS, 1 otherwise. *)
open Formalrv_compile

let () = Refusal.report_uncaught "factory_rate"

let () =
  let args = Array.to_list Sys.argv in
  let get flag =
    let rec go = function f :: v :: _ when f = flag -> Some v | _ :: rest -> go rest | [] -> None in
    go args
  in
  match (args, get "--machine", get "--inputs") with
  | _ :: listing :: _, Some m, Some p ->
      let r =
        Factory_rate.evaluate
          ~machine:(Sysc_machine.of_text (Artifact_io.read_file m))
          ~point:(Factory_rate.read_point p) (Artifact_io.read_file listing)
      in
      print_endline (Factory_rate.render r);
      exit (if r.Factory_rate.verdict = "PASS" then 0 else 1)
  | _ ->
      prerr_endline "usage: factory_rate LISTING --machine M --inputs POINT";
      exit 2

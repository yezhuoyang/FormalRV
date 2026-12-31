(* `--clocks`: the faults of declared trip clocks (`trip-clocks`, `dyadic-clocks`; design 4.6a, S3).  In each loop of a
   declared step: the step halved, the step one nanosecond longer (its unit's declared span unchanged), and the body's
   first item delayed by the step.  C6's spans refuse each (the fit, the loop's end). *)

open Formalrv_compile
open Gexpr
open Mutant_faults
open Mutant_session
module S = Sys_ast

(* the first operation or call of the body, [by] later *)
let delay_first by body =
  let first = ref true in
  let rec delay (p : S.prog) : S.prog =
    match p with
    | S.Op o when !first ->
        first := false;
        S.Op { o with S.at = fold (Add (o.S.at, by)) }
    | S.Call (n, args, at) when !first ->
        first := false;
        S.Call (n, args, fold (Add (at, by)))
    | S.Seq (a, c) ->
        let a = delay a in
        S.Seq (a, delay c)
    | S.ForRange (w, l, h, q, x) -> S.ForRange (w, l, h, q, delay x)
    | S.Guard (bs, x) -> S.Guard (bs, delay x)
    | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, x) -> (j, delay x)) arms)
    | p -> p
  in
  delay body

let run session =
  let tally = tally () in
  each_unit session (fun name body ->
      let seen = ref 0 in
      List.iteri
        (fun k node ->
          match node with
          | S.ForRange (v, lo, hi, per, b) when S.declared_step v per && !seen < session.limit ->
              incr seen;
              let plant what per' b' =
                attempt tally session
                  (Printf.sprintf "%s, loop over %s: %s" name v what)
                  (with_body session name (at_node k (S.ForRange (v, lo, hi, per', b')) body))
              in
              plant "step halved" (Div (per, Lit 2)) b;
              plant "step one nanosecond longer" (fold (Add (per, Lit 1))) b;
              plant "first item delayed by the step" per (delay_first per b)
          | _ -> ())
        (nodes_of body));
  print_summary "clock" tally;
  passed tally

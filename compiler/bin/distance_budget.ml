(* distance_budget pick|scale: the code distance a compiled run's error budget needs, and the machine
   at a distance (Distance_budget).

     distance_budget pick --model FILE --at D (--vm VERDICT.json | --runtime-ns R --qubits Q) [--check]
     distance_budget scale --d0 D0 --d D [--cultivated NAME]... IN.machine -o OUT.machine

   `pick` prints a JSON line; with `--check` it exits 1 unless the run is at its fixed point (the
   distance it needs is the one it was compiled at), and 2 if no distance meets the budget. *)
open Formalrv_compile

let read path = In_channel.with_open_bin path In_channel.input_all

let usage () =
  prerr_endline
    "usage: distance_budget pick --model FILE --at D (--vm VERDICT.json | --runtime-ns R --qubits Q) [--check]\n\
    \       distance_budget scale --d0 D0 --d D [--cultivated NAME]... IN.machine -o OUT.machine";
  exit 64

let q_str q = Printf.sprintf "\"%s\"" (Q.to_string q)
let q_float q = Q.to_float q

let pick args =
  let model = ref None
  and at = ref None
  and vm = ref None
  and rt = ref None
  and qb = ref None
  and check = ref false in
  let rec go = function
    | "--model" :: f :: r ->
        model := Some f;
        go r
    | "--at" :: d :: r ->
        at := Some (int_of_string d);
        go r
    | "--vm" :: f :: r ->
        vm := Some f;
        go r
    | "--runtime-ns" :: n :: r ->
        rt := Some (int_of_string n);
        go r
    | "--qubits" :: n :: r ->
        qb := Some (int_of_string n);
        go r
    | "--check" :: r ->
        check := true;
        go r
    | [] -> ()
    | _ -> usage ()
  in
  go args;
  let m = match !model with Some f -> Distance_budget.model_of_text (read f) | None -> usage () in
  let at = match !at with Some d -> d | None -> usage () in
  let runtime_ns, qubits =
    match (!vm, !rt, !qb) with
    | Some f, None, None -> (
        let t = read f in
        if not (Distance_budget.validated t) then (
          prerr_endline "distance_budget: the verdict is not RESOURCE_VALIDATED";
          exit 2);
        match
          ( Distance_budget.json_int "runtime_upper_bound_ns" t,
            Distance_budget.json_int "peak_qubits_upper_bound" t )
        with
        | Some r, Some q -> (r, q)
        | _ ->
            prerr_endline "distance_budget: no runtime and qubit bounds in the verdict";
            exit 2)
    | None, Some r, Some q -> (r, q)
    | _ -> usage ()
  in
  match Distance_budget.pick m ~runtime_ns ~qubits ~at with
  | None ->
      Printf.printf "{\"at\": %d, \"needed\": null}\n" at;
      exit 2
  | Some p ->
      Printf.printf
        "{\"at\": %d, \"runtime_ns\": %d, \"qubits\": %d, \"steps_at\": %d, \"tiles_at\": %d, \"fails_at\": \
         %s, \"fails_at_approx\": %.6g, \"needed\": %d, \"fails_needed\": %s, \"fails_needed_approx\": %.6g, \
         \"fixed\": %b}\n"
        at runtime_ns qubits
        (Distance_budget.steps m ~runtime_ns at)
        (Distance_budget.tiles m ~qubits at) (q_str p.fails_at) (q_float p.fails_at) p.needed
        (q_str p.fails_needed) (q_float p.fails_needed) p.fixed;
      if !check && not p.fixed then exit 1

let scale args =
  let d0 = ref None and d = ref None and cult = ref [] and out = ref None and input = ref None in
  let rec go = function
    | "--d0" :: n :: r ->
        d0 := Some (int_of_string n);
        go r
    | "--d" :: n :: r ->
        d := Some (int_of_string n);
        go r
    | "--cultivated" :: n :: r ->
        cult := n :: !cult;
        go r
    | "-o" :: f :: r ->
        out := Some f;
        go r
    | f :: r when !input = None && String.length f > 0 && f.[0] <> '-' ->
        input := Some f;
        go r
    | [] -> ()
    | _ -> usage ()
  in
  go args;
  match (!d0, !d, !input, !out) with
  | Some d0, Some d, Some i, Some o ->
      let text = Distance_budget.scale_machine ~cultivated:!cult ~d0 ~d (read i) in
      Out_channel.with_open_bin o (fun oc -> output_string oc text)
  | _ -> usage ()

let () = Refusal.report_uncaught "distance_budget"

let () =
  match Array.to_list Sys.argv with
  | _ :: "pick" :: rest -> pick rest
  | _ :: "scale" :: rest -> scale rest
  | _ -> usage ()

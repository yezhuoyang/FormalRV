(* The premise attribution table (docs/design/PREMISE_LAYER.md) from VM verdicts.

   usage: premise_attribution --base VM.json [--with NAME=VM.json]... [--all VM.json] [--paper NS]

   --base is the audited verdict, compiled with no premise; each --with is the same program compiled with one
   premise granted, --all with every one.  A verdict that is not RESOURCE_VALIDATED is refused, and so is a --base
   verdict conditional on a premise or a --with verdict that does not list its premise as used. *)
let () = Formalrv_compile.Refusal.report_uncaught "premise_attribution"

let () =
  let args = Array.to_list Sys.argv in
  let rec flag_values flag = function
    | f :: v :: rest when f = flag -> v :: flag_values flag rest
    | _ :: rest -> flag_values flag rest
    | [] -> []
  in
  let one flag =
    match flag_values flag args with [ v ] -> Some v | [] -> None | _ -> failwith (flag ^ " is given once")
  in
  let fail m =
    prerr_endline ("premise_attribution: " ^ m);
    exit 2
  in
  let open Yojson.Safe.Util in
  let read path =
    let v =
      try Yojson.Safe.from_file path with Sys_error m | Yojson.Json_error m -> fail (path ^ ": " ^ m)
    in
    if (try v |> member "status" |> to_string with _ -> "") <> "RESOURCE_VALIDATED" then
      fail (path ^ ": not RESOURCE_VALIDATED");
    let used =
      try
        v |> member "premises_used" |> to_list
        |> List.filter_map (fun p ->
               if p |> member "count" |> to_int > 0 then Some (p |> member "name" |> to_string) else None)
      with _ -> []
    in
    let number key =
      match v |> member key with
      | `Int n -> n
      | `Intlit s | `String s -> (
          match int_of_string_opt s with
          | Some n -> n
          | None -> fail (path ^ ": " ^ key ^ " is not a whole number"))
      | _ -> fail (path ^ ": no " ^ key)
    in
    let f =
      {
        Formalrv_compile.Premise_decl.runtime_ns = number "runtime_upper_bound_ns";
        qubits = number "peak_qubits_upper_bound";
      }
    in
    (f, used)
  in
  let base = match one "--base" with Some p -> p | None -> fail "--base is required" in
  let base, used = read base in
  if used <> [] then fail "--base is the audited figure: it grants no premise";
  let each =
    List.map
      (fun spec ->
        match String.index_opt spec '=' with
        | Some i ->
            let name = String.sub spec 0 i and path = String.sub spec (i + 1) (String.length spec - i - 1) in
            let f, used = read path in
            if not (List.mem name used) then
              fail (path ^ ": the verdict does not list premise " ^ name ^ " as used");
            (name, f)
        | None -> fail "--with is NAME=VM.json")
      (flag_values "--with" args)
  in
  let all = Option.map (fun p -> fst (read p)) (one "--all") in
  let paper =
    Option.map
      (fun ns -> { Formalrv_compile.Premise_decl.runtime_ns = int_of_string ns; qubits = 0 })
      (one "--paper")
  in
  print_string (Formalrv_compile.Premise_decl.attribution_table ?paper ~base ~each ?all ())

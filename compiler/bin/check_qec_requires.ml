(* Evaluate the `requires` of a `.qec` at one concrete point.

     check_qec_requires FILE.qec --inputs FILE [--limit N]

   Every conjunct of every unit's `requires` line (a gadget's carried precondition, `Requires`; a program's, if a `.qec`
   states one) is evaluated with the compiler's own index evaluator (`Gexpr.idx_eval_z`) at the inputs, and reported as
   one of

     holds                the conjunct is true at the inputs
     fails                it is false, at the printed point
     not decidable here   this tool cannot decide it at the inputs; it is never counted as true

   The ways that decide a conjunct are in `Requires_at_point`, the format of the inputs file in `Point_values`.  The
   file's own `witness` scalars are bound too, and an input may not rebind one.

   What is not decidable here: a quantifier over more values than the limit (10^6 unless `--limit`); any read of a
   `bound[...]` table; a name no input binds; arithmetic past the evaluator's explicit million-bit ceiling; a conjunct
   outside the clause language of `Requires` (the `.qec` reader drops it; it is listed here); calls that could not all
   be enumerated, unless the values over the call sites or a proof at the call sites decide it.

   Exit status: 0 every conjunct holds; 1 a conjunct fails; 3 none fails and one is not decidable here; 2 a usage or
   input error. *)
open Formalrv_compile
open Requires_at_point

let () = Refusal.report_uncaught "check_qec_requires"

let refuse fmt =
  Printf.ksprintf
    (fun s ->
      prerr_endline ("check_qec_requires: " ^ s);
      exit 2)
    fmt

let arguments () : string * string * int =
  let rec go qec inputs limit = function
    | [] -> (qec, inputs, limit)
    | "--inputs" :: p :: rest -> go qec (Some p) limit rest
    | "--limit" :: n :: rest -> go qec inputs (int_of_string n) rest
    | p :: rest when qec = None -> go (Some p) inputs limit rest
    | _ -> (None, None, limit)
  in
  match try go None None 1_000_000 (List.tl (Array.to_list Sys.argv)) with _ -> (None, None, 0) with
  | Some qec, Some inputs, limit when limit >= 1 -> (qec, inputs, limit)
  | _ ->
      prerr_endline "usage: check_qec_requires FILE.qec --inputs FILE [--limit N]";
      exit 2

type tally = { mutable hold : int; mutable proved : int; mutable fail : int; mutable unknown : int }

let print_conjunct tally known { text; verdict; rests_on } =
  let print tag note =
    Printf.printf "  %-19s %s%s\n" tag text
      (if note = "" then "" else "\n  " ^ String.make 20 ' ' ^ "[" ^ note ^ "]")
  in
  let unknown note =
    tally.unknown <- tally.unknown + 1;
    print "not decidable here" note
  in
  match verdict with
  | Holds note -> (
      match List.filter (fun caller -> not (List.mem caller known)) rests_on with
      | [] ->
          tally.hold <- tally.hold + 1;
          if rests_on <> [] then tally.proved <- tally.proved + 1;
          print "holds" note
      | open_callers ->
          unknown
            (Printf.sprintf "%s; but not every precondition of %s is established" note
               (String.concat ", " open_callers)))
  | Fails note ->
      tally.fail <- tally.fail + 1;
      print "fails" note
  | Unknown note -> unknown note

let () =
  let qec, inputs, limit = arguments () in
  let text = Artifact_io.read_file qec in
  let file =
    try Qec_text_input.parse text with e -> refuse "%s does not parse as a .qec: %s" qec (Refusal.message e)
  in
  let point =
    try Point_values.read ~limit ~witness:file.witness inputs
    with Point_values.Invalid message -> refuse "%s" message
  in
  let units = units point ~text file in
  let known = established units and tally = { hold = 0; proved = 0; fail = 0; unknown = 0 } in
  Printf.printf "check_qec_requires: %s at %s (limit %d)\n" qec inputs limit;
  List.iter
    (fun u ->
      print_endline (u.name ^ ": " ^ if u.stated = 0 then "no requires" else count u.stated "conjunct");
      List.iter (print_conjunct tally known) u.conjuncts)
    units;
  Printf.printf "summary: %d hold, %d fail, %d not decidable here\n" tally.hold tally.fail tally.unknown;
  if tally.proved > 0 then
    Printf.printf
      "proofs: %d of the conjuncts that hold are proved at call sites, from the callers' preconditions\n"
      tally.proved;
  exit (if tally.fail > 0 then 1 else if tally.unknown > 0 then 3 else 0)

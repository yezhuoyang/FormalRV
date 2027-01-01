(* `spacelike-trips` (Sysc_schedule): the trips of a `pipeline-carry` chain overlap once the carry is handed over.
   Fixture: GidneyEkera2021's own `relocAdder(3, 0, 4)`, prepared at d = 3 with the stored recipe and `pipeline-carry`
   (fixtures/spacelike_trips.qec), its MAJ chain two regular trips that share the carried block; the paper machine
   with its factories' outputs at d = 3 (fixtures/spacelike_trips.machine).
   - without the option the chain's period is the trip's span: one trip after another;
   - with it the period is below the span, and the run is shorter.
   The resource VM validates both listings (2 November 2026: 995,810 ns and 968,150 ns, `RESOURCE_VALIDATED
   --require-specs`); the compiler's tests cannot run it. *)

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let exe name = Filename.concat (Sys.getcwd ()) ("../../bin/" ^ name ^ ".exe")
let fixture name = Filename.concat (Sys.getcwd ()) ("../fixtures/" ^ name)

let base =
  "pack-calls,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts,distance-loops,call-ranges,stream-decodes,cell-decode,prompt-releases,heavy-route,late-prep,wide-loops,guard-windows,call-windows,case-windows"

let dir =
  let d = Filename.temp_file "spacelike_trips" "" in
  Sys.remove d;
  Sys.mkdir d 0o755;
  d

let compile tag opts =
  let out = Filename.concat dir (tag ^ ".sysprog") in
  let rc, log =
    Test_support.run_program
      ~env:[ ("SYSC_CLEAN_MEMO", "1"); ("FORMALRV_HEAP_BUDGET_MB", "3000") ]
      ~log:(Filename.concat dir "log") (exe "qec_sys_staged")
      [
        fixture "spacelike_trips.qec";
        "--machine";
        fixture "spacelike_trips.machine";
        "--maintenance";
        "background";
        "--point";
        fixture "spacelike_trips.inputs";
        "--opt";
        base ^ opts;
        "-o";
        out;
      ]
  in
  if rc <> 0 then failwith ("compile " ^ tag ^ ": " ^ log);
  In_channel.with_open_bin out In_channel.input_all

let lines text = String.split_on_char '\n' text

let after prefix l =
  if String.starts_with ~prefix l then
    Some (String.sub l (String.length prefix) (String.length l - String.length prefix))
  else None

let number_before suffix s =
  match String.index_opt s ' ' with
  | Some i when String.sub s i (String.length s - i) = suffix -> int_of_string_opt (String.sub s 0 i)
  | _ -> None

(* the MAJ chain's trip period: `for 0 <= k < n - 1 every P ns:` right before the trip call *)
let period text =
  List.find_map
    (fun l -> Option.bind (after "  for 0 <= k < n - 1 every " l) (number_before " ns:"))
    (lines text)

(* the trip's span: `gadget spacelikeTrip_cuccaroMAJ[...] spans S ns:` *)
let span text =
  List.find_map
    (fun l ->
      if String.starts_with ~prefix:"gadget spacelikeTrip_cuccaroMAJ[" l then
        match String.split_on_char ' ' l |> List.rev with
        | _ :: s :: "spans" :: _ -> int_of_string_opt s
        | _ -> None
      else None)
    (lines text)

let runtime text =
  let rec go = function
    | l :: r :: _ when l = "spec program:" -> (
        try Scanf.sscanf (String.trim r) "resource { qubits: %d total, runtime: %d ns" (fun _ t -> Some t)
        with _ -> None)
    | _ :: rest -> go rest
    | [] -> None
  in
  go (lines text)

let () =
  let off = compile "off" "" and on = compile "on" ",spacelike-trips" in
  let show what = function Some n -> Printf.printf "%s %d\n" what n | None -> Printf.printf "%s ?\n" what in
  show "off: period" (period off);
  show "off: span" (span off);
  show "on: period" (period on);
  show "on: span" (span on);
  show "off: runtime" (runtime off);
  show "on: runtime" (runtime on);
  check "off: the chain's trips run one after another (period = span)"
    (match (period off, span off) with Some p, Some s -> p = s | _ -> false);
  check "on: the next trip starts before this one ends (period < span)"
    (match (period on, span on) with Some p, Some s -> p < s | _ -> false);
  check "on: the run is shorter" (match (runtime off, runtime on) with Some a, Some b -> b < a | _ -> false);
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)

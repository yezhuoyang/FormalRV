(* The heap budget (Compile_profile.heap_budget, FORMALRV_HEAP_BUDGET_MB).

   A workload that keeps some data live and allocates many times as much in short-lived blocks,
   large and small, with the collector told to let the heap grow (space overhead 1000).  Without
   a budget its heap passes twice what counts as near the budget.  With a budget a collection is
   forced whenever the heap may have passed it, so at the end of every major cycle the heap is
   near the budget; the workload's result is the same both times.  The sizes are a quarter of
   those the rule was first tried at (100 MB live, 3 GB allocated, budget 200 MB: 1,151 MB
   without, 233 MB with); the collector lags the same way at this size.

   The heap is read as the runtime reports it, at the end of a major cycle (`Gc.quick_stat`), in
   the alarm the runtime calls at the end of every major cycle.

   And the variable's value: a positive whole number of megabytes or unset; anything else is
   refused, with the value named. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL heap budget: %s\n" label;
    exit 1)

(* sizes in MB: live, allocated, budget (other sizes from the command line, for a trial) *)
let live_mb, allocated_mb, budget =
  match Array.to_list Sys.argv with
  | [ _; l; a; b ] -> (int_of_string l, int_of_string a, int_of_string b)
  | _ -> (25, 750, 50)

(* the largest heap the runtime reported at the end of a major cycle, and a checksum of what
   was allocated *)
let top = ref 0
let _alarm = Gc.create_alarm (fun () -> top := max !top (Compile_profile.heap_mb ()))

let workload () : int * int =
  let live = Array.init live_mb (fun i -> Array.make 131072 i) in
  (* live_mb x 1 MB *)
  top := 0;
  let sum = ref 0 in
  for i = 1 to allocated_mb * 32 do
    let block = Array.make 4096 i in
    (* 32 KB, straight to the major heap *)
    let small = List.init 64 (fun k -> k + i) in
    (* and small blocks, as a compile makes *)
    sum :=
      (!sum + block.(i land 4095) + List.fold_left ( + ) 0 small + Array.length live.(i mod live_mb))
      land 0xFFFFFFF
  done;
  (!top, !sum)

let () =
  (* the variable's value *)
  let value = Compile_profile.heap_budget_value in
  check "unset and empty: no budget" (value None = Ok None && value (Some "") = Ok None);
  check "8500 is 8500 MB" (value (Some "8500") = Ok (Some 8500));
  List.iter
    (fun v ->
      check
        (Printf.sprintf "`%s` is refused, and the refusal names it" v)
        (match value (Some v) with
        | Error m ->
            let n = String.length v in
            let rec has i = i + n <= String.length m && (String.sub m i n = v || has (i + 1)) in
            has 0
        | Ok _ -> false))
    [ "8.5G"; "8500MB"; "0"; "-200"; "many" ];
  Unix.putenv "FORMALRV_HEAP_BUDGET_MB" "8.5G";
  check "a value that is not understood installs nothing and is returned as an error"
    (match Compile_profile.heap_budget () with Error _ -> true | Ok () -> false);
  (* the budget at work *)
  Gc.set { (Gc.get ()) with Gc.space_overhead = 1000 };
  let free_top, free_sum = workload () in
  (* near the budget: a quarter above it, and 32 MB for what is allocated between two looks (a
     look every million words) and before the collection it asks for has run *)
  let near = budget + (budget / 4) + 32 in
  check
    (Printf.sprintf
       "the control: without a budget the heap passes twice what counts as near the budget (%d MB seen, near \
        is %d MB)"
       free_top near)
    (free_top > 2 * near);
  check "no collection is forced without a budget" (!Compile_profile.heap_collections = 0);
  Gc.compact ();
  Unix.putenv "FORMALRV_HEAP_BUDGET_MB" (string_of_int budget);
  check "the budget is installed" (Compile_profile.heap_budget () = Ok ());
  let top, sum = workload () in
  check
    (Printf.sprintf "with a budget of %d MB the heap stays near it (%d MB seen, near is %d MB)" budget top
       near)
    (top <= near);
  check "collections were forced" (!Compile_profile.heap_collections > 0);
  check "the workload computes the same" (sum = free_sum);
  Printf.printf
    "heap budget: %d MB allocated over %d MB live; heap up to %d MB without a budget, %d MB with a budget of \
     %d MB (%d collections forced, %.1f s); same result; a value that is not a positive number of MB is \
     refused\n"
    allocated_mb live_mb free_top top budget !Compile_profile.heap_collections !Compile_profile.heap_seconds

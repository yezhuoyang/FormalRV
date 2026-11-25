(* Opt-in local diagnostics; never written into a compiled artifact. *)
let stage name run =
  if Sys.getenv_opt "FORMALRV_PROFILE" <> Some "1" then run () else begin
    let start = Sys.time () and allocated = Gc.allocated_bytes () in
    Printf.eprintf "START %s\n%!" name;
    let result = run () in
    Printf.eprintf "DONE %s cpu=%.6fs allocated=%.0f words\n%!" name
      (Sys.time () -. start) ((Gc.allocated_bytes () -. allocated) /. 8.);
    result
  end

(* A line of local diagnostics on stderr, under the same switch. *)
let note text = if Sys.getenv_opt "FORMALRV_PROFILE" = Some "1" then prerr_endline text

(* Trusted local diagnostic data, not a compiler input or a certificate. Keep
   sharing so a renderer/checker can be profiled without repeating lowering. *)
let snapshot variable value =
  if Sys.getenv_opt "FORMALRV_PROFILE" = Some "1" then
    match Sys.getenv_opt variable with
    | None -> ()
    | Some path ->
        let out = open_out_bin path in
        Fun.protect ~finally:(fun () -> close_out out)
          (fun () -> Marshal.to_channel out value [])

(* Collector setting for paper-scale compiles: a 64 MiB minor heap (8M words, against the runtime's
   default 256K) nearly halves the staged compile of the paper programs, whose values mostly die
   young.  It changes when memory is reclaimed, never an output.  OCAMLRUNPARAM, when set, keeps the
   runtime's own parsing of it. *)
let gc_defaults () =
  if Sys.getenv_opt "OCAMLRUNPARAM" = None && Sys.getenv_opt "CAMLRUNPARAM" = None then
    Gc.set { (Gc.get ()) with Gc.minor_heap_size = 8 * 1024 * 1024 }

(* A heap budget, for a compile that does not fit otherwise: FORMALRV_HEAP_BUDGET_MB=N (off unless
   set).  The collector's pacing is a target and not a bound.  While CainXu2026's fan ladders were
   scheduled the heap ran at 2.3 times the live data with the space overhead set to 40 (10.0 GB
   against 5.2 GB), and that garbage, not the data, was the compile's peak.  With a budget, a full
   major collection is made when the heap may have passed N MB, and after it only once it may be
   a fifth above what that collection left: a compile whose live data exceeds the budget slows
   down, it does not collect without end.

   What "may have passed" reads.  The runtime's figure for the heap's size (`Gc.quick_stat`) is
   the size at the end of the last major cycle, so it says nothing while a cycle is long, which
   is the case this is for.  The words allocated in the major heap are counted as they happen.
   So the heap is taken to be at most its size at the last cycle's end plus what the major heap
   was given since: exact right after a cycle, an upper bound until the next one.  A compile the
   collector keeps up with is therefore not disturbed, and one it falls behind on is collected
   after at most (budget - live data) of allocation.

   Where it looks: at the allocation samples of the runtime's statistical profiler (`Gc.Memprof`,
   one sample a million words, no call stack), on the main domain, so nothing in the compiler
   calls it and no stage is without it; the worker domains of the template check are not held to
   it.  It changes when memory is reclaimed, never an output.  `heap_collections`,
   `heap_seconds`: the collections it made and their time.

   The variable's value is a positive whole number of megabytes.  Unset or empty: no budget.
   Anything else (`8.5G`, `8500MB`, 0) is an error, returned to the caller: a budget that was
   asked for and is not in force would be learnt of ten minutes later, at the memory it was
   meant to prevent. *)
let heap_collections = ref 0
let heap_seconds = ref 0.0
let words_per_mb = 1048576 / (Sys.word_size / 8)
let heap_mb () = (Gc.quick_stat ()).Gc.heap_words / words_per_mb
let heap_budget_value (value : string option) : (int option, string) result =
  match value with
  | None | Some "" -> Ok None
  | Some v ->
      match int_of_string_opt (String.trim v) with
      | Some n when n > 0 -> Ok (Some n)
      | _ -> Error (Printf.sprintf "FORMALRV_HEAP_BUDGET_MB=%s is not a positive whole number of megabytes (for 8.5 GB write 8500)" v)
let heap_budget () : (unit, string) result =
  match heap_budget_value (Sys.getenv_opt "FORMALRV_HEAP_BUDGET_MB") with
  | Error m -> Error m
  | Ok None -> Ok ()
  | Ok (Some budget) ->
      let next = ref budget in
      (* at the last cycle end seen: the cycle count, the heap's size, the major words allocated *)
      let cycles = ref (-1) and base_heap = ref 0 and base_words = ref 0.0 in
      let sample (_ : Gc.Memprof.allocation) : unit option =
        if Domain.is_main_domain () then begin
          let s = Gc.quick_stat () in
          if s.Gc.major_collections <> !cycles then begin
            cycles := s.Gc.major_collections;
            base_heap := s.Gc.heap_words / words_per_mb;
            base_words := s.Gc.major_words
          end;
          let at_most = !base_heap + int_of_float ((s.Gc.major_words -. !base_words) /. float words_per_mb) in
          if at_most >= !next then begin
            let t0 = Unix.gettimeofday () in
            Gc.full_major ();
            let s = Gc.quick_stat () in
            let left = s.Gc.heap_words / words_per_mb in
            cycles := s.Gc.major_collections; base_heap := left; base_words := s.Gc.major_words;
            incr heap_collections;
            heap_seconds := !heap_seconds +. (Unix.gettimeofday () -. t0);
            next := max budget (left + left / 5);
            if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
              Printf.eprintf "[sysc] heap budget %d MB: collection %d at no more than %d MB left %d MB (%.1f s, %.0f s in all); next at %d MB\n%!"
                budget !heap_collections at_most left (Unix.gettimeofday () -. t0) !heap_seconds !next
          end
        end;
        None in
      ignore (Gc.Memprof.start ~sampling_rate:1e-6 ~callstack_size:0
                { Gc.Memprof.null_tracker with Gc.Memprof.alloc_minor = sample; alloc_major = sample });
      Ok ()

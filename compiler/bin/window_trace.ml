(* window_trace SERIAL.qec WINDOWED.qec [--json]

   Every gadget of the windowed stage that holds a surgery window, against the gadget of that name in the serial
   stage: the same logical operations on every logical qubit, outcome and source cell, in the same order
   (Qec_window_trace). The serial stage is the same source lowered with the same options less the window pass
   (`surgery-windows`, `lp-windows`, `window-runs`). Exit 0 when every gadget is the same, 1 otherwise. *)
open Formalrv_compile

let () = Refusal.report_uncaught "window_trace"

let () =
  let files = ref [] and json = ref false in
  Arg.parse
    [ ("--json", Arg.Set json, " a JSON report") ]
    (fun f -> files := !files @ [ f ])
    "window_trace SERIAL.qec WINDOWED.qec [--json]";
  match !files with
  | [ serial; windowed ] -> (
      let read f = Qec_text_input.parse (Artifact_io.read_file f) in
      let md5 f = Digest.to_hex (Digest.string (Artifact_io.read_file f)) in
      match Qec_window_trace.compare_files ~serial:(read serial) ~windowed:(read windowed) with
      | Error m ->
          prerr_endline ("window_trace: " ^ m);
          exit 1
      | Ok vs ->
          let bad = List.filter (fun (v : Qec_window_trace.verdict) -> v.result <> Ok ()) vs in
          let sum f = List.fold_left (fun a v -> a + f v) 0 vs in
          let esc s =
            String.concat "\\\""
              (String.split_on_char '"' (String.concat "\\\\" (String.split_on_char '\\' s)))
          in
          if !json then begin
            Printf.printf
              "{\n\
              \  \"serial\": \"%s\", \"serial_md5\": \"%s\",\n\
              \  \"windowed\": \"%s\", \"windowed_md5\": \"%s\",\n"
              (esc serial) (md5 serial) (esc windowed) (md5 windowed);
            Printf.printf "  \"gadgets_with_windows\": %d, \"gadgets_the_same\": %d,\n" (List.length vs)
              (List.length vs - List.length bad);
            Printf.printf
              "  \"window_statements\": %d, \"window_products\": %d, \"serial_operations\": %d, \
               \"windowed_operations\": %d, \"resources\": %d,\n"
              (sum (fun v -> v.Qec_window_trace.windows_))
              (sum (fun v -> v.Qec_window_trace.products_))
              (sum (fun v -> v.Qec_window_trace.serial_ops))
              (sum (fun v -> v.Qec_window_trace.windowed_ops))
              (sum (fun v -> v.Qec_window_trace.resources));
            Printf.printf "  \"status\": \"%s\",\n  \"differences\": [%s]\n}\n"
              (if bad = [] then "SAME_OPERATIONS" else "DIFFERENT")
              (String.concat ","
                 (List.map
                    (fun (v : Qec_window_trace.verdict) ->
                      Printf.sprintf "\n    {\"gadget\": \"%s\", \"finding\": \"%s\"}" (esc v.unit_name)
                        (match v.result with Error m -> esc m | Ok () -> ""))
                    bad))
          end
          else begin
            List.iter
              (fun (v : Qec_window_trace.verdict) ->
                match v.result with Ok () -> () | Error m -> Printf.printf "%s: %s\n" v.unit_name m)
              bad;
            Printf.printf
              "window_trace: %d gadgets with windows, %d the same as their serial stage; %d window \
               statements, %d products; %d serial operations on %d resources\n"
              (List.length vs)
              (List.length vs - List.length bad)
              (sum (fun v -> v.Qec_window_trace.windows_))
              (sum (fun v -> v.Qec_window_trace.products_))
              (sum (fun v -> v.Qec_window_trace.serial_ops))
              (sum (fun v -> v.Qec_window_trace.resources))
          end;
          exit (if bad = [] then 0 else 1))
  | _ ->
      prerr_endline "usage: window_trace SERIAL.qec WINDOWED.qec [--json]";
      exit 2

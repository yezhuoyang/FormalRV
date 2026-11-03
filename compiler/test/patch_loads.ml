(* `patch-loads` and `replan-once` on Pinnacle's `jonesFourT`, alone under a one-call program.

   Five |Y+> patches held at once and a factory's four decoders came to 9 decoders on a machine that
   leaves 8 beside its 158 maintained blocks.  P6 did not count a held patch, so planning with more
   held back gave the same 9, four times over (6.6 hours on the whole program).  With the option the
   list scheduler charges a patch from its request to its release, and the contract holds the patches
   and the services swept together, as the VM counts them. *)
open Formalrv_compile

let check label ok = if not ok then (Printf.printf "FAIL patch loads: %s\n" label; exit 1)

open Stage_reduce

let recipe = "pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,\
              round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,\
              presence-split,dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts,\
              distance-loops,call-ranges,reuse-instances,program-room"

let () =
  let exe = Filename.concat (Sys.getcwd ()) "../bin/qec_sys_staged.exe" in
  match find_root (Sys.getcwd ()) with
  | None -> print_endline "patch loads: the Pinnacle stage is not in reach, nothing checked"
  | Some root ->
      let inputs = "FormalRV/Audit/Pinnacle/Resource/Inputs/Assumed" in
      let dir = Filename.temp_file "patch_loads" "" in
      Sys.remove dir; Sys.mkdir dir 0o755;
      let qec = Filename.concat dir "p.qec" and out = Filename.concat dir "p.sysprog" and log = Filename.concat dir "log" in
      Sys.chdir root;
      let text = reduced (Artifact_io.read_file "FormalRV/Audit/Pinnacle/Pinnacle.qec") "jonesFourT"
          "jonesFourT(pnA, pnB, pnR, 0, 0, 0, 0, 0, Memory, LogicalAncilla, Processing)" in
      Out_channel.with_open_bin qec (fun oc -> output_string oc text);
      let compile opts =
        let cmd = Printf.sprintf "OCAMLRUNPARAM=o=40 SYSC_LISTING_REPORT_ONLY=1 SYSC_LISTING_CHECKS=off SYSC_C5=off %s %s --machine %s/assumed_us_e4.machine \
                                  --maintenance background --point %s/Assumed.inputs --opt %s -o %s > %s 2>&1"
            (Filename.quote exe) qec inputs inputs (recipe ^ opts) out log in
        let rc = Sys.command cmd in
        (rc, In_channel.with_open_bin log In_channel.input_all) in
      let rc, text = compile "" in
      check ("without it, refused at C6 (rc " ^ string_of_int rc ^ ")") (rc <> 0 && contains "decoders load 9" text);
      let replans s = List.length (List.filter (contains "planned again") (String.split_on_char '\n' s)) in
      check "without either, four plans more" (replans text = 4);
      let rc, text = compile ",replan-once" in
      check "`replan-once` stops at the first repeat" (rc <> 0 && replans text = 1);
      let rc, text = compile ",patch-loads" in
      check ("with `patch-loads`, compiled: " ^ text) (rc = 0);
      let listing = Artifact_io.read_file out in
      let rec after = function
        | l :: spec :: _ when starts "spec jonesFourT:" l -> spec
        | _ :: rest -> after rest
        | [] -> "" in
      let spec = after (String.split_on_char '\n' listing) in
      check ("the contract fits the 8 decoders: " ^ spec) (contains "decoders: 8 total" spec);
      print_endline "patch loads: refused without the option, one plan with `replan-once`, compiled within the machine with `patch-loads`"

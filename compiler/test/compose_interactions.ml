(* Optional passes run together (the closure's compose step, 2026-11-02): each check is one interaction that
   refused or broke a small-point compile until it was fixed, on a fixture cut from Gidney2025's adder and
   readout gadgets (fixtures/compose_adder.qppm) and one gadget of the stored CainXu2026 stage.

   - `carry-fold` then `shape-copies`: a fold copy (`gidneyForwardProp__cf`) shares its source's origin, and
     the copies of both were placed after each, so the file declared `gidneyForwardProp__cf__s4` twice;
   - `case-windows` or `frame-layers`: an empty presence is placed without closing the segment before it, so
     it reaches the listing before a loop the allocated program has first, and K6 refused the order;
   - `patch-loads`: the sweep of one trip printed a gadget's services below what overlapping trips hold, and
     the VM refused the contract (GADGET_PROFILE_NOT_ADMITTED); the sum is printed where it fits;
   - `stream-records` with `prefetch-magic`: a cell whose state is delivered starts its cat at once, and its
     streamed record decode came before its window, which the VM refuses (DECODE_WINDOW);
   - `software-frames` with a `--system-spec`: a frame update that names no qubit failed L1's template row.

   The two VM refusals are read off the listing here: the compiler's tests cannot run the VM. *)
open Formalrv_compile
open Stage_reduce

let fails = ref 0
let check what ok = if ok then Printf.printf "ok   %s\n" what else (incr fails; Printf.printf "FAIL %s\n" what)

let exe name = Filename.concat (Sys.getcwd ()) ("../bin/" ^ name ^ ".exe")
let fixture name = Filename.concat (Sys.getcwd ()) ("fixtures/" ^ name)

let base = "pack-calls,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,\
            actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,\
            derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,\
            heavy-route,cell-decode,late-prep,wide-loops,guard-windows,derive-contracts,factory-holds"

let prepare_opts = "--code surface --distance 25 --requires --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh \
                    --opt fuse-cx-pair --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt fuse-fanout --opt reset-read \
                    --opt reset-read-linear --opt carry-fold --opt shape-copies"

let dir = let d = Filename.temp_file "compose" "" in Sys.remove d; Sys.mkdir d 0o755; d
let point = Filename.concat dir "p.inputs"
let () = Out_channel.with_open_bin point (fun oc -> output_string oc "top=40\n")

let run cmd = Sys.command (cmd ^ " > " ^ Filename.concat dir "log" ^ " 2>&1")
let log () = In_channel.with_open_bin (Filename.concat dir "log") In_channel.input_all

let prepare tag extra =
  let out = Filename.concat dir (tag ^ ".qec") in
  let rc = run (Printf.sprintf "%s %s %s %s --point %s -o %s" (exe "prepare_qec") (fixture "compose_adder.qppm")
                  prepare_opts extra point out) in
  if rc <> 0 then failwith ("prepare " ^ tag ^ ": " ^ log ());
  out

let compile tag qec opts =
  let out = Filename.concat dir (tag ^ ".sysprog") in
  let rc = run (Printf.sprintf "FORMALRV_HEAP_BUDGET_MB=3000 %s %s --machine %s --maintenance background --point %s --opt %s -o %s"
                  (exe "qec_sys_staged") qec (fixture "compose_g25.machine") point (base ^ opts) out) in
  (rc, if rc = 0 then In_channel.with_open_bin out In_channel.input_all else log ())

let lines text = String.split_on_char '\n' text

(* the `spec NAME:` resource line's `gates: N total` *)
let gates_of name text =
  let rec go = function
    | l :: r :: _ when l = "spec " ^ name ^ ":" ->
        let key = "gates: " in
        let n = String.length key in
        let rec at i = if String.sub r i n = key then i + n else at (i + 1) in
        let i = at 0 in
        int_of_string (String.sub r i (String.index_from r i ' ' - i))
    | _ :: rest -> go rest
    | [] -> failwith ("no spec " ^ name) in
  go (lines text)

(* a decode at a gadget's top level that starts before its window: `  @T ns ... streamed  window_ns=W` *)
let early_streamed text =
  List.exists (fun l ->
      starts "  @" l && not (starts "   " l) && contains "streamed" l && contains "window_ns=" l
      && (try Scanf.sscanf l "  @%d ns" (fun t ->
            let k = "window_ns=" in
            let rec at i = if String.sub l i (String.length k) = k then i + String.length k else at (i + 1) in
            Scanf.sscanf (String.sub l (at 0) (String.length l - at 0)) "%d" (fun w -> t < w))
          with _ -> false)) (lines text)

let () =
  (* carry-fold, then shape-copies: one declaration per copy *)
  let src = Qppm_parse.parse_file (In_channel.with_open_bin (fixture "compose_adder.qppm") In_channel.input_all) in
  let folded, _ = Carry_fold.apply src in
  Shape_copies.point := [ ("top", 40) ];
  let shaped, _ = Shape_copies.apply folded in
  let names = List.map (fun (g : Qppm_ast.gadget) -> g.Qppm_ast.gname) shaped.Qppm_ast.gadgets in
  check "carry-fold then shape-copies: copies of a fold copy are declared once"
    (List.length names = List.length (List.sort_uniq compare names)
     && List.mem "gidneyForwardProp__cf__s4" names);
  let qec = prepare "fold" "" in
  let rc, text = compile "windows" qec ",case-windows,frame-layers" in
  check ("case-windows, frame-layers: K6 keeps an empty presence placed early" ^ if rc = 0 then "" else ": " ^ text) (rc = 0);
  let rc0, plain = compile "plain" qec "" in
  let rc1, loads = compile "loads" qec ",patch-loads" in
  check "patch-loads: the trips' patches stay in a contract that fits the machine"
    (rc0 = 0 && rc1 = 0 && gates_of "finalCxCascade__s5" loads >= gates_of "finalCxCascade__s5" plain);
  let qec = prepare "magic" "--opt prefetch-magic" in
  let rc, text = compile "records" qec ",stream-records,seam-layer,software-frames,magic-in-apart" in
  check "stream-records with a delivered state: no streamed decode before its window" (rc = 0 && not (early_streamed text));
  (* software-frames under a system specification's frame templates *)
  (match find_root ~marker:"FormalRV/Audit/CainXu2026/CainXu2026.qec" (Sys.getcwd ()) with
   | None -> print_endline "skip software-frames with templates: the CainXu2026 stage is not in reach"
   | Some root ->
       let full = Filename.concat root "FormalRV/Audit/CainXu2026/Resource/System/Full" in
       let qec = Filename.concat dir "cx.qec" in
       Out_channel.with_open_bin qec (fun oc -> output_string oc
         (reduced (Artifact_io.read_file (Filename.concat root "FormalRV/Audit/CainXu2026/CainXu2026.qec")) "cxExpMeasure"
            "cxExpMeasure(1, 0, 4, 2, 6, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)"));
       let rc = run (Printf.sprintf "SYSC_CLEAN_MEMO=1 SYSC_C5=off FORMALRV_HEAP_BUDGET_MB=5500 OCAMLRUNPARAM=s=8M %s %s \
                                     --machine %s/CainXu2026.machine --system-spec %s/CainXu2026.sysspec --maintenance background \
                                     --point %s/CainXu2026.paper_point.inputs --opt pack-calls,pipeline-loops,pack-loops,late-items,\
                                     cat-checks,software-frames -o %s"
                       (exe "qec_sys_staged") qec full full full (Filename.concat dir "cx.sysprog")) in
       check ("software-frames with frame templates: L1 reads a table row with its targets" ^ if rc = 0 then "" else ": " ^ log ()) (rc = 0));
  if !fails > 0 then exit 1;
  print_endline "compose interactions: fold copies, empty presences, patch loads, streamed records, table frames"

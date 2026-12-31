(* The high-rate surgery certificate (Qec_surgery_certificate) on the design's FourTwoTwo windows: accepted as
   written; each planted defect refused by the rule that names it. Ideal circuit only. *)
open Formalrv_compile

let text =
  String.concat "\n"
    [
      "codes:";
      "  FourTwoTwo [[4,2,2]]:";
      "    stab    X[0]X[1]X[2]X[3]";
      "    stab    Z[0]Z[1]Z[2]Z[3]";
      "    logX[0] X[0]X[1]";
      "    logX[1] X[0]X[2]";
      "    logZ[0] Z[0]Z[2]";
      "    logZ[1] Z[0]Z[1]";
      "  part BothZ on FourTwoTwo sites=3 ancilla=1 cokernel=0:";
      "    init |0> a[0,1)";
      "    new Z[0] X[a.0]";
      "    new Z[1] X[a.0]";
      "    new Z[2] X[a.0]";
      "    deform 0 Z[a.0]";
      "    gives[0] Z[0] = new[0] new[2]";
      "    gives[1] Z[1] = new[0] new[1]";
      "    read Z a[0,1)";
      "  part OnlyZ0 on FourTwoTwo sites=2 ancilla=1 cokernel=0:";
      "    init |0> a[0,1)";
      "    new Z[0] X[a.0]";
      "    new Z[2] X[a.0]";
      "    deform 0 Z[a.0]";
      "    gives[0] Z[0] = new[0] new[1]";
      "    by X[1] a[0]";
      "    read Z a[0,1)";
      "  system BothZ1 measures=2 bridges=0:";
      "    slot 0 BothZ";
      "    product[0] 0.gives[0]";
      "    product[1] 0.gives[1]";
      "  system TwoZ measures=2 bridges=0:";
      "    slot 0..2 OnlyZ0";
      "    product[0] 0.gives[0]";
      "    product[1] 1.gives[0]";
      "";
      "program[LogicData: 2, c: 7, ancilla: 16] (FourTwoTwo[2] LogicData):";
      "  alloc ancilla[0,1)";
      "  BothZ1 W0 = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] on LogicData[0] with ancilla[0,1) -> \
       c[0,2) commuting=proved distinct=proved";
      "  extract surgery W0 rounds=2 using ancilla[1,6) -> syndrome[0,10)";
      "  decode rounds=2 syndrome[0,10)";
      "  decode rounds=2 c[0,2)";
      "  Z[LogicData[0][0]] & Z[LogicData[0][1]] = split W0 -> c[2,3)";
      "  alloc ancilla[6,8)";
      "  TwoZ W1 = surgery Z[LogicData[0][0]] & Z[LogicData[1][0]] on LogicData[0], LogicData[1] with \
       ancilla[6,8) -> c[3,5) commuting=proved distinct=proved";
      "  extract surgery W1 rounds=2 using ancilla[8,16) -> syndrome[10,26)";
      "  decode rounds=2 syndrome[10,26)";
      "  Z[LogicData[0][0]] & Z[LogicData[1][0]] = split W1 -> c[5,7)";
      "";
    ]

let replace old next t =
  let n = String.length old in
  let rec go i =
    if i + n > String.length t then failwith ("absent: " ^ old)
    else if String.sub t i n = old then
      String.sub t 0 i ^ next ^ String.sub t (i + n) (String.length t - i - n)
    else go (i + 1)
  in
  go 0

let verdict t =
  match Qec_text_input.parse t with
  | exception Qec_text_input.Error m -> `Unreadable m
  | f -> ( match Qec_surgery_certificate.validate f with Ok () -> `Ok | Error m -> `Refused m)

let refused = ref 0

let expect_refused name t =
  match verdict t with
  | `Refused m ->
      incr refused;
      Printf.printf "refused %s: %s\n" name m
  | `Ok ->
      Printf.printf "FAIL %s: accepted\n" name;
      exit 1
  | `Unreadable m ->
      Printf.printf "FAIL %s: unreadable: %s\n" name m;
      exit 1

let () =
  (match verdict text with
  | `Ok -> print_endline "the design's windows are accepted"
  | `Refused m ->
      Printf.printf "FAIL: refused: %s\n" m;
      exit 1
  | `Unreadable m ->
      Printf.printf "FAIL: unreadable: %s\n" m;
      exit 1);
  expect_refused "A-S2 a new check of the wrong letter"
    (replace "    new Z[1] X[a.0]" "    new X[1] X[a.0]" text);
  expect_refused "A-S2 the deformed check missing"
    (replace "    deform 0 Z[a.0]\n    gives[0] Z[0] = new[0] new[2]" "    gives[0] Z[0] = new[0] new[2]" text);
  expect_refused "A-S3 a gives row off by one check"
    (replace "gives[0] Z[0] = new[0] new[2]" "gives[0] Z[0] = new[0] new[1]" text);
  expect_refused "A-S3 a gives row with the wrong sign"
    (replace "gives[0] Z[0] = new[0] new[2]" "gives[0] -Z[0] = new[0] new[2]" text);
  expect_refused "A-S4 a window measuring an undeclared logical"
    (replace "    gives[1] Z[1] = new[0] new[1]\n" ""
       (replace "product[1] 0.gives[1]" "product[1] 0.gives[0]" text));
  expect_refused "A-S5 a wrong cokernel"
    (replace "part BothZ on FourTwoTwo sites=3 ancilla=1 cokernel=0"
       "part BothZ on FourTwoTwo sites=3 ancilla=1 cokernel=1" text);
  expect_refused "A-S5 a wrong site count"
    (replace "part BothZ on FourTwoTwo sites=3" "part BothZ on FourTwoTwo sites=2" text);
  expect_refused "A-S6 a wrong frame row" (replace "by X[1] a[0]" "by X[0] a[0]" text);
  expect_refused "A-S6 a missing frame row" (replace "    by X[1] a[0]\n" "" text);
  expect_refused "A-T6 two slots bound to one block"
    (replace "on LogicData[0], LogicData[1]" "on LogicData[0], LogicData[0]" text);
  expect_refused "A-T1 statement products not the system's"
    (replace "TwoZ W1 = surgery Z[LogicData[0][0]] & Z[LogicData[1][0]]"
       "TwoZ W1 = surgery Z[LogicData[0][1]] & Z[LogicData[1][0]]" text);
  expect_refused "A-T3 an extraction check band narrower than the merged rows"
    (replace "using ancilla[8,16) -> syndrome[10,26)" "using ancilla[8,13) -> syndrome[10,20)" text);
  expect_refused "A-T3 an extraction check band overlapping the window's ancilla"
    (replace "using ancilla[8,16) -> syndrome[10,26)" "using ancilla[6,14) -> syndrome[10,26)" text);
  expect_refused "A-T3 a syndrome band that is not rounds x rows"
    (replace "using ancilla[8,16) -> syndrome[10,26)" "using ancilla[8,16) -> syndrome[10,20)" text);
  expect_refused "A-T4 split before the decode of the syndrome band"
    (replace "  decode rounds=2 syndrome[10,26)\n" "" text);
  expect_refused "A-T4 a decode of the syndrome band over other rounds"
    (replace "  decode rounds=2 syndrome[10,26)" "  decode rounds=3 syndrome[10,26)" text);
  expect_refused "A-T3 a wrong outcome band" (replace "-> c[3,5) commuting" "-> c[3,6) commuting" text);
  expect_refused "A-T4 split before extraction"
    (replace "  extract surgery W1 rounds=2 using ancilla[8,16) -> syndrome[10,26)\n" "" text);
  expect_refused "A-S5 bridges= without its bridge rows"
    (replace "  system TwoZ measures=2 bridges=0:" "  system TwoZ measures=2 bridges=1:" text);
  expect_refused "A-S4 system: a product across slots with no bridge measures each half"
    (replace "    product[0] 0.gives[0]\n    product[1] 1.gives[0]" "    product[0] 0.gives[0] 1.gives[0]"
       (replace "  system TwoZ measures=2 bridges=0:" "  system TwoZ measures=1 bridges=0:" text));
  (* statement families (`ALL v from LO to HI . ITEM`): the same windows written as families are accepted, print
     back as families, and a wrong range or a block family binding one block twice is refused *)
  let family =
    replace "Z[LogicData[0][0]] & Z[LogicData[0][1]] = split W0"
      "ALL v from 0 to 2 . Z[LogicData[0][v]] = split W0"
      (replace "BothZ1 W0 = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] on"
         "BothZ1 W0 = surgery ALL v from 0 to 2 . Z[LogicData[0][v]] on"
         (replace "on LogicData[0], LogicData[1] with" "on ALL b from 0 to 2 . LogicData[b] with" text))
  in
  (match verdict family with
  | `Ok -> ()
  | `Refused m | `Unreadable m ->
      Printf.printf "FAIL: the family form is not accepted: %s\n" m;
      exit 1);
  let printed = Qec_print.render (Qec_text_input.parse family) in
  let contains s sub =
    let n = String.length sub in
    let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
    go 0
  in
  if
    not
      (contains printed "surgery ALL v from 0 to 2 . Z[LogicData[0][v]] on"
      && contains printed "on ALL b from 0 to 2 . LogicData[b] with"
      && contains printed "ALL v from 0 to 2 . Z[LogicData[0][v]] = split W0")
  then (
    print_endline "FAIL: the family form does not print back as families";
    exit 1);
  (match verdict printed with
  | `Ok -> ()
  | `Refused m | `Unreadable m ->
      Printf.printf "FAIL: the printed family form is not accepted: %s\n" m;
      exit 1);
  expect_refused "A-T1 a product family one too long"
    (replace "surgery ALL v from 0 to 2 ." "surgery ALL v from 0 to 3 ." family);
  expect_refused "A-T6 a block family binding one block twice"
    (replace "ALL b from 0 to 2 . LogicData[b]" "ALL b from 0 to 2 . LogicData[0]" family);
  expect_refused "A-T4 a split family that is not the surgery's products"
    (replace "ALL v from 0 to 2 . Z[LogicData[0][v]] = split" "ALL v from 1 to 3 . Z[LogicData[0][v]] = split"
       family);
  Printf.printf
    "surgery certificate: accepted as written and as families (printed back as families); %d planted defects \
     refused\n"
    !refused

(* A triangle graph whose parent check needs both edge deformations. Each
   fragment alone anticommutes with a vertex check; the combined row commutes.
   The full check-band width explicitly selects its one cycle and physical
   recovery. This is a compiler fixture, not a paper workload. *)
let graph_text =
  String.concat "\n"
    [
      "codes:";
      "  ThreeTwoOne [[3,2,1]]:";
      "    stab Z[0]Z[2]";
      "    logX[0] X[0]X[1]X[2]";
      "    logX[1] X[1]";
      "    logZ[0] Z[0]";
      "    logZ[1] Z[0]Z[1]";
      "  part Triangle on ThreeTwoOne sites=3 ancilla=3 cokernel=1:";
      "    init |0> a[0,3)";
      "    new X[0] X[a.0]X[a.2]";
      "    new X[1] X[a.0]X[a.1]";
      "    new X[2] X[a.1]X[a.2]";
      "    deform 0 Z[a.0]";
      "    deform 0 Z[a.1]";
      "    gives[0] X[0] = new[0] new[1] new[2]";
      "    by Z[1] a[0]";
      "    read Z a[0,3)";
      "  system Triangle1 measures=1 bridges=0:";
      "    slot 0 Triangle";
      "    product[0] 0.gives[0]";
      "program[LogicData: 1, c: 4, ancilla: 8] (ThreeTwoOne[1] LogicData):";
      "  alloc ancilla[0,3)";
      "  Triangle1 W = surgery X[LogicData[0][0]] on LogicData[0] with ancilla[0,3) -> c[0,1) \
       commuting=proved distinct=proved";
      "  extract surgery W rounds=2 using ancilla[3,8) -> syndrome[0,10)";
      "  decode rounds=2 syndrome[0,10)";
      "  decode rounds=2 c[0,1)";
      "  X[LogicData[0][0]] = split W -> c[1,4)";
      "";
    ]

let () =
  let require label yes = if not yes then failwith ("graph certificate: " ^ label) in
  require "combined deformation and graph width accepted" (verdict graph_text = `Ok);
  let file = Qec_text_input.parse graph_text in
  require "graph code well formed" (List.for_all (fun c -> (Code.check_wf c).wf_ok) file.codes);
  let part = List.find_map (function Qec_ast.SPart p -> Some p | _ -> None) file.fsurgery |> Option.get in
  let system =
    List.find_map (function Qec_ast.SSystem s -> Some s | _ -> None) file.fsurgery |> Option.get
  in
  let graph =
    Qec_surgery_certificate.select_graph_protocol ~codes:file.codes ~parts:[ part ] ~system ~check_rows:5 ()
    |> Option.get
  in
  require "all graph rows and edge recoveries retained"
    (Array.length graph.gd_base = 1
    && Array.length graph.gd_new = 3
    && Array.length graph.gd_cycles = 1
    && Array.length graph.gd_recovery = 3);
  require "both edge factors appear in one parent row"
    (graph.gd_base.(0).sites = [ (0, Code.PZ); (2, Code.PZ); (3, Code.PZ); (4, Code.PZ) ]);
  require "cycle is positive Z on all triangle edges" (graph.gd_cycles.(0) = Code.uniform Code.PZ [ 3; 4; 5 ]);
  require "physical tree recovery restores non-normalizer parent signs"
    (graph.gd_recovery = [| Code.uniform Code.PX [ 1 ]; Code.uniform Code.PX []; Code.uniform Code.PX [ 2 ] |]);
  require "legacy width does not select graph recovery"
    (Qec_surgery_certificate.select_graph_protocol ~codes:file.codes ~parts:[ part ] ~system ~check_rows:4 ()
    = None);
  let legacy =
    replace "using ancilla[3,8)" "using ancilla[3,7)" graph_text
    |> replace "syndrome[0,10)" "syndrome[0,8)"
    |> replace "syndrome[0,10)" "syndrome[0,8)"
  in
  require "legacy graph-sized part retains baseline schedule" (verdict legacy = `Ok);
  require "serialized full width survives print/readback" (verdict (Qec_print.render file) = `Ok);
  let reversed =
    replace "    deform 0 Z[a.0]\n    deform 0 Z[a.1]" "    deform 0 Z[a.1]\n    deform 0 Z[a.0]" graph_text
    |> Qec_text_input.parse
  in
  let reversed_part =
    List.find_map (function Qec_ast.SPart p -> Some p | _ -> None) reversed.fsurgery |> Option.get
  in
  require "combined deformation order is irrelevant"
    (Qec_surgery_certificate.graph_of_part reversed.codes reversed_part = Some graph);
  expect_refused "combined deformation cannot omit its second factor"
    (replace "    deform 0 Z[a.1]\n" "" graph_text);
  expect_refused "duplicate deformation pair"
    (replace "    deform 0 Z[a.1]" "    deform 0 Z[a.1]\n    deform 0 Z[a.1]" graph_text);
  expect_refused "deformation parent outside code" (replace "deform 0 Z[a.1]" "deform 1 Z[a.1]" graph_text);
  expect_refused "deformation edge outside part" (replace "deform 0 Z[a.1]" "deform 0 Z[a.3]" graph_text);
  expect_refused "graph check band is neither complete nor legacy"
    (replace "using ancilla[3,8)" "using ancilla[3,9)" graph_text);
  expect_refused "graph syndrome band cannot use legacy row stride"
    (replace "syndrome[0,10)" "syndrome[0,8)" graph_text);
  print_endline
    "graph certificate: grouped deformations, exact width policy, cycles, physical recovery and roundtrip \
     passed";
  match Array.to_list Sys.argv with
  | [ _ ] -> ()
  | [ _; "--qec"; path ] -> (
      let file = Qec_text_input.parse (Artifact_io.read_file path) in
      match Qec_surgery_certificate.validate file with
      | Error message -> failwith ("file surgery certificate: " ^ message)
      | Ok () ->
          Printf.printf
            "File surgery certificate passed: %d gadgets, %d surgery declarations; physical scheduling and \
             VM admission remain separate\n\
             %!"
            (List.length file.Qec_ast.gadgets) (List.length file.fsurgery))
  | _ -> failwith "usage: surgery_certificate [--qec FILE]"

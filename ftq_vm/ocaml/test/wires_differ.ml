(* Two wires that differ: the gate of the rule that gives `1 - (1 - (w0 - w1 + (w1 - w0)))` the
   value 1 inside a parametric walk, under an obligation that the two differ wherever the summary
   is used (resource_vm.ml, [eval]; FORMALRV_VM_NO_WIRES_DIFFER=1 is the VM without the rule).

   usage: wires_differ VM [--seed N] [--count N] [--keep DIR] [--show]

   The compiler prints "these two wires differ" as that expression: 1 where they differ, 0 where
   they are the same wire. A gadget on two wires uses it as a trip count, in a call argument, in an
   operand and as a selector. Without the rule a formal under it is never a parameter, and the
   gadget is walked once per pair of wires. From a fixed seed the test builds such gadgets (`item`,
   and sometimes `outer`, which calls `item` on its own two wires, moved or exchanged) and programs
   that call them at pairs of wires, from loops over one wire and from loops over both, some of
   the pairs equal. Each is written twice:

     form     the gadget as the compiler prints it, the calls and loops as generated
     oracle   two copies of the gadget, the expression replaced by the number 1 in one and by 0 in
              the other, and every call of every trip written out at its own time, to the copy its
              two wires select (the generator knows them)

   The oracle names the expression nowhere, so neither the rule nor the truncated subtraction it
   replaces has anything to act on there. The VM runs on the form with and without the rule, and
   on the oracle with and without. The test fails, printing the listing, when
   - the oracle moves with the switch in any field but the cpu time;
   - the form with the rule differs from the form without it in any field but the cpu time, the
     three work counters and the sample a finding shows ([comparable] below): the rule is meant
     to change the work and nothing else;
   - the form and the oracle differ in status, or, validated, in runtime, or the form's
     instruction count or peak is below the oracle's (a loop is charged by a summary, and a loop
     over a wire that meets the other one is charged the trip the expression may give: never
     less than the calls written out), or, refused, in the refusal's code;
   - no form at all is walked with less work under the rule (the test would then not exercise it).
   Some items put an operand out of its register exactly when the two wires are the same: a
   summary used for such a call would hide the refusal the oracle gives.

   A rule can pass all of the above and still be wrong on the following shapes, which the test
   also builds:
   - the second wire is no parameter (it is a loop bound of its own), so the form stands on a
     parameter and a number: the rule does not apply, and a trip that "may run" must not be
     charged in place of the refusal;
   - where the wires differ a record is measured that a later statement decodes, or the round
     gadget of an explicit listing is called: with the wires the same, the unwritten record is a
     finding and a program that never calls its round is refused (MAINTENANCE_MODE), and a walk
     under the rule's value whose summary is then not used must leave neither behind;
   - the item has a contract with the expression in its runtime: the limit of one caller's wires
     must not be kept for another's;
   - a trip count written as a sum of the expression. Under a loop over a wire the VM has no
     summary for that, with the rule or without (NONUNIFORM_LOOP): counted, not compared. *)

open Verdict_json

let wires = 10

(* wire arguments are below [top]: `outer` may move one by 1, and an item may add 1 to an index *)
let top = wires - 3
let ind = "1 - (1 - (w0 - w1 + (w1 - w0)))"

(* long enough for a measurement and the decoding of its record *)
let slot = 3000

let machine =
  "machine { qubits: 64 total, factories: 2 total, max_parallel_gates: 16 total, decoders: 4 total, \
   classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 8 qubits/us, ancilla_bandwidth: 10 \
   qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, route_latency_ns: \
   1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }\n\
   spec factory:\n\
  \  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, \
   decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }\n"

let program_spec = "spec program:\n  resource { qubits: 64 total, runtime: 100000000 ns }\n"

(* the data register: one qubit per wire, then four spare qubits *)
let spare = wires
let registers = Printf.sprintf "[data: %d, ancilla: 4, c: 8, syndrome: 16]" (wires + 4)

(* One statement of an item, in a slot of its own. *)
type piece =
  | Own (* a gate on the first wire *)
  | Other (* as many trips as the expression: a gate on the second wire *)
  | Both (* as many trips as the expression: a gate on the two wires *)
  | Count of int (* the expression plus c trips, each on a spare qubit of its own *)
  | Argument (* a call whose argument is the second wire times the expression *)
  | Index of int (* a spare qubit at the expression plus c *)
  | Select (* a `case` on the expression: a spare qubit at 0, the second wire at 1 *)
  | Strict of int (* the second wire moved by d where the wires are the same *)
  | Total (* twice the expression trips, the count written as a sum *)
  | Record
    (* as many trips as the expression: the second wire measured into a record, which is then decoded *)
  | Round (* as many trips as the expression: the round gadget of an explicit listing, on the second wire *)
  | Pin (* the second wire as a loop bound of its own: it is then no parameter *)

(* `outer(a, b)`: [reps] calls of `item`, on (a + shift, b), or on (b, a + shift) when [swap]. *)
type outer = { reps : int; shift : int; swap : bool }

type statement =
  | Call of int * int (* G(x, y) *)
  | Loop of int * int * int * bool (* n trips: G(i + a, b), or G(b, i + a) *)
  | Grid of int * int * int * int (* n by m trips: G(i + a, j + b) *)

(* [explicit]: the listing keeps its data alive by its own calls of `round`, and the program must
   make one. [limit]: `item` has a contract whose runtime is this number where the wires are the
   same and the item's span more where they differ (the expression stands in the contract). *)
type case = {
  pieces : piece list;
  outer : outer option;
  program : statement list;
  explicit : bool;
  limit : int option;
}

let replace_all text what by =
  let n = String.length what and b = Buffer.create (String.length text) in
  let rec go i =
    if i > String.length text - n then Buffer.add_string b (String.sub text i (String.length text - i))
    else if String.sub text i n = what then (
      Buffer.add_string b by;
      go (i + n))
    else (
      Buffer.add_char b text.[i];
      go (i + 1))
  in
  go 0;
  Buffer.contents b

let piece_text t = function
  | Own -> Printf.sprintf "  @%d ns  H  data[w0]\n" t
  | Other -> Printf.sprintf "  for 0 <= k < %s every 100 ns:\n    @%d ns  H  data[w1]\n" ind t
  | Both -> Printf.sprintf "  for 0 <= k < %s every 200 ns:\n    @%d ns  CNOT  data[w0], data[w1]\n" ind t
  | Count c ->
      Printf.sprintf "  for 0 <= k < %s + %d every 100 ns:\n    @%d ns  H  data[k + %d]\n" ind c t spare
  | Argument -> Printf.sprintf "  @%d ns  call leaf(w1*(%s))\n" t ind
  | Index c -> Printf.sprintf "  @%d ns  H  data[%s + %d]\n" t ind (spare + c)
  | Select ->
      Printf.sprintf "  case %s:\n    0:\n      @%d ns  H  data[%d]\n    1:\n      @%d ns  H  data[w1]\n" ind
        t spare t
  | Strict d -> Printf.sprintf "  @%d ns  H  data[w1 + %d*(1 - (%s))]\n" t d ind
  | Total ->
      Printf.sprintf "  for 0 <= k < (Σ j < 2 . %s) every 100 ns:\n    @%d ns  H  data[k + %d]\n" ind t spare
  | Record ->
      Printf.sprintf
        "  for 0 <= k < %s every 1000 ns:\n\
        \    @%d ns  measure  basis=Z  data[w1]  -> c[0]\n\
        \  @%d ns  c[0] -> decode_syndrome  rounds=1\n"
        ind t (t + 500)
  | Round -> Printf.sprintf "  for 0 <= k < %s every 400 ns:\n    @%d ns  call round(w1)\n" ind t
  | Pin -> Printf.sprintf "  for w1 <= t < w1 + 1 every 0 ns:\n    @%d ns  H  data[t]\n" t

let item_span (c : case) = slot * List.length c.pieces
let leaf = Printf.sprintf "gadget leaf%s(a) spans 100 ns:\n  @0 ns  H  data[a]\n" registers

let round =
  Printf.sprintf "gadget round%s(b) spans 300 ns:\n  @0 ns  measure  basis=Z  data[b]  -> syndrome[b]\n"
    registers

(* what stands before the gadgets: the machine, the maintenance mode, the program's contract *)
let head (c : case) =
  machine ^ (if c.explicit then "maintenance explicit round(0)\n" else "maintenance none\n") ^ program_spec

let helpers (c : case) = leaf ^ if c.explicit then round else ""

(* the contract of an item, the expression in its runtime *)
let contract name (c : case) =
  match c.limit with
  | None -> ""
  | Some l ->
      Printf.sprintf
        "spec %s:\n\
        \  resource { qubits: 64 total, runtime: %d + %d*(%s) ns, gates: 16 total, factories: 2 total, \
         decoders: 4 total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 8 qubits/us, \
         ancilla_bandwidth: 10 qubits/us }\n"
        name l (item_span c) ind

let item name (c : case) =
  Printf.sprintf "gadget %s%s(w0, w1) spans %d ns:\n" name registers (item_span c)
  ^ String.concat "" (List.mapi (fun i p -> piece_text (i * slot) p) c.pieces)

let outer_text name callee (c : case) (o : outer) =
  let first = if o.shift = 0 then "a" else Printf.sprintf "a + %d" o.shift in
  let args = if o.swap then "b, " ^ first else first ^ ", b" in
  Printf.sprintf "gadget %s%s(a, b) spans %d ns:\n" name registers (o.reps * item_span c)
  ^
  if o.reps = 1 then Printf.sprintf "  @0 ns  call %s(%s)\n" callee args
  else
    Printf.sprintf "  for 0 <= r < %d every %d ns:\n    @0 ns  call %s(%s)\n" o.reps (item_span c) callee args

(* the gadget the program calls, and how long one call of it lasts *)
let called (c : case) = match c.outer with Some _ -> "outer" | None -> "item"
let duration (c : case) = match c.outer with Some o -> o.reps * item_span c | None -> item_span c

(* are the item's two wires the same at the call G(x, y) *)
let same (c : case) x y = match c.outer with Some o -> x + o.shift = y | None -> x = y
let program_head = Printf.sprintf "program%s:\n" registers

let form (c : case) =
  let d = duration c and g = called c in
  let t = ref 0 in
  let statements =
    List.map
      (fun s ->
        let at = !t in
        match s with
        | Call (x, y) ->
            t := at + d;
            Printf.sprintf "  @%d ns  call %s(%d, %d)\n" at g x y
        | Loop (n, a, b, second) ->
            t := at + (n * d);
            let moving = if a = 0 then "i" else Printf.sprintf "i + %d" a in
            Printf.sprintf "  for 0 <= i < %d every %d ns:\n    @%d ns  call %s(%s)\n" n d at g
              (if second then Printf.sprintf "%d, %s" b moving else Printf.sprintf "%s, %d" moving b)
        | Grid (n, m, a, b) ->
            t := at + (n * m * d);
            Printf.sprintf
              "  for 0 <= i < %d every %d ns:\n\
              \    for 0 <= j < %d every %d ns:\n\
              \      @%d ns  call %s(%s, %s)\n"
              n (m * d) m d at g
              (if a = 0 then "i" else Printf.sprintf "i + %d" a)
              (if b = 0 then "j" else Printf.sprintf "j + %d" b))
      c.program
  in
  head c ^ contract "item" c ^ helpers c ^ item "item" c
  ^ (match c.outer with Some o -> outer_text "outer" "item" c o | None -> "")
  ^ program_head ^ String.concat "" statements

let oracle (c : case) =
  let d = duration c and g = called c in
  let t = ref 0 in
  let call x y =
    let at = !t in
    t := at + d;
    Printf.sprintf "  @%d ns  call %s_%s(%d, %d)\n" at g (if same c x y then "same" else "differ") x y
  in
  let statements =
    List.concat_map
      (function
        | Call (x, y) -> [ call x y ]
        | Loop (n, a, b, second) -> List.init n (fun i -> if second then call b (i + a) else call (i + a) b)
        | Grid (n, m, a, b) ->
            List.concat (List.init n (fun i -> List.init m (fun j -> call (i + a) (j + b)))))
      c.program
  in
  head c
  ^ replace_all (contract "item_differ" c) ind "1"
  ^ replace_all (contract "item_same" c) ind "0"
  ^ helpers c
  ^ replace_all (item "item_differ" c) ind "1"
  ^ replace_all (item "item_same" c) ind "0"
  ^ (match c.outer with
    | Some o -> outer_text "outer_differ" "item_differ" c o ^ outer_text "outer_same" "item_same" c o
    | None -> "")
  ^ program_head ^ String.concat "" statements

let make st k : case =
  let int n = Random.State.int st n in
  let pieces =
    List.init
      (1 + int 4)
      (fun _ ->
        match int 10 with
        | 0 -> Own
        | 1 | 2 -> Other
        | 3 -> Both
        | 4 -> Count (1 + int 2)
        | 5 -> Argument
        | 6 -> Index (int 3)
        | 7 -> Total
        | _ -> Select)
  in
  (* every item names the expression; one item in six moves an operand where the wires are the
     same, half of those out of the register *)
  let pieces = if List.for_all (fun p -> p = Own) pieces then pieces @ [ Other ] else pieces in
  let pieces = if k mod 6 = 5 then pieces @ [ Strict (if int 2 = 0 then 1 else wires + 4) ] else pieces in
  (* one program in five measures the second wire into a record where the wires differ; one in
     five is an explicit listing whose round is called where they differ; in one in four the second
     wire is no parameter; one in seven gives the item a contract with the expression in it *)
  let pieces = if k mod 5 = 1 then pieces @ [ Record ] else pieces in
  let explicit = k mod 5 = 3 in
  let pieces = if explicit then pieces @ [ Round ] else pieces in
  let pieces = if k mod 4 = 2 then Pin :: pieces else pieces in
  let limit = if k mod 7 = 4 then Some (if int 2 = 0 then 0 else slot * List.length pieces) else None in
  let outer =
    if k mod 2 = 0 then None else Some { reps = 1 + int 2; shift = int 2; swap = Random.State.bool st }
  in
  let program =
    List.init
      (1 + int 5)
      (fun _ ->
        match int 6 with
        | 0 | 1 | 2 -> Call (int top, int top)
        | 3 | 4 ->
            let n = 2 + int (top - 1) in
            Loop (n, int (top - n + 1), int top, Random.State.bool st)
        | _ ->
            let n = 2 + int 3 and m = 2 + int 3 in
            Grid (n, m, int (top - n + 1), int (top - m + 1)))
  in
  { pieces; outer; program; explicit; limit }

(* Running the VM *)

let switch = "FORMALRV_VM_NO_WIRES_DIFFER"

let environment extra =
  let dropped =
    [
      "FORMALRV_VM_MEMPROF";
      "FORMALRV_VM_DIAG";
      "FORMALRV_VM_ACTUAL_SERVICES";
      "FORMALRV_VM_ABSTRACT_TABLE_ARGS";
      "FORMALRV_VM_MEMORY_TAILS";
      "FORMALRV_VM_NO_PARAM";
      switch;
    ]
  in
  let starts prefix s =
    String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix
  in
  Array.of_list
    (List.filter
       (fun v -> not (List.exists (fun d -> starts (d ^ "=") v) dropped))
       (Array.to_list (Unix.environment ()))
    @ extra)

let vm_verdict (vm : string) (dir : string) (name : string) (text : string) ~(rule : bool) : json =
  let listing = Filename.concat dir (name ^ ".sysprog")
  and out = Filename.concat dir (name ^ if rule then ".json" else ".off.json") in
  write listing text;
  let fo = Unix.openfile out [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
  let null = Unix.openfile (if Sys.win32 then "NUL" else "/dev/null") [ Unix.O_WRONLY ] 0 in
  let pid =
    Unix.create_process_env vm
      [| vm; listing; "--json"; "--validate-resources" |]
      (environment (if rule then [] else [ switch ^ "=1" ]))
      Unix.stdin fo null
  in
  Unix.close fo;
  Unix.close null;
  ignore (Unix.waitpid [] pid);
  try parse_json (String.trim (read out)) with Bad m -> Obj [ ("status", Str ("no verdict: " ^ m)) ]

let text j path = match field j [ path ] with Some (Str s) -> s | Some (Num s) -> s | _ -> ""
let work = [ "summary_nodes_visited"; "cached_gadget_instances"; "summary_cache_hits" ]

(* What follows the walks that were made, and so may move with the rule, beside the work counters:
   the sample each protocol finding shows of its first occurrence (written with the formals where
   the gadget was walked with parameters, with the numbers where it was walked at them). The
   counts and first lines of the findings are compared, in a verdict whose findings are
   complete: a refused program's are those of the walks made before the refusal, and the verdict
   says so (`complete: false`). *)
let rec without_samples = function
  | Obj fs ->
      Obj (List.filter_map (fun (k, v) -> if k = "first" then None else Some (k, without_samples v)) fs)
  | Arr l -> Arr (List.map without_samples l)
  | j -> j

let comparable = function
  | Obj fs ->
      Obj
        (List.map
           (fun (k, v) ->
             ( k,
               if k <> "protocol_findings" then v
               else if field v [ "complete" ] = Some (Bool false) then Obj [ ("complete", Bool false) ]
               else without_samples v ))
           fs)
  | j -> j

(* the fields of two verdicts that differ, [left] out *)
let differing left a b =
  let fields = function Obj fs -> List.filter (fun (k, _) -> not (List.mem k left)) fs | _ -> [] in
  let fa = fields a and fb = fields b in
  List.sort_uniq compare
    (List.filter_map (fun (k, v) -> if List.assoc_opt k fb = Some v then None else Some k) fa
    @ List.filter_map (fun (k, v) -> if List.assoc_opt k fa = Some v then None else Some k) fb)

(* whole numbers of any length, as the verdict prints them *)
let below a b = String.length a < String.length b || (String.length a = String.length b && a < b)

let () =
  let usage = "usage: wires_differ VM [--seed N] [--count N] [--keep DIR] [--show]" in
  let seed = ref 20261013 and count = ref 150 and keep = ref None and show = ref false and vm = ref None in
  let rec parse = function
    | "--seed" :: v :: rest ->
        seed := int_of_string v;
        parse rest
    | "--count" :: v :: rest ->
        count := int_of_string v;
        parse rest
    | "--keep" :: v :: rest ->
        keep := Some v;
        parse rest
    | "--show" :: rest ->
        show := true;
        parse rest
    | v :: rest when !vm = None ->
        vm := Some v;
        parse rest
    | v :: _ ->
        Printf.eprintf "unknown argument %s\n%s\n" v usage;
        exit 2
    | [] -> ()
  in
  parse (List.tl (Array.to_list Sys.argv));
  let vm =
    match !vm with
    | Some v -> v
    | None ->
        prerr_endline usage;
        exit 2
  in
  let dir =
    match !keep with
    | Some d ->
        if not (Sys.file_exists d) then Sys.mkdir d 0o700;
        d
    | None ->
        let d = Filename.temp_file "wires_differ_" "" in
        Sys.remove d;
        Sys.mkdir d 0o700;
        d
  in
  let st = Random.State.make [| !seed |] in
  let failures = ref 0
  and validated = ref 0
  and refused = ref 0
  and less_work = ref 0
  and above = ref 0
  and unsummarized = ref 0 in
  let fail name listing what =
    incr failures;
    if !failures <= 5 then Printf.printf "FAIL %s: %s\n--- the listing\n%s---\n%!" name what listing
  in
  for k = 0 to !count - 1 do
    let c = make st k in
    let name part = Printf.sprintf "case%03d.%s" k part in
    let form_text = form c and oracle_text = oracle c in
    let truth = vm_verdict vm dir (name "oracle") oracle_text ~rule:true
    and truth_off = vm_verdict vm dir (name "oracle") oracle_text ~rule:false in
    let on = vm_verdict vm dir (name "form") form_text ~rule:true
    and off = vm_verdict vm dir (name "form") form_text ~rule:false in
    (match differing [ "cpu_seconds" ] truth truth_off with
    | [] -> ()
    | l ->
        fail (name "oracle") oracle_text
          ("the written-out program moves with the switch in " ^ String.concat ", " l));
    (match differing ("cpu_seconds" :: work) (comparable on) (comparable off) with
    | [] -> ()
    | l ->
        fail (name "form") form_text
          ("with the rule and without it the verdicts differ in " ^ String.concat ", " l));
    let status = text on "status" in
    if
      status = "ERROR"
      && text on "code" = "NONUNIFORM_LOOP"
      && text off "code" = "NONUNIFORM_LOOP"
      && text on "message" = text off "message"
    then
      (* a loop the VM has no summary for, with the rule and without it, for one and the same
         reason (a trip count written as a sum under a loop over a wire): nothing to compare with
         the calls written out; counted *)
      incr unsummarized
    else if status <> text truth "status" then
      fail (name "form") form_text
        (Printf.sprintf "UNSOUND or lost: %s %s, the written-out program is %s %s" status (text on "code")
           (text truth "status") (text truth "code"))
    else if status = "RESOURCE_VALIDATED" then begin
      incr validated;
      let same_field f = text on f = text truth f in
      if not (same_field "runtime_upper_bound_ns") then
        fail (name "form") form_text
          (Printf.sprintf "runtime %s, the written-out program's is %s" (text on "runtime_upper_bound_ns")
             (text truth "runtime_upper_bound_ns"))
      else if below (text on "dynamic_instruction_count") (text truth "dynamic_instruction_count") then
        fail (name "form") form_text
          (Printf.sprintf "UNSOUND: %s instructions, the written-out program has %s"
             (text on "dynamic_instruction_count")
             (text truth "dynamic_instruction_count"))
      else if below (text on "peak_qubits_upper_bound") (text truth "peak_qubits_upper_bound") then
        fail (name "form") form_text
          (Printf.sprintf "UNSOUND: peak %s is below the written-out program's %s"
             (text on "peak_qubits_upper_bound")
             (text truth "peak_qubits_upper_bound"))
      else if below (text truth "peak_qubits_upper_bound") (text on "peak_qubits_upper_bound") then incr above
    end
    else begin
      incr refused;
      if text on "code" <> text truth "code" then
        fail (name "form") form_text
          (Printf.sprintf "refused with %s, the written-out program with %s" (text on "code")
             (text truth "code"))
    end;
    if below (text on "summary_nodes_visited") (text off "summary_nodes_visited") then incr less_work;
    if !show then
      Printf.printf "%s: %s %s, nodes %s with the rule, %s without, %s written out\n" (name "form") status
        (text on "code") (text on "summary_nodes_visited") (text off "summary_nodes_visited")
        (text truth "summary_nodes_visited")
  done;
  if !less_work = 0 && !count >= 20 then begin
    incr failures;
    print_endline "FAIL: no program is walked with less work under the rule; the test does not exercise it"
  end;
  if !keep = None then begin
    Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with Sys_error _ -> ()) (Sys.readdir dir);
    try Sys.rmdir dir with Sys_error _ -> ()
  end;
  Printf.printf
    "wires differ: %d programs against their calls written out (seed %d): %d validated (%d charged a higher \
     peak than written out), %d refused as the written-out program is, %d without a summary with the rule \
     and without it, %d walked with less work under the rule; %d failures\n"
    !count !seed !validated !above !refused !unsummarized !less_work !failures;
  if !failures > 0 then exit 1

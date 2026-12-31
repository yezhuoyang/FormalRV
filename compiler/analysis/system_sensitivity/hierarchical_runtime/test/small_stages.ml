(* Small `.qec` stages written as text, for the cases of the layer runtime: two blocks of a toy code with six logical
   qubits each (family Data), one spare block (Aux), fresh blocks of declared chain codes, and gadgets called at given
   cells.  A round takes 1 ns, a readout 1 ns and a decode 100 ns. *)

open Formalrv_compile
open Runtime_checks

let stage ?(templates = []) ?(gadgets = []) body =
  Qec_text_input.parse
    (String.concat "\n"
       ([
          "codes:";
          "  RepCat3 [[3,1,3]]:";
          "    stab    Z[0]Z[1]";
          "    stab    Z[1]Z[2]";
          "    logX[0] X[0]X[1]X[2]";
          "    logZ[0] Z[0]";
          "  CatLDPC11 [[11,6,2]]:";
          "    stab    Z[1]Z[3]Z[6]";
          "    stab    Z[0]Z[2]Z[4]Z[7]";
          "    stab    Z[1]Z[5]Z[8]";
          "    stab    Z[0]Z[9]";
          "    stab    Z[2]Z[10]";
          "    logX[0] X[0]X[7]X[9]";
          "    logX[1] X[3]X[6]";
          "    logX[2] X[1]X[6]X[8]";
          "    logX[3] X[4]X[7]";
          "    logX[4] X[2]X[7]X[10]";
          "    logX[5] X[5]X[8]";
          "    logZ[0] Z[0]";
          "    logZ[1] Z[3]";
          "    logZ[2] Z[1]";
          "    logZ[3] Z[4]";
          "    logZ[4] Z[2]";
          "    logZ[5] Z[5]";
          "  Chain3Zd2 [[3,1,2]]:";
          "    stab    Z[0]Z[1]";
          "    stab    Z[1]Z[2]";
          "    logX[0] X[0]X[1]X[2]";
          "    logZ[0] Z[0]";
          "  Chain8Zd2 [[8,1,2]]:";
          "    stab    Z[0]Z[1]";
          "    stab    Z[1]Z[2]";
          "    stab    Z[2]Z[3]";
          "    stab    Z[3]Z[4]";
          "    stab    Z[4]Z[5]";
          "    stab    Z[5]Z[6]";
          "    stab    Z[6]Z[7]";
          "    logX[0] X[0]X[1]X[2]X[3]X[4]X[5]X[6]X[7]";
          "    logZ[0] Z[0]";
        ]
       @ templates @ [ "" ] @ gadgets
       @ [
           "program[LogicData: 13, c: 64, ancilla: 64] (CatLDPC11[2] Data, RepCat3[1] Aux, RepCat3[4] \
            LogicalAncilla):";
         ]
       @ List.map (fun l -> "  " ^ l) body
       @ [ "" ]))

let services =
  Runtime_spec.parse_services
    (String.concat "\n"
       [
         "services s";
         "tick 1 ns";
         "service syndrome_round 1 ns";
         "service readout_round 1 ns";
         "service decode_reaction 100 ns";
         "service magic_state_production 1 ns";
         "";
       ])

(* the longest path of a stage, in ns.  Every gadget is a unit; with [timed], those are, and the others are walked
   through their loops and calls. *)
let runtime ?(timed = []) ?(loop_runs = false) ?(decompose = []) ?(shared_calls = false) ?(marks = false)
    ?(wide_inputs = false) ?(wide_parity = false) ?(unknown_tables = []) file =
  let lp = Unit_forms.create `Generate in
  lp.marks_key <- marks;
  (Layer_runtime.qec ~lp ~services ~timed ~loop_runs ~decompose ~shared_calls ~wide_inputs
     ?wide_parity:(if wide_parity then Some 2 else None)
     ~point:[]
     ~arrays:(fun _ _ -> None)
     ~unknown_tables file)
    .ticks

(* how often gadget `t` is planned: its forms (one extraction, one set of certificates each) and the placements of
   these forms on cells *)
let forms_and_placements ?(wide_parity = false) file =
  let lp = Unit_forms.create `Generate in
  ignore
    (Layer_runtime.qec ~lp ~services ~timed:[]
       ?wide_parity:(if wide_parity then Some 2 else None)
       ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] file);
  let forms =
    Hashtbl.fold (fun id (f : Unit_forms.form) acc -> if f.label = "t" then id :: acc else acc) lp.forms []
  in
  let cells = Hashtbl.create 8 in
  Hashtbl.iter
    (fun _ (i : Unit_forms.instance) -> if List.mem i.form forms then Hashtbl.replace cells i.records ())
    lp.instances;
  (List.length forms, Hashtbl.length cells)

let same name expected results =
  check
    (Printf.sprintf "%s: %d in every cut (got %s)" name expected
       (String.concat ", " (List.map string_of_int results)))
    (List.for_all (( = ) expected) results)

let gadget name formals lines =
  Printf.sprintf
    "gadget %s[LogicData: 13, c: 64, ancilla: 64](%srv_database, rv_ancillabase, rv_logicalancillabase, \
     rv_synbase, rv_recbase, CatLDPC11[2] Data, RepCat3[1] Aux, RepCat3[4] LogicalAncilla):"
    name
    (String.concat "" (List.map (fun f -> f ^ ", ") formals))
  :: List.map (fun l -> "  " ^ l) lines
  @ [ "" ]

(* a call, its own arguments as text *)
let call ?(args = []) name =
  Printf.sprintf "%s(%s)" name (String.concat ", " (args @ [ "0, 0, 0, 0, 0, Data, Aux, LogicalAncilla" ]))

let call_at name cell = call ~args:[ string_of_int cell ] name
let times n lines = Printf.sprintf "for 0 <= i < %d:" n :: List.map (fun l -> "  " ^ l) lines
let copies n line = List.init n (fun _ -> line)

(* a readout whose outcome is stored in source cell [cell] *)
let store cell =
  [ "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)"; Printf.sprintf "source c[%s] <- c[0,3)" cell ]

(* a frame under a stored cell, and the next round of its block *)
let reader cell =
  [
    Printf.sprintf "frame on source c[%s] X[Data[0][0]]" cell;
    "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";
    "decode rounds=1 syndrome[0,5)";
  ]

(* a trip of a loop of calls `t(cb)`: it stores its cell and reads it *)
let trip = store "cb" @ reader "cb"

(* the cell of trip i in a loop whose cells move with it *)
let moving = "i*3 + 7"
let cell_of_trip i = (i * 3) + 7

(* [n] calls of `t`, each on its own cell, as a loop and written out *)
let looped ?(body = trip) ?(head = []) n tail =
  stage ~gadgets:(gadget "t" [ "cb" ] body) (head @ times n [ call ~args:[ moving ] "t" ] @ tail)

let unrolled ?(body = trip) ?(head = []) n tail =
  stage ~gadgets:(gadget "t" [ "cb" ] body) (head @ List.init n (fun i -> call_at "t" (cell_of_trip i)) @ tail)

(* Covering statements (docs/design/COVER_ACCESS_PROPOSAL.md), and the cut of a stage into units: a cell that one unit
   stores and another reads orders them, whatever is a unit. *)

open Formalrv_compile
open Runtime_checks
open Small_stages

let lay k code rows =
  [
    Printf.sprintf "alloc LogicalAncilla@%s[%d,%d)" code k (k + 1);
    Printf.sprintf "prepare |+> -> LogicalAncilla@%s[%d,%d)" code k (k + 1);
    Printf.sprintf "transversal CX LogicalAncilla@%s[%d] %s" code k rows;
  ]

let read k code lo =
  [
    Printf.sprintf "measure X[LogicalAncilla@%s[%d][0]] -> c[%d,%d)" code k lo (lo + 3);
    Printf.sprintf "decode rounds=1 c[%d,%d)" lo (lo + 3);
  ]

let covers () =
  (* One cover: its two rounds beside the block's two, its readout, the decode. *)
  let one =
    stage
      (lay 0 "Chain3Zd2" "X[Data[0][0]]"
      @ [
          "extract LogicalAncilla@Chain3Zd2[0][0] rounds=2 using ancilla[0,2) -> syndrome[0,4)";
          "extract Data[0][0] rounds=2 using ancilla[2,7) -> syndrome[4,14)";
        ]
      @ read 0 "Chain3Zd2" 0)
  in
  same "a cover, the rounds after it and its readout" 103 [ runtime one ];
  (* The second cover is laid after 4 rounds of the block the first one covers: it waits for
     them when its row is on that block (4 + 3 rounds, readout, decode), not on another. *)
  let two second =
    stage
      (lay 0 "Chain3Zd2" "X[Data[0][0]]"
      @ [ "extract Data[0][0] rounds=4 using ancilla[0,5) -> syndrome[0,20)" ]
      @ lay 1 "Chain3Zd2" second
      @ [ "extract LogicalAncilla@Chain3Zd2[1][0] rounds=3 using ancilla[5,7) -> syndrome[20,26)" ]
      @ read 1 "Chain3Zd2" 0)
  in
  same "two covers on one block are ordered" 108 [ runtime (two "X[Data[0][3]]") ];
  same "covers on two blocks overlap" 104 [ runtime (two "X[Data[1][3]]") ];
  (* The family form holds the block whatever its word selects, an unavailable word included. *)
  let family mask = two (Printf.sprintf "PROD j from 0 to 3 if %s . X[Data[0][2*j]]" mask) in
  check "a cover a table word selects is read from the stage's text"
    (List.exists
       (function Qec_ast.TransversalFan _ -> true | _ -> false)
       (Qec_exprs.of_statements (fun s -> [ s ]) (family "T[0]/2^j%2").body));
  same "a cover under an unavailable word is ordered after the block's rounds" 108
    [ runtime ~unknown_tables:[ "T" ] (family "T[0]/2^j%2") ];
  same "a cover whose word selects no row is ordered the same" 108 [ runtime (family "0") ]

let fresh_blocks () =
  (* A fresh block of a declared code is its unit's own: allocated in the program's run and
     used in a gadget's unit, nothing would order the two. *)
  let across =
    stage
      ~gadgets:(gadget "use" [] [ "transversal CX LogicalAncilla@Chain3Zd2[0] X[Data[0][0]]" ])
      [ "alloc LogicalAncilla@Chain3Zd2[0,1)"; "prepare |+> -> LogicalAncilla@Chain3Zd2[0,1)"; call "use" ]
  in
  refuses "a fresh block of a declared code used in another unit than its alloc" (fun () -> runtime across);
  (* The index of a fresh block names no data: a gadget called at three of them is one unit,
     and at two data rows two. *)
  let keys body =
    let seen = Hashtbl.create 8 in
    ignore
      (Qec_plan.plan ~point:[]
         ~arrays:(fun _ _ -> None)
         ~unknown_tables:[] ~timed:[ "lay" ]
         (stage
            ~gadgets:
              (gadget "lay" [ "s"; "l" ]
                 [
                   "alloc LogicalAncilla@Chain3Zd2[s,s + 1)";
                   "prepare |+> -> LogicalAncilla@Chain3Zd2[s,s + 1)";
                   "transversal CX LogicalAncilla@Chain3Zd2[s] X[Data[0][l]]";
                   "extract LogicalAncilla@Chain3Zd2[s][0] rounds=2 using ancilla[0,2) -> syndrome[0,4)";
                 ])
            body)
         ~register:(fun key slots _ _ _ ->
           Hashtbl.replace seen (key, slots) ();
           [ { Walk_costs.tag = Unit_keys.id_tag; count = Gexpr.Lit (Hashtbl.length seen) } ]));
    Hashtbl.length seen
  in
  check "the index of a fresh block of a declared code keys no unit"
    (keys (times 3 [ call ~args:[ "i"; "0" ] "lay" ]) = 1);
  check "the covered row keys the unit" (keys (times 2 [ call ~args:[ "0"; "i" ] "lay" ]) = 2)

let stored_cells () =
  (* A source cell stored in a gadget through its formal and read by its caller: the
     readout (1), its decode (100), then the block's round under the stored cell and its
     decode (100). One run, the gadget a unit, and the gadget a unit below a walked one. *)
  let w = gadget "w" [ "cb" ] (store "cb") in
  same "a cell stored through a formal and read by the caller" 201
    [
      runtime (stage (store "5" @ reader "5"));
      runtime (stage ~gadgets:w (call_at "w" 5 :: reader "5"));
      runtime ~timed:[ "w" ]
        (stage
           ~gadgets:(w @ gadget "mid" [ "b" ] [ call ~args:[ "b + 2" ] "w" ])
           (call_at "mid" 3 :: reader "5"));
    ];
  (* A unit under a guard waits for the guard's record: the readout and its decode (101),
     then under the stored cell three rounds of a fresh block, its readout and decode (205),
     a frame of the block under them and the decode of the block's rounds (305): one run,
     the guarded call a unit, the guarded call walked. *)
  let guarded =
    [
      "alloc LogicalAncilla[0,1)";
      "prepare |+> -> LogicalAncilla[0,1)";
      "extract LogicalAncilla[0][0] rounds=3 using ancilla[0,2) -> syndrome[10,16)";
      "measure X[LogicalAncilla[0][0]] -> c[10,13)";
      "decode rounds=1 c[10,13)";
      "frame on c[10,13) X[Data[0][0]]";
      "extract Data[0][0] rounds=2 using ancilla[2,7) -> syndrome[16,26)";
      "decode rounds=2 syndrome[16,26)";
    ]
  in
  let under lines = store "5" @ ("when source c[5]:" :: List.map (fun l -> "  " ^ l) lines) in
  same "a call under a guard" 305
    [
      runtime (stage (under guarded));
      runtime (stage ~gadgets:(gadget "g" [] guarded) (under [ call "g" ]));
      runtime ~timed:[ "g" ]
        (stage ~gadgets:(gadget "g" [] guarded @ gadget "mid" [] [ call "g" ]) (under [ call "mid" ]));
    ];
  refuses "a unit under a guard that stores the guard's cell" (fun () ->
      runtime (stage ~gadgets:w (under [ call_at "w" 5 ])))

let unavailable_formals () =
  (* A known over-approximation, pinned: a walked gadget's formal that is unavailable at
     one call is unavailable at every call (its unit then reserves what the formal
     decides), where the gadget as a unit is keyed call by call. The round is reserved
     once with the gadget a unit (5) and at both calls when it is walked (10). *)
  let reserved decompose =
    runtime ~decompose ~unknown_tables:[ "T" ]
      (stage
         ~gadgets:
           (gadget "u" [ "p" ]
              [ "for 0 <= g < p%2:"; "  extract Data[0][0] rounds=5 using ancilla[0,5) -> syndrome[0,25)" ]
           @ gadget "mid" [ "p" ] [ call ~args:[ "p" ] "u" ])
         [ call ~args:[ "0" ] "mid"; call ~args:[ "T[0]" ] "mid" ])
  in
  same "an unavailable formal of a unit reserves at its call only" 5 [ reserved [] ];
  same "an unavailable formal of a walked gadget reserves at every call" 10 [ reserved [ "mid" ] ]

let () =
  covers ();
  fresh_blocks ();
  stored_cells ();
  unavailable_formals ();
  finish "cover access"

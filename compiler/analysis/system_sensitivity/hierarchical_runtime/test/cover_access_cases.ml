(* Covering statements. *)

open Formalrv_compile
open Runtime_checks

(* Covering statements (docs/design/COVER_ACCESS_PROPOSAL.md), read from the text of a small
   stage: two blocks of a toy code with six logical qubits each (family Data) and fresh blocks
   of declared chain codes laid over their logical X rows. A round takes 1 ns, a readout 1 ns
   and a decode 100 ns. *)
let () =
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
  in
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
  in
  let ticks ?(unknown_tables = []) file =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables file)
      .ticks
  in
  let lay k code rows =
    [
      Printf.sprintf "alloc LogicalAncilla@%s[%d,%d)" code k (k + 1);
      Printf.sprintf "prepare |+> -> LogicalAncilla@%s[%d,%d)" code k (k + 1);
      Printf.sprintf "transversal CX LogicalAncilla@%s[%d] %s" code k rows;
    ]
  in
  let read k code lo =
    [
      Printf.sprintf "measure X[LogicalAncilla@%s[%d][0]] -> c[%d,%d)" code k lo (lo + 3);
      Printf.sprintf "decode rounds=1 c[%d,%d)" lo (lo + 3);
    ]
  in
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
  check
    (Printf.sprintf "a cover, the rounds after it and its readout: 103 (got %d)" (ticks one))
    (ticks one = 103);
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
  check
    (Printf.sprintf "two covers on one block are ordered: 108 (got %d)" (ticks (two "X[Data[0][3]]")))
    (ticks (two "X[Data[0][3]]") = 108);
  check
    (Printf.sprintf "covers on two blocks overlap: 104 (got %d)" (ticks (two "X[Data[1][3]]")))
    (ticks (two "X[Data[1][3]]") = 104);
  (* The family form holds the block whatever its word selects, an unavailable word included. *)
  let family mask = two (Printf.sprintf "PROD j from 0 to 3 if %s . X[Data[0][2*j]]" mask) in
  check "a cover a table word selects is read from the stage's text"
    (List.exists
       (function Qec_ast.TransversalFan _ -> true | _ -> false)
       (Qec_plan.prog_stmts (family "T[0]/2^j%2").body));
  check
    (Printf.sprintf "a cover under an unavailable word is ordered after the block's rounds: 108 (got %d)"
       (ticks ~unknown_tables:[ "T" ] (family "T[0]/2^j%2")))
    (ticks ~unknown_tables:[ "T" ] (family "T[0]/2^j%2") = 108);
  check "a cover whose word selects no row is ordered the same" (ticks (family "0") = 108);
  (* A fresh block of a declared code is its unit's own: allocated in the program's run and
     used in a gadget's unit, nothing would order the two. *)
  let across =
    stage
      ~gadgets:
        [
          "gadget use[LogicData: 13, c: 8, ancilla: 8](rv_database, rv_ancillabase, rv_logicalancillabase, \
           rv_synbase, rv_recbase, CatLDPC11[2] Data, RepCat3[1] Aux, RepCat3[4] LogicalAncilla):";
          "  transversal CX LogicalAncilla@Chain3Zd2[0] X[Data[0][0]]";
          "";
        ]
      [
        "alloc LogicalAncilla@Chain3Zd2[0,1)";
        "prepare |+> -> LogicalAncilla@Chain3Zd2[0,1)";
        "use(0, 0, 0, 0, 0, Data, Aux, LogicalAncilla)";
      ]
  in
  refuses "a fresh block of a declared code used in another unit than its alloc" (fun () -> ticks across);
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
              [
                "gadget lay[LogicData: 13, c: 8, ancilla: 8](s, l, rv_database, rv_ancillabase, \
                 rv_logicalancillabase, rv_synbase, rv_recbase, CatLDPC11[2] Data, RepCat3[1] Aux, \
                 RepCat3[4] LogicalAncilla):";
                "  alloc LogicalAncilla@Chain3Zd2[s,s + 1)";
                "  prepare |+> -> LogicalAncilla@Chain3Zd2[s,s + 1)";
                "  transversal CX LogicalAncilla@Chain3Zd2[s] X[Data[0][l]]";
                "  extract LogicalAncilla@Chain3Zd2[s][0] rounds=2 using ancilla[0,2) -> syndrome[0,4)";
                "";
              ]
            body)
         ~register:(fun key slots _ _ _ ->
           Hashtbl.replace seen (key, slots) ();
           [ { Layer_walk.tag = Unit_keys.id_tag; count = Gexpr.Lit (Hashtbl.length seen) } ]));
    Hashtbl.length seen
  in
  check "the index of a fresh block of a declared code keys no unit"
    (keys [ "for 0 <= i < 3:"; "  lay(i, 0, 0, 0, 0, 0, 0, Data, Aux, LogicalAncilla)" ] = 1);
  check "the covered row keys the unit"
    (keys [ "for 0 <= i < 2:"; "  lay(0, i, 0, 0, 0, 0, 0, Data, Aux, LogicalAncilla)" ] = 2);

  (* The cut of a stage into units changes nothing (QEC).
     [cuts gadgets body]: the stage walked with every gadget a unit, and with each of the
     gadgets of [timed] a unit and the others walked through their loops and calls. *)
  let header name formals =
    Printf.sprintf
      "gadget %s[LogicData: 13, c: 64, ancilla: 64](%srv_database, rv_ancillabase, rv_logicalancillabase, \
       rv_synbase, rv_recbase, CatLDPC11[2] Data, RepCat3[1] Aux, RepCat3[4] LogicalAncilla):"
      name
      (String.concat "" (List.map (fun f -> f ^ ", ") formals))
  in
  let gadget name formals lines = (header name formals :: List.map (fun l -> "  " ^ l) lines) @ [ "" ] in
  let rest = "0, 0, 0, 0, 0, Data, Aux, LogicalAncilla" in
  let walk ?(timed = []) ?(loop_runs = false) file =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed ~loop_runs ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] file)
      .ticks
  in
  let same name expected results =
    check
      (Printf.sprintf "%s: %d in every cut (got %s)" name expected
         (String.concat ", " (List.map string_of_int results)))
      (List.for_all (( = ) expected) results)
  in
  (* A source cell stored in a gadget through its formal and read by its caller: the
     readout (1), its decode (100), then the block's round under the stored cell and its
     decode (100). One run, the gadget a unit, and the gadget a unit below a walked one. *)
  let store = [ "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)"; "source c[cb] <- c[0,3)" ] in
  let reader cell =
    [
      Printf.sprintf "frame on source c[%s] X[Data[0][0]]" cell;
      "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";
      "decode rounds=1 syndrome[0,5)";
    ]
  in
  let subst cb = List.map (fun l -> Str.global_replace (Str.regexp_string "c[cb]") ("c[" ^ cb ^ "]") l) in
  same "a cell stored through a formal and read by the caller" 201
    [
      walk (stage (subst "5" store @ reader "5"));
      walk (stage ~gadgets:(gadget "w" [ "cb" ] store) (("w(5, " ^ rest ^ ")") :: reader "5"));
      walk ~timed:[ "w" ]
        (stage
           ~gadgets:(gadget "w" [ "cb" ] store @ gadget "mid" [ "b" ] [ "w(b + 2, " ^ rest ^ ")" ])
           (("mid(3, " ^ rest ^ ")") :: reader "5"));
    ];
  (* A unit under a guard waits for the guard's record: the readout and its decode (101),
     then under the stored cell three rounds of a fresh block, its readout and decode (205),
     a frame of the block under them and the decode of the block's rounds (305): one run,
     the guarded call a unit, the guarded call walked. *)
  let cell = [ "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)"; "source c[5] <- c[0,3)" ] in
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
  let under lines = "when source c[5]:" :: List.map (fun l -> "  " ^ l) lines in
  same "a call under a guard" 305
    [
      walk (stage (cell @ under guarded));
      walk (stage ~gadgets:(gadget "g" [] guarded) (cell @ under [ "g(" ^ rest ^ ")" ]));
      walk ~timed:[ "g" ]
        (stage
           ~gadgets:(gadget "g" [] guarded @ gadget "mid" [] [ "g(" ^ rest ^ ")" ])
           (cell @ under [ "mid(" ^ rest ^ ")" ]));
    ];
  refuses "a unit under a guard that stores the guard's cell" (fun () ->
      walk (stage ~gadgets:(gadget "w" [ "cb" ] store) (cell @ under [ "w(5, " ^ rest ^ ")" ])));
  (* The same guard around a loop of calls, each trip on its own cells: the loop is
     walked once for its trips, and trip by trip when a later statement reads a cell of
     its second trip by its index. *)
  let trip =
    [
      "measure X[Aux[0][0]] -> c[0,3)";
      "decode rounds=1 c[0,3)";
      "source c[cb] <- c[0,3)";
      "frame on source c[cb] X[Data[0][0]]";
      "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";
      "decode rounds=1 syndrome[0,5)";
    ]
  in
  let looped tail =
    stage ~gadgets:(gadget "t" [ "cb" ] trip) ([ "for 0 <= i < 4:"; "  t(i*3 + 7, " ^ rest ^ ")" ] @ tail)
  in
  let unrolled tail =
    stage ~gadgets:(gadget "t" [ "cb" ] trip)
      (List.init 4 (fun i -> Printf.sprintf "t(%d, %s)" ((i * 3) + 7) rest) @ tail)
  in
  same "a loop on cells that move with its trips" 501 [ walk (looped []); walk (unrolled []) ];
  let tail = reader "10" in
  same "a cell of a trip read after the loop" (walk (unrolled tail)) [ walk (looped tail) ];
  (* What is shared. A gadget called on other cells is one form (one extraction, one set
     of certificates) placed on each call's cells; a loop whose trips have their own cells
     is planned at its first trip; a loop whose cells something else names is planned
     trip by trip. *)
  let units file =
    let lp = Unit_forms.create `Generate in
    ignore
      (Layer_runtime.qec ~lp ~services ~timed:[] ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file);
    let forms =
      Hashtbl.fold (fun id (f : Unit_forms.form) acc -> if f.label = "t" then id :: acc else acc) lp.forms []
    in
    let cells = Hashtbl.create 8 in
    Hashtbl.iter
      (fun _ (i : Unit_forms.instance) -> if List.mem i.form forms then Hashtbl.replace cells i.records ())
      lp.instances;
    (List.length forms, Hashtbl.length cells)
  in
  check "four calls on four cells: one form, four placements" (units (unrolled []) = (1, 4));
  check "a loop on its own cells: one form, the placement of its first trip" (units (looped []) = (1, 1));
  (* the plan made first, on the first trip's placement, leaves its instance behind *)
  check "a loop whose cell is read after it: one form, a placement a trip"
    (let forms, placements = units (looped tail) in
     forms = 1 && placements >= 4);
  (* `walk wide-inputs`: a family selected by host-input source cells (`mask=input`)
     reads every source cell at once. [lookup a cb]: an entry merge whose members are
     selected by the cells c[cb], c[cb+1] (table T unavailable: both members taken), on
     logical ancilla a. *)
  let wi_stage ?gadgets body =
    stage
      ~templates:
        [
          "  merged1 = canonical_product base=CatLDPC11 factors=1 requires=commuting_factors(P) \
           blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
           ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes \
           check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z";
        ]
      ?gadgets body
  in
  let wi_walk ?(timed = []) ?(wide = false) file =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed ~wide_inputs:wide ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[ "T" ] file)
      .ticks
  in
  let lookup ?(d = 0) a cb =
    [
      Printf.sprintf "alloc LogicalAncilla@CatLDPC11[%d,%d)" a (a + 1);
      Printf.sprintf "prepare |+> -> LogicalAncilla@CatLDPC11[%d,%d)" a (a + 1);
      Printf.sprintf
        "merged1 M%d = merge X[LogicalAncilla@CatLDPC11[%d][0]] * PROD j from 0 to 2 if T[j]%%2 . \
         X[Data[%d][j]] mask=input source c[%s] with ancilla[0,1) checks ancilla[1,3) -> c[%d,%d) \
         commuting=proved"
        a a d cb
        (20 + (4 * a))
        (24 + (4 * a));
      Printf.sprintf "extract M%d[0][0] over Data[%d,%d) rounds=2 using ancilla[3,5) -> syndrome[%d,%d)" a d
        (d + 1) (8 * a)
        ((8 * a) + 4);
      Printf.sprintf "decode rounds=2 syndrome[%d,%d)" (8 * a) ((8 * a) + 4);
      Printf.sprintf "decode rounds=2 c[%d,%d)" (20 + (4 * a)) (24 + (4 * a));
      Printf.sprintf "X[LogicalAncilla@CatLDPC11[%d][0]] = split M%d" a a;
    ]
  in
  let slow_store cell =
    [
      "extract Aux[0][0] rounds=2000 using ancilla[5,6) -> syndrome[40,2040)";
      "measure X[Aux[0][0]] -> c[0,3)";
      "decode rounds=1 c[0,3)";
      Printf.sprintf "source c[%s] <- c[0,3)" cell;
    ]
  in
  let wi_cmp name ?(timed = []) file =
    let n = wi_walk ~timed file and w = wi_walk ~timed ~wide:true file in
    check (Printf.sprintf "wide-inputs %s: wide %d below the exact %d" name w n) (w >= n);
    (n, w)
  in
  (* a store of one of the cells the entry reads, before it: the same in both *)
  let n, w =
    wi_cmp "a store of a selection cell before the entry" (wi_stage (slow_store "51" @ lookup 0 "50"))
  in
  check
    (Printf.sprintf "wide-inputs: the entry waits for the store of its cell (%d = %d)" n w)
    (n = w && n > 2000);
  (* a store of another cell: only the wide read waits for it *)
  let n, w = wi_cmp "a store of another cell before the entry" (wi_stage (slow_store "60" @ lookup 0 "50")) in
  check (Printf.sprintf "wide-inputs: the wide entry waits for any store (%d < %d)" n w) (n < w);
  (* a store after the entry in one unit: ordered after the entry, not refused *)
  let g = gadget "u" [] (lookup 0 "50" @ slow_store "51") in
  ignore
    (wi_cmp ~timed:[ "u" ] "a store of a selection cell after the entry, in one unit"
       (wi_stage ~gadgets:g [ "u(" ^ rest ^ ")" ]));
  (* a quick store of a selection cell after a late entry, in one unit, read by a later
     statement: the store waits for the entry, so the reader follows both *)
  let late =
    [
      "extract Data[0][0] rounds=300 using ancilla[5,6) -> syndrome[100,700)";
      "decode rounds=300 syndrome[100,700)";
    ]
  in
  let quick cell =
    [
      "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)"; Printf.sprintf "source c[%s] <- c[0,3)" cell;
    ]
  in
  let reads1 cell =
    [
      Printf.sprintf "when source c[%s]:" cell;
      "  extract Data[1][0] rounds=500 using ancilla[0,5) -> syndrome[100,600)";
    ]
  in
  let g3 = gadget "u" [] (late @ lookup 0 "50" @ quick "51") in
  let n, w =
    wi_cmp ~timed:[ "u" ] "a quick store after a late entry, in one unit, read later"
      (wi_stage ~gadgets:g3 (("u(" ^ rest ^ ")") :: reads1 "51"))
  in
  check
    (Printf.sprintf "wide-inputs: the in-unit store waits for the entry (%d, %d > 800)" n w)
    (n > 800 && w >= n);
  let g4 = gadget "u" [] (late @ lookup 0 "50" @ lookup 1 "52" @ quick "53") in
  ignore
    (wi_cmp ~timed:[ "u" ] "two late entries then a quick store, read later"
       (wi_stage ~gadgets:g4 (("u(" ^ rest ^ ")") :: reads1 "53")));
  (* a late entry that reads the stored cell, then a quick entry on another block, then the
     store: the store must wait for the first entry too (the wide events chain) *)
  let g5 = gadget "u" [] (late @ lookup 0 "53" @ lookup ~d:1 1 "50" @ quick "53") in
  let n, w =
    wi_cmp ~timed:[ "u" ] "a late entry, a quick entry, then a store of the first one's cell"
      (wi_stage ~gadgets:g5 (("u(" ^ rest ^ ")") :: reads1 "53"))
  in
  check
    (Printf.sprintf "wide-inputs: the store waits for the earlier entry (%d, %d > 800)" n w)
    (n > 800 && w >= n);
  let g2 = gadget "u" [] (lookup 0 "50" @ lookup 1 "52" @ slow_store "53") in
  ignore
    (wi_cmp ~timed:[ "u" ] "two entries then a store, in one unit"
       (wi_stage ~gadgets:g2 [ "u(" ^ rest ^ ")" ]));
  (* the CX26 pattern: a loop whose trips read their own input band and store a cell that
     lies in a later trip's band; exact and wide in every cut, wide never below *)
  let wi_trip = lookup 0 "ib" @ slow_store "cb" in
  let wi_looped =
    wi_stage
      ~gadgets:(gadget "t" [ "ib"; "cb" ] wi_trip)
      [ "for 0 <= i < 4:"; "  t(i*2 + 50, i + 52, " ^ rest ^ ")" ]
  in
  let wi_unrolled =
    wi_stage
      ~gadgets:(gadget "t" [ "ib"; "cb" ] wi_trip)
      (List.init 4 (fun i -> Printf.sprintf "t(%d, %d, %s)" ((i * 2) + 50) (i + 52) rest))
  in
  let n, _ = wi_cmp "overlapping bands, looped" wi_looped in
  let n', _ = wi_cmp "overlapping bands, unrolled" wi_unrolled in
  check "wide-inputs: exact looped and unrolled agree" (n = n');
  check "wide-inputs: the timed unit, exact and wide"
    (let a, b = wi_cmp ~timed:[ "t" ] "overlapping bands, t timed" wi_looped in
     a = n && b >= a);
  (* Review cases, round 2 *)
  let r2_wide ?(timed = []) file =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed ~wide_parity:2 ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] file)
      .ticks
  in
  let r2_try f = try string_of_int (f ()) with e -> "EXN " ^ Printexc.to_string e in
  let r2_cmp ?(timed = []) name file =
    Printf.printf "REVIEW2 %s: narrow=%s wide=%s\n%!" name
      (r2_try (fun () -> walk ~timed file))
      (r2_try (fun () -> r2_wide ~timed file))
  in
  let g_w = gadget "w" [] [ "extract Data[1][0] rounds=500 using ancilla[5,6) -> syndrome[200,700)" ] in
  let g_p =
    gadget "p" []
      [
        "parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)";
        "when c[60,61):";
        "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
        "  decode rounds=300 syndrome[200,500)";
      ]
  in
  let g_s =
    gadget "s" [ "cb" ]
      [
        "extract Aux[0][0] rounds=2000 using ancilla[0,1) -> syndrome[0,2000)";
        "measure X[Aux[0][0]] -> c[0,3)";
        "decode rounds=1 c[0,3)";
        "source c[cb] <- c[0,3)";
      ]
  in
  let call g = g ^ "(" ^ rest ^ ")" and calls g cb = Printf.sprintf "%s(%d, %s)" g cb rest in
  (* T11: the unit memo. The parity unit p is applied twice at the same relative wires;
     between the two a late store raises Program_all's write mark but not its access
     mark, which alone decides whether a record keys the unit. *)
  let gs = g_w @ g_p @ g_s in
  r2_cmp "T11 w; p; s(7); p" (stage ~gadgets:gs [ call "w"; call "p"; calls "s" 7; call "p" ]);
  r2_cmp "T11b w; s(7); p (control)" (stage ~gadgets:gs [ call "w"; calls "s" 7; call "p" ]);
  (* T12: a store in one unit and a wide parity in a later unit of the same trip, relocated *)
  let r2_loop n =
    stage ~gadgets:gs
      [ call "w"; Printf.sprintf "for 0 <= i < %d:" n; "  s(i*3 + 7, " ^ rest ^ ")"; "  " ^ call "p" ]
  in
  let r2_unr n =
    stage ~gadgets:gs (call "w" :: List.concat (List.init n (fun i -> [ calls "s" ((i * 3) + 7); call "p" ])))
  in
  List.iter
    (fun n ->
      r2_cmp (Printf.sprintf "T12 %d trips of s; p, written out" n) (r2_unr n);
      r2_cmp (Printf.sprintf "T12 %d trips of s; p, looped" n) (r2_loop n))
    [ 1; 4; 12 ];
  (* T13: the shared-call memo: mid (walked) calls p; visited before and after a late store *)
  let gm = gs @ gadget "mid" [] [ call "p" ] in
  r2_cmp ~timed:[ "p"; "s"; "w" ] "T13 w; mid; mid; s(7); mid"
    (stage ~gadgets:gm [ call "w"; call "mid"; call "mid"; calls "s" 7; call "mid" ]);
  (* T14: nested relocated loops, then a wide parity *)
  let g_t =
    gadget "t" [ "cb" ]
      [
        "measure X[Aux[0][0]] -> c[0,3)";
        "decode rounds=1 c[0,3)";
        "source c[cb] <- c[0,3)";
        "frame on source c[cb] X[Data[0][0]]";
        "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";
        "decode rounds=1 syndrome[0,5)";
      ]
  in
  let par_all =
    [
      "parity c[60,61) <- ⊕ k < 40 . (source c[k] ∧ 1)";
      "when c[60,61):";
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
      "  decode rounds=300 syndrome[200,500)";
    ]
  in
  r2_cmp "T14 nest then parity, looped"
    (stage ~gadgets:g_t
       ([ "for 0 <= i < 3:"; "  for 0 <= j < 4:"; "    t(i*13 + j*3 + 1, " ^ rest ^ ")" ] @ par_all));
  r2_cmp "T14 nest then parity, written out"
    (stage ~gadgets:g_t
       (List.concat (List.init 3 (fun i -> List.init 4 (fun j -> calls "t" ((i * 13) + (j * 3) + 1))))
       @ par_all));
  (* T15: a guard around a wide parity inside every trip *)
  let g_t2 =
    gadget "t" [ "cb" ]
      [
        "measure X[Aux[0][0]] -> c[0,3)";
        "decode rounds=1 c[0,3)";
        "source c[cb] <- c[0,3)";
        "when source c[cb]:";
        "  parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)";
        "when c[60,61):";
        "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
        "  decode rounds=300 syndrome[200,500)";
      ]
  in
  r2_cmp "T15 guarded parity in every trip, looped"
    (stage ~gadgets:g_t2 [ "for 0 <= i < 4:"; "  t(i*3 + 7, " ^ rest ^ ")" ]);
  r2_cmp "T15 guarded parity in every trip, written out"
    (stage ~gadgets:g_t2 (List.init 4 (fun i -> calls "t" ((i * 3) + 7))));
  (* T16: the loop recurrence alone: a late store on its own chain, then a loop whose
     body is a wide parity unit (no store in the body), many trips *)
  List.iter
    (fun n ->
      r2_cmp
        (Printf.sprintf "T16 s(7); %d trips of p, looped" n)
        (stage ~gadgets:gs [ calls "s" 7; Printf.sprintf "for 0 <= i < %d:" n; "  " ^ call "p" ]);
      r2_cmp
        (Printf.sprintf "T16 s(7); %d trips of p, written out" n)
        (stage ~gadgets:gs (calls "s" 7 :: List.init n (fun _ -> call "p")));
      r2_cmp
        (Printf.sprintf "T16b w; %d trips of p; s(7) in the middle, looped" n)
        (stage ~gadgets:gs
           [
             call "w";
             Printf.sprintf "for 0 <= i < %d:" n;
             "  " ^ call "p";
             calls "s" 7;
             Printf.sprintf "for 0 <= i < %d:" n;
             "  " ^ call "p";
           ]);
      r2_cmp
        (Printf.sprintf "T16b w; %d trips of p; s(7) in the middle, written out" n)
        (stage ~gadgets:gs
           ((call "w" :: List.init n (fun _ -> call "p")) @ [ calls "s" 7 ] @ List.init n (fun _ -> call "p"))))
    [ 3; 20 ];
  let r2_sound ?(timed = []) name file =
    let n = walk ~timed file and w = r2_wide ~timed file in
    check (Printf.sprintf "REVIEW2 %s: wide %d below the exact %d" name w n) (w >= n)
  in
  r2_sound "T11 unit memo: Program_all's write mark not in the key (w; p; s(7); p)"
    (stage ~gadgets:gs [ call "w"; call "p"; calls "s" 7; call "p" ]);
  r2_sound ~timed:[ "p"; "s"; "w" ]
    "T13 shared-call memo: Program_all's write mark not in the key (w; mid; mid; s(7); mid)"
    (stage ~gadgets:gm [ call "w"; call "mid"; call "mid"; calls "s" 7; call "mid" ]);
  (* The fix, as exact equalities: Program_all keys a unit and a shared call by the later
     of its marks, so the parity after the store is not taken from before it. *)
  let t11 = stage ~gadgets:gs [ call "w"; call "p"; calls "s" 7; call "p" ] in
  same "T11: a wide parity unit applied before and after a store" (walk t11) [ r2_wide t11 ];
  let t13 = stage ~gadgets:gm [ call "w"; call "mid"; call "mid"; calls "s" 7; call "mid" ] in
  same "T13: a shared call of a wide parity visited before and after a store"
    (walk ~timed:[ "p"; "s"; "w" ] t13)
    [ r2_wide ~timed:[ "p"; "s"; "w" ] t13 ];
  (* The shared call's own key (`walk shared-calls`): its visits start past the longest
     unit, so its memo is consulted, each long after the last parity read, so Program_all's
     access mark is below the floor; the store comes after the block is free, on a chain
     of its own. *)
  let gm2 =
    gm
    @ gadget "u" [] [ "extract Aux[0][0] rounds=2000 using ancilla[0,1) -> syndrome[0,2000)" ]
    @ gadget "s1" [ "cb" ]
        [ "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)"; "source c[cb] <- c[0,3)" ]
  in
  let ws = List.init 6 (fun _ -> call "w") in
  let t13b =
    stage ~gadgets:gm2
      (List.init 5 (fun _ -> call "u")
      @ ws
      @ [ call "mid" ]
      @ ws
      @ [ call "mid" ]
      @ ws
      @ [ calls "s1" 7; call "mid" ])
  in
  let timed = [ "p"; "s1"; "u"; "w" ] in
  let shared ?wide_parity file =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed ?wide_parity ~decompose:[ "mid" ]
       ~shared_calls:true ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] file)
      .ticks
  in
  let exact = shared t13b in
  check
    (Printf.sprintf "T13b: the last parity waits for the late store (%d)" exact)
    (exact > shared (stage ~gadgets:gm2 (List.init 5 (fun _ -> call "u") @ [ calls "s1" 7 ] @ ws @ ws @ ws)));
  same "T13b: a shared call visited past the longest unit, before and after a store" exact
    [ shared ~wide_parity:2 t13b; walk ~timed t13b; r2_wide ~timed t13b ];
  (* Claim (3): stages that name no Program_all: the ticks and every certificate *)
  let r2_digest ?(timed = []) file =
    let lp = Unit_forms.create `Generate in
    let r =
      Layer_runtime.qec ~lp ~services ~timed ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file
    in
    let certs = List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) lp.certificates []) in
    Printf.sprintf "%d/%d/%s" r.ticks (List.length certs)
      (Digest.to_hex (Digest.string (Marshal.to_string certs [])))
  in
  List.iteri
    (fun i (timed, file) ->
      Printf.printf "REVIEW3 %d %s\n%!" i
        (r2_try (fun () -> 0) |> fun _ -> try r2_digest ~timed file with e -> Printexc.to_string e))
    [
      ([], looped []);
      ([], looped (reader "10"));
      ([], unrolled []);
      ([], r2_loop 12);
      ([], r2_unr 12);
      ([ "p"; "s"; "w" ], stage ~gadgets:gm [ call "w"; call "mid"; call "mid"; calls "s" 7; call "mid" ]);
      ( [],
        stage ~gadgets:g_t
          ([ "for 0 <= i < 3:"; "  for 0 <= j < 4:"; "    t(i*13 + j*3 + 1, " ^ rest ^ ")" ] @ par_all) );
      ([], stage ~gadgets:g_t2 [ "for 0 <= i < 40:"; "  t(i*3 + 7, " ^ rest ^ ")" ]);
      ([], stage ~gadgets:(gadget "t" [ "cb" ] trip) [ "for 0 <= i < 200:"; "  t(i*3 + 7, " ^ rest ^ ")" ]);
      ( [ "t" ],
        stage
          ~gadgets:(gadget "t" [ "cb" ] trip @ gadget "mid" [ "b" ] [ "t(b, " ^ rest ^ ")" ])
          [ "for 0 <= i < 40:"; "  mid(i*3 + 7, " ^ rest ^ ")" ] );
    ];
  (* A wide parity (`walk wide-parities`) reads every source cell at once, the cells
     of a relocated loop's frame included: after the loop, and inside it. The rounds
     under its outcome wait for the parity, which waits for the latest store. The loop
     stays relocated. *)
  let wide_walk file =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~wide_parity:2 ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] file)
      .ticks
  in
  let wide_units file =
    let lp = Unit_forms.create `Generate in
    ignore
      (Layer_runtime.qec ~lp ~services ~timed:[] ~wide_parity:2 ~point:[]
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
  in
  let parity at =
    [
      Printf.sprintf "parity c[%d,%d) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)" at (at + 1);
      Printf.sprintf "when c[%d,%d):" at (at + 1);
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
      "  decode rounds=300 syndrome[200,500)";
    ]
  in
  let tail = parity 60 in
  let t = wide_walk (unrolled tail) in
  check
    (Printf.sprintf
       "a wide parity waits for the loop's last store: the rounds under its outcome end last (%d)" t)
    (t > wide_walk (unrolled []));
  same "a wide parity after a loop on cells that move with its trips, and the cells read one by one" t
    [ wide_walk (looped tail); walk (unrolled tail); walk (looped tail) ];
  check "a loop read by a wide parity after it: one form, the placement of its first trip"
    (wide_units (looped tail) = (1, 1));
  let trip_wide = trip @ parity 60 in
  let looped_wide =
    stage ~gadgets:(gadget "t" [ "cb" ] trip_wide) [ "for 0 <= i < 4:"; "  t(i*3 + 7, " ^ rest ^ ")" ]
  in
  let unrolled_wide =
    stage ~gadgets:(gadget "t" [ "cb" ] trip_wide)
      (List.init 4 (fun i -> Printf.sprintf "t(%d, %s)" ((i * 3) + 7) rest))
  in
  same "a wide parity in every trip of a loop on cells that move with its trips" (wide_walk unrolled_wide)
    [ wide_walk looped_wide ];
  check "a loop with a wide parity in every trip: one form, the placement of its first trip"
    (wide_units looped_wide = (1, 1));
  (* Review cases: attempts to break the relocated-loop / Program_all join *)
  let rv_wide file =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~wide_parity:2 ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] file)
      .ticks
  in
  let rv_try f = try string_of_int (f ()) with e -> "EXN " ^ Printexc.to_string e in
  let rv_report name pairs =
    Printf.printf "REVIEW %s: %s\n%!" name
      (String.concat "  " (List.map (fun (k, f) -> k ^ "=" ^ rv_try f) pairs))
  in
  let rv_par n at =
    [
      Printf.sprintf "parity c[%d,%d) <- ⊕ k < %d . (source c[k*3 + 7] ∧ 1)" at (at + 1) n;
      Printf.sprintf "when c[%d,%d):" at (at + 1);
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
      "  decode rounds=300 syndrome[200,500)";
    ]
  in
  let rv_loop ?(tr = trip) n head tail =
    stage ~gadgets:(gadget "t" [ "cb" ] tr)
      (head @ [ Printf.sprintf "for 0 <= i < %d:" n; "  t(i*3 + 7, " ^ rest ^ ")" ] @ tail)
  in
  let rv_unr ?(tr = trip) n head tail =
    stage ~gadgets:(gadget "t" [ "cb" ] tr)
      (head @ List.init n (fun i -> Printf.sprintf "t(%d, %s)" ((i * 3) + 7) rest) @ tail)
  in
  let rv_cmp name ?tr n head tail =
    rv_report name
      [
        ("wide_unrolled", fun () -> rv_wide (rv_unr ?tr n head tail));
        ("narrow_unrolled", fun () -> walk (rv_unr ?tr n head tail));
        ("wide_looped", fun () -> rv_wide (rv_loop ?tr n head tail));
        ("narrow_looped", fun () -> walk (rv_loop ?tr n head tail));
      ]
  in
  (* T1: a wide parity before the loop that reads a cell stored late: each trip's store
     must wait for the parity's read (write after read). *)
  let late =
    [
      "extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
      "decode rounds=300 syndrome[200,500)";
      "measure X[Data[1][0]] -> c[40,43)";
      "decode rounds=1 c[40,43)";
      "source c[2] <- c[40,43)";
      "parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)";
    ]
  in
  rv_cmp "T1 parity before a 4-trip loop" 4 late [];
  rv_cmp "T1b parity before a 24-trip loop" 24 late [];
  (* T5: a wide parity before the loop, delayed by a guard on a cell stored late; the
     parity really reads the cells the loop's trips store after it (write after read). *)
  let late_guarded =
    [
      "extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";
      "decode rounds=300 syndrome[200,500)";
      "measure X[Data[1][0]] -> c[40,43)";
      "decode rounds=1 c[40,43)";
      "source c[2] <- c[40,43)";
      "when source c[2]:";
      "  parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)";
    ]
  in
  rv_report "T5 head alone"
    [ ("narrow", fun () -> walk (stage late_guarded)); ("wide", fun () -> rv_wide (stage late_guarded)) ];
  rv_cmp "T5 guarded parity before a 4-trip loop" 4 late_guarded [];
  rv_cmp "T5b guarded parity before a 1-trip loop" 1 late_guarded [];
  rv_cmp "T5c guarded parity before a 24-trip loop" 24 late_guarded [];
  (* T2: many trips (recurrence skipping) then a wide parity after the loop *)
  List.iter
    (fun n -> rv_cmp (Printf.sprintf "T2 %d-trip loop then parity" n) n [] (rv_par 4 200))
    [ 4; 8; 16; 24; 40 ];
  (* T3: wide parity in every trip, many trips *)
  List.iter
    (fun n ->
      rv_cmp ~tr:(trip @ rv_par 4 60) (Printf.sprintf "T3 %d-trip loop, parity in every trip" n) n [] [])
    [ 4; 16; 40 ];
  (* T4: the loop's trips all store the same (unmoving) cell, then a wide parity *)
  let rv_fixed n tail =
    stage ~gadgets:(gadget "t" [ "cb" ] trip)
      ([ Printf.sprintf "for 0 <= i < %d:" n; "  t(5, " ^ rest ^ ")" ] @ tail)
  in
  let rv_fixed_unr n tail =
    stage ~gadgets:(gadget "t" [ "cb" ] trip) (List.init n (fun _ -> "t(5, " ^ rest ^ ")") @ tail)
  in
  List.iter
    (fun n ->
      rv_report
        (Printf.sprintf "T4 %d trips on one cell then parity" n)
        [
          ("wide_unrolled", fun () -> rv_wide (rv_fixed_unr n (rv_par 4 200)));
          ("wide_looped", fun () -> rv_wide (rv_fixed n (rv_par 4 200)));
        ])
    [ 4; 24; 40 ];
  (* T6: many trips, so that the recurrence skips cycles, then a wide parity after the loop *)
  List.iter
    (fun n -> rv_cmp (Printf.sprintf "T6 %d-trip loop then parity" n) n [] (rv_par 4 200))
    [ 100; 200 ];
  List.iter
    (fun n ->
      rv_report
        (Printf.sprintf "T6b %d trips on one cell then parity" n)
        [
          ("wide_unrolled", fun () -> rv_wide (rv_fixed_unr n (rv_par 4 200)));
          ("wide_looped", fun () -> rv_wide (rv_fixed n (rv_par 4 200)));
        ])
    [ 100; 200 ];
  List.iter
    (fun n -> rv_cmp (Printf.sprintf "T8 %d-trip loop then parity" n) n [] (rv_par 4 200))
    [ 600; 1000 ];
  List.iter
    (fun n ->
      rv_report
        (Printf.sprintf "T8b %d trips on one cell then parity" n)
        [
          ("wide_unrolled", fun () -> rv_wide (rv_fixed_unr n (rv_par 4 200)));
          ("wide_looped", fun () -> rv_wide (rv_fixed n (rv_par 4 200)));
        ])
    [ 600; 1000 ];
  (* T9: a wire-bound trip (the store follows the trip's long extraction on one block), so
     that the loop's recurrence skips cycles; then a wide parity after the loop. *)
  let trip2 =
    [
      "extract Data[0][0] rounds=500 using ancilla[0,5) -> syndrome[0,5)";
      "measure X[Data[0][0]] -> c[0,3)";
      "decode rounds=1 c[0,3)";
      "source c[cb] <- c[0,3)";
    ]
  in
  List.iter
    (fun n ->
      rv_cmp ~tr:trip2 (Printf.sprintf "T9 %d-trip wire-bound loop then parity" n) n [] (rv_par 4 200))
    [ 1; 4; 12; 40 ];
  (* T9b: the parity reads every trip's cell (k < n), so the truth needs the last store *)
  List.iter
    (fun n ->
      rv_cmp ~tr:trip2
        (Printf.sprintf "T9b %d-trip wire-bound loop then a parity over all its cells" n)
        n [] (rv_par n 200))
    [ 4; 12; 40 ];
  (* T10: the same with the trip inside a gadget walked through its calls (a shared call). *)
  let rv_wide_t ?(timed = []) file =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed ~wide_parity:2 ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] file)
      .ticks
  in
  let mids = gadget "t" [ "cb" ] trip2 @ gadget "mid" [ "b" ] [ "t(b, " ^ rest ^ ")" ] in
  let rv_mid_loop n tail =
    stage ~gadgets:mids ([ Printf.sprintf "for 0 <= i < %d:" n; "  mid(i*3 + 7, " ^ rest ^ ")" ] @ tail)
  in
  let rv_mid_unr n tail =
    stage ~gadgets:mids (List.init n (fun i -> Printf.sprintf "mid(%d, %s)" ((i * 3) + 7) rest) @ tail)
  in
  let rv_mid_same n tail = stage ~gadgets:mids (List.init n (fun _ -> "mid(7, " ^ rest ^ ")") @ tail) in
  List.iter
    (fun n ->
      rv_report
        (Printf.sprintf "T10 %d trips through a walked gadget then parity" n)
        [
          ("wide_unrolled", fun () -> rv_wide_t ~timed:[ "t" ] (rv_mid_unr n (rv_par 4 200)));
          ("narrow_unrolled", fun () -> walk ~timed:[ "t" ] (rv_mid_unr n (rv_par 4 200)));
          ("wide_looped", fun () -> rv_wide_t ~timed:[ "t" ] (rv_mid_loop n (rv_par 4 200)));
          ("narrow_looped", fun () -> walk ~timed:[ "t" ] (rv_mid_loop n (rv_par 4 200)));
          ("wide_same_unr", fun () -> rv_wide_t ~timed:[ "t" ] (rv_mid_same n (rv_par 4 200)));
          ("narrow_same_unr", fun () -> walk ~timed:[ "t" ] (rv_mid_same n (rv_par 4 200)));
        ])
    [ 1; 4; 12; 40 ];
  (* The breaks as checks: a wide parity only adds reads, so it never ends below the
     cells read one by one (the exact longest path), looped or written out. *)
  let rv_sound name truth got =
    check (Printf.sprintf "REVIEW %s: %d below the exact %d" name got truth) (got >= truth)
  in
  rv_sound "T5 a guarded wide parity before a relocated loop (write after read)"
    (walk (rv_unr 4 late_guarded []))
    (rv_wide (rv_loop 4 late_guarded []));
  rv_sound "T9b a wide parity after a relocated loop whose cycles are skipped"
    (walk (rv_unr ~tr:trip2 40 [] (rv_par 40 200)))
    (rv_wide (rv_loop ~tr:trip2 40 [] (rv_par 40 200)));
  rv_sound "T3 a store and a wide parity in one unit (both commits)"
    (walk (rv_unr ~tr:(trip @ rv_par 4 60) 4 [] []))
    (rv_wide (rv_unr ~tr:(trip @ rv_par 4 60) 4 [] []));
  (* The fixes, as exact equalities: looped as written out, wide as read one by one
     where the parity reads every cell stored. *)
  same "T5: a guarded wide parity before a relocated loop"
    (walk (rv_unr 4 late_guarded []))
    [ rv_wide (rv_unr 4 late_guarded []); rv_wide (rv_loop 4 late_guarded []) ];
  same "T9b: a wide parity over every cell after a relocated loop whose cycles are skipped"
    (walk (rv_unr ~tr:trip2 40 [] (rv_par 40 200)))
    [ rv_wide (rv_unr ~tr:trip2 40 [] (rv_par 40 200)); rv_wide (rv_loop ~tr:trip2 40 [] (rv_par 40 200)) ];
  same "T10: the same with the trip a shared call"
    (rv_wide_t ~timed:[ "t" ] (rv_mid_unr 40 (rv_par 4 200)))
    [
      rv_wide_t ~timed:[ "t" ] (rv_mid_loop 40 (rv_par 4 200));
      rv_wide_t ~timed:[ "t" ] (rv_mid_same 40 (rv_par 4 200));
    ];
  (* Review cases, round 4: `walk marks` with `walk wide-parities` *)
  let r4_qec ?(timed = []) ?(decompose = []) ?(shared_calls = false) ~marks ~wide file =
    let lp = Unit_forms.create `Generate in
    lp.marks_key <- marks;
    (Layer_runtime.qec ~lp ~services ~timed ~decompose ~shared_calls
       ?wide_parity:(if wide then Some 2 else None)
       ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] file)
      .ticks
  in
  let r4 ?(timed = []) ?decompose ?shared_calls name exact_file looped_file =
    let t f = try string_of_int (f ()) with e -> "EXN " ^ Printexc.to_string e in
    let exact =
      try r4_qec ~timed ?decompose ?shared_calls ~marks:false ~wide:false exact_file with _ -> -1
    in
    let mw = try r4_qec ~timed ?decompose ?shared_calls ~marks:true ~wide:true looped_file with _ -> -1 in
    Printf.printf "REVIEW4 %s: exact=%d marks+wide=%d marks+wide(written)=%s marks(narrow)=%s%s\n%!" name
      exact mw
      (t (fun () -> r4_qec ~timed ?decompose ?shared_calls ~marks:true ~wide:true exact_file))
      (t (fun () -> r4_qec ~timed ?decompose ?shared_calls ~marks:true ~wide:false looped_file))
      (if mw < exact then "  <-- BELOW" else "")
  in
  r4 "T5 guarded parity before a relocated loop" (rv_unr 4 late_guarded []) (rv_loop 4 late_guarded []);
  r4 "T5c 24 trips" (rv_unr 24 late_guarded []) (rv_loop 24 late_guarded []);
  List.iter
    (fun n ->
      r4
        (Printf.sprintf "T9b %d wire-bound trips then a parity" n)
        (rv_unr ~tr:trip2 n [] (rv_par n 200))
        (rv_loop ~tr:trip2 n [] (rv_par n 200)))
    [ 4; 40 ];
  List.iter
    (fun n ->
      r4
        (Printf.sprintf "T2 %d trips (record-bound) then a parity" n)
        (rv_unr n [] (rv_par n 200))
        (rv_loop n [] (rv_par n 200)))
    [ 4; 40; 200 ];
  List.iter
    (fun n ->
      r4
        (Printf.sprintf "T3 %d trips, parity in every trip" n)
        (rv_unr ~tr:(trip @ rv_par 4 60) n [] [])
        (rv_loop ~tr:(trip @ rv_par 4 60) n [] []))
    [ 4; 40 ];
  r4 "T11 w; p; s(7); p"
    (stage ~gadgets:gs [ call "w"; call "p"; calls "s" 7; call "p" ])
    (stage ~gadgets:gs [ call "w"; call "p"; calls "s" 7; call "p" ]);
  r4 ~timed:[ "p"; "s"; "w" ] "T13 w; mid; mid; s(7); mid"
    (stage ~gadgets:gm [ call "w"; call "mid"; call "mid"; calls "s" 7; call "mid" ])
    (stage ~gadgets:gm [ call "w"; call "mid"; call "mid"; calls "s" 7; call "mid" ]);
  List.iter (fun n -> r4 (Printf.sprintf "T12 %d trips of s; p" n) (r2_unr n) (r2_loop n)) [ 4; 12 ];
  List.iter
    (fun n ->
      r4
        (Printf.sprintf "T16 s(7); %d trips of p" n)
        (stage ~gadgets:gs (calls "s" 7 :: List.init n (fun _ -> call "p")))
        (stage ~gadgets:gs [ calls "s" 7; Printf.sprintf "for 0 <= i < %d:" n; "  " ^ call "p" ]))
    [ 3; 20 ];
  List.iter
    (fun n ->
      r4 ~timed:[ "t" ]
        (Printf.sprintf "T10 %d trips through a walked gadget" n)
        (rv_mid_unr n (rv_par n 200))
        (rv_mid_loop n (rv_par n 200)))
    [ 4; 40 ];
  (* A shared call whose key leaves Program_all out: its visits come long after every
     parity read and every store (both marks below the floor), then a late store and a
     last visit; walked as shared calls (`walk shared-calls`) and through the unit memo. *)
  let gm4 =
    gm
    @ gadget "u" [] [ "extract Aux[0][0] rounds=2000 using ancilla[0,1) -> syndrome[0,2000)" ]
    @ gadget "s1" [ "cb" ]
        [ "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)"; "source c[cb] <- c[0,3)" ]
  in
  let ws = List.init 12 (fun _ -> call "w") in
  let f4 =
    stage ~gadgets:gm4
      ([ calls "s1" 7 ]
      @ ws
      @ [ call "mid" ]
      @ ws
      @ [ call "mid" ]
      @ ws
      @ [ call "mid" ]
      @ List.init 3 (fun _ -> call "u")
      @ [ calls "s1" 10; call "mid" ])
  in
  r4 ~timed:[ "p"; "s1"; "u"; "w" ] ~decompose:[ "mid" ] ~shared_calls:true
    "T17 shared call, Program_all below the floor, then a store" f4 f4;
  r4 ~timed:[ "p"; "s1"; "u"; "w" ] "T17b the same through the unit memo" f4 f4;
  let f5 =
    stage ~gadgets:gm4
      ([ calls "s1" 7 ]
      @ List.init 10 (fun _ -> call "u")
      @ ws
      @ [ call "mid" ]
      @ ws
      @ [ call "mid" ]
      @ ws
      @ [ call "mid" ]
      @ [ calls "s1" 10; call "mid" ])
  in
  r4 ~timed:[ "p"; "s1"; "u"; "w" ] ~decompose:[ "mid" ] ~shared_calls:true
    "T18 shared call, Program_all below the floor, store binds the last visit" f5 f5;
  r4 ~timed:[ "p"; "s1"; "u"; "w" ] "T18b the same through the unit memo" f5 f5;
  r4 ~timed:[ "p"; "s1"; "u"; "w" ] "T18c control: without the late store"
    (stage ~gadgets:gm4
       ([ calls "s1" 7 ]
       @ List.init 10 (fun _ -> call "u")
       @ ws
       @ [ call "mid" ]
       @ ws
       @ [ call "mid" ]
       @ ws
       @ [ call "mid"; call "mid" ]))
    (stage ~gadgets:gm4
       ([ calls "s1" 7 ]
       @ List.init 10 (fun _ -> call "u")
       @ ws
       @ [ call "mid" ]
       @ ws
       @ [ call "mid" ]
       @ ws
       @ [ call "mid"; call "mid" ]));
  same "T3: a store and a wide parity in one unit"
    (walk (rv_unr ~tr:(trip @ rv_par 4 60) 4 [] []))
    [ rv_wide (rv_unr ~tr:(trip @ rv_par 4 60) 4 [] []); rv_wide (rv_loop ~tr:(trip @ rv_par 4 60) 4 [] []) ];
  (* Relocated loops nest: a loop inside a loop, each trip of the two on its own cell.
     The nest against the six calls written out and against one run of their statements
     (each copy on bands of its own); then with a statement after the nest that reads the
     cell of an inner trip, which makes the loops loops as any other. *)
  let cell_of i j = (i * 10) + (j * 3) + 7 in
  let nest tail =
    stage ~gadgets:(gadget "t" [ "cb" ] trip)
      ([ "for 0 <= i < 3:"; "  for 0 <= j < 2:"; "    t(i*10 + j*3 + 7, " ^ rest ^ ")" ] @ tail)
  in
  let written tail =
    stage ~gadgets:(gadget "t" [ "cb" ] trip)
      (List.concat
         (List.init 3 (fun i -> List.init 2 (fun j -> Printf.sprintf "t(%d, %s)" (cell_of i j) rest)))
      @ tail)
  in
  let one_run tail =
    stage
      (List.concat
         (List.init 6 (fun k ->
              let cb = cell_of (k / 2) (k mod 2) and at = 100 * k in
              [
                Printf.sprintf "measure X[Aux[0][0]] -> c[%d,%d)" at (at + 3);
                Printf.sprintf "decode rounds=1 c[%d,%d)" at (at + 3);
                Printf.sprintf "source c[%d] <- c[%d,%d)" cb at (at + 3);
                Printf.sprintf "frame on source c[%d] X[Data[0][0]]" cb;
                Printf.sprintf "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[%d,%d)" at (at + 5);
                Printf.sprintf "decode rounds=1 syndrome[%d,%d)" at (at + 5);
              ]))
      @ tail)
  in
  same "a loop inside a loop, each trip on its own cell"
    (walk (one_run []))
    [ walk (nest []); walk (written []) ];
  check "a nest on its own cells: one form, one placement" (units (nest []) = (1, 1));
  check "the six calls written out: one form, six placements" (units (written []) = (1, 6));
  let tail = reader (string_of_int (cell_of 1 1)) in
  same "a cell of an inner trip read after the nest"
    (walk (one_run tail))
    [ walk (nest tail); walk (written tail) ];
  check "a nest whose cell is read after it: one form, a placement a trip"
    (let forms, placements = units (nest tail) in
     forms = 1 && placements >= 6);
  (* An outer loop whose trips differ in their work is walked trip by trip; the loop
     inside is one loop at every outer trip, on cells that move with both loops. *)
  let work =
    gadget "v" [ "p" ]
      [
        "for 0 <= g < p:";
        "  extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";
        "  decode rounds=1 syndrome[0,5)";
      ]
  in
  let varying tail =
    stage
      ~gadgets:(gadget "t" [ "cb" ] trip @ work)
      ([
         "for 0 <= i < 3:"; "  v(i, " ^ rest ^ ")"; "  for 0 <= j < 2:"; "    t(i*10 + j*3 + 7, " ^ rest ^ ")";
       ]
      @ tail)
  and varying_written tail =
    stage
      ~gadgets:(gadget "t" [ "cb" ] trip @ work)
      (List.concat
         (List.init 3 (fun i ->
              Printf.sprintf "v(%d, %s)" i rest
              :: List.init 2 (fun j -> Printf.sprintf "t(%d, %s)" (cell_of i j) rest)))
      @ tail)
  in
  same "a loop inside a loop whose trips differ" (walk (varying_written [])) [ walk (varying []) ];
  check "a nest whose outer trips differ: one form, one placement" (units (varying []) = (1, 1));
  same "a cell of an inner trip read after a nest whose outer trips differ"
    (walk (varying_written tail))
    [ walk (varying tail) ];
  (* An inner loop on cells that do not move with the outer loop: the same cells at every
     outer trip, so the inner loop is not relocated, and the nest is the calls written out. *)
  let reused =
    stage ~gadgets:(gadget "t" [ "cb" ] trip)
      [ "for 0 <= i < 3:"; "  for 0 <= j < 2:"; "    t(j*3 + 7, " ^ rest ^ ")" ]
  and reused_written =
    stage ~gadgets:(gadget "t" [ "cb" ] trip)
      (List.concat
         (List.init 3 (fun _ -> List.init 2 (fun j -> Printf.sprintf "t(%d, %s)" ((j * 3) + 7) rest))))
  in
  same "an inner loop on the same cells at every outer trip" (walk reused_written) [ walk reused ];
  (* A gadget that calls itself, its calls shared plans (`walk shared-calls`): a band it
     measures and decodes before the call and frames a block under after it is refused
     when the gadget is walked through its calls (Frame_checks.check_frames); with the
     frame before the call, it is accepted. Without shared calls the gadget has one
     frame for the stage and nothing is started afresh. *)
  let rec_gadget lines =
    gadget "w" [ "d" ] ("for 0 <= g < 1 - (1 - d):" :: List.map (fun l -> "  " ^ l) lines)
  in
  let self = "w(d - 1, " ^ rest ^ ")" in
  let readout = [ "measure X[Aux[0][0]] -> c[0,3)"; "decode rounds=1 c[0,3)" ]
  and framed = "frame on c[0,3) X[Data[0][0]]" in
  let across = rec_gadget (readout @ [ self; framed ])
  and one_side = rec_gadget (readout @ [ framed; self ]) in
  let walked ?(shared_calls = true) ?(decompose = [ "w" ]) g =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~decompose ~shared_calls
       ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[]
       (stage ~gadgets:g [ "w(2, " ^ rest ^ ")" ]))
      .ticks
  in
  (match walked across with
  | n ->
      incr failures;
      Printf.printf "FAIL a band on both sides of the gadget's call of itself: walked to %d\n%!" n
  | exception Invalid_argument m ->
      List.iter
        (fun part ->
          check
            (Printf.sprintf
               "a band on both sides of the gadget's call of itself: the refusal says `%s` (it says: %s)" part
               m)
            (try
               ignore (Str.search_forward (Str.regexp_string part) m 0);
               true
             with Not_found -> false))
        [
          "w is walked through its calls and calls itself between two uses of a record of its frame";
          "c[0,3)";
          "written by w#";
          "read by w#";
          "Keep w as one unit";
        ]);
  same "a band on both sides of the call, the gadget a unit or its calls not shared"
    (walked ~decompose:[] across)
    [ walked ~shared_calls:false across ];
  same "a band on one side of the gadget's call of itself" (walked ~decompose:[] one_side) [ walked one_side ];
  (* A known over-approximation, pinned: a walked gadget's formal that is unavailable at
     one call is unavailable at every call (its unit then reserves what the formal
     decides), where the gadget as a unit is keyed call by call. The round is reserved
     once with the gadget a unit (5) and at both calls when it is walked (10). *)
  let reserved decompose =
    (Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~decompose ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[ "T" ]
       (stage
          ~gadgets:
            (gadget "u" [ "p" ]
               [ "for 0 <= g < p%2:"; "  extract Data[0][0] rounds=5 using ancilla[0,5) -> syndrome[0,25)" ]
            @ gadget "mid" [ "p" ] [ "u(p, " ^ rest ^ ")" ])
          [ "mid(0, " ^ rest ^ ")"; "mid(T[0], " ^ rest ^ ")" ]))
      .ticks
  in
  check
    (Printf.sprintf "an unavailable formal of a unit reserves at its call only: 5 (got %d)" (reserved []))
    (reserved [] = 5);
  check
    (Printf.sprintf "an unavailable formal of a walked gadget reserves at every call: 10 (got %d)"
       (reserved [ "mid" ]))
    (reserved [ "mid" ] = 10)

let () = finish "cover access"

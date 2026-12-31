open Formalrv_compile
open Walk_costs
open Contract_nodes
open Layer_walk
open Gexpr
open Qppm_ast

let charge n = [ { tag = "unit"; count = n } ]

let profile =
  {
    name = "test";
    prices = [ ("unit", Q.of_int 2) ];
    ppm_leaf =
      (function
      | PrepMagic (_, _) -> charge (Lit 1)
      | PpmRot r -> charge r.pmagic
      | Cond _ | CondNot _ | FrameP _ | FrameC _ -> []
      | _ -> raise (Walk_costs.Refused "test profile unsupported leaf"));
    qec_leaf =
      (fun _ _ -> function
        | Qec_ast.Extract (n, _) -> charge n
        | _ -> raise (Walk_costs.Refused "test profile unsupported QEC leaf"));
  }

let prep = PrepMagic (TState, Lit 0)
let ppm ?(gadgets = []) body = { empty_file with gadgets; prog_body = Some body }

let run ?parallel_rule ?gadget_charges f =
  run_ppm ?parallel_rule ?gadget_charges ~point:[] ~arrays:(fun _ _ -> None) ~profile f

let count r = match List.assoc_opt "unit" r.totals.work with Some n -> n | None -> Z.zero

let check label span work r =
  if (not (Q.equal r.totals.span_ns (Q.of_string span))) || not (Z.equal (count r) (Z.of_string work)) then
    failwith (label ^ ": incorrect span/work")

let rejects label f =
  match f () with _ -> failwith (label ^ ": did not refuse") | exception Walk_costs.Refused _ -> ()

let gadget n ps b = { gname = n; gparams = ps; gbody = b }
let call n args = Call (n, args, MapId)

let () =
  (* The full CainXu call cache varies late window/iteration fields behind a
     constant prefix. Generic structural hashing collapses these 253308 keys
     into one hash. Exercise distribution and exact lookup, not fixed hashes. *)
  let key e k =
    ( "cxLaAt",
      [
        ("W", Some 2048);
        ("addrZone", Some 12519);
        ("anzBase", Some 8346);
        ("bits", Some 2086);
        ("eBase", Some 0);
        ("eWin", Some e);
        ("gSep", Some 0);
        ("k", Some k);
        ("lg", Some 11);
        ("pieceLen", Some 2086);
        ("srcBase", Some 0);
        ("tgtBase", Some 2086);
        ("wExp", Some 5);
        ("wMul", Some 5);
      ] )
  in
  let key_count = 606 * 418 in
  let calls = Call_cache.create key_count and hashes = Hashtbl.create key_count in
  for e = 0 to 605 do
    for k = 0 to 417 do
      let key = key e k in
      Call_cache.add calls key (e, k);
      let hash = Call_key.hash key in
      Hashtbl.replace hashes hash (1 + Option.value ~default:0 (Hashtbl.find_opt hashes hash))
    done
  done;
  assert (Call_cache.length calls = key_count);
  assert (Hashtbl.length hashes > key_count * 99 / 100);
  assert (Hashtbl.fold (fun _ n largest -> max n largest) hashes 0 < 8);
  for e = 0 to 605 do
    for k = 0 to 417 do
      assert (Call_cache.find calls (key e k) = (e, k))
    done
  done;
  let name, args = key 0 0 in
  let missing_late = (name, List.map (fun (v, value) -> (v, if v = "k" then None else value)) args) in
  assert (not (Call_cache.mem calls missing_late));
  Call_cache.add calls missing_late (-1, -1);
  assert (Call_cache.find calls missing_late = (-1, -1));
  assert (Call_cache.find calls (key 0 0) = (0, 0));
  Printf.printf "full call-key hashing: %d keys, %d distinct hashes, maximum collision %d\n%!" key_count
    (Hashtbl.length hashes)
    (Hashtbl.fold (fun _ n largest -> max n largest) hashes 0);
  Call_cache.clear calls;
  Hashtbl.clear hashes;
  let annotated =
    ppm
      ~gadgets:[ gadget "annotated" [ "n" ] prep ]
      (App (call "annotated" [ Lit 3 ], call "annotated" [ Lit 5 ]))
  in
  let counted =
    run ~gadget_charges:(fun g -> if g.gname = "annotated" then charge (Var "n") else []) annotated
  in
  check "per-call annotation retains complete body and formal dependencies" "20" "10" counted;
  assert (counted.stats.calls_computed = 2);
  check "unannotated body unchanged" "4" "2" (run annotated);
  let annotation_profile = { profile with prices = ("representation", Q.zero) :: profile.prices } in
  let counted =
    run_ppm ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile:annotation_profile
      ~gadget_charges:(fun _ -> [ { tag = "representation"; count = Lit 1 } ])
      annotated
  in
  check "zero-priced annotation preserves emitted-body work" "4" "2" counted;
  assert (List.assoc "representation" counted.totals.work = Z.of_int 2);
  let f =
    ppm
      ~gadgets:[ gadget "leaf" [ "address" ] prep ]
      (ForRange ("i", Lit 0, Lit 1000000000, call "leaf" [ Var "i" ]))
  in
  let r = run f in
  check "billion call composition" "2000000000" "1000000000" r;
  assert (r.stats.calls_computed = 1 && r.stats.loops_collapsed = 1);
  let variable =
    PpmRot
      {
        pneg = false;
        paxis = [];
        pexp = Lit 4;
        pmagic = Add (Var "i", Lit 1);
        anc_lo = Lit 0;
        anc_hi = Lit 0;
        c_lo = Lit 0;
        c_hi = Lit 0;
      }
  in
  check "parallel work versus span" "6" "6"
    (run
       (ppm
          (ForRange
             ("i__par", Lit 0, Lit 3, Qppm_ast.map_exprs (Gexpr.subst_idx [ ("i", Var "i__par") ]) variable))));
  let a = prep and b = App (prep, prep) in
  check "unknown branch upper envelope" "4" "2" (run (ppm (Ite (PNonzero (Arr ("T", Lit 0)), a, b))));
  let fs = [ gadget "g" [] prep; gadget "!rev!g" [] (App (prep, prep)) ] in
  check "exact reverse name" "4" "2" (run (ppm ~gadgets:fs (call "!rev!g" [])));
  rejects "missing reverse" (fun () -> run (ppm ~gadgets:[ gadget "g" [] prep ] (call "!rev!g" [])));
  rejects "unknown charged table" (fun () ->
      run
        (ppm
           (match variable with
           | PpmRot r -> PpmRot { r with pmagic = Arr ("missing", Lit 0) }
           | _ -> assert false)));
  rejects "overflow" (fun () ->
      run
        (ppm
           (match variable with
           | PpmRot r -> PpmRot { r with pmagic = Mul (Lit max_int, Lit 2) }
           | _ -> assert false)));
  let recurse = Ite (PNonzero (Var "n"), App (prep, call "recur" [ Sub (Var "n", Lit 1) ]), Nop) in
  check "decreasing recursion" "10" "5"
    (run (ppm ~gadgets:[ gadget "recur" [ "n" ] recurse ] (call "recur" [ Lit 5 ])));
  rejects "nondecreasing recursion" (fun () ->
      run (ppm ~gadgets:[ gadget "bad" [] (call "bad" []) ] (call "bad" [])));
  let rule =
    {
      probe_vars = (fun ~binder:_ _ -> [ "base" ]);
      probe =
        (fun ~env ~binder:_ ~lo:_ ~hi:_ ~body:_ ->
          if List.assoc_opt "base" env = Some 7 then Some 2 else None);
    }
  in
  let g = gadget "batch" [ "base" ] (ForRange ("i", Lit 0, Lit 5, prep)) in
  check "parallel batch cap and projected probe input" "6" "5"
    (run ~parallel_rule:rule (ppm ~gadgets:[ g ] (call "batch" [ Lit 7 ])));
  check "failed parallel proof remains serial" "10" "5"
    (run ~parallel_rule:rule (ppm ~gadgets:[ g ] (call "batch" [ Lit 8 ])));
  let source_call n args = Prog.CCall (n, args, Prog.MGen (Var "i")) in
  let source_gadget =
    {
      Prog.dname = "wrapper";
      dparams = [ "n" ];
      dwidth = Lit 1;
      dcwidth = Lit 1;
      dbody = Prog.CForRange ("i", Lit 0, Var "n", source_call "priced" []);
    }
  in
  let priced = { source_gadget with Prog.dname = "priced"; dparams = []; dbody = Prog.CSkip } in
  let source body =
    {
      Prog.empty_prog_file with
      fgadgets = [ source_gadget; priced ];
      fprograms = [ { Prog.pname = "main"; pqubits = Lit 1; precords = Lit 1; pbody = body } ];
    }
  in
  let macro ~controls name _ = if name = "priced" then Some (charge (Lit (controls + 1))) else None in
  let source_run ?(node = fun _ -> None) ?(parallel_loops = []) f =
    Layer_program.run ~parallel_loops ~point:[] ~arrays:(fun _ _ -> None) ~profile ~macro ~node f
  in
  let combined =
    Prog.CSeq
      ( source_call "wrapper" [ Lit 3 ],
        Prog.CSeq (Prog.CCtrl (Lit 0, source_call "wrapper" [ Lit 3 ]), source_call "!rev!wrapper" [ Lit 3 ])
      )
  in
  check "Program controls and symmetric inverse calls" "24" "12" (source_run (source combined));
  let node = function Prog.CForRange ("i", _, _, _) -> Some (charge (Lit 5)) | _ -> None in
  check "Program node replacement has no double charge" "10" "5"
    (source_run ~node (source (source_call "wrapper" [ Lit 3 ])));
  check "Program declared author parallel completion" "2" "3"
    (source_run ~parallel_loops:[ ("wrapper", "i") ] (source (source_call "wrapper" [ Lit 3 ])));
  rejects "stale Program parallel override" (fun () ->
      source_run ~parallel_loops:[ ("absent", "i") ] (source (source_call "wrapper" [ Lit 3 ])));
  let qt = { Qec_ast.t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit 1 } in
  let qec body =
    {
      Qec_ast.params = [];
      witness = [];
      codes = [ Code.rotated_surface 3 ];
      merged_decls = [];
      fsurgery = [];
      gadgets = [];
      prog_formals =
        [ Qec_ast.FFam ("Surface", Lit 1, "LogicData"); Qec_ast.FFam ("Surface", Lit 1, "LogicalAncilla") ];
      prog_q = Some (Lit 1);
      prog_c = Some (Lit 0);
      prog_anc = Some (Lit 0);
      body;
      ftotals = qt;
    }
  in
  let unknown =
    gadget "masked" [ "address" ] (Ite (PNonzero (Arr ("T", Var "address")), prep, App (prep, prep)))
  in
  let huge = ppm ~gadgets:[ unknown ] (ForRange ("i", Lit 0, Lit 1000000000, call "masked" [ Var "i" ])) in
  let bounded = run_ppm ~unknown_tables:[ "T" ] ~point:[] ~arrays:(fun _ _ -> None) ~profile huge in
  check "bounded-table address projection" "4000000000" "2000000000" bounded;
  assert (bounded.stats.calls_computed = 1 && bounded.stats.loops_collapsed = 1);
  let mask =
    Loop
      ( "mask",
        Lit 0,
        Mod (Div (Arr ("T", Var "address"), Pow (Lit 2, Lit 2048)), Lit 2),
        false,
        charges (charge (Lit 1)) )
  in
  let bounded =
    Layer_walk.run ~unknown_tables:[ "T" ] ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile (Hashtbl.create 0) mask
  in
  check "QEC bounded mask is reserved without inventing table values" "2" "1" bounded;
  let constant_bit =
    Loop ("guard", Lit 0, Mod (Div (Var "cst", Pow (Lit 2, Var "i")), Lit 2), false, charges (charge (Lit 1)))
  in
  let bound =
    Layer_walk.run ~point:[ ("i", 2048) ] ~arrays:(fun _ _ -> None) ~profile (Hashtbl.create 0) constant_bit
  in
  check "unknown large constant bit uses a proved Boolean envelope" "2" "1" bound;
  let known =
    Layer_walk.run
      ~point:[ ("i", 2); ("cst", 0) ]
      ~arrays:(fun _ _ -> None)
      ~profile (Hashtbl.create 0) constant_bit
  in
  check "known zero bit remains zero" "0" "0" known;
  rejects "unknown non-Boolean loop does not acquire an invented upper bound" (fun () ->
      Layer_walk.run ~point:[]
        ~arrays:(fun _ _ -> None)
        ~profile (Hashtbl.create 0)
        (Loop ("j", Lit 0, Var "cst", false, charges (charge (Lit 1)))));
  let table_body = Qec_ast.Stmt (Extract (Add (Lit 1, TableMax ("tSynth", Lit 3)), None)) in
  let table_array name i = if name = "tSynth" then List.nth_opt [ 2; 5; 3 ] i else None in
  let maximum = run_qec ~point:[] ~arrays:table_array ~profile (qec table_body) in
  check "QEC exact table maximum uses the shared index evaluator" "12" "6" maximum;
  rejects "QEC missing table maximum refuses" (fun () ->
      run_qec ~point:[] ~arrays:(fun _ _ -> None) ~profile (qec table_body));
  let free = Hashtbl.create 4 in
  add_decl free "free_leaf" [ "address" ] (Loop ("j", Lit 0, Arr ("unavailable", Var "address"), false, Zero));
  add_decl free "free_helper" [ "address" ]
    (Choice
       (PNonzero (Arr ("unavailable", Var "address")), Invoke ("free_leaf", [ Var "address" ]), Charges []));
  let r =
    Layer_walk.run ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile free
      (Loop ("i", Lit 0, Lit 1000000000, false, Invoke ("free_helper", [ Var "i" ])))
  in
  check "free helper fixed point removes unknown loop and predicate inputs" "0" "0" r;
  assert (r.stats.calls_computed = 0 && r.stats.trips_visited = 0);
  let demand = { profile with prices = [ ("unit", Q.zero) ] } in
  let r =
    Layer_walk.run ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile:demand (Hashtbl.create 0)
      (Loop ("i", Lit 0, Lit 1000000000, false, charges (charge (Lit 1))))
  in
  check "zero-priced work is retained" "0" "1000000000" r;
  let computed = ref 0 in
  let contract =
    Computed
      ( [ Mod (Var "i", Lit 2) ],
        function
        | [ n ] ->
            incr computed;
            charge (Lit (n + 1))
        | _ -> assert false )
  in
  let r =
    Layer_walk.run ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile (Hashtbl.create 0)
      (Loop ("i", Lit 0, Lit 20, false, contract))
  in
  check "computed contracts share exact-input memo and charge machinery" "60" "30" r;
  assert (!computed = 2);
  rejects "computed contracts require actual inputs" (fun () ->
      Layer_walk.run ~point:[]
        ~arrays:(fun _ _ -> None)
        ~profile (Hashtbl.create 0)
        (Computed ([ Var "missing" ], fun _ -> charge (Lit 1))));
  let table_reads = ref 0 in
  let arrays name i =
    incr table_reads;
    table_array name i
  in
  let r =
    Layer_walk.run ~point:[] ~arrays ~profile (Hashtbl.create 0)
      (Loop ("i", Lit 0, Lit 20, false, charges (charge (Add (Var "i", TableMax ("tSynth", Lit 3))))))
  in
  check "table prefix maximum memo preserves varying surrounding arithmetic" "580" "290" r;
  assert (!table_reads = 3);
  let scaled = Mul (Lit 3, IfLt (Var "i", Lit 10, Lit 2, Lit 4)) in
  let r =
    Layer_walk.run ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile (Hashtbl.create 0)
      (Loop ("i", Lit 0, Lit 20, false, charges (charge scaled)))
  in
  check "round-scaled conditional charge stays exact without Iverson expansion" "360" "180" r;
  (* Placed units. A loop whose body depends on its binder only through the placement of
     its cells is walked once, with the slope of each placement and the loop's trips; a
     placement that is not its first value plus a slope a trip, a named loop, a loop inside
     such a loop and a loop of one trip are walked trip by trip. *)
  let seen = ref [] in
  let placed cells =
    Computed_placed
      ( [],
        cells,
        fun _ (p : placement) ->
          seen := p :: !seen;
          charge (Lit 1) )
  in
  let walk ?no_relocate node =
    seen := [];
    let r =
      Layer_walk.run ?no_relocate
        ~point:[ ("b", 100) ]
        ~arrays:(fun _ _ -> None)
        ~profile (Hashtbl.create 0) node
    in
    (r, List.rev !seen)
  in
  let cell = Add (Var "b", Mul (Lit 3, Var "i")) in
  let r, ps = walk (Loop ("i", Lit 2, Lit 6, false, placed [ cell; Sub (Var "b", Var "i"); Var "b" ])) in
  check "a loop on moving placements is charged for every trip" "8" "4" r;
  assert (
    ps
    = [ { cells = [ (Some 106, [ (1, 3) ]); (Some 98, [ (1, -1) ]); (Some 100, []) ]; trips = [ (1, 4) ] } ]);
  assert (r.relocated = [ (1, ("program", "i")) ]);
  let r, ps = walk ~no_relocate:[ ("program", "i") ] (Loop ("i", Lit 2, Lit 6, false, placed [ cell ])) in
  check "a named loop is walked trip by trip" "8" "4" r;
  assert (
    List.map (fun p -> p.cells) ps = List.init 4 (fun k -> [ (Some (106 + (3 * k)), []) ]) && r.relocated = []);
  let _, ps = walk (Loop ("i", Lit 0, Lit 4, false, placed [ Mul (Var "i", Var "i") ])) in
  assert (List.length ps = 4 && List.for_all (fun p -> p.trips = []) ps);
  (* a difference that truncates on the way: 2, 1, 0, 0 *)
  let _, ps = walk (Loop ("i", Lit 0, Lit 4, false, placed [ Sub (Lit 2, Var "i") ])) in
  assert (List.map (fun p -> p.cells) ps = [ [ (Some 2, []) ]; [ (Some 1, []) ]; [ (Some 0, []) ] ]);
  (* relocated loops nest: the unit gets the placement at the first trip of both, with a
     slope a trip of each; a placement that moves with the outer loop alone has one slope *)
  let r, ps =
    walk
      (Loop ("i", Lit 0, Lit 3, false, Loop ("j", Lit 0, Lit 2, false, placed [ Add (cell, Var "j"); cell ])))
  in
  assert (
    ps
    = [ { cells = [ (Some 100, [ (1, 3); (2, 1) ]); (Some 100, [ (1, 3) ]) ]; trips = [ (1, 3); (2, 2) ] } ]);
  assert (r.relocated = [ (2, ("program", "j")); (1, ("program", "i")) ] && r.repeated = []);
  (* the inner loop walked trip by trip inside the outer one walked once: the same placement
     at each of its trips *)
  let _, ps =
    walk
      (Loop
         ( "i",
           Lit 0,
           Lit 3,
           false,
           Loop
             ( "j",
               Lit 0,
               Lit 2,
               false,
               Computed_placed
                 ( [ Var "j" ],
                   [ Add (cell, Var "j") ],
                   fun _ (p : placement) ->
                     seen := p :: !seen;
                     charge (Lit 1) ) ) ))
  in
  assert (
    ps
    = [
        { cells = [ (Some 100, [ (1, 3); (2, 1) ]) ]; trips = [ (1, 3); (2, 2) ] };
        { cells = [ (Some 100, [ (1, 3); (2, 1) ]) ]; trips = [ (1, 3); (2, 2) ] };
      ]);
  (* a difference that keeps its sign over the trips of both loops moves; one that does not
     (i - j truncates at some trips of the two) leaves the outer loop a loop as any other,
     inside which the inner loop is relocated alone *)
  let _, ps =
    walk
      (Loop
         ( "i",
           Lit 0,
           Lit 3,
           false,
           Loop ("j", Lit 0, Lit 2, false, placed [ Sub (Add (Var "b", Var "i"), Var "j") ]) ))
  in
  assert (ps = [ { cells = [ (Some 100, [ (1, 1); (2, -1) ]) ]; trips = [ (1, 3); (2, 2) ] } ]);
  let _, ps =
    walk (Loop ("i", Lit 0, Lit 3, false, Loop ("j", Lit 0, Lit 2, false, placed [ Sub (Var "i", Var "j") ])))
  in
  assert (ps <> [] && List.for_all (fun p -> List.length p.trips <= 1) ps);
  (* a relocated loop in a loop walked once whose binder it does not read runs again on the
     same placements, and so does one in a call found again at the same trips *)
  let r, _ = walk (Loop ("r", Lit 0, Lit 3, false, Loop ("i", Lit 0, Lit 4, false, placed [ cell ]))) in
  assert (r.relocated = [ (1, ("program", "i")) ] && r.repeated = [ 1 ]);
  let again = Hashtbl.create 1 in
  add_decl again "h" [ "c" ] (Loop ("i", Lit 0, Lit 4, false, placed [ Add (Var "c", Var "i") ]));
  let r =
    Layer_walk.run ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile again
      (Sequence (Invoke ("h", [ Lit 7 ]), Invoke ("h", [ Lit 7 ])))
  in
  assert (r.repeated = [ 1 ]);
  let r =
    Layer_walk.run ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile again
      (Loop ("k", Lit 0, Lit 3, false, Invoke ("h", [ Mul (Lit 10, Var "k") ])))
  in
  assert (List.length r.relocated = 2 && r.repeated = []);
  (* An outer loop walked trip by trip (its work reads the binder): the loop inside is one
     loop at every outer trip, its unit computed once on the placement at the first trips;
     so is an inner loop whose lower bound moves with the trips of a relocated loop. *)
  let reads_i = Computed ([ Var "i" ], fun _ -> charge (Lit 1)) in
  let r, ps =
    walk
      (Loop
         ( "i",
           Lit 0,
           Lit 3,
           false,
           Sequence (reads_i, Loop ("j", Lit 0, Lit 2, false, placed [ Add (cell, Var "j") ])) ))
  in
  check "a relocated loop inside one walked trip by trip" "18" "9" r;
  assert (ps = [ { cells = [ (Some 100, [ (1, 3); (2, 1) ]) ]; trips = [ (1, 3); (2, 2) ] } ]);
  assert (r.relocated = [ (2, ("program", "j")); (1, ("program", "i")) ] && r.repeated = []);
  let r, ps =
    walk
      (Loop
         ( "i",
           Lit 0,
           Lit 3,
           false,
           Sequence
             ( reads_i,
               Sequence
                 ( placed [ cell ],
                   Loop
                     ( "j",
                       Mul (Lit 2, Var "i"),
                       Add (Mul (Lit 2, Var "i"), Lit 2),
                       false,
                       placed [ Add (Var "b", Var "j") ] ) ) ) ))
  in
  assert (
    List.sort compare ps
    = [
        { cells = [ (Some 100, [ (1, 2); (2, 1) ]) ]; trips = [ (1, 3); (2, 2) ] };
        { cells = [ (Some 100, [ (1, 3) ]) ]; trips = [ (1, 3) ] };
      ]);
  assert (List.length r.relocated = 2 && r.repeated = []);
  (* the same loop met twice at the same trips runs twice on the same cells; two loops
     written alike are two loops (the check of the cells tells whether they share cells) *)
  let twice = Loop ("i", Lit 0, Lit 4, false, placed [ cell ]) in
  let r, _ = walk (Sequence (twice, twice)) in
  assert (r.relocated = [ (1, ("program", "i")) ] && r.repeated = [ 1 ]);
  let r, _ =
    walk
      (Sequence
         (Loop ("i", Lit 0, Lit 4, false, placed [ cell ]), Loop ("i", Lit 0, Lit 4, false, placed [ cell ])))
  in
  assert (List.length r.relocated = 2 && r.repeated = []);
  (* and so in two calls that differ in what their work reads and not in their cells *)
  let alike = Hashtbl.create 1 in
  add_decl alike "h" [ "c"; "w" ]
    (Sequence
       ( Computed ([ Var "w" ], fun _ -> charge (Lit 1)),
         Loop ("i", Lit 0, Lit 4, false, placed [ Add (Var "c", Var "i") ]) ));
  let r =
    Layer_walk.run ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile alike
      (Sequence (Invoke ("h", [ Lit 7; Lit 1 ]), Invoke ("h", [ Lit 7; Lit 2 ])))
  in
  assert (r.stats.calls_computed = 2 && r.relocated = [ (1, ("h", "i")) ] && r.repeated = [ 1 ]);
  (* A call in a relocated loop walked trip by trip is computed once when its formal only
     places cells (found again at the other trips, on the placement at the first trip), and
     at every trip when its work reads the formal. *)
  let calls = Hashtbl.create 2 in
  add_decl calls "g" [ "c" ] (placed [ Add (Var "c", Lit 1) ]);
  add_decl calls "r" [ "c" ]
    (Sequence (Computed ([ Var "c" ], fun _ -> charge (Lit 1)), placed [ Add (Var "c", Lit 1) ]));
  let in_loop callee =
    seen := [];
    let r =
      Layer_walk.run ~point:[]
        ~arrays:(fun _ _ -> None)
        ~profile calls
        (Loop ("i", Lit 0, Lit 5, false, Sequence (reads_i, Invoke (callee, [ Mul (Lit 7, Var "i") ]))))
    in
    (r.stats.calls_computed, r.stats.cache_hits, !seen)
  in
  assert (in_loop "g" = (1, 4, [ { cells = [ (Some 1, [ (1, 7) ]) ]; trips = [ (1, 5) ] } ]));
  assert (in_loop "r" = (5, 0, [ { cells = [ (Some 1, [ (1, 7) ]) ]; trips = [ (1, 5) ] } ]));
  (* a call found again brings the loops relocated inside it: found again in a loop walked
     once at a later trip, they run again on the same cells *)
  let r =
    Layer_walk.run ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile again
      (Loop
         ( "k",
           Lit 0,
           Lit 2,
           false,
           Choice
             ( PIsZero (Var "k"),
               Invoke ("h", [ Mul (Lit 10, Var "k") ]),
               Loop ("r", Lit 0, Lit 3, false, Invoke ("h", [ Mul (Lit 10, Var "k") ])) ) ))
  in
  assert (r.stats.calls_computed = 1 && List.length r.relocated = 2 && r.repeated = [ 2 ]);
  (* a unit on more placements than its table keeps is computed for each *)
  let r, ps = walk ~no_relocate:[ ("program", "i") ] (Loop ("i", Lit 0, Lit 5000, false, placed [ cell ])) in
  check "a unit on five thousand placements" "10000" "5000" r;
  assert (List.length ps = 5000 && r.relocated = []);
  (* a body whose work reads the binder is walked trip by trip, each trip's unit given the
     placement of the first trip *)
  let varying =
    Computed_placed
      ( [ Var "i" ],
        [ cell ],
        fun _ (p : placement) ->
          seen := p :: !seen;
          charge (Lit 1) )
  in
  let r, ps = walk (Loop ("i", Lit 2, Lit 6, false, varying)) in
  check "a relocated loop walked trip by trip" "8" "4" r;
  assert (
    List.length ps = 4
    && List.for_all (fun p -> p = { cells = [ (Some 106, [ (1, 3) ]) ]; trips = [ (1, 4) ] }) ps
    && r.relocated = [ (1, ("program", "i")) ]);
  let _, ps = walk (Loop ("i", Lit 5, Lit 6, false, placed [ cell ])) in
  assert (ps = [ { cells = [ (Some 115, []) ]; trips = [] } ]);
  (* through a call: the callee's formal moves with the caller's loop *)
  let decls = Hashtbl.create 1 in
  add_decl decls "g" [ "c" ] (placed [ Add (Var "c", Lit 1) ]);
  seen := [];
  ignore
    (Layer_walk.run ~point:[]
       ~arrays:(fun _ _ -> None)
       ~profile decls
       (Loop ("i", Lit 0, Lit 5, false, Invoke ("g", [ Mul (Lit 7, Var "i") ]))));
  assert (!seen = [ { cells = [ (Some 1, [ (1, 7) ]) ]; trips = [ (1, 5) ] } ]);
  print_endline "layer_walk_cases: serial/parallel/calls/guards/refusals/Program/placement checks passed"

(* The runtime of a `.qec` stage: its bands, its plan and the units it is cut into. *)

open Formalrv_compile
open Runtime_checks

(* A QEC frame update in a loop, guarded by a band the run before it decoded,
   waits for that decode, and a later decode of the block waits for the
   update: 10 rounds of merge, a 100 ns decode, then a 100 ns decode of the
   updated block (not 110: the update would otherwise go at tick 0). *)
let () =
  let open Qec_ast in
  let b lo hi = { lo = Gexpr.Lit lo; hi = Gexpr.Lit hi } in
  let data q =
    {
      lfam = "LogicData";
      patch = Gexpr.Lit q;
      logical = Gexpr.Lit 0;
      lkind = Qppm_ast.Z;
      bound_depth = 0;
      lsel = None;
    }
  in
  let seq xs = List.fold_left (fun a x -> if a = Skip then x else Seq (a, x)) Skip xs in
  let totals = { t_bits = Gexpr.Lit 0; t_anc = Gexpr.Lit 0; t_qubits = Gexpr.Lit 0 } in
  let body =
    seq
      [
        Stmt
          (MergeOp
             ( [ data 0; data 1 ],
               Some
                 {
                   mty = "Surface";
                   mname = "M";
                   manc = b 0 1;
                   mcheck_anc = b 1 2;
                   mout = b 0 2;
                   mcommuting = true;
                   mfan = None;
                 } ));
        Stmt
          (Extract
             ( Gexpr.Lit 10,
               Some
                 {
                   eblk = { fam = "M"; blk = Gexpr.Lit 0; log = Gexpr.Lit 0 };
                   edst = b 20 30;
                   eblocks = 2;
                   eanc = None;
                   eparents = None;
                   ephase = None;
                   erange = None;
                 } ));
        Stmt (Split (Some { sblk = "M"; yields = [ data 0; data 1 ] }));
        Stmt (Decode (Gexpr.Lit 10, Some (CRec, b 0 2)));
        ForRange
          ( "i",
            Gexpr.Lit 0,
            Gexpr.Lit 1,
            Stmt (CondFrame ([ SelBits (CRec, b 0 2, 0) ], [ { (data 2) with lkind = Qppm_ast.X } ])) );
        Stmt
          (Extract
             ( Gexpr.Lit 1,
               Some
                 {
                   eblk = { fam = "LogicData"; blk = Gexpr.Lit 2; log = Gexpr.Lit 0 };
                   edst = b 40 42;
                   eblocks = 1;
                   eanc = None;
                   eparents = None;
                   ephase = None;
                   erange = None;
                 } ));
        Stmt (Decode (Gexpr.Lit 1, Some (CSyn, b 40 42)));
      ]
  in
  let file =
    {
      params = [];
      witness = [];
      codes = [];
      merged_decls = [];
      fsurgery = [];
      gadgets = [];
      prog_formals = [];
      prog_q = None;
      prog_c = None;
      prog_anc = None;
      ftotals = totals;
      body;
    }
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
  let r =
    Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~point:[]
      ~arrays:(fun _ _ -> None)
      ~unknown_tables:[] file
  in
  check
    (Printf.sprintf "a QEC guard after a loop boundary waits for its decode: 210 (got %d)" r.ticks)
    (r.ticks = 210);
  (* The same with a native surgery: its extract is the merge's 10 rounds on both
     blocks, its split writes its band at no time, and the guard and the later
     decode wait as for a merge. *)
  let surgery =
    seq
      [
        Stmt
          (Surgery
             {
               sys = "S";
               wname = "W";
               products = [ [ data 0; data 1 ] ];
               blocks = [ ("LogicData", Gexpr.Lit 0); ("LogicData", Gexpr.Lit 1) ];
               pfam = None;
               bfam = None;
               sanc = b 0 1;
               sout = b 0 2;
               scommuting = true;
               sdistinct = true;
             });
        Stmt (ExtractSurgery ("W", Gexpr.Lit 10, b 1 2, b 20 30));
        Stmt (SplitSurgery ([ [ data 0; data 1 ] ], None, "W", b 2 4));
        Stmt (Decode (Gexpr.Lit 10, Some (CRec, b 0 2)));
        ForRange
          ( "i",
            Gexpr.Lit 0,
            Gexpr.Lit 1,
            Stmt (CondFrame ([ SelBits (CRec, b 2 4, 0) ], [ { (data 2) with lkind = Qppm_ast.X } ])) );
        Stmt (CondFrame ([ SelBits (CRec, b 0 2, 0) ], [ { (data 2) with lkind = Qppm_ast.X } ]));
        Stmt
          (Extract
             ( Gexpr.Lit 1,
               Some
                 {
                   eblk = { fam = "LogicData"; blk = Gexpr.Lit 2; log = Gexpr.Lit 0 };
                   edst = b 40 42;
                   eblocks = 1;
                   eanc = None;
                   eparents = None;
                   ephase = None;
                   erange = None;
                 } ));
        Stmt (Decode (Gexpr.Lit 1, Some (CSyn, b 40 42)));
      ]
  in
  let r =
    Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~point:[]
      ~arrays:(fun _ _ -> None)
      ~unknown_tables:[] { file with body = surgery }
  in
  check (Printf.sprintf "a native surgery is timed as a merge: 210 (got %d)" r.ticks) (r.ticks = 210);
  (* A guard on a decoded band over a unit that writes a piece of that band:
     the guard reads CRec[0, 2), and a parity under it, beside the call that
     makes the guard an envelope, writes CRec[1, 3) at no time, at the guard's latest
     write, so the marks tie. A band read and a band write are never one record, so
     only their intervals tell; the guard rule refuses it. *)
  let z =
    {
      gname = "z";
      gformals = [];
      gbody = Stmt (Frame [ { (data 3) with lkind = Qppm_ast.X } ]);
      gtotals = totals;
      grequires = [];
      gmagic_in = [];
    }
  in
  let guarded =
    seq
      [
        Stmt
          (MergeOp
             ( [ data 0; data 1 ],
               Some
                 {
                   mty = "Surface";
                   mname = "M";
                   manc = b 0 1;
                   mcheck_anc = b 1 2;
                   mout = b 0 2;
                   mcommuting = true;
                   mfan = None;
                 } ));
        Stmt
          (Extract
             ( Gexpr.Lit 10,
               Some
                 {
                   eblk = { fam = "M"; blk = Gexpr.Lit 0; log = Gexpr.Lit 0 };
                   edst = b 20 30;
                   eblocks = 2;
                   eanc = None;
                   eparents = None;
                   ephase = None;
                   erange = None;
                 } ));
        Stmt (Split (Some { sblk = "M"; yields = [ data 0; data 1 ] }));
        Stmt (Decode (Gexpr.Lit 10, Some (CRec, b 0 2)));
        Guard
          ( [ SelBits (CRec, b 0 2, 0) ],
            seq
              [
                Stmt (ParityRec ("t", Gexpr.Lit 1, Gexpr.Lit 0, [ SelBits (CRec, b 0 2, 0) ], b 1 3));
                Call ("z", []);
              ] );
      ]
  in
  let band_file = { file with gadgets = [ z ]; body = guarded } in
  let qwalk rule =
    let lp = Unit_forms.create `Generate in
    lp.guard_writes <- rule;
    (Layer_runtime.qec ~lp ~services ~timed:[] ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] band_file)
      .ticks
  in
  (match qwalk true with
  | n ->
      check
        (Printf.sprintf
           "the guard rule refuses a unit under a QEC guard that writes a piece of its band: accepted (%d)" n)
        false
  | exception Invalid_argument m ->
      let want = "longest path: a unit under a guard writes a record the guard reads: " in
      check
        (Printf.sprintf
           "the guard rule refuses a unit under a QEC guard that writes a piece of its band, naming band [1, \
            3) (got: %s)"
           m)
        (String.starts_with ~prefix:want m
        &&
        let sub = "band [1, 3)" in
        let n = String.length sub and k = String.length m in
        let rec at i = i + n <= k && (String.sub m i n = sub || at (i + 1)) in
        at 0));
  Printf.printf "GUARD-RULE QEC band: without the rule %d\n%!" (qwalk false);
  refuses "an extract of a surgery that is not open" (fun () ->
      Layer_runtime.qec ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~point:[]
        ~arrays:(fun _ _ -> None)
        ~unknown_tables:[]
        { file with body = Stmt (ExtractSurgery ("W", Gexpr.Lit 10, b 1 2, b 20 30)) })

let () =
  (* A small QEC program: a timed Toffoli gadget called in a loop by an
     ancestor gadget, a Clifford gadget with no timed macro inside, and loose
     statements in the program body. Every call and every loose run is one unit. *)
  begin
    let open Qec_ast in
    let b lo hi = { lo = Gexpr.Lit lo; hi = Gexpr.Lit hi } in
    let data q k =
      { lfam = "LogicData"; patch = q; logical = Gexpr.Lit 0; lkind = k; bound_depth = 0; lsel = None }
    in
    let anc a k = { (Qec_events.qec_logical_ancilla a) with lkind = k } in
    let merge name t out =
      Stmt
        (MergeOp
           ( t,
             Some
               {
                 mty = "Surface";
                 mname = name;
                 manc = b 0 1;
                 mcheck_anc = b 1 2;
                 mout = out;
                 mcommuting = true;
                 mfan = None;
               } ))
    in
    let extract name =
      Stmt
        (Extract
           ( Gexpr.Lit 27,
             Some
               {
                 eblk = { fam = name; blk = Gexpr.Lit 0; log = Gexpr.Lit 0 };
                 edst = b 0 10;
                 eblocks = 2;
                 eanc = None;
                 eparents = None;
                 ephase = None;
                 erange = None;
               } ))
    in
    let surgery name t out =
      [ merge name t out; extract name; Stmt (Split (Some { sblk = name; yields = t })) ]
    in
    let seq xs = List.fold_left (fun a x -> if a = Skip then x else Seq (a, x)) Skip xs in
    let totals = { t_bits = Gexpr.Lit 0; t_anc = Gexpr.Lit 0; t_qubits = Gexpr.Lit 0 } in
    let bases = [ "rv_database"; "rv_ancillabase"; "rv_logicalancillabase"; "rv_synbase"; "rv_recbase" ] in
    let gadget gname params gbody =
      {
        gname;
        gbody;
        gtotals = totals;
        grequires = [];
        gmagic_in = [];
        gformals =
          List.map (fun x -> FIdx x) (params @ bases) @ [ FFam ("Surface", Gexpr.Lit 8, "LogicData") ];
      }
    in
    let call ~relocation n xs = Call (n, xs @ relocation @ [ Gexpr.Var "LogicData" ]) in
    let inner = call ~relocation:(List.map (fun x -> Gexpr.Var x) bases) in
    let q = Gexpr.Var "q" in
    let file n_calls =
      {
        params = [ "N" ];
        witness = [];
        codes = [];
        merged_decls = [];
        fsurgery = [];
        gadgets =
          [
            gadget "tof" [ "q" ]
              (seq
                 ([ Stmt (Alloc (ALogical, b 0 3)); Stmt (Magic (MCczState, Gexpr.Lit 1, Some (b 0 3))) ]
                 @ surgery "M0" [ data q Z; anc 0 Z ] (b 0 2)
                 @ [ Stmt (Decode (Gexpr.Lit 27, Some (CRec, b 0 2))) ]));
            gadget "cliff" [ "q" ]
              (seq (surgery "M1" [ data q X; data (Gexpr.Add (q, Gexpr.Lit 1)) X ] (b 2 4)));
            gadget "outer" [ "n" ]
              (seq
                 [
                   ForRange ("i", Gexpr.Lit 0, Gexpr.Var "n", inner "tof" [ Gexpr.Var "i" ]);
                   inner "cliff" [ Gexpr.Lit 0 ];
                 ]);
          ];
        prog_formals = [];
        prog_q = None;
        prog_c = None;
        prog_anc = None;
        ftotals = totals;
        body =
          seq
            ([ call ~relocation:(List.map (fun _ -> Gexpr.Lit 0) bases) "outer" [ Gexpr.Lit n_calls ] ]
            @ surgery "M2" [ data (Gexpr.Lit 0) Z; data (Gexpr.Lit 5) Z ] (b 4 6));
      }
    in
    let registered = Hashtbl.create 8 in
    let register key slots _ _ _ =
      let id =
        match Hashtbl.find_opt registered (key, slots) with
        | Some id -> id
        | None ->
            let id = Hashtbl.length registered + 1 in
            Hashtbl.add registered (key, slots) id;
            id
      in
      [
        { Layer_walk.tag = Unit_keys.id_tag; count = Gexpr.Lit id };
        {
          tag = "qec_toffoli_requests";
          count = Gexpr.Lit (if key = Qec_plan.Unit_gadget "tof" then 1 else 0);
        };
      ]
    in
    let plan =
      Qec_plan.plan
        ~point:[ ("N", 3) ]
        ~arrays:(fun _ _ -> None)
        ~unknown_tables:[] ~timed:[ "tof" ] (file 3) ~register
    in
    check "QEC plan: unit gadgets" (plan.unit_gadgets = [ "cliff"; "tof" ]);
    check "QEC plan: requests summed"
      (List.assoc_opt "qec_toffoli_requests" plan.interpreted.totals.work = Some (Z.of_int 3));
    let keys = Hashtbl.fold (fun (k, _) _ acc -> k :: acc) registered [] in
    check "QEC plan: one unit per data block"
      (List.length (List.filter (( = ) (Qec_plan.Unit_gadget "tof")) keys) = 3);
    check "QEC plan: loose program statements are a segment"
      (List.exists (function Qec_plan.Unit_segment _ -> true | _ -> false) keys);
    (* A gadget addressing its blocks from its data base is keyed by that base:
     called at data base 5 it names the program's block 5, the block a program
     statement names as LogicData[5]. *)
    let rv = Gexpr.Add (Gexpr.Var "rv_database", q) in
    let based =
      {
        (file 1) with
        gadgets =
          [
            gadget "far" [ "q" ]
              (seq (surgery "M3" [ data rv Z; data (Gexpr.Add (rv, Gexpr.Lit 1)) Z ] (b 0 2)));
          ];
        body =
          seq
            ([
               call
                 ~relocation:(Gexpr.Lit 5 :: List.map (fun _ -> Gexpr.Lit 0) (List.tl bases))
                 "far" [ Gexpr.Lit 0 ];
             ]
            @ surgery "M4" [ data (Gexpr.Lit 5) Z; data (Gexpr.Lit 7) Z ] (b 4 6));
      }
    in
    Hashtbl.reset registered;
    ignore
      (Qec_plan.plan
         ~point:[ ("N", 3) ]
         ~arrays:(fun _ _ -> None)
         ~unknown_tables:[] ~timed:[ "far" ] based ~register);
    check "QEC plan: a unit is keyed by its data base"
      (Hashtbl.fold
         (fun (k, slots) _ acc ->
           acc || (k = Qec_plan.Unit_gadget "far" && List.mem (Event_index.Known (Event_index.const 5)) slots))
         registered false)
  end;
  (* An index into an unavailable table is never evaluated, so it keys nothing. *)
  let e =
    Gexpr.Add
      (Gexpr.Var "q", Gexpr.Mod (Gexpr.Arr ("T", Gexpr.Add (Gexpr.Var "i", Gexpr.Var "t")), Gexpr.Lit 2))
  in
  check "unavailable table index" (List.sort compare (Unit_keys.key_vars [ "T" ] e) = [ "q" ]);
  check "available table index" (List.sort compare (Unit_keys.key_vars [] e) = [ "i"; "q"; "t" ]);
  (* A variable in the bound of a known table's maximum is never bound to the
     relocation base; an unknown table's read is withheld unevaluated. *)
  let e = Gexpr.Add (Gexpr.Var "r", Gexpr.TableMax ("S", Gexpr.Add (Gexpr.Var "n", Gexpr.Lit 2))) in
  check "known table bound" (Qec_plan.table_vars [] e = [ "n" ]);
  check "unknown table bound" (Qec_plan.table_vars [ "S" ] e = [])

let () = finish "code layer"

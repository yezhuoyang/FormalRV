open Formalrv_compile
open Gexpr
open Prog
open Event_index
open Prog_events
open Event_services
open Ppm_events
open Qec_events

let require label condition = if not condition then failwith ("source events: " ^ label)

let rejects label f =
  match f () with
  | _ -> failwith ("source events accepted invalid input: " ^ label)
  | exception Invalid_argument _ -> ()

let seq xs = List.fold_left (fun a b -> CSeq (a, b)) CSkip xs
let gadget dname dparams dbody = { dname; dparams; dwidth = Lit 64; dcwidth = Lit 64; dbody }
let file gadgets = { empty_prog_file with fgadgets = gadgets }

let options =
  {
    unknown_tables = [ "T" ];
    unitary_only = false;
    event_limit = 10_000;
    classify = (fun ~stack:_ gate -> if gate = "CCX" then 1 else 0);
  }

let extract ?(options = options) gadgets name arguments =
  extract options ~arrays:(fun _ _ -> None) (file gadgets) ~gadget:name ~arguments

let event ?(reads = [||]) ?(writes = [||]) ?(service = 0) gate quantum =
  { gate; quantum = Array.of_list quantum; reads; writes; service }

(* An independent oracle: the earliest start of each event under its
   dependencies (a shared wire; a record written before it is read; a record
   read or written before it is written again), each event taking its
   service's ticks. Returns the starts and the makespan. *)
let asap (c : contract) (events : event array) =
  let wire = Hashtbl.create 64 and written = Hashtbl.create 64 and read = Hashtbl.create 64 in
  let clock t k = Option.value ~default:0 (Hashtbl.find_opt t k) in
  let finish = ref 0 in
  let starts =
    Array.map
      (fun (e : event) ->
        let r = ref 0 in
        Array.iter (fun q -> r := max !r (clock wire q)) e.quantum;
        Array.iter (fun x -> r := max !r (clock written x)) e.reads;
        Array.iter (fun x -> r := max !r (max (clock written x) (clock read x))) e.writes;
        let f = !r + c.services.(e.service).ticks in
        finish := max !finish f;
        Array.iter (fun q -> Hashtbl.replace wire q f) e.quantum;
        Array.iter (fun x -> Hashtbl.replace read x (max f (clock read x))) e.reads;
        Array.iter
          (fun x ->
            Hashtbl.replace written x f;
            Hashtbl.remove read x)
          e.writes;
        !r)
      events
  in
  (starts, !finish)

let extraction_cases () =
  (* measurement, record guard and an undecided table write *)
  let body =
    seq
      [
        CCCX (Lit 0, Lit 1, Lit 2);
        CMeasure (Lit 2, Add (Var "cb", Lit 3));
        CCif (Add (Var "cb", Lit 3), CX_ (Lit 4));
        CIte (PTestBit (Arr ("T", Var "off"), Lit 0), CCXg (Lit 5, Lit 6), CSkip);
      ]
  in
  let x = extract [ gadget "m" [ "off"; "cb" ] body ] "m" [ Withheld_argument; Record_origin ] in
  require "events in source order"
    (List.map (fun e -> e.gate) (Array.to_list x.events) = [ "CCX"; "M"; "X"; "CX" ]);
  require "origin-relative record"
    (x.relative_records && x.events.(1).writes = [| 3 |] && x.events.(2).reads = [| 3 |]);
  require "table envelope counted" (x.envelopes = 1 && x.guarded_events = 1);
  require "Toffoli class" (x.events.(0).service = 1 && x.events.(1).service = 0);
  let shifted = extract [ gadget "m" [ "off"; "cb" ] body ] "m" [ Value 9; Record_origin ] in
  require "withheld offset does not change the envelope program" (shifted.events = x.events);
  rejects "withheld wire" (fun () ->
      extract [ gadget "m" [ "off" ] (CX_ (Var "off")) ] "m" [ Withheld_argument ]);
  rejects "withheld loop bound" (fun () ->
      extract
        [ gadget "m" [ "off" ] (CForRange ("i", Lit 0, Var "off", CX_ (Lit 0))) ]
        "m" [ Withheld_argument ]);
  rejects "origin on a wire" (fun () ->
      extract [ gadget "m" [ "cb" ] (CX_ (Var "cb")) ] "m" [ Record_origin ]);
  rejects "truncating origin subtraction" (fun () ->
      extract [ gadget "m" [ "cb" ] (CMeasure (Lit 0, Sub (Var "cb", Lit 1))) ] "m" [ Record_origin ]);
  rejects "mixed absolute and relative records" (fun () ->
      extract
        [ gadget "m" [ "cb" ] (seq [ CMeasure (Lit 0, Var "cb"); CMeasure (Lit 1, Lit 7) ]) ]
        "m" [ Record_origin ]);
  rejects "aliased Toffoli" (fun () -> extract [ gadget "m" [] (CCCX (Lit 0, Lit 0, Lit 1)) ] "m" []);
  rejects "controlled call" (fun () ->
      extract [ gadget "m" [] (CCtrl (Lit 0, CCall ("n", [], map_id))); gadget "n" [] (CX_ (Lit 1)) ] "m" []);
  (* CZ is a controlled Z rotation; a controlled CX is a Toffoli *)
  let y =
    extract
      [ gadget "m" [] (seq [ CCtrl (Lit 0, CRz (Lit 1, Lit 0)); CCtrl (Lit 2, CCXg (Lit 3, Lit 4)) ]) ]
      "m" []
  in
  require "CZ and controlled CX"
    (Array.map (fun e -> (e.gate, e.service)) y.events = [| ("CZ", 0); ("CCX", 1) |]);
  (* parity guard reads every addressed record; call placement maps wires *)
  let z =
    extract
      [
        gadget "m" [ "cb" ]
          (seq
             [
               CCifPar ("i", Lit 3, Add (Var "cb", Var "i"), PNonzero (Lit 1), CX_ (Lit 0));
               CCall ("n", [ Lit 2 ], MGen (Add (Var idx_var, Lit 10)));
             ]);
        gadget "n" [ "q" ] (CX_ (Var "q"));
      ]
      "m" [ Record_origin ]
  in
  require "parity reads" (z.events.(0).reads = [| 0; 1; 2 |]);
  require "placed call" (z.events.(1).quantum = [| 12 |] && z.calls = 2);
  (* Bounds over unavailable table cells, which may be any natural. *)
  let iv e = interval ~arrays:(fun _ _ -> None) ~unknown:[ "T" ] [ ("i", Known (const 2)) ] e in
  let cell = Arr ("T", Var "i") in
  require "table bit bounds" (iv (Mod (cell, Lit 4)) = (0, Some 3));
  require "monus of a bounded bit" (iv (Sub (Lit 1, Sub (Lit 1, Mod (cell, Lit 2)))) = (0, Some 1));
  require "unbounded table sum" (iv (Add (cell, Lit 1)) = (1, None));
  require "bit of a table cell past the machine integers"
    (iv (Mod (Div (cell, Pow (Lit 2, Lit 2000)), Lit 2)) = (0, Some 1));
  rejects "unitary mode refuses measurements" (fun () ->
      extract ~options:unitary_options [ gadget "m" [] (CMeasure (Lit 0, Lit 0)) ] "m" [])

let schedule_cases () =
  let c =
    {
      tick_ns = Q.of_int 1000;
      services = [| ideal; { name = "toffoli"; ticks = 2 }; { name = "slow"; ticks = 3 } |];
    }
  in
  validate c;
  rejects "a nonideal service 0" (fun () -> validate { c with services = [| { name = "x"; ticks = 1 } |] });
  rejects "a negative duration" (fun () ->
      validate { c with services = [| ideal; { name = "x"; ticks = -1 } |] });
  (* Two independent Toffolis then a dependent one; a zero-time Clifford between. *)
  let events =
    [|
      event ~service:1 "CCX" [ 0; 1; 2 ];
      event ~service:1 "CCX" [ 3; 4; 5 ];
      event "CX" [ 2; 6 ];
      event ~service:1 "CCX" [ 6; 7; 8 ];
    |]
  in
  require "oracle starts" (asap c events = ([| 0; 0; 2; 2 |], 4));
  (* record hazards: a guard waits for its measurement; a rewrite waits for readers *)
  let recs =
    [|
      event ~service:2 "CCX" [ 0; 1; 2 ];
      event ~writes:[| 0 |] "M" [ 2 ];
      event ~reads:[| 0 |] "X" [ 9 ];
      event ~writes:[| 0 |] "M" [ 8 ];
    |]
  in
  require "record hazards" (fst (asap c recs) = [| 0; 3; 3; 3 |]);
  require "a rewrite waits for an earlier reader"
    (fst (asap c [| event ~service:1 ~reads:[| 0 |] "CCX" [ 9; 1; 2 ]; event ~writes:[| 0 |] "M" [ 8 ] |])
    = [| 0; 2 |])

let ppm_cases () =
  let open Qppm_ast in
  let q i k = { qubit = i; kind = k; reg = Q; sel = None }
  and a i k = { qubit = Lit i; kind = k; reg = Anc; sel = None } in
  let m k = { cidx = Lit k; creg = M } in
  (* A rotation-like block on data a, then a frame on b guarded by its outcome,
     then a measurement of b. The frame must not delay the b measurement. *)
  let block =
    seq_all
      [
        PrepMagic (YPlus, Lit 0);
        MeasP ([ q (Var "x") Z; a 0 Z ], m 0);
        MeasP ([ a 0 X ], m 1);
        Cond (m 0, FrameP [ q (Var "y") Z ]);
        MeasP ([ q (Var "y") Z ], m 2);
        Cond (m 2, MeasP ([ q (Var "x") X ], m 3));
      ]
  in
  let file =
    {
      empty_file with
      gadgets =
        [
          { gname = "blk"; gparams = [ "x"; "y" ]; gbody = block };
          {
            gname = "two";
            gparams = [];
            gbody = App (Call ("blk", [ Lit 0; Lit 1 ], MapId), Call ("blk", [ Lit 2; Lit 3 ], MapId));
          };
          {
            gname = "shifted";
            gparams = [];
            gbody =
              App (Call ("blk", [ Lit 0; Lit 1 ], MapId), Call ("blk", [ Lit 0; Lit 1 ], MapShift (Lit 2)));
          };
        ];
    }
  in
  let c : contract = { tick_ns = Q.of_int 1; services = [| ideal; { name = "ppm"; ticks = 1 } |] } in
  let extract ?skip_guarded g =
    ppm_extract ?skip_guarded ~unknown_tables:[]
      ~arrays:(fun _ _ -> None)
      ~classify:(fun gate -> if gate = "M" || gate = "M1" then 1 else 0)
      file ~gadget:g ~arguments:[]
  in
  let schedule (x : extraction) = snd (asap c x.events) in
  let one =
    ppm_extract ~unknown_tables:[]
      ~arrays:(fun _ _ -> None)
      ~classify:(fun gate -> if gate = "M" || gate = "M1" then 1 else 0)
      file ~gadget:"blk" ~arguments:[ Value 0; Value 1 ]
  in
  let s, makespan = asap c one.events in
  (* m0 [0,1); readout m1 [1,2); m2 on b [0,1) despite the earlier frame on b;
     the guarded m3 on a waits for m2's settled record and for a after m0. *)
  let at0 =
    Array.length
      (Array.of_list
         (List.filter (fun i -> one.events.(i).service = 1 && s.(i) = 0) (List.init (Array.length s) Fun.id)))
  in
  require "frames do not block quantum work" (makespan = 2 && at0 = 2);
  (* the n-th measurement, joint ("M") or single-qubit ("M1") *)
  let index _ n =
    let rec go i k =
      if String.length one.events.(i).gate > 0 && one.events.(i).gate.[0] = 'M' then
        if k = n then i else go (i + 1) (k + 1)
      else go (i + 1) k
    in
    go 0 0
  in
  require "settled record follows its frame inputs" (s.(index "M" 2) = 0 && s.(index "M" 3) = 1);
  require "the guarded measurement reads a settled record" (one.events.(index "M" 3).reads <> [||]);
  let skipped =
    ppm_extract ~skip_guarded:true ~unknown_tables:[]
      ~arrays:(fun _ _ -> None)
      ~classify:(fun gate -> if gate = "M" || gate = "M1" then 1 else 0)
      file ~gadget:"blk" ~arguments:[ Value 0; Value 1 ]
  in
  require "skipping guards removes guarded work" (Array.length skipped.events < Array.length one.events);
  (* fresh ancillas and per-call records: two calls on disjoint data run in parallel *)
  require "fresh ancillas and outcome registers per call" (schedule (extract "two") = 2);
  require "data shifts but ancillas stay local" (schedule (extract "shifted") = 2);
  let x = extract "two" in
  let half = Array.length x.events / 2 in
  require "signatures are invariant under renaming"
    (signature x.events 0 half = signature x.events half (2 * half)
    && signature x.events 0 half = signature one.events 0 half);
  rejects "unprepared ancilla" (fun () ->
      ppm_extract ~unknown_tables:[]
        ~arrays:(fun _ _ -> None)
        ~classify:(fun _ -> 0)
        { empty_file with gadgets = [ { gname = "bad"; gparams = []; gbody = MeasP ([ a 7 X ], m 0) } ] }
        ~gadget:"bad" ~arguments:[]);
  rejects "Clifford frame" (fun () ->
      ppm_extract ~unknown_tables:[]
        ~arrays:(fun _ _ -> None)
        ~classify:(fun _ -> 0)
        { empty_file with gadgets = [ { gname = "bad"; gparams = []; gbody = FrameC [ q (Lit 0) X ] } ] }
        ~gadget:"bad" ~arguments:[])

let template_stream_cases () =
  let open Qppm_ast in
  let q e k = { qubit = e; kind = k; reg = Q; sel = None }
  and a i k = { qubit = Lit i; kind = k; reg = Anc; sel = None } in
  let m k = { cidx = Lit k; creg = M } in
  let v x = Var x in
  (* A Toffoli-like template: one magic preparation, a joint measurement, a
     readout, and a guarded follow-up. Seven events. *)
  let tof =
    seq_all
      [
        PrepMagic (AutoCczState, Lit 0);
        MeasP ([ q (v "a") Z; q (v "b") Z; a 0 Z ], m 0);
        MeasP ([ a 0 X ], m 1);
        Cond (m 0, MeasP ([ a 3 Z ], m 2));
        FrameP [ q (v "c") X ];
      ]
  in
  let cliff =
    seq_all
      [
        PrepMagic (YPlus, Lit 0);
        MeasP ([ q (v "a") Z; a 0 Z ], m 0);
        MeasP ([ a 0 X ], m 1);
        Cond (m 0, FrameP [ q (v "a") Z ]);
      ]
  in
  let seven =
    seq_all [ PrepMagic (TState, Lit 0); MeasP ([ q (v "a") Z; a 0 Z ], m 0); MeasP ([ a 0 X ], m 1) ]
  in
  let call g args = Call (g, List.map (fun n -> Lit n) args, MapId) in
  let file =
    {
      empty_file with
      gadgets =
        [
          { gname = "tof"; gparams = [ "a"; "b"; "c" ]; gbody = tof };
          { gname = "cliff"; gparams = [ "a" ]; gbody = cliff };
          { gname = "seven"; gparams = [ "a" ]; gbody = seven };
          {
            gname = "main";
            gparams = [];
            gbody =
              seq_all
                [
                  call "tof" [ 0; 1; 2 ];
                  call "cliff" [ 2 ];
                  call "tof" [ 2; 3; 4 ];
                  call "seven" [ 4 ];
                  call "cliff" [ 9 ];
                ];
          };
        ];
    }
  in
  let plain g args =
    (ppm_extract ~unknown_tables:[]
       ~arrays:(fun _ _ -> None)
       ~classify:(fun _ -> 0)
       file ~gadget:g
       ~arguments:(List.map (fun n -> Value n) args))
      .events
  in
  let block = plain "tof" [ 0; 1; 2 ] and call7 = plain "seven" [ 0 ] in
  let rule ?(length = Array.length block) () =
    {
      block_start = "prep:AutoCCZ";
      block_length = length;
      block_signature = signature block 0 (Array.length block);
      call_gadgets = [ ("seven", signature call7 0 (Array.length call7)) ];
      timed = (function "M" -> 1 | "M1" -> 2 | "settle" -> 3 | _ -> 0);
      consumer = 4;
      collapse_calls = None;
    }
  in
  let stream ?merge_threshold r =
    template_stream ?merge_threshold r ~extract:(fun ~sink ~on_exit ->
        ignore
          (ppm_extract ~sink ~on_exit ~unknown_tables:[]
             ~arrays:(fun _ _ -> None)
             ~classify:(fun _ -> 0)
             file ~gadget:"main" ~arguments:[]))
  in
  let s = stream (rule ()) in
  require "two blocks, one seven-T call, short runs kept event by event"
    (s.block_templates = 2 && s.call_templates = 1 && s.merged_runs = 0
    && Array.exists (fun e -> e.gate = "M" && e.service = 0) s.stream_events);
  let merged = stream ~merge_threshold:0 (rule ()) in
  let free = List.filter (fun e -> e.gate = "free") (Array.to_list merged.stream_events) in
  (* Each Clifford run splits into its unguarded quantum part (data wire only,
     the returned frame's ancilla dropped) and its classical part. *)
  require "a merged run splits quantum and classical work and drops returned ancillas"
    (List.map (fun e -> e.quantum) free = [ [| 4 |]; [||]; [| 18 |]; [||] ]
    && List.for_all (fun e -> Array.length e.quantum = 0 || Array.length e.reads = 0) free);
  let s = merged in
  let draws = List.filter (fun e -> e.service = 4) (Array.to_list s.stream_events) in
  (* The first template's data are q0 and q1; its frame on q2 is classical. *)
  require "each template draws once, joined to its data wires"
    (List.length draws = 3
    && List.for_all (fun w -> Array.mem w (List.hd draws).quantum) [ 0; 2 ]
    && not (Array.mem 4 (List.hd draws).quantum));
  require "template measurements are timed"
    (Array.exists (fun e -> e.gate = "M" && e.service = 1) s.stream_events
    && Array.exists (fun e -> e.gate = "settle" && e.service = 3) s.stream_events);
  rejects "template instance mismatch" (fun () -> stream (rule ~length:6 ()));
  let collapsed = stream { (rule ()) with collapse_calls = Some 5 } in
  require "a collapsed call is one event of the logical service on its data wires"
    (List.map
       (fun e -> e.quantum)
       (List.filter (fun e -> e.gate = "toffoli") (Array.to_list collapsed.stream_events))
     = [ [| 8 |] ]
    && Array.exists (fun e -> e.gate = "toffoli" && e.service = 5) collapsed.stream_events
    && collapsed.call_templates = 1)

(* A CCZ request on data block 0 (one teleport merge and one ancilla
   readout), a correction merge guarded by that readout, and an unrelated
   Clifford merge. *)
let qec_cases () =
  let open Qec_ast in
  let b lo hi = { lo = Lit lo; hi = Lit hi } in
  let data q k =
    { lfam = "LogicData"; patch = Lit q; logical = Lit 0; lkind = k; bound_depth = 0; lsel = None }
  in
  let anc a k = { (Unit_scope.whole_block "LogicalAncilla" (Lit a)) with lkind = k } in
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
  let extract name syn =
    Stmt
      (Extract
         ( Lit 27,
           Some
             {
               eblk = { fam = name; blk = Lit 0; log = Lit 0 };
               edst = syn;
               eblocks = 2;
               eanc = None;
               eparents = None;
               ephase = None;
               erange = None;
             } ))
  in
  let surgery name t out syn =
    [ merge name t out; extract name syn; Stmt (Split (Some { sblk = name; yields = t })) ]
  in
  let seq xs = List.fold_left (fun a x -> Seq (a, x)) Skip xs in
  let totals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit 0 } in
  let bases =
    List.map
      (fun x -> FIdx x)
      [ "rv_database"; "rv_ancillabase"; "rv_logicalancillabase"; "rv_synbase"; "rv_recbase" ]
  in
  let file body =
    {
      params = [];
      witness = [];
      codes = [];
      merged_decls = [];
      fsurgery = [];
      gadgets =
        [
          {
            gname = "t";
            gformals = (FIdx "q" :: bases) @ [ FFam ("Surface", Lit 8, "LogicData") ];
            gbody = body;
            gtotals = totals;
            grequires = [];
            gmagic_in = [];
          };
        ];
      prog_formals = [];
      prog_q = None;
      prog_c = None;
      prog_anc = None;
      body = Skip;
      ftotals = totals;
    }
  in
  let extract body =
    qec_extract ~unknown_tables:[]
      ~arrays:(fun _ _ -> None)
      ~classify:(fun ~template _ -> if template then 1 else 0)
      (file body)
      (Macro ("t", [ Value 3 ]))
  in
  let body =
    seq
      ([ Stmt (Alloc (ALogical, b 0 3)); Stmt (Magic (MCczState, Lit 1, Some (b 0 3))) ]
      @ surgery "M0" [ data 0 Z; anc 0 Z ] (b 0 2) (b 0 10)
      @ [
          Stmt (Decode (Lit 27, Some (CRec, b 0 2)));
          Stmt (MeasLogical (anc 1 X, b 2 3));
          Stmt (Decode (Lit 1, Some (CRec, b 2 3)));
          Guard ([ SelBits (CRec, b 2 3, 0) ], seq (surgery "M1" [ data 1 Z; data 2 Z ] (b 3 5) (b 10 20)));
        ]
      @ surgery "M2" [ { (data 0 X) with patch = Var "q" }; data 4 X ] (b 5 7) (b 20 30))
  in
  let x = extract body in
  let gates = Array.to_list (Array.map (fun e -> e.gate) x.events) in
  require "QEC events"
    (gates
    = [
        "request";
        "magic:CCZ";
        "merge:Surface:27";
        "decode:27";
        "readout:Surface:1";
        "decode:1";
        "merge:Surface:27";
        "merge:Surface:27";
      ]);
  require "Toffoli request events" (Array.map (fun e -> e.service) x.events = [| 0; 1; 1; 1; 1; 1; 1; 0 |]);
  let e = Array.sub x.events 1 7 in
  require "request waits for the request's data blocks"
    (x.events.(0).quantum = [| 0; 2; 4 |] && Array.mem x.events.(0).writes.(0) e.(0).reads);
  require "state blocks are fresh odd wires"
    (Array.for_all (fun w -> w land 1 = 1) e.(0).quantum && Array.length e.(0).quantum = 3);
  require "data blocks are even wires" (e.(1).quantum.(0) = 0 && e.(6).quantum = [| 6; 8 |]);
  require "decode reads the merge outcome" (Array.mem e.(1).writes.(0) e.(2).reads);
  require "guard reads the settled readout" (Array.mem e.(4).writes.(0) e.(5).reads);
  require "unguarded Clifford reads nothing" (e.(6).reads = [||]);
  let start, _ = asap { tick_ns = Q.of_int 1; services = [| ideal; { name = "t"; ticks = 1 } |] } x.events in
  require "guarded merge waits for the readout's decode" (start.(6) > start.(5));
  (* A known over-approximation, pinned: a request also waits for the blocks of every event
     that reads, through any chain of records, what the events on its state's blocks wrote,
     as far as the unit reaches. The readout's bit stored in a source cell and a readout of
     block 6 under that cell: block 6 (wire 12) joins the request's blocks in this unit, and
     would not if the guarded readout were another unit. *)
  let reach =
    extract
      (seq
         [
           body;
           Stmt (StoreSrc (Qppm_ast.C, Lit 7, SelBits (CRec, b 2 3, 0)));
           Guard ([ SelSrc (Qppm_ast.C, Lit 7) ], Stmt (MeasLogical (data 6 X, b 30 31)));
         ])
  in
  require "a request reaches the readers of a stored outcome within its unit"
    (reach.events.(0).quantum = [| 0; 2; 4; 12 |] && not (Array.mem 12 x.events.(0).quantum));
  (* Placements of source cells. A cell index is read as a sum over the unit's placements:
     the unit is extracted with placement 0 at the base 1000, and the cell's form says where
     it is at any other. A difference of two placements moves; a product of two does not. *)
  let names = Hashtbl.create 8 and needs = ref [] in
  let placed body =
    qec_extract ~record_names:names ~cell_needs:needs ~unknown_tables:[]
      ~arrays:(fun _ _ -> None)
      ~classify:(fun ~template:_ _ -> 0)
      (file Skip)
      (Statements
         ( "run",
           [
             ("a", Known (Event_index.placed 0 1000));
             ("b", Known (Event_index.placed 1 1000));
             ("r", Known (Event_index.rebased 1000));
             ("k", Known (const 3));
           ],
           body ))
  in
  let cell_of (x : extraction) = Hashtbl.find_opt names x.events.(0).writes.(0) in
  let store i = Stmt (StoreSrc (Qppm_ast.C, i, SelSrc (Qppm_ast.C, Lit 0))) in
  require "a cell at a placement plus a number"
    (cell_of (placed (store (Add (Var "a", Add (Var "k", Lit 30)))))
    = Some (Unit_records.Cell (true, [ (0, 1) ], 33)));
  require "a cell at a fixed index"
    (cell_of (placed (store (Add (Var "k", Lit 30)))) = Some (Unit_records.Source (true, false, 33)));
  require "a cell at the difference of two placements, with its need"
    (cell_of (placed (store (Add (Add (Var "b", Lit 98), Sub (Var "a", Add (Var "b", Lit 98))))))
     = Some (Unit_records.Cell (true, [ (0, 1) ], 0))
    && !needs = [ ([ (0, 1); (1, -1) ], -98) ]);
  rejects "a cell at a product of placements" (fun () -> placed (store (Mul (Var "a", Var "b"))));
  rejects "a cell that reads a base of bands" (fun () -> placed (store (Add (Var "r", Lit 1))));
  rejects "unallocated logical ancilla" (fun () -> extract (Stmt (MeasLogical (anc 0 X, b 0 1))));
  rejects "multi-logical block" (fun () ->
      extract (Stmt (MeasLogical ({ (data 0 Z) with logical = Lit 1 }, b 0 1))));
  (* A rotation injects its T states one at a time. *)
  let rot =
    extract
      (Stmt
         (PpmRot
            {
              rneg = false;
              rcommuting = true;
              raxis = [ data 0 Z ];
              rexp = Lit 3;
              rmagic = Lit 2;
              ranc = b 0 1;
              rbits = b 0 1;
              rrounds = Lit 27;
            }))
  in
  require "rotation steps"
    (Array.map (fun e -> e.gate) rot.events
    = [| "magic:T"; "merge:Surface:27"; "decode:27"; "magic:T"; "merge:Surface:27"; "decode:27" |]);
  require "adaptive rotation" (Array.mem rot.events.(2).writes.(0) rot.events.(4).reads);
  rejects "unsupported surgery" (fun () ->
      extract (Stmt (CondMerge ([ SelSeam ], [ data 0 Z ], [ data 1 Z ]))));
  (* A bit far above a known constant is 0, and the constant is its own remainder. *)
  let far =
    ForRange
      ( "k",
        Lit 0,
        Mod (Div (Var "q", Pow (Lit 2, Lit 100)), Add (Pow (Lit 2, Lit 90), Lit 0)),
        Stmt (MeasLogical (data 0 X, b 0 1)) )
  in
  require "far bit" ((extract far).events = [||]);
  require "own remainder"
    (Array.length
       (extract
          (ForRange ("k", Lit 0, Mod (Var "q", Pow (Lit 2, Lit 90)), Stmt (MeasLogical (data 0 X, b 0 1)))))
         .events
    = 3);
  (* A bit of an unavailable input bounds a loop by one trip, reserved as taken. *)
  let bit = ForRange ("k", Lit 0, Mod (Div (Var "q", Lit 2), Lit 2), Stmt (MeasLogical (data 0 X, b 0 1))) in
  let hidden =
    qec_extract ~unknown_tables:[]
      ~arrays:(fun _ _ -> None)
      ~classify:(fun ~template:_ _ -> 0)
      (file bit)
      (Macro ("t", [ Withheld_argument ]))
  in
  require "unavailable bit reserved" (Array.map (fun e -> e.gate) hidden.events = [| "readout:Surface:1" |]);
  rejects "unbounded unavailable loop" (fun () ->
      qec_extract ~unknown_tables:[]
        ~arrays:(fun _ _ -> None)
        ~classify:(fun ~template:_ _ -> 0)
        (file (ForRange ("k", Lit 0, Var "q", Stmt (MeasLogical (data 0 X, b 0 1)))))
        (Macro ("t", [ Withheld_argument ])));
  rejects "source arity" (fun () ->
      qec_extract ~unknown_tables:[]
        ~arrays:(fun _ _ -> None)
        ~classify:(fun ~template:_ _ -> 0)
        (file Skip)
        (Macro ("t", [])));
  (* Covering statements (docs/design/COVER_ACCESS_PROPOSAL.md): a fresh block of a declared
     code laid over logical X rows of a block with several logical qubits. Blocks are whole
     wires, as the stage walk reads them: family Data, two blocks of six logical qubits. *)
  let chain = lanc_of "Chain4Zd2" in
  let cover k = block_factor chain (Lit k) in
  let row ?(block = 0) l =
    { lfam = "Data"; patch = Lit block; logical = l; lkind = Qppm_ast.X; bound_depth = 0; lsel = None }
  in
  let fresh k =
    [
      Stmt (Alloc (ALogicalOf "Chain4Zd2", b k (k + 1)));
      Stmt (PrepState (PSPlus, PFreshOf ("Chain4Zd2", b k (k + 1))));
    ]
  in
  let rounds fam block r =
    Stmt
      (Extract
         ( Lit r,
           Some
             {
               eblk = { fam; blk = Lit block; log = Lit 0 };
               edst = b 0 1;
               eblocks = 1;
               eanc = None;
               eparents = None;
               ephase = None;
               erange = None;
             } ))
  in
  let listed k rows =
    Stmt (Transversal { tgate = "CX"; tblocks = cover_operands (cover k) Qppm_ast.X rows })
  in
  let toy body =
    {
      (file body) with
      gadgets =
        [
          {
            gname = "t";
            gbody = body;
            gtotals = totals;
            grequires = [];
            gmagic_in = [];
            gformals =
              (FIdx "q" :: bases) @ [ FFam ("Toy", Lit 2, "Data"); FFam ("Rep", Lit 4, "LogicalAncilla") ];
          };
        ];
    }
  in
  (* An extraction or a readout is its rounds long, anything else takes no time. *)
  let rounds_of gate =
    match String.split_on_char ':' gate with
    | [ ("extract" | "merge" | "readout"); _; r ] -> int_of_string r
    | _ -> 0
  in
  let walk ?(intern_data = true) body =
    qec_extract ~intern_data ~unknown_tables:[ "T" ]
      ~arrays:(fun _ _ -> None)
      ~classify:(fun ~template:_ gate -> rounds_of gate)
      (toy body)
      (Macro ("t", [ Value 3 ]))
  in
  let clock =
    {
      tick_ns = Q.of_int 1;
      services = Array.init 8 (fun i -> if i = 0 then ideal else { name = "r"; ticks = i });
    }
  in
  let x =
    walk
      (seq
         (fresh 0
         @ [
             listed 0 [ row (Lit 0); row (Lit 4) ];
             rounds chain 0 2;
             rounds "Data" 0 2;
             Stmt (MeasLogical ({ (cover 0) with lkind = Qppm_ast.X }, b 0 4));
             Stmt (Decode (Lit 1, Some (CRec, b 0 4)));
           ]))
  in
  require "a cover over listed rows: its events, named after the codes of their blocks"
    (Array.to_list (Array.map (fun e -> e.gate) x.events)
    = [
        "prep"; "transversal:Toy:0"; "extract:Chain4Zd2:2"; "extract:Toy:2"; "readout:Chain4Zd2:1"; "decode:1";
      ]);
  let c = x.events.(0).quantum.(0) in
  require "a fresh block of a declared code is one ancilla wire from its preparation to its readout"
    (c land 1 = 1
    && x.events.(0).quantum = [| c |] && x.events.(2).quantum = [| c |] && x.events.(4).quantum = [| c |]);
  require "the cover holds the covered block once, whatever the number of rows"
    (x.events.(1).quantum = [| 0; c |] && x.events.(3).quantum = [| 0 |]);
  require "the cover's rounds and the block's run together"
    (fst (asap clock x.events) = [| 0; 0; 0; 0; 2; 3 |]);
  (* The dependency a cover adds: a second cover over another row of the block waits for the
     block's rounds; over a row of another block it does not. *)
  let second block =
    walk
      (seq
         (fresh 0
         @ [ listed 0 [ row (Lit 0) ]; rounds "Data" 0 4 ]
         @ fresh 1
         @ [ listed 1 [ row ~block (Lit 3) ]; rounds chain 1 3 ]))
  in
  require "two covers on one block are ordered" (fst (asap clock (second 0).events) = [| 0; 0; 0; 0; 4; 4 |]);
  require "covers on two blocks are not" (fst (asap clock (second 1).events) = [| 0; 0; 0; 0; 0; 0 |]);
  (* The family form: the cover is laid over the union of the rows whatever the word selects. *)
  let fan ?(lo = 0) mask =
    {
      fbinder = "v";
      flo = Lit lo;
      fhi = Lit 3;
      fmask = mask;
      ffactor = row (Mul (Lit 2, Var "v"));
      finput = false;
      fsrc = None;
      frec = None;
    }
  in
  let family ?(guard = []) f =
    walk
      (seq (fresh 0 @ [ Guard (guard, Stmt (TransversalFan { ugate = "CX"; ucover = cover 0; ufan = f })) ]))
  in
  let word = Mod (Div (Arr ("T", Lit 0), Pow (Lit 2, Var "v")), Lit 2) in
  let unavailable = family (fan word) and none = family (fan (Lit 0)) in
  require "a family under an unavailable table word is one layer on the cover and the block"
    (Array.map (fun e -> e.gate) unavailable.events = [| "prep"; "transversal:Toy:0" |]
    && Array.length unavailable.events.(1).quantum = 2
    && unavailable.events.(1).quantum.(0) = 0);
  require "a family whose word selects no row still holds the block" (none.events = unavailable.events);
  require "a family without members is the cover alone"
    (Array.length (family (fan ~lo:3 word)).events.(1).quantum = 1);
  require "a family under a guard reads the guard's record"
    (Array.length (family ~guard:[ SelSrc (Qppm_ast.C, Lit 5) ] (fan word)).events.(1).reads = 1
    && unavailable.events.(1).reads = [||]);
  rejects "a covering family with an input mask" (fun () ->
      family { (fan word) with finput = true; fsrc = Some (Lit 0) });
  rejects "a covering family with a record mask" (fun () -> family { (fan word) with frec = Some (Lit 0) });
  rejects "a guarded merge is still refused beside a cover" (fun () ->
      walk
        (seq
           (fresh 0
           @ [ listed 0 [ row (Lit 0) ]; Stmt (CondMerge ([ SelSeam ], [ row (Lit 0) ], [ row (Lit 1) ])) ])));
  (* Without whole-block wires a fresh block of a declared code is an ancilla all the same, and
     a row of a block with several logical qubits is refused. *)
  require "a fresh block of a declared code without whole-block wires"
    (Array.map
       (fun e -> e.gate)
       (walk ~intern_data:false
          (seq (fresh 0 @ [ Stmt (MeasLogical ({ (cover 0) with lkind = Qppm_ast.X }, b 0 4)) ])))
         .events
    = [| "prep"; "readout:Chain4Zd2:1" |]);
  rejects "a fresh block of a declared code before its alloc" (fun () ->
      walk ~intern_data:false (Stmt (MeasLogical ({ (cover 0) with lkind = Qppm_ast.X }, b 0 4))));
  rejects "a second logical qubit of a fresh block" (fun () ->
      walk
        (seq
           (fresh 0 @ [ Stmt (MeasLogical ({ (cover 0) with lkind = Qppm_ast.X; logical = Lit 1 }, b 0 4)) ])));
  rejects "a cover over a row without whole-block wires" (fun () ->
      walk ~intern_data:false (seq (fresh 0 @ [ listed 0 [ row (Lit 4) ] ])))

let () =
  extraction_cases ();
  schedule_cases ();
  ppm_cases ();
  template_stream_cases ();
  qec_cases ();
  print_endline "source events: extraction envelopes, record hazards and the earliest-start oracle passed"

(* Malformed `.qec` files the staged compiler must refuse: a surgery without one of its steps, bands of the wrong
   width, splits that name another seam, states delivered outside their blocks, contracts that do not match a request.
   Each is one change of a file that compiles. *)
open Formalrv_compile
open Gexpr
open Qec_ast

let accepted = ref 0
and refused = ref 0

let accept name ?machine file =
  match Sys_statevector.refusal ?machine file with
  | None -> incr accepted
  | Some why -> failwith (name ^ " was refused: " ^ why)

let refuse name ?machine file =
  match Sys_statevector.refusal ?machine file with
  | None -> failwith (name ^ " was accepted")
  | Some _ -> incr refused

let lower code text = (Rules1.compile code (Qppm_parse.parse_file text)).file

let rec change f = function
  | Stmt s -> f s
  | Seq (a, b) -> Seq (change f a, change f b)
  | ForRange (v, lo, hi, p) -> ForRange (v, lo, hi, change f p)
  | Guard (s, p) -> Guard (s, change f p)
  | p -> p

let band lo hi = { lo = Lit lo; hi = Lit hi }
let longer by (b : band) = { b with hi = fold (if by < 0 then Sub (b.hi, Lit (-by)) else Add (b.hi, Lit by)) }

(* --- the steps and bands of one measurement --- *)

let () =
  let file = lower Code.steane "code steane d=3\nprogram[q: 2, c: 1]:\n  measure Z data[0] -> c[0]\n" in
  accept "a measurement" file;
  accept "a measurement read back from its text" (Qec_text_input.parse (Qec_print.render file));
  accept "a measurement in a loop" { file with body = ForRange ("i", Lit 0, Lit 2, file.body) };
  let refuse_change name f =
    let body = change f file.body in
    if body = file.body then failwith (name ^ ": the file does not change");
    refuse name { file with body }
  in
  refuse_change "no parent extraction" (function
    | Extract _ | Decode (_, Some (CSyn, _)) -> Skip
    | s -> Stmt s);
  refuse_change "no decoding of the seam" (function Decode (_, Some (CRec, _)) -> Skip | s -> Stmt s);
  refuse_change "too few decoded rounds" (function
    | Decode (_, Some (CRec, b)) -> Stmt (Decode (Lit 1, Some (CRec, b)))
    | s -> Stmt s);
  refuse_change "no split" (function Split _ -> Skip | s -> Stmt s);
  refuse_change "two splits" (function Split _ as s -> Seq (Stmt s, Stmt s) | s -> Stmt s);
  refuse_change "an extraction under a guard of its own" (function
    | Extract _ as s -> Guard ([], Stmt s)
    | s -> Stmt s);
  refuse_change "no preparation of the seam ancilla" (function PrepPlus _ -> Skip | s -> Stmt s);
  refuse_change "a seam ancilla prepared twice" (function
    | PrepPlus _ as s -> Seq (Stmt s, Stmt s)
    | s -> Stmt s);
  refuse_change "a measurement without its descriptor" (function
    | MergeOp (t, _) -> Stmt (MergeOp (t, None))
    | s -> Stmt s);
  refuse_change "a batch of measurements without descriptors" (function
    | MergeOp (t, _) -> Stmt (MergeBatch ([ t ], None))
    | s -> Stmt s);
  let merged name f =
    refuse_change name (function MergeOp (t, Some m) -> Stmt (MergeOp (t, Some (f m))) | s -> Stmt s)
  in
  List.iter
    (fun by ->
      let name what = Printf.sprintf "%s of the wrong width (%+d)" what by in
      merged (name "the check ancillas") (fun m -> { m with mcheck_anc = longer by m.mcheck_anc });
      merged (name "the records of the seam") (fun m -> { m with mout = longer by m.mout });
      let extraction what f =
        refuse_change (name what) (function
          | Extract (r, Some e) -> Stmt (Extract (r, Some (f e)))
          | s -> Stmt s)
      in
      extraction "the syndrome" (fun e -> { e with edst = longer by e.edst });
      extraction "the ancillas of the extraction" (fun e -> { e with eanc = Option.map (longer by) e.eanc }))
    [ -1; 1 ];
  merged "a seam ancilla of two qubits" (fun m -> { m with manc = longer 1 m.manc });
  let split name f =
    refuse_change ("a split of " ^ name) (function
      | Split (Some s) -> Stmt (Split (Some (f s)))
      | s -> Stmt s)
  in
  split "another seam" (fun s -> { s with sblk = "Other" });
  split "no operand" (fun s -> { s with yields = [] });
  split "an operand twice" (fun s -> { s with yields = s.yields @ s.yields });
  List.iter
    (fun (name, f) -> split name (fun s -> { s with yields = List.map f s.yields }))
    [
      ("another block", fun (f : lfactor) -> { f with patch = Lit 1 });
      ("another axis", fun f -> { f with lkind = X });
      ("another family", fun f -> { f with lfam = "LogicalAncilla" });
    ];
  let gadget body : gadget =
    {
      gname = "part";
      gformals = file.prog_formals;
      grequires = [];
      gmagic_in = [];
      gbody = body;
      gtotals = file.ftotals;
    }
  in
  accept "a measurement in a gadget" { file with gadgets = [ gadget file.body ] };
  refuse "a gadget without its split"
    { file with gadgets = [ gadget (change (function Split _ -> Skip | s -> Stmt s) file.body) ] }

(* --- allocations and delivered states --- *)

let () =
  let code = Code.steane in
  let program blocks body : qec_file =
    {
      params = [];
      witness = [];
      codes = [ code ];
      fsurgery = [];
      merged_decls = [];
      gadgets = [];
      prog_formals = [ FFam (code.name, Lit 0, "LogicData"); FFam (code.name, Lit blocks, "LogicalAncilla") ];
      prog_q = Some (Lit 0);
      prog_c = Some (Lit 0);
      prog_anc = Some (Lit 0);
      body = seq_all body;
      ftotals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit blocks };
    }
  in
  let alloc lo hi = Stmt (Alloc (ALogical, band lo hi)) in
  let deliver state count lo hi = Stmt (Magic (state, Lit count, Some (band lo hi))) in
  accept "two T states" (program 2 [ alloc 0 2; deliver MTState 2 0 2 ]);
  accept "two CCZ states" (program 6 [ alloc 0 6; deliver MCczState 2 0 6 ]);
  accept "T states inside a longer allocation" (program 6 [ alloc 0 6; deliver MTState 2 1 3 ]);
  List.iter
    (fun (name, file) -> refuse name file)
    [
      ("T states past their allocation", program 2 [ alloc 0 1; deliver MTState 2 0 2 ]);
      ("a CCZ state past its allocation", program 3 [ alloc 0 1; deliver MCczState 1 0 3 ]);
      ("a CCZ state on the next allocation", program 20 [ alloc 0 1; alloc 1 20; deliver MCczState 1 0 3 ]);
      ("two T states on one block", program 2 [ alloc 0 2; deliver MTState 2 0 1 ]);
      ("one T state on two blocks", program 2 [ alloc 0 2; deliver MTState 1 0 2 ]);
      ("a CCZ state on one block", program 3 [ alloc 0 3; deliver MCczState 1 0 1 ]);
      ("a state in no block", program 1 [ alloc 0 0; Stmt (PrepState (PSYPlus, PFresh (band 0 1))) ]);
      ( "a preparation past its allocation",
        program 0
          [ Stmt (Alloc (APhys, band 0 1)); Stmt (Alloc (APhys, band 10 11)); Stmt (PrepPlus (band 0 2)) ] );
      ("a request for a region", program 0 [ Stmt (Request (RCells [ (Lit 0, Lit 1) ])) ]);
      ("a release of no region", program 0 [ Stmt Release ]);
      ( "an extraction of an unallocated block",
        program 1
          [
            Stmt
              (Extract
                 ( Lit 1,
                   Some
                     {
                       eblk = { fam = "LogicalAncilla"; blk = Lit 0; log = Lit 0 };
                       eblocks = 1;
                       edst = band 0 6;
                       eanc = Some (band 0 6);
                       eparents = None;
                       ephase = None;
                       erange = None;
                     } ));
          ] );
    ];

  (* the factory a request is served by *)
  let machine ?(hold = 135000) ?(workspace = 1) ?(latency = 1000) outputs =
    Sys_statevector.machine_text ~hold
      [
        Printf.sprintf
          "spec factory:\n\
          \  resource { output_qubits: %d total, workspace_qubits: %d total, latency: %d ns, gates: 0 total, \
           decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }\n"
          outputs workspace latency;
      ]
  in
  refuse "a decoder without records" (program 0 [ Stmt (Decode (Lit 1, None)) ]);

  let t = program 1 [ alloc 0 1; deliver MTState 1 0 1 ]
  and ccz = program 3 [ alloc 0 3; deliver MCczState 1 0 3 ] in
  accept "a T state from its factory" ~machine:(machine 7) t;
  accept "a CCZ state from its factory" ~machine:(machine 21) ccz;
  List.iter
    (fun wrong ->
      refuse "a T state from a factory of another width" ~machine:(machine (7 + wrong)) t;
      refuse "a CCZ state from a factory of another width" ~machine:(machine (21 + wrong)) ccz)
    [ -7; -1; 1 ];
  refuse "a factory without workspace" ~machine:(machine ~workspace:0 7) t;
  refuse "a factory without latency" ~machine:(machine ~latency:0 7) t;
  refuse "a machine that holds a state for less than its factory's latency"
    ~machine:(machine ~hold:100 ~latency:500 7) t;
  let both = program 4 [ alloc 0 4; deliver MTState 1 0 1; deliver MCczState 1 1 4 ] in
  List.iter
    (fun outputs -> refuse "T and CCZ states from one factory" ~machine:(machine outputs) both)
    [ 7; 21 ];
  Printf.printf "refusals of the staged compiler: %d malformed files refused, %d variants accepted\n" !refused
    !accepted

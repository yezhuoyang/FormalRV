(* Executable language boundaries, not paper protocol implementations. Keep the
   positive controls when extending the currently refused capabilities. *)
open Formalrv_compile
open Qec_ast
open Gexpr
open Test_support

let checks = ref 0

let check label ok =
  if not ok then failwith ("QEC protocol capability: " ^ label);
  incr checks

let replace old next text =
  let n = String.length old in
  let rec go i =
    if i + n > String.length text then failwith ("missing test input: " ^ old)
    else if String.sub text i n = old then
      String.sub text 0 i ^ next ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1)
  in
  go 0

let parse_refused label diagnostic text =
  match Qec_text_input.parse text with
  | _ -> failwith (label ^ " unexpectedly parsed; review the capability report")
  | exception Qec_text_operands.Error message -> check (label ^ ": " ^ message) (contains message diagnostic)

let compiles label file = check label (Sys_statevector.refusal file = None)

let lower_refused label diagnostic file =
  match Sys_statevector.refusal file with
  | None -> failwith (label ^ " unexpectedly compiled; review the capability report")
  | Some message -> check (label ^ ": " ^ message) (contains message diagnostic)

let empty code =
  {
    params = [];
    witness = [];
    codes = [ code ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [];
    prog_formals = [ FFam (code.Code.name, Lit 1, "LogicData") ];
    prog_q = Some (Lit 1);
    prog_c = Some (Lit 0);
    prog_anc = Some (Lit 0);
    body = Skip;
    ftotals = { t_qubits = Lit 1; t_bits = Lit 0; t_anc = Lit 0 };
  }

let roundtrip file = Qec_text_input.parse (Qec_print.render file)

let parity code kinds =
  let source =
    {
      Qppm_ast.empty_file with
      prog_qubits = Some (Lit (List.length kinds));
      prog_bits = Some (Lit 1);
      prog_body =
        Some
          (Qppm_ast.MeasP
             ( List.mapi (fun i kind -> { Qppm_ast.qubit = Lit i; kind; reg = Qppm_ast.Q; sel = None }) kinds,
               { Qppm_ast.creg = Qppm_ast.C; cidx = Lit 0 } ));
    }
  in
  let generated = Rules1.compile code source in
  check "homogeneous source accepted by R1" (generated.refusals = []);
  roundtrip generated.file

let rec statements = function
  | Skip | Call _ -> []
  | Stmt s -> [ s ]
  | Seq (a, b) -> statements a @ statements b
  | ForRange (_, _, _, p) | Guard (_, p) -> statements p

let rec map_statements f = function
  | Stmt s -> Stmt (f s)
  | Seq (a, b) -> Seq (map_statements f a, map_statements f b)
  | ForRange (v, lo, hi, p) -> ForRange (v, lo, hi, map_statements f p)
  | Guard (g, p) -> Guard (g, map_statements f p)
  | p -> p

let () =
  let surface = Code.rotated_surface 3 and steane = Code.steane in
  let input = empty surface in
  let hetero =
    {
      input with
      codes = [ surface; steane ];
      prog_formals = [ FFam (surface.name, Lit 1, "LogicData"); FFam (steane.name, Lit 1, "Store") ];
    }
  in
  let parsed = roundtrip hetero in
  check "multiple code declarations and typed families survive text roundtrip"
    (parsed.codes = hetero.codes && parsed.prog_formals = hetero.prog_formals);
  lower_refused "heterogeneous file must declare the combined capacity" "sum of typed family extents" parsed;
  let same_code =
    {
      input with
      prog_formals = [ FFam (surface.name, Lit 1, "LogicData"); FFam (surface.name, Lit 1, "Store") ];
    }
  in
  lower_refused "two data families need the combined capacity" "sum of typed family extents"
    (roundtrip same_code);
  let syndrome = { lo = Lit 0; hi = Lit (Code.check_count surface) } in
  let storage =
    {
      input with
      prog_anc = Some syndrome.hi;
      ftotals = { input.ftotals with t_anc = syndrome.hi; t_bits = syndrome.hi };
      body =
        seq_all
          [
            Stmt
              (Extract
                 ( Lit 1,
                   Some
                     {
                       eblk = { fam = "LogicData"; blk = Lit 0; log = Lit 0 };
                       edst = syndrome;
                       eblocks = 1;
                       eanc = Some syndrome;
                       eparents = None;
                       ephase = None;
                       erange = None;
                     } ));
            Stmt (Decode (Lit 1, Some (CSyn, syndrome)));
          ];
    }
  in
  compiles "one round of extraction of a stored block" (roundtrip storage);
  let storage_text = Qec_print.render storage in
  parse_refused "source cannot select a subset of stabilizer checks" "trailing text after QEC address"
    (replace " rounds=1 using" " checks=inner rounds=1 using" storage_text);
  (* |0>, |+> and |Y+> are prepared on a fresh
     logical ancilla or on an existing logical qubit. *)
  let zero_text = replace "  skip" "  prepare |0> -> LogicalAncilla[0,1)" (Qec_print.render input) in
  let zero = Qec_text_input.parse zero_text in
  check "encoded zero preparation is a source instruction and round-trips"
    (Qec_print.render zero = zero_text
    && List.exists (function PrepState (PSZero, PFresh _) -> true | _ -> false) (statements zero.body));
  parse_refused "an unknown prepared state is not a source instruction" "unsupported QEC instruction"
    (replace "  skip" "  prepare |-> -> LogicalAncilla[0,1)" (Qec_print.render input));
  let homogeneous = parity surface [ Qppm_ast.X; Qppm_ast.Z ] in
  compiles "canonical surgery in one code, from its text" homogeneous;
  let text = Qec_print.render homogeneous in
  let target, merged =
    List.find_map (function MergeOp (t, Some m) -> Some (t, m) | _ -> None) (statements homogeneous.body)
    |> Option.get
  in
  let mixed_target =
    List.mapi (fun i f -> if i = 1 then { f with lfam = "Store"; patch = Lit 0 } else f) target
  in
  let mixed =
    {
      homogeneous with
      codes = [ surface; steane ];
      prog_formals = homogeneous.prog_formals @ [ FFam (steane.name, Lit 1, "Store") ];
      body =
        map_statements
          (function MergeOp (_, Some m) -> MergeOp (mixed_target, Some m) | s -> s)
          homogeneous.body;
    }
  in
  parse_refused "canonical merge cannot combine two code types"
    "merge operand code differs from its template base" (Qec_print.render mixed);
  parse_refused "canonical descriptor cannot be a custom ancilla graph"
    "unsupported canonical product specification"
    (replace "ancillas=1 checks=" "ancillas=2 checks=" text);
  let changed_split =
    {
      homogeneous with
      body =
        map_statements
          (function
            | Split (Some s) ->
                Split (Some { s with yields = List.map (fun f -> { f with patch = Lit 2 }) s.yields })
            | s -> s)
          homogeneous.body;
    }
  in
  parse_refused "split cannot introduce new destination blocks"
    "split does not return the active merge's exact operands" (Qec_print.render changed_split);
  let changed_rounds =
    {
      homogeneous with
      body =
        map_statements
          (function Extract (_, Some s) when s.eblk.fam = merged.mname -> Extract (Lit 1, Some s) | s -> s)
          homogeneous.body;
    }
    |> roundtrip
  in
  lower_refused "surgery cannot choose its own round count independently of code.d"
    "canonical surgery requires parent extraction" changed_rounds;
  let packed : Code.block =
    {
      name = "FourTwoTwo";
      n = 4;
      k = 2;
      d = 2;
      stabs = List.map Code.oper_of_word [ "XXXX"; "ZZZZ" ];
      log_x = List.map Code.oper_of_word [ "XXII"; "XIXI" ];
      log_z = List.map Code.oper_of_word [ "ZIZI"; "ZZII" ];
      phases = [];
      tgates = [];
    }
  in
  check "packed positive control is a well-formed stabilizer code" (Code.check_wf packed).wf_ok;
  let packed_parity = parity packed [ Qppm_ast.X; Qppm_ast.Z ] in
  let packed_target =
    List.find_map (function MergeOp (t, _) -> Some t | _ -> None) (statements packed_parity.body)
    |> Option.get
  in
  check "two logical factors may address the same packed block"
    (List.map (fun f -> (f.patch, f.logical)) packed_target = [ (Lit 0, Lit 0); (Lit 0, Lit 1) ]);
  compiles "canonical parity of two qubits of one block" packed_parity;
  if Array.length Sys.argv = 2 then
    Artifact_io.write_file (Filename.concat Sys.argv.(1) "heterogeneous.qec") (Qec_print.render hetero);
  Printf.printf "QEC protocol capabilities: %d checks passed; no paper protocol or formal proof claimed\n"
    !checks

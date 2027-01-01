open Formalrv_compile
open Gexpr
open Qec_ast
open Qec_shift

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let offsets =
  [
    Add (Lit 11, Mul (Var "u", Lit 3));
    Add (Lit 23, Mul (Var "u", Lit 5));
    Add (Lit 37, Mul (Var "u", Lit 7));
    Add (Lit 53, Mul (Var "u", Lit 11));
  ]

let relocate above p =
  match offsets with
  | [ physical; logical; syndrome; record ] ->
      p |> shift_syn syndrome above |> shift_anc physical |> shift_lanc logical above
      |> shift_rec record above
  | _ -> assert false

let controls () =
  let band = { lo = Var "a"; hi = Add (Var "a", Lit 2) } in
  let factor depth : lfactor =
    {
      lfam = "LogicalAncilla";
      patch = Var "p";
      logical = Lit 0;
      lkind = Qppm_ast.Z;
      bound_depth = depth;
      lsel = None;
    }
  in
  let factors = [ factor 0; factor 1; factor 2; factor 3 ] in
  let selectors =
    [
      SelBits (CRec, band, 0);
      SelBits (CRec, band, 2);
      SelBits (CSyn, band, 1);
      SelBits (CSyn, band, 3);
      SelSeam;
    ]
  in
  let merged =
    {
      mty = "m";
      mname = "block";
      manc = band;
      mcheck_anc = band;
      mout = band;
      mcommuting = true;
      mfan = None;
    }
  in
  let extraction =
    {
      eblk = { fam = "block"; blk = Lit 0; log = Lit 0 };
      edst = band;
      eblocks = 4;
      eanc = Some band;
      eparents = Some factors;
      ephase = None;
      erange = None;
    }
  in
  let rotation =
    PpmRot
      {
        rneg = true;
        rcommuting = true;
        raxis = factors;
        rexp = Var "e";
        rmagic = Var "m";
        ranc = band;
        rbits = band;
        rrounds = Lit 3;
      }
  in
  let statements =
    [
      Alloc (APhys, band);
      Alloc (ALogical, band);
      PrepPlus band;
      PrepState (PSYPlus, PFresh band);
      Magic (MTState, Lit 1, Some band);
      Magic (MCczState, Lit 1, None);
      MergeOp (factors, Some merged);
      MergeOp (factors, None);
      CondMerge (selectors, factors, List.rev factors);
      MergeBatch ([ factors; List.rev factors ], None);
      Extract (Lit 3, Some extraction);
      Extract (Lit 1, None);
      Decode (Lit 3, Some (CSyn, band));
      Decode (Lit 3, Some (CRec, band));
      Decode (Lit 3, None);
      Split (Some { sblk = "block"; yields = factors });
      Split None;
      Frame factors;
      CondFrame (selectors, factors);
      MeasLogical (factor 2, band);
      rotation;
      Request (RRect (Lit 0, Lit 0, Lit 1));
      Release;
    ]
  in
  let nested =
    ForRange
      ( "i",
        Var "lo",
        Var "hi",
        Guard (selectors, List.fold_right (fun s p -> Seq (Stmt s, p)) statements Skip) )
  in
  nested :: List.init 10 (fun length -> Call ("g", List.init length (fun i -> Lit i)))

let () =
  if Array.length Sys.argv <> 3 then failwith "usage: program_relocation fixture-directory output.lean";
  let root = Sys.argv.(1) and output = Sys.argv.(2) in
  let examples =
    [
      ("ScopedLoopParents.qppm", "steane", 3);
      ("GuardNestedChoice.qppm", "surface", 1);
      ("CallReturn.qppm", "surface", 1);
    ]
  in
  let programs =
    List.concat_map
      (fun (name, code, distance) ->
        let source = Qppm_parse.parse_file (read (Filename.concat root name)) in
        let compiled = Rules1.compile (Code.of_name code distance) source in
        compiled.file.body :: List.map (fun g -> g.gbody) compiled.file.gadgets)
      examples
  in
  let samples =
    List.concat_map (fun p -> List.init 3 (fun above -> (above, p, relocate above p))) (programs @ controls ())
  in
  let b = Buffer.create 32768 in
  Buffer.add_string b
    "import FormalRV.QParamQEC.Syntax\n\n\
     /-!\n\
     # Program relocation outputs\n\n\
     Actual production relocation outputs.\n\
     The first cases compile saved QPPM examples; remaining controls cover every statement form,\n\
     selectors from different origins, and short/full call argument lists. No loops are expanded.\n\
     -/\n\n\
     namespace FormalRV.CompilerExportTests.ProgramRelocationFixture\n\n";
  Buffer.add_string b "def offsets : List FormalRV.QEC.Parametric.IdxExpr := ";
  Lean_export.list Lean_export.idx offsets b;
  List.iteri
    (fun i (above, before, after) ->
      Printf.bprintf b
        "\n\ndef sample%d : Nat × FormalRV.QParamQEC.Syntax.Prog × FormalRV.QParamQEC.Syntax.Prog := " i;
      Lean_export.tuple
        [ Lean_export.nat above; Lean_export.target_prog before; Lean_export.target_prog after ]
        b)
    samples;
  Buffer.add_string b
    "\n\ndef samples : List (Nat × FormalRV.QParamQEC.Syntax.Prog × FormalRV.QParamQEC.Syntax.Prog) := [";
  Buffer.add_string b (String.concat ", " (List.mapi (fun i _ -> "sample" ^ string_of_int i) samples));
  Buffer.add_char b ']';
  Buffer.add_string b "\n\nend FormalRV.CompilerExportTests.ProgramRelocationFixture\n";
  let channel = open_out_bin output in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel (Buffer.contents b));
  Printf.printf "production relocation: %d symbolic AST cases exported\n" (List.length samples)

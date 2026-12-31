(** Serialize the actual OCaml syntax trees as Lean data. This module does not compile, normalize,
    instantiate, inline, or validate a quantum program. The exporter and its association of raw text with a
    tree remain trusted until an independently checked reader/renderer establishes that boundary. *)

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

type doc = Buffer.t -> unit

let text s b = Buffer.add_string b s

let nat n =
  if n < 0 then refuse "negative OCaml integer %d has no natural-number Lean image" n;
  text (string_of_int n)

let boolean = function true -> text "true" | false -> text "false"

(* Lean strings are Unicode. Preserve valid UTF-8 bytes and reject malformed
   input, rather than replacing bytes with different characters. *)
let valid_utf8 s =
  let len = String.length s in
  let byte i = Char.code s.[i] in
  let continuation i = i < len && byte i land 0xc0 = 0x80 in
  let rec go i =
    if i = len then true
    else
      let a = byte i in
      if a < 0x80 then go (i + 1)
      else if a >= 0xc2 && a <= 0xdf then continuation (i + 1) && go (i + 2)
      else if a >= 0xe0 && a <= 0xef then
        continuation (i + 1)
        && continuation (i + 2)
        && (a <> 0xe0 || byte (i + 1) >= 0xa0)
        && (a <> 0xed || byte (i + 1) < 0xa0)
        && go (i + 3)
      else if a >= 0xf0 && a <= 0xf4 then
        continuation (i + 1)
        && continuation (i + 2)
        && continuation (i + 3)
        && (a <> 0xf0 || byte (i + 1) >= 0x90)
        && (a <> 0xf4 || byte (i + 1) < 0x90)
        && go (i + 4)
      else false
  in
  go 0

let string s b =
  if not (valid_utf8 s) then refuse "string contains malformed UTF-8";
  Buffer.add_char b '"';
  String.iter
    (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c < 32 || Char.code c = 127 ->
          refuse "string contains unsupported control byte 0x%02x" (Char.code c)
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"'

let separated sep docs b =
  List.iteri
    (fun i d ->
      if i > 0 then text sep b;
      d b)
    docs

let list f xs b =
  text "[" b;
  separated ", " (List.map f xs) b;
  text "]" b

let option f = function
  | None -> text "none"
  | Some x ->
      fun b ->
        text "(some " b;
        f x b;
        text ")" b

let tuple docs b =
  text "(" b;
  separated ", " docs b;
  text ")" b

let node name args b =
  match args with
  | [] -> text ("." ^ name) b
  | _ ->
      text ("(." ^ name ^ " ") b;
      separated " " args b;
      text ")" b

let record fields b =
  text "{ " b;
  separated ", "
    (List.map
       (fun (name, value) b ->
         text (name ^ " := ") b;
         value b)
       fields)
    b;
  text " }" b

let render d =
  let b = Buffer.create 4096 in
  d b;
  Buffer.contents b

(* Match ArtifactText's reflected character representation, avoiding repeated
   kernel UTF-8 decoding when relating an exported string to independently read bytes. *)
let string_as_chars s b =
  if not (valid_utf8 s) then refuse "string contains malformed UTF-8";
  text "(String.ofList [" b;
  let rec loop offset =
    if offset < String.length s then begin
      if offset > 0 then text ", " b;
      let decoded = String.get_utf_8_uchar s offset in
      text "Char.ofNat " b;
      nat (Uchar.to_int (Uchar.utf_decode_uchar decoded)) b;
      loop (offset + Uchar.utf_decode_length decoded)
    end
  in
  loop 0;
  text "])" b

(* The same reflected Unicode text, with bounded expression depth. Keep the
   256-scalar partition in sync with ArtifactText.chunkedText. *)
let string_as_chunked_chars s =
  if not (valid_utf8 s) then refuse "string contains malformed UTF-8";
  let rec chunks start offset count acc =
    if offset = String.length s then
      List.rev (if offset = start then acc else String.sub s start (offset - start) :: acc)
    else if count = 256 then chunks offset offset 0 (String.sub s start (offset - start) :: acc)
    else
      let decoded = String.get_utf_8_uchar s offset in
      chunks start (offset + Uchar.utf_decode_length decoded) (count + 1) acc
  in
  let parts = Array.of_list (chunks 0 0 0 []) in
  let rec balanced lo hi =
    if lo = hi then string_as_chars ""
    else if hi = lo + 1 then string_as_chars parts.(lo)
    else
      let mid = lo + ((hi - lo) / 2) in
      fun b ->
        text "(" b;
        balanced lo mid b;
        text " ++ " b;
        balanced mid hi b;
        text ")" b
  in
  balanced 0 (Array.length parts)

let rec idx = function
  | Gexpr.Lit n -> node "lit" [ nat n ]
  | Gexpr.Var s -> node "var" [ string s ]
  | Gexpr.Add (a, b) -> node "add" [ idx a; idx b ]
  | Gexpr.Sub (a, b) -> node "sub" [ idx a; idx b ]
  | Gexpr.Mul (a, b) -> node "mul" [ idx a; idx b ]
  | Gexpr.Pow (a, b) -> node "pow" [ idx a; idx b ]
  | Gexpr.Div (a, b) -> node "div" [ idx a; idx b ]
  | Gexpr.Mod (a, b) -> node "mod" [ idx a; idx b ]
  | Gexpr.Arr (s, i) -> node "arr" [ string s; idx i ]
  | Gexpr.TableMax (s, i) -> node "tableMax" [ string s; idx i ]
  | (Gexpr.IfLt _ | Gexpr.RecBand _ | Gexpr.Sum _) as e -> Gexpr.no_index_image e

let rec gexpr = function
  | Gexpr.Lit n -> node "lit" [ nat n ]
  | Gexpr.Var s -> node "var" [ string s ]
  | Gexpr.Add (a, b) -> node "add" [ gexpr a; gexpr b ]
  | Gexpr.Sub (a, b) -> node "sub" [ gexpr a; gexpr b ]
  | Gexpr.Mul (a, b) -> node "mul" [ gexpr a; gexpr b ]
  | Gexpr.Div (a, b) -> node "div" [ gexpr a; gexpr b ]
  | Gexpr.Mod (a, b) -> node "mod" [ gexpr a; gexpr b ]
  | Gexpr.Pow (a, b) -> node "pow" [ gexpr a; gexpr b ]
  | Gexpr.Arr (s, i) -> node "idx" [ string s; gexpr i ]
  | Gexpr.IfLt (x, y, a, b) -> node "ifLt" [ gexpr x; gexpr y; gexpr a; gexpr b ]
  | Gexpr.RecBand (lo, hi, step) -> node "recBand" [ gexpr lo; gexpr hi; gexpr step ]
  | Gexpr.Sum _ -> refuse "Sum has no constructor in the authoritative Lean GExpr"
  | Gexpr.TableMax _ -> refuse "TableMax has no constructor in the authoritative Lean GExpr"

let gpred = function
  | Gexpr.PIsZero e -> node "isZero" [ gexpr e ]
  | Gexpr.PNonzero e -> node "nonzero" [ gexpr e ]
  | Gexpr.PTestBit (e, k) -> node "testBit" [ gexpr e; gexpr k ]

let pkind = function Qppm_ast.X -> text ".x" | Y -> text ".y" | Z -> text ".z"
let preg = function Qppm_ast.Q -> text ".q" | Anc -> text ".anc"
let source_creg = function Qppm_ast.C -> text ".c" | M -> text ".m"

let source_factor (f : Qppm_ast.pfactor) =
  if f.sel <> None then refuse "a factor selected by a record has no Lean form yet";
  record [ ("qubit", gexpr f.qubit); ("kind", pkind f.kind); ("reg", preg f.reg) ]

let source_site (s : Qppm_ast.csite) = record [ ("idx", gexpr s.cidx); ("reg", source_creg s.creg) ]

let species = function
  | Qppm_ast.TState -> text ".tState"
  | CczState -> text ".cczState"
  | AutoCczState -> text ".autoCczState"
  | YPlus -> text ".yState"

let source_gate = function
  | Qppm_ast.GateX q -> node "X" [ gexpr q ]
  | Qppm_ast.GateCX (a, b) -> node "CX" [ gexpr a; gexpr b ]
  | Qppm_ast.GateCCX (a, b, c) -> node "CCX" [ gexpr a; gexpr b; gexpr c ]

let source_rotation (r : Qppm_ast.rot_sym) =
  record [ ("neg", boolean r.rneg); ("exp", gexpr r.rexp); ("axis", list source_factor r.raxis) ]

let source_map = function
  | Qppm_ast.MapId -> node "gen" [ node "var" [ string "#i" ] ]
  | Qppm_ast.MapShift e -> node "gen" [ node "add" [ gexpr e; node "var" [ string "#i" ] ] ]

let source_prog_layer recurse = function
  | Qppm_ast.Nop -> text ".nop"
  | App (a, b) -> node "app" [ recurse a; recurse b ]
  | ForRange (v, lo, hi, b) -> node "forRange" [ string v; gexpr lo; gexpr hi; recurse b ]
  | ForRangeH (v, lo, hi, b) -> node "forRangeH" [ string v; gexpr lo; gexpr hi; recurse b ]
  | ForRangeDown (v, hi, b) -> node "forRangeDown" [ string v; gexpr hi; recurse b ]
  | Ite (p, a, b) -> node "ite" [ gpred p; recurse a; recurse b ]
  | Cond (s, b) -> node "cond" [ source_site s; recurse b ]
  | CondNot (s, b) -> node "condNot" [ source_site s; recurse b ]
  | Embed (off, b) -> node "embed" [ gexpr off; recurse b ]
  | Call (name, args, map) -> node "call" [ string name; list gexpr args; source_map map ]
  | MeasP (f, s) -> node "measP" [ list source_factor f; source_site s ]
  | ParityC (v, n, src, p, dst) ->
      node "parityC" [ string v; gexpr n; source_site src; gpred p; source_site dst ]
  | Meas (q, c) -> node "meas" [ gexpr q; gexpr c ]
  | PrepMagic (s, q) -> node "prepMagic" [ species s; gexpr q ]
  | PpmRot r ->
      node "ppmRot"
        [
          boolean r.pneg;
          list source_factor r.paxis;
          gexpr r.pexp;
          gexpr r.pmagic;
          gexpr r.anc_lo;
          gexpr r.anc_hi;
          gexpr r.c_lo;
          gexpr r.c_hi;
        ]
  | FrameP f -> node "frameP" [ list source_factor f ]
  | FrameC _ -> refuse "FrameC has no signed angle in the OCaml AST and no faithful Lean image"
  | Gate g -> node "gate" [ source_gate g ]
  | Rot r -> node "rot" [ source_rotation r ]

let rec source_prog p = source_prog_layer source_prog p

let source_gadget_with body (g : Qppm_ast.gadget) =
  record [ ("name", string g.gname); ("params", list string g.gparams); ("body", body g.gbody) ]

let code_kind = function Code.PX -> text ".x" | PY -> text ".y" | PZ -> text ".z"

(* A positive uniform row prints through `CodeOper.uniform`; any other row — mixed
   letters or a negative sign — prints its actual sites, so the Lean side reads
   exactly the declaration and never infers a letter. *)
let code_oper (o : Code.oper) =
  match Code.uniform_kind o with
  | Some k when not o.Code.negative -> node "uniform" [ code_kind k; list nat (Code.support o) ]
  | _ ->
      record
        [
          ("negative", boolean o.Code.negative);
          ("sites", list (fun (q, p) -> tuple [ nat q; code_kind p ]) o.Code.sites);
        ]

let code_block (c : Code.block) =
  if c.phases <> [] then
    failwith ("Lean export: code `" ^ c.name ^ "` declares check phases, which the export does not write");
  record
    [
      ("name", string c.name);
      ("n", nat c.n);
      ("k", nat c.k);
      ("d", nat c.d);
      ("stabs", list code_oper c.stabs);
      ("logX", list code_oper c.log_x);
      ("logZ", list code_oper c.log_z);
    ]

let named_nat (s, n) = tuple [ string s; nat n ]

let source_file_with body (f : Qppm_ast.qppm_file) =
  record
    [
      ("params", list string f.params);
      ("gadgets", list (source_gadget_with body) f.gadgets);
      ("progQubits", option gexpr f.prog_qubits);
      ("progBits", option gexpr f.prog_bits);
      ("progBody", option body f.prog_body);
      ("codeDecl", option named_nat f.code_decl);
      ("witnessDecl", option (list named_nat) f.witness_decl);
      ("codes", list code_block f.codes_decl);
    ]

let source_file = source_file_with source_prog
let band (b : Qec_ast.band) = record [ ("lo", idx b.lo); ("hi", idx b.hi) ]

let lfactor (f : Qec_ast.lfactor) =
  if f.lsel <> None then refuse "a factor selected by a record has no Lean form yet";
  record
    [
      ("lfam", string f.lfam);
      ("patch", idx f.patch);
      ("logical", idx f.logical);
      ("lkind", pkind f.lkind);
      ("boundDepth", nat f.bound_depth);
    ]

let ltarget = list lfactor
let creg = function Qec_ast.CSyn -> text ".cSyn" | CRec -> text ".cRec"

let rec csel = function
  | Qec_ast.SelBits (r, b, d) -> node "bits" [ creg r; band b; nat d ]
  | SelSeam -> text ".seam"
  | SelSrc _ -> failwith "Lean export: the source record register has no Lean syntax yet"
  | SelNot s -> node "not" [ csel s ]

let saddr (s : Qec_ast.saddr) = record [ ("fam", string s.fam); ("blk", idx s.blk); ("log", idx s.log) ]

let areg = function
  | Qec_ast.ALogical -> text ".logical"
  | APhys -> text ".phys"
  | ALogicalOf code -> failwith ("the Lean export does not hold blocks of `" ^ Qec_ast.lanc_of code ^ "` yet")

let merged (m : Qec_ast.merged_blk) =
  record
    ([
       ("mty", string m.mty);
       ("mname", string m.mname);
       ("manc", band m.manc);
       ("mcheckAnc", band m.mcheck_anc);
       ("mout", band m.mout);
       ("mcommuting", boolean m.mcommuting);
     ]
    @
    match m.mfan with
    | None -> []
    | Some fn when fn.finput -> failwith "Lean export: a family merge with `mask=input` has no Lean form yet"
    | Some fn ->
        [
          ( "mfan",
            record
              [
                ("fbinder", string fn.fbinder);
                ("flo", idx fn.flo);
                ("fhi", idx fn.fhi);
                ("fmask", idx fn.fmask);
                ("ffactor", lfactor fn.ffactor);
              ] );
        ])

let split (s : Qec_ast.split_site) = record [ ("sblk", string s.sblk); ("yields", ltarget s.yields) ]

let extract (s : Qec_ast.extract_site) =
  (* The Lean statement has no phase, so a phased extraction is refused rather than exported as
     one of all checks (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md). *)
  if s.ephase <> None then failwith "Lean export: an extraction with `phase=` has no Lean form yet";
  if s.erange <> None then
    failwith "Lean export: a per-block family extraction (`over FAM[PLO,PHI)`) has no Lean form yet";
  record
    [
      ("eblk", saddr s.eblk);
      ("edst", band s.edst);
      ("eblocks", nat s.eblocks);
      ("eanc", option band s.eanc);
      ("eparents", option ltarget s.eparents);
    ]

let region = function
  | Qec_ast.RCells sites -> node "cells" [ list (fun (a, b) -> tuple [ idx a; idx b ]) sites ]
  | RRect (r, c, w) -> node "rect" [ idx r; idx c; idx w ]

let magic = function
  | Qec_ast.MTState -> text ".tState"
  | MCczState -> text ".cczState"
  | MAutoCczState -> text ".autoCczState"

let prep_state = function Qec_ast.PSYPlus -> text ".yPlus" | PSPlus -> text ".plus" | PSZero -> text ".zero"

let stmt = function
  | Qec_ast.Alloc (r, b) -> node "alloc" [ areg r; band b ]
  | PrepPlus b -> node "prepPlus" [ band b ]
  | Request r -> node "request" [ region r ]
  | MergeOp (t, m) -> node "mergeOp" [ ltarget t; option merged m ]
  | CondMerge (s, a, b) -> node "condMerge" [ list csel s; ltarget a; ltarget b ]
  | MergeBatch (_, Some _) -> refuse "a `mergebatch` with its own ancilla has no Lean form yet"
  | MergeBatch (ts, None) -> node "mergeBatch" [ list ltarget ts ]
  | Extract (r, s) -> node "extract" [ idx r; option extract s ]
  | Split s -> node "split" [ option split s ]
  | Surgery _ | ExtractSurgery _ | SplitSurgery _ ->
      failwith
        "Lean export: high-rate surgery (`surgery` / `extract surgery` / `split .. -> c`) has no Lean form \
         yet"
  | CatMeasure _ -> failwith "Lean export: a cat-state measurement (`catmeasure`) has no Lean form yet"
  | CliffordFrame _ ->
      failwith "Lean export: a run-time Clifford frame (`frame clifford`) has no Lean form yet"
  | Release -> text ".release"
  | Decode (r, s) -> node "decode" [ idx r; option (fun (c, b) -> tuple [ creg c; band b ]) s ]
  | Magic (k, n, b) -> node "magic" [ magic k; idx n; option band b ]
  | PrepState (s, PFresh b) -> node "prepState" [ prep_state s; band b ]
  | PrepState (_, PFreshOf (code, _)) ->
      failwith ("the Lean export does not hold blocks of `" ^ Qec_ast.lanc_of code ^ "` yet")
  | PrepState (s, PLogical f) -> node "prepLogical" [ prep_state s; lfactor f ]
  | Frame t -> node "frame" [ ltarget t ]
  | CondFrame (s, t) -> node "condFrame" [ list csel s; ltarget t ]
  | MeasLogical (f, b) -> node "measLogical" [ lfactor f; band b ]
  | ParityRec (v, n, m, [ s ], b) -> node "parityRec" [ string v; idx n; idx m; csel s; band b ]
  | ParityRec _ -> failwith "a conjunctive record parity has no Lean export"
  | StoreSrc _ -> failwith "Lean export: the source record register has no Lean syntax yet"
  | Transversal x -> node "transversal" [ string x.tgate; ltarget x.tblocks ]
  | TransversalFan _ -> failwith "Lean export: a block laid over a family of rows has no Lean syntax yet"
  | PpmRot r ->
      node "ppmRot"
        [
          record
            [
              ("rneg", boolean r.rneg);
              ("raxis", ltarget r.raxis);
              ("rcommuting", boolean r.rcommuting);
              ("rexp", idx r.rexp);
              ("rmagic", idx r.rmagic);
              ("ranc", band r.ranc);
              ("rbits", band r.rbits);
              ("rrounds", idx r.rrounds);
            ];
        ]

let target_prog_layer recurse = function
  | Qec_ast.Skip -> text ".skip"
  | Stmt s -> node "stmt" [ stmt s ]
  | Seq (a, b) -> node "seq" [ recurse a; recurse b ]
  | ForRange (v, lo, hi, p) -> node "forRange" [ string v; idx lo; idx hi; recurse p ]
  | Call (n, args) -> node "call" [ string n; list idx args ]
  | Guard (s, p) -> node "guard" [ list csel s; recurse p ]

let rec target_prog p = target_prog_layer target_prog p

let formal = function
  | Qec_ast.FIdx n -> node "idx" [ string n ]
  | FFam (c, n, f) -> node "fam" [ string c; idx n; string f ]

let totals (t : Qec_ast.totals) =
  record [ ("tBits", idx t.t_bits); ("tAnc", idx t.t_anc); ("tQubits", idx t.t_qubits) ]

let gadget_with body (g : Qec_ast.gadget) =
  record
    [
      ("gname", string g.gname);
      ("gformals", list formal g.gformals);
      ("gbody", body g.gbody);
      ("gtotals", totals g.gtotals);
    ]

let gadget = gadget_with target_prog

let target_file_with body (f : Qec_ast.qec_file) =
  record
    [
      ("params", list string f.params);
      ("witness", list named_nat f.witness);
      ( "codes",
        list code_block
          (if f.fsurgery = [] then f.codes
           else failwith "Lean export: `part` / `system` blocks have no Lean form yet") );
      ("mergedDecls", list (fun (a, b, n) -> tuple [ string a; string b; nat n ]) f.merged_decls);
      ("gadgets", list (gadget_with body) f.gadgets);
      ("progFormals", list formal f.prog_formals);
      ("progQ", option idx f.prog_q);
      ("progC", option idx f.prog_c);
      ("progAnc", option idx f.prog_anc);
      ("body", body f.body);
      ("ftotals", totals f.ftotals);
    ]

let target_file = target_file_with target_prog
let serialize_source f = render (source_file f)
let serialize_target f = render (target_file f)

(* Bound the size/depth of each elaborated program term. These are data definitions;
   the ordinary independent text/AST gates still check every constructor. *)
let shared_program_file ~prefix ~typ ~layer ~file_document file =
  let table = Hashtbl.create 512 and definitions = Buffer.create 4096 in
  let rec program p =
    let body = render (layer program p) in
    match Hashtbl.find_opt table body with
    | Some name -> text name
    | None ->
        let name = prefix ^ string_of_int (Hashtbl.length table) in
        Hashtbl.add table body name;
        Buffer.add_string definitions
          ("private noncomputable def " ^ name ^ " : " ^ typ ^ " := " ^ body ^ "\n\n");
        text name
  in
  let value = render (file_document program file) in
  (Buffer.contents definitions, value)

let shared_source_document ~prefix source =
  shared_program_file ~prefix ~typ:"FormalRV.QParamPPM.QParamPPMAST" ~layer:source_prog_layer
    ~file_document:source_file_with source

let shared_target_document ~prefix target =
  shared_program_file ~prefix ~typ:"FormalRV.QParamQEC.Syntax.Prog" ~layer:target_prog_layer
    ~file_document:target_file_with target

let checked_name role s =
  let first = function 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false in
  let rest c = first c || match c with '0' .. '9' | '\'' -> true | _ -> false in
  let pieces = String.split_on_char '.' s in
  if not (List.for_all (fun p -> String.length p > 0 && first p.[0] && String.for_all rest p) pieces) then
    refuse "invalid Lean %s name %S" role s;
  s

(** Data only: a caller can append kernel-checked validation declarations. Optional source text records the
    parser input without claiming a parser proof. *)
let artifact_with_text ?(imports = []) ?(include_target = true) ?(text_as_chars = false) ?(large_data = false)
    ?(share_programs = false) ?source_text ~namespace ~source ~target ~qec_text () =
  let namespace = checked_name "namespace" namespace in
  let imports = "FormalRV.QParamQEC.Syntax" :: imports |> List.sort_uniq String.compare in
  let b = Buffer.create 16384 in
  List.iter (fun name -> text ("import " ^ checked_name "import" name ^ "\n") b) imports;
  text ("\n/-!\n# Compiler artifact `" ^ namespace ^ "`\n\n") b;
  text
    (if include_target then "Generated from the actual OCaml source and target ASTs.\n"
     else "Generated from the actual OCaml source AST and compiled target text.\n")
    b;
  text
    "No compilation rule is replayed here, and loops and calls are not expanded.\n\
     The exporter, the source parser and the association of raw text with tree are trusted\n\
     boundaries.\n\
     -/\n\n"
    b;
  if large_data then text "set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n\n" b;
  text ("namespace " ^ namespace ^ "\n\n") b;
  let source_defs, source_data =
    if share_programs then shared_source_document ~prefix:"sourceProgramData" source
    else ("", serialize_source source)
  in
  let target_defs, target_data =
    if share_programs && include_target then shared_target_document ~prefix:"targetProgramData" target
    else ("", if include_target then serialize_target target else "")
  in
  text source_defs b;
  text target_defs b;
  text
    ((if large_data then "noncomputable " else "")
    ^ "def source : FormalRV.QParamQEC.Syntax.SourceFile :=\n  ")
    b;
  text source_data b;
  if include_target then begin
    text
      ("\n\n"
      ^ (if large_data then "noncomputable " else "")
      ^ "def target : FormalRV.QParamQEC.Syntax.File :=\n  ")
      b;
    text target_data b
  end;
  if large_data && text_as_chars then begin
    (match source_text with
    | None -> text "\n\ndef sourceText : Option String := none" b
    | Some value ->
        text "\n\nartifact_proof_literal_def sourceTextValue := " b;
        string value b;
        text "\n\nnoncomputable def sourceText : Option String := some sourceTextValue" b);
    text "\n\nartifact_checked_text qecText := " b;
    string qec_text b
  end
  else begin
    text "\n\ndef sourceText : Option String :=\n  " b;
    let encode_text = if text_as_chars then string_as_chars else string in
    option encode_text source_text b;
    text "\n\ndef qecText : String :=\n  " b;
    encode_text qec_text b
  end;
  text ("\n\nend " ^ namespace ^ "\n") b;
  Buffer.contents b

let artifact ~namespace ~source ~target ~qec_text = artifact_with_text ~namespace ~source ~target ~qec_text ()

(* The .qec printer.  Term in, artifact text out.

   The text is the first-class citizen.  So this
   printer's output must be exactly what FormalRV/QParamQEC/ParserProgram.lean
   reads back: the round-trip (A0b) is what makes every theorem about the term
   a theorem about the file.

   The printed size is O(nodes) and independent of every parameter.  A form you
   cannot print in a few hundred lines is not parametric, merely compressed. *)

open Gexpr

(* The printer's fold, and only the printer's.  `Gexpr.norm` collapses an
   `Add` spine's literals; it is not in `Gexpr.fold` because `Ppmc` prints
   through that one and `prog_passes check` is 20/22 byte-identical against the
   Lean emitter.  Value-preserving, so a number this changes is still the
   same number - only its spelling, hundreds of terms long, gets shorter. *)
(* The same hook as `Sys_ast.render_normalizer` of the .sysprog printer: `None` is `norm`, and
   `Canon_emit.enable` installs the shared normal form
   (docs/design/SYMBOLIC_ARITHMETIC_PLAN.md §3.7). *)
let render_normalizer : (idx -> idx) option ref = ref None

let fold_pr (e : idx) : idx =
  let normalize = Option.value ~default:norm !render_normalizer in
  (* an expression whose value leaves the native integers (IonQ's GCD constant `2^256 - K`) is
     printed as it is written *)
  try normalize (fold e) with Gexpr.Refused _ -> e

open Qec_ast

let buf = Buffer.create 65536
let indent n = String.make (2 * n) ' '

let fmt_region : region -> string = function
  | RCells cs ->
      "{"
      ^ String.concat ", " (List.map (fun (a, b) -> "(" ^ pp (fold_pr a) ^ "," ^ pp (fold_pr b) ^ ")") cs)
      ^ "}"
  | RRect (row, c0, w) ->
      "{row " ^ pp (fold_pr row) ^ ", cols " ^ pp (fold_pr c0) ^ " +" ^ pp (fold_pr w) ^ "}"

let fmt_band (b : band) : string = "[" ^ pp (fold_pr b.lo) ^ "," ^ pp (fold_pr b.hi) ^ ")"

(* What a guard is conditioned on — `c[0,3)`, `syndrome[0,72)`, or `seam`.
    The register is named, exactly as `decode` names its own.  Printing `c[<idx>]` for every
      selector would name a bit in a register the guard has nothing to do with; see
      `Qec_ast.csel`. *)
let fmt_csel (sel : Qec_ast.csel list) : string =
  let rec one = function
    | Qec_ast.SelBits (rg, b, _) -> creg_pretty rg ^ fmt_band b
    | Qec_ast.SelSeam -> "seam"
    | Qec_ast.SelSrc (r, i) -> "source " ^ Qppm_ast.creg_pretty r ^ "[" ^ pp (fold_pr i) ^ "]"
    | Qec_ast.SelNot s -> "\xc2\xac" ^ one s
  in
  String.concat ", " (List.map one sel)

(** A logical Pauli product, factor by factor: `Z[Q[0][0]]` — the surface form the .qec corpus writes. *)
let fmt_target (_fam : string) (t : ltarget) : string =
  String.concat " "
    (List.map
       (fun f ->
         (* The factor's own family, not the program's.  An `anc` factor
            printed as `Q[...]` put two disjoint registers into one address
            space — A5b failing in the emitted text, not merely unproved. *)
         Printf.sprintf "%s[%s[%s][%s]]%s" (Qppm_ast.pkind_pretty f.lkind) f.lfam
           (pp (fold_pr f.patch))
           (pp (fold_pr f.logical))
           (* A record-selected factor, `^c[lo,hi)` (SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md). *)
           (match f.lsel with
           | None -> ""
           | Some s -> "^" ^ fmt_csel [ s ]))
       t)

let fmt_saddr (a : saddr) : string =
  Printf.sprintf "%s[%s][%s]" a.fam (pp (fold_pr a.blk)) (pp (fold_pr a.log))

let pstate_pretty = function PSZero -> "|0>" | PSPlus -> "|+>" | PSYPlus -> "|Y+>"
let magic_pretty = function MTState -> "|T>" | MCczState -> "|CCZ>" | MAutoCczState -> "|AutoCCZ>"

(* Statements.  One line each, in the corpus's own spelling. *)

(* High-rate surgery declarations and statements (Qec_ast.surgery_decl) *)
let surgery_letter = Qppm_ast.pkind_pretty

let part_row_line = function
  | PrInit (lo, hi) -> Printf.sprintf "init |0> a[%d,%d)" lo hi
  | PrNew (neg, site, anc) ->
      "new"
      ^ (if neg then " -" else "")
      ^ (match site with Some (l, q) -> Printf.sprintf " %s[%d]" (surgery_letter l) q | None -> "")
      ^ String.concat "" (List.map (Printf.sprintf " X[a.%d]") anc)
  | PrDeform (i, k) -> Printf.sprintf "deform %d Z[a.%d]" i k
  | PrFlux ks -> "flux" ^ String.concat "" (List.map (Printf.sprintf " Z[a.%d]") ks)
  | PrGives (g, neg, ops, news, bases) ->
      Printf.sprintf "gives[%d] %s%s = %s%s" g
        (if neg then "-" else "")
        (String.concat "" (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (surgery_letter l) i) ops))
        (String.concat " " (List.map (Printf.sprintf "new[%d]") news))
        (if bases = [] then "" else " base " ^ String.concat " " (List.map string_of_int bases))
  | PrBy (ops, bits) ->
      Printf.sprintf "by %s%s"
        (String.concat "" (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (surgery_letter l) i) ops))
        (String.concat "" (List.map (Printf.sprintf " a[%d]") bits))
  | PrRead (lo, hi) -> Printf.sprintf "read Z a[%d,%d)" lo hi

let system_row_line = function
  | SrFlux (o, ancs, bs) ->
      Printf.sprintf "flux[%d]%s%s" o
        (String.concat "" (List.map (Printf.sprintf " %d.a[%d]" o) ancs))
        (String.concat "" (List.map (Printf.sprintf " bridge[%d]") bs))
  | SrSlot (lo, hi, part) ->
      if hi = lo + 1 then Printf.sprintf "slot %d %s" lo part else Printf.sprintf "slot %d..%d %s" lo hi part
  | SrProduct (j, l) ->
      Printf.sprintf "product[%d]%s" j
        (String.concat "" (List.map (fun (s, g) -> Printf.sprintf " %d.gives[%d]" s g) l))
  | SrBridge (b, l) ->
      Printf.sprintf "bridge[%d]%s" b
        (String.concat "" (List.map (fun (s, i) -> Printf.sprintf " %d.new[%d]" s i) l))
  | SrBy (ops, bits) ->
      Printf.sprintf "by %s%s"
        (String.concat "" (List.map (fun (s, l, i) -> Printf.sprintf "%s[%d.%d]" (surgery_letter l) s i) ops))
        (String.concat ""
           (List.map
              (function
                | SbAnc (s, k) -> Printf.sprintf " %d.a[%d]" s k
                | SbBridge b -> Printf.sprintf " bridge[%d]" b)
              bits))

(* Rows as families : a row is printed as `ALL s < m . ROW` when the next m rows are
   its images under the symmetry, in order, so that the reader's expansion gives back the same rows. *)
let family_lines ~m expand line rows =
  let a = Array.of_list rows in
  let n = Array.length a in
  let rec go i acc =
    if i >= n then List.rev acc
    else if
      m > 1
      && i + m <= n
      &&
      let ok = ref true in
      for s = 1 to m - 1 do
        if a.(i + s) <> expand a.(i) s then ok := false
      done;
      !ok && a.(i + 1) <> a.(i)
    then go (i + m) (Printf.sprintf "ALL s < %d . %s" m (line a.(i)) :: acc)
    else go (i + 1) (line a.(i) :: acc)
  in
  go 0 []

let surgery_decl_lines ?(syms : code_symmetry list = []) d =
  let sym name = List.find_opt (fun y -> y.yname = name) syms in
  match d with
  | SPart p -> (
      let header =
        Printf.sprintf "  part %s on %s sites=%d ancilla=%d cokernel=%d" p.pname p.pcode p.psites p.pancilla
          p.pcokernel
      in
      match p.pfamily with
      | Some (y, a_cyc, g_cyc) ->
          Printf.sprintf "%s symmetry=%s cyclic=%d,%d:" header y a_cyc g_cyc
          :: List.map
               (fun l -> "    " ^ l)
               (match sym y with
               | Some y ->
                   family_lines ~m:y.yorder
                     (Qec_ast.expand_part_row ~m:y.yorder ~c:y.ystride ~a_cyc ~g_cyc)
                     part_row_line p.prows
               | None -> List.map part_row_line p.prows)
      | None -> (header ^ ":") :: List.map (fun r -> "    " ^ part_row_line r) p.prows)
  | SSystem s -> (
      let header = Printf.sprintf "  system %s measures=%d bridges=%d" s.sname s.smeasures s.sbridges in
      match s.sfamily with
      | Some (y, g_cyc) ->
          Printf.sprintf "%s symmetry=%s cyclic=%d:" header y g_cyc
          :: List.map
               (fun l -> "    " ^ l)
               (match sym y with
               | Some y ->
                   family_lines ~m:y.yorder
                     (Qec_ast.expand_system_row ~m:y.yorder ~g_cyc)
                     system_row_line s.srows
               | None -> List.map system_row_line s.srows)
      | None -> (header ^ ":") :: List.map (fun r -> "    " ^ system_row_line r) s.srows)
  | SSym y -> [ Printf.sprintf "  symmetry %s of %s shift=%d labels=%d" y.yname y.ycode y.yorder y.ystride ]
  | SCat c ->
      let word ops =
        String.concat "" (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (surgery_letter l) i) ops)
      in
      Printf.sprintf "  cat %s on %s weight=%d verify=%d:" c.cname c.ccode c.cweight c.cverify
      :: List.map
           (fun r ->
             Printf.sprintf "    gives[%d] %s =%s %s" r.cgindex (word r.cglogical)
               (if r.cgnegative then " -" else "")
               (word r.cgphysical))
           c.crows

let stmt_lines (fam : string) (s : stmt) : string list =
  match s with
  | Alloc (r, b) -> [ "alloc " ^ Qec_ast.areg_pretty r ^ fmt_band b ]
  | PrepPlus b -> [ "prepare |+> -> ancilla" ^ fmt_band b ]
  | Request g -> [ "syscall request " ^ fmt_region g ]
  | MergeOp (t, None) -> [ "merge " ^ fmt_target fam t ]
  | MergeOp (t, Some m) ->
      let family =
        match m.mfan with
        | None -> ""
        | Some fn -> (
            Printf.sprintf " * PROD %s from %s to %s if %s . %s%s" fn.fbinder
              (pp (fold_pr fn.flo))
              (pp (fold_pr fn.fhi))
              (pp (fold_pr fn.fmask))
              (fmt_target fam [ fn.ffactor ])
              (if fn.finput then
                 " mask=input"
                 ^ match fn.fsrc with Some s -> " source c[" ^ pp (fold_pr s) ^ "]" | None -> ""
               else "")
            ^ match fn.frec with Some r -> " mask=record c[" ^ pp (fold_pr r) ^ "]" | None -> "")
      in
      [
        Printf.sprintf "%s %s = merge %s%s with ancilla%s checks ancilla%s -> c%s commuting=%s" m.mty m.mname
          (fmt_target fam t) family (fmt_band m.manc) (fmt_band m.mcheck_anc) (fmt_band m.mout)
          (if m.mcommuting then "proved" else "required");
      ]
  | CondMerge (sel, tt, te) ->
      [ Printf.sprintf "condmerge on %s ? %s : %s" (fmt_csel sel) (fmt_target fam tt) (fmt_target fam te) ]
  | MergeBatch (ts, None) -> [ "mergebatch " ^ String.concat " & " (List.map (fmt_target fam) ts) ]
  | MergeBatch (ts, Some m) ->
      [
        Printf.sprintf "%s %s = mergebatch %s with ancilla%s checks ancilla%s -> c%s commuting=%s" m.mty
          m.mname
          (String.concat " & " (List.map (fmt_target fam) ts))
          (fmt_band m.manc) (fmt_band m.mcheck_anc) (fmt_band m.mout)
          (if m.mcommuting then "proved" else "required");
      ]
  | Extract (r, None) -> [ "extract rounds=" ^ pp (fold_pr r) ]
  | Extract (r, Some st) ->
      [
        Printf.sprintf "extract %s%s%s rounds=%s%s -> syndrome%s" (fmt_saddr st.eblk)
          (match st.ephase with None -> "" | Some p -> " phase=" ^ p)
          (match st.erange with None -> "" | Some (f, b) -> " over " ^ f ^ fmt_band b)
          (pp (fold_pr r))
          (match st.eanc with None -> "" | Some b -> " using ancilla" ^ fmt_band b)
          (fmt_band st.edst);
      ]
  | Surgery x ->
      [
        Printf.sprintf "%s %s = surgery %s on %s with ancilla%s -> c%s commuting=%s distinct=%s" x.sys x.wname
          (String.concat " & "
             (List.map (fmt_target fam) x.products
             @
             match x.pfam with
             | None -> []
             | Some (v, lo, hi, t) ->
                 [
                   Printf.sprintf "ALL %s from %s to %s . %s" v
                     (pp (fold_pr lo))
                     (pp (fold_pr hi))
                     (fmt_target fam t);
                 ]))
          (String.concat ", "
             (List.map (fun (f, i) -> f ^ "[" ^ pp (fold_pr i) ^ "]") x.blocks
             @
             match x.bfam with
             | None -> []
             | Some (v, lo, hi, f, i) ->
                 [
                   Printf.sprintf "ALL %s from %s to %s . %s[%s]" v
                     (pp (fold_pr lo))
                     (pp (fold_pr hi))
                     f
                     (pp (fold_pr i));
                 ]))
          (fmt_band x.sanc) (fmt_band x.sout)
          (if x.scommuting then "proved" else "required")
          (if x.sdistinct then "proved" else "required");
      ]
  | CatMeasure x ->
      [
        (Printf.sprintf
           "%s %s = catmeasure %s on %s%s with ancilla%s rounds=%s -> c%s commuting=%s disjoint=%s"
           (String.concat "+" x.cmcats) x.cmname
           (String.concat " & " (List.map (fmt_target fam) x.cmproducts))
           (String.concat ", " (List.map (fun (f, i) -> f ^ "[" ^ pp (fold_pr i) ^ "]") x.cmblocks))
           (if x.cmstitch = 0 then "" else Printf.sprintf " stitch=%d" x.cmstitch)
           (fmt_band x.cmanc)
           (pp (fold_pr x.cmrounds))
           (fmt_band x.cmout)
           (if x.cmcommuting then "proved" else "required")
           (if x.cmdisjoint then "proved" else "required")
        ^ if x.cmvia then " via frame" else "");
      ]
  | CliffordFrame { cfneg; cfaxis } ->
      let block =
        match cfaxis with f :: _ -> Printf.sprintf "%s[%s]" f.lfam (pp (fold_pr f.patch)) | [] -> "?"
      in
      [ Printf.sprintf "frame clifford on %s %s%s" block (if cfneg then "-" else "") (fmt_target fam cfaxis) ]
  | ExtractSurgery (n, r, a, s) ->
      [
        Printf.sprintf "extract surgery %s rounds=%s using ancilla%s -> syndrome%s" n
          (pp (fold_pr r))
          (fmt_band a) (fmt_band s);
      ]
  | SplitSurgery (ps, pf, n, b) ->
      [
        Printf.sprintf "%s = split %s -> c%s"
          (String.concat " & "
             (List.map (fmt_target fam) ps
             @
             match pf with
             | None -> []
             | Some (v, lo, hi, t) ->
                 [
                   Printf.sprintf "ALL %s from %s to %s . %s" v
                     (pp (fold_pr lo))
                     (pp (fold_pr hi))
                     (fmt_target fam t);
                 ]))
          n (fmt_band b);
      ]
  | Split None -> [ "split" ]
  | Split (Some st) -> [ Printf.sprintf "%s = split %s" (fmt_target fam st.yields) st.sblk ]
  | Release -> [ "syscall release" ]
  | Decode (r, None) -> [ "decode rounds=" ^ pp (fold_pr r) ]
  | Decode (r, Some (rg, b)) ->
      [ Printf.sprintf "decode rounds=%s %s%s" (pp (fold_pr r)) (creg_pretty rg) (fmt_band b) ]
  | Magic (k, c, None) -> [ Printf.sprintf "%s magic %s" (pp (fold_pr c)) (magic_pretty k) ]
  (* The state is named and so is its block.  `prepare` rather than `magic`,
     because no factory is involved — the same word the `.qppm` uses. *)
  | PrepState (s, PFresh b) ->
      [ Printf.sprintf "prepare %s -> LogicalAncilla%s" (pstate_pretty s) (fmt_band b) ]
  | PrepState (s, PFreshOf (code, b)) ->
      [ Printf.sprintf "prepare %s -> %s%s" (pstate_pretty s) (Qec_ast.lanc_of code) (fmt_band b) ]
  | PrepState (s, PLogical f) ->
      [
        Printf.sprintf "prepare %s -> %s[%s][%s]" (pstate_pretty s) f.lfam
          (pp (fold_pr f.patch))
          (pp (fold_pr f.logical));
      ]
  | Magic (k, c, Some b) ->
      [ Printf.sprintf "%s magic %s -> LogicalAncilla%s" (pp (fold_pr c)) (magic_pretty k) (fmt_band b) ]
  (* The new surface form.                                            [A4a] *)
  | Frame t -> [ "frame " ^ fmt_target fam t ]
  | ParityRec (v, n, m, s, b) ->
      [
        Printf.sprintf "parity c%s <- \xe2\x8a\x95 %s < %s . (%s \xe2\x88\xa7 %s)" (fmt_band b) v
          (pp (fold_pr n))
          (String.concat " \xe2\x88\xa7 " (List.map (fun s -> fmt_csel [ s ]) s))
          (pp (fold_pr m));
      ]
  | StoreSrc (r, i, s) ->
      [ Printf.sprintf "source %s[%s] <- %s" (Qppm_ast.creg_pretty r) (pp (fold_pr i)) (fmt_csel [ s ]) ]
  | Transversal { tgate; tblocks } ->
      let block (f : lfactor) = f.lfam ^ "[" ^ pp (fold_pr f.patch) ^ "]" in
      (* a cover and the rows it is laid over: the control first, the cover for X rows *)
      let operands =
        match Qec_ast.transversal_form tblocks with
        | TBlocks blocks -> List.map block blocks
        | TCover { cover; letter = Qppm_ast.X; rows } -> [ block cover; fmt_target fam rows ]
        | TCover { cover; rows; _ } -> [ fmt_target fam rows; block cover ]
      in
      [ String.concat " " ("transversal" :: tgate :: operands) ]
  | TransversalFan { ugate; ucover; ufan = fn } ->
      (* a cover and the family of rows it is laid over, written as a merge writes a family *)
      [
        Printf.sprintf "transversal %s %s[%s] PROD %s from %s to %s if %s . %s" ugate ucover.lfam
          (pp (fold_pr ucover.patch))
          fn.fbinder
          (pp (fold_pr fn.flo))
          (pp (fold_pr fn.fhi))
          (pp (fold_pr fn.fmask))
          (fmt_target fam [ fn.ffactor ]);
      ]
  | MeasLogical (f, b) ->
      [
        Printf.sprintf "measure %s[%s[%s][%s]] -> c%s" (Qppm_ast.pkind_pretty f.lkind) f.lfam
          (pp (fold_pr f.patch))
          (pp (fold_pr f.logical))
          (fmt_band b);
      ]
  | PpmRot r ->
      [
        Printf.sprintf
          "ppmrot(%spi/2^%s) %s with %s magic states rounds=%s ancilla%s c%s requires=commuting_factors(P) \
           commuting=%s"
          (if r.rneg then "-" else "")
          (pp (fold_pr r.rexp))
          (fmt_target fam r.raxis)
          (pp (fold_pr r.rmagic))
          (pp (fold_pr r.rrounds))
          (fmt_band r.ranc) (fmt_band r.rbits)
          (if r.rcommuting then "proved" else "required");
      ]
  | CondFrame (sel, t) ->
      (* The selector names its register, exactly as `decode` above already does.  `frame on
         c[0,3)` is the XOR-parity of a declared band; `frame on seam` is the open merge's parity,
         whose bits belong to the system layer.  Printing `frame on c[<idx>]` for both would name a bit in a
         register the guard has nothing to do with — see `Qec_ast.csel`. *)
      [ Printf.sprintf "frame on %s %s" (fmt_csel sel) (fmt_target fam t) ]

let rec prog_lines (fam : string) (ind : int) (p : prog) : string list =
  match p with
  | Skip -> [ indent ind ^ "skip" ]
  | Stmt s -> List.map (fun l -> indent ind ^ l) (stmt_lines fam s)
  | Seq (a, b) -> prog_lines fam ind a @ prog_lines fam ind b
  | ForRange (v, lo, hi, b) ->
      (indent ind ^ Printf.sprintf "for %s <= %s < %s:" (pp (fold_pr lo)) v (pp (fold_pr hi)))
      :: prog_lines fam (ind + 1) b
  (* The guard is a block, in the same spelling the `.qppm` uses one layer up —
     `when <selector>:` and an indented body.  The selector prints its register,
     exactly as `frame on c[0,3)` already does. *)
  | Guard (sel, b) -> (indent ind ^ Printf.sprintf "when %s:" (fmt_csel sel)) :: prog_lines fam (ind + 1) b
  (* One line, whatever the callee holds — the printed size of a call is the
     parametricity claim made visible. *)
  | Call (nm, args) ->
      [ indent ind ^ Qec_ast.call_pretty nm (String.concat ", " (List.map (fun e -> pp (fold_pr e)) args)) ]

(* The file. *)

let code_lines (c : Code.block) : string list =
  let head = Printf.sprintf "  %s [[%d,%d,%d]]:" c.Code.name c.Code.n c.Code.k c.Code.d in
  let stabs = List.map (fun o -> "    stab    " ^ Code.oper_pretty o) c.Code.stabs in
  let lx = List.mapi (fun i o -> Printf.sprintf "    logX[%d] %s" i (Code.oper_pretty o)) c.Code.log_x in
  let lz = List.mapi (fun i o -> Printf.sprintf "    logZ[%d] %s" i (Code.oper_pretty o)) c.Code.log_z in
  (* Check phases (P1) are printed only when declared, so a code without phases prints as it
     always has.  The period is printed as parsed (`Qppm_parse.parse_codes_block`). *)
  let phases =
    List.map
      (fun (ph : Code.phase) ->
        Printf.sprintf "    phase %s every %s checks [%d,%d)" ph.Code.pname (pp ph.Code.period) ph.Code.lo
          ph.Code.hi)
      c.Code.phases
  in
  (* Declared transversal gates, printed only when declared (`Qppm_parse.parse_codes_block`). *)
  let gates =
    List.map
      (fun (g : Code.tgate) ->
        Printf.sprintf "    gate %s layer %s%s" g.Code.tname
          (String.concat " "
             (List.map
                (fun (o, qs) -> o ^ "[" ^ String.concat "," (List.map string_of_int qs) ^ "]")
                g.Code.tops))
          (match g.Code.trelabel with
          | None -> ""
          | Some r -> " relabel " ^ String.concat "," (List.map string_of_int (Array.to_list r))))
      c.Code.tgates
  in
  (head :: stabs) @ lx @ lz @ phases @ gates

let render (f : qec_file) : string =
  Buffer.clear buf;
  let add s =
    Buffer.add_string buf s;
    Buffer.add_char buf '\n'
  in
  (* A6a: the codes section is the user's declaration, reproduced.  The compiler
     never invents, widens or renames a code block. *)
  if f.params <> [] then add ("params  " ^ String.concat ", " f.params);
  if f.witness <> [] then
    add ("witness " ^ String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) f.witness));
  add "";
  add "codes:";
  List.iter (fun c -> List.iter add (code_lines c)) f.codes;
  List.iter
    (fun (nm, base, factors) ->
      if String.length nm > 5 && String.sub nm 0 5 = "batch" then
        add
          (Printf.sprintf
             "  %s = canonical_batch base=%s products=%d requires=commuting_products(P) \
              blocks=union(family,block) ancillas=products checks=(base_checks,P_i*X[a_i],X[a_i]) \
              check_signs=decoded_outcomes check_prepare=|+> check_read=X split=Z"
             nm base factors)
      else
        add
          (Printf.sprintf
             "  %s = canonical_product base=%s factors=%d requires=commuting_factors(P) \
              blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
              ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes \
              check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z"
             nm base factors))
    f.merged_decls;
  let syms = List.filter_map (function SSym y -> Some y | _ -> None) f.fsurgery in
  List.iter (fun d -> List.iter add (surgery_decl_lines ~syms d)) f.fsurgery;
  let fam = match f.prog_formals with FFam (x, _, _) :: _ -> x | _ -> "LogicData" in
  List.iter
    (fun (g : gadget) ->
      add "";
      (* The `.prog` shape, and a gadget declares its totals too.
         `Grover.prog` writes `gadget groverIterate[q: anc + n - 2](n, s, anc):` -
         a bracket before the formals.  The `.qec` program header has it, and so do its
         gadgets; a `uses ...` suffix would be a different language, which the reader
         silently swallows into the formal list. *)
      add
        (Printf.sprintf "gadget %s[LogicData: %s, c: %s, ancilla: %s](%s)%s:" g.gname
           (pp (fold_pr g.gtotals.t_qubits))
           (pp (fold_pr g.gtotals.t_bits))
           (pp (fold_pr g.gtotals.t_anc))
           (String.concat ", " (List.map formal_pretty g.gformals))
           (String.concat ""
              (List.map
                 (fun (k, b) -> " magic_in " ^ magic_pretty k ^ " -> LogicalAncilla" ^ fmt_band b)
                 g.gmagic_in)));
      if g.grequires <> [] then add ("  requires " ^ Requires.to_string g.grequires);
      List.iter add (prog_lines fam 1 g.gbody))
    f.gadgets;
  add "";
  let hdr =
    let part name = function None -> None | Some e -> Some (name ^ ": " ^ pp (fold_pr e)) in
    List.filter_map
      (fun x -> x)
      (* The field is named after the register it counts.
         `.prog` writes `q:`, and the readers still accept it. *)
      (* At the QEC layer this field counts code blocks, so it is named after them.
         `data:` would name the system layer's physical register, which this number is
         not about. *)
      [ part "LogicData" f.prog_q; part "c" f.prog_c; part "ancilla" f.prog_anc ]
  in
  (* The program header carries the bracket and no `uses ...` suffix -
     one declaration, in one place, in one shape. *)
  add
    (Printf.sprintf "program[%s] (%s):" (String.concat ", " hdr)
       (String.concat ", " (List.map formal_pretty f.prog_formals)));
  List.iter add (prog_lines fam 1 f.body);
  Buffer.contents buf

(* Static syntax census: each retained loop/gadget body is counted once, and
   calls are not expanded. This footer is not a bound on executed service work,
   magic-state demand, qubit capacity or runtime. *)

type counts = {
  merges : int;
  extracts : int;
  decodes : int;
  allocs : int;
  magic : int;
  frames : int;
  calls : int;
  loops : int;
  rots : int;
  logmeas : int;
      (* Guarded blocks the artifact keeps.  Its companion is
                 `drops.cond_flattened`, which counts the ones it could not keep;
                 with `QECProg.guard` that number is 0 and this one is the census. *)
  guards : int; (* logical stabiliser-state preparations: `|Y+>` *)
  preps : int;
      (* transversal logical gates (docs/design/TRANSVERSAL_GATES.md); printed only when
                 nonzero, so a file without one prints as before *)
  transversals : int;
}

let counts_zero =
  {
    merges = 0;
    extracts = 0;
    decodes = 0;
    allocs = 0;
    magic = 0;
    frames = 0;
    calls = 0;
    loops = 0;
    rots = 0;
    logmeas = 0;
    guards = 0;
    preps = 0;
    transversals = 0;
  }

let rec count (a : counts) (p : prog) : counts =
  match p with
  | Skip -> a
  | Call _ -> { a with calls = a.calls + 1 }
  | Seq (x, y) -> count (count a x) y
  | ForRange (_, _, _, b) -> count { a with loops = a.loops + 1 } b
  | Guard (_, b) -> count { a with guards = a.guards + 1 } b
  | Stmt s -> (
      match s with
      | MergeOp _ | CondMerge _ | MergeBatch _ -> { a with merges = a.merges + 1 }
      | Extract _ -> { a with extracts = a.extracts + 1 }
      | MeasLogical _ -> { a with logmeas = a.logmeas + 1 }
      | Decode _ -> { a with decodes = a.decodes + 1 }
      | Alloc _ -> { a with allocs = a.allocs + 1 }
      (* Not `magic`.  A stabiliser state costs no distilled resource, and
         folding it into that column is exactly the fivefold T inflation R1.12
         refuses. *)
      | PrepState _ -> { a with preps = a.preps + 1 }
      | Magic _ -> { a with magic = a.magic + 1 }
      | Frame _ | CondFrame _ -> { a with frames = a.frames + 1 }
      | PpmRot _ -> { a with rots = a.rots + 1 }
      | Transversal _ | TransversalFan _ -> { a with transversals = a.transversals + 1 }
      | _ -> a)

let count_file (f : qec_file) : counts =
  List.fold_left (fun a (g : gadget) -> count a g.gbody) (count counts_zero f.body) f.gadgets

let counts_pretty (c : counts) : string =
  Printf.sprintf
    "resource { merges: %d, extracts: %d, decodes: %d, allocs: %d, magic: %d, frames: %d, ppmrots: %d, \
     log_meas: %d, calls: %d, loops: %d, guards: %d, preps: %d%s }"
    c.merges c.extracts c.decodes c.allocs c.magic c.frames c.rots c.logmeas c.calls c.loops c.guards c.preps
    (if c.transversals > 0 then Printf.sprintf ", transversals: %d" c.transversals else "")

(* The .qec reader: the statements of a gadget and the blocks they stand in. *)

open Qec_ast
open Gexpr
module P = Qppm_parse
open Qec_text_operands

let commuting = function
  | "proved" -> true
  | "required" -> false
  | _ -> bad "expected commuting=proved or commuting=required"

(* The code blocks of the file being read, for the `phase=` check of an extraction. *)
let declared_codes : Code.block list ref = ref []

(* A surgery binding is local to this straight-line lexical block, with one
   active merge; crossing a loop/guard/call boundary needs a separate protocol. *)
let leaf families templates active t =
  if t = "skip" then Skip
  else if prefix "alloc " t then
    let s = drop 6 t in
    if prefix "LogicalAncilla[" s then Stmt (Alloc (ALogical, band "LogicalAncilla" s))
    else if prefix "LogicalAncilla@" s then
      match typed_band s with
      | Some (code, b) -> Stmt (Alloc (ALogicalOf code, b))
      | None -> bad "expected `alloc LogicalAncilla@CODE[lo,hi)`"
    else Stmt (Alloc (APhys, band "ancilla" s))
  else if prefix "parity c[" t then begin
    let dst, rhs = pair " <- " (drop 7 t) in
    if not (prefix "\xe2\x8a\x95" rhs) then bad "a record parity reads `XOR i < n . (c[lo,hi) AND mask)`";
    let range, term = pair " . " (drop 3 rhs) in
    let v, n = pair " < " range in
    let term =
      if prefix "(" term && P.ends_with ")" term then trim (String.sub term 1 (String.length term - 2))
      else term
    in
    (* `(s1 AND ... AND mask)`: every term but the last is a selector. *)
    let terms =
      let sep = " \xe2\x88\xa7 " in
      let n = String.length sep in
      let rec go start i acc =
        if i + n > String.length term then List.rev (String.sub term start (String.length term - start) :: acc)
        else if String.sub term i n = sep then go (i + n) (i + n) (String.sub term start (i - start) :: acc)
        else go start (i + 1) acc
      in
      go 0 0 []
    in
    let rec split = function
      | [] | [ _ ] -> bad "a record parity reads `(c[lo,hi) AND ... AND mask)`"
      | [ s; m ] -> ([ s ], m)
      | s :: rest ->
          let sels, m = split rest in
          (s :: sels, m)
    in
    let sels, mask = split terms in
    let sels =
      List.map
        (fun s ->
          match selectors s with [ s ] -> s | _ -> bad "each record-parity term reads one selector family")
        sels
    in
    Stmt (ParityRec (identifier v, expr n, expr mask, sels, band "c" dst))
  end
  else if prefix "source " t then begin
    let dst, rhs = pair " <- " t in
    let r, i = source_cell dst in
    let sel = match selectors rhs with [ s ] -> s | _ -> bad "a source store reads one selector" in
    Stmt (StoreSrc (r, i, sel))
  end
  else if prefix "prepare |+> -> ancilla[" t then Stmt (PrepPlus (band "ancilla" (drop 15 t)))
    (* `prepare <state> -> LogicalAncilla[lo,hi)` on a fresh block, or
     `prepare <state> -> F[b][l]` on an existing logical qubit. *)
  else if prefix "prepare " t then begin
    let state, dest = pair " -> " (drop 8 t) in
    let s =
      match state with
      | "|0>" -> PSZero
      | "|+>" -> PSPlus
      | "|Y+>" -> PSYPlus
      | _ -> bad "unsupported QEC instruction"
    in
    if prefix "LogicalAncilla[" dest && P.ends_with ")" dest then
      Stmt (PrepState (s, PFresh (band "LogicalAncilla" dest)))
    else if prefix "LogicalAncilla@" dest then
      match typed_band dest with
      | Some (code, b) -> Stmt (PrepState (s, PFreshOf (code, b)))
      | None -> bad "expected `prepare STATE -> LogicalAncilla@CODE[lo,hi)`"
    else
      Stmt
        (PrepState
           (s, prep_factor s (factor families (Qppm_ast.pkind_pretty (pstate_pauli s) ^ "[" ^ dest ^ "]"))))
  end
  else if List.length (split " = surgery " t) = 2 then begin
    (* `SYS W = surgery P0 & P1 .. on B0, B1 .. with ancilla[..) -> c[..) commuting=.. distinct=..` *)
    let names, rest = pair " = surgery " t in
    let sys, wname =
      match Machine_decl.words names with
      | [ s; w ] -> (identifier s, identifier w)
      | _ -> bad "expected `SYSTEM NAME = surgery ...`"
    in
    let prods, rest = pair " on " rest in
    let blks, rest = pair " with " rest in
    let anc, rest = pair " -> " rest in
    let out, rest = pair " commuting=" rest in
    let comm, dist = pair " distinct=" rest in
    (* a family `ALL v from LO to HI . ITEM`, last in its list *)
    let family item =
      if not (prefix "ALL " item) then None
      else begin
        let head, body = pair " . " (drop 4 item) in
        let v, range = pair " from " head in
        let lo, hi = pair " to " range in
        Some (identifier (trim v), expr lo, expr hi, body)
      end
    in
    let split_family items =
      match List.rev items with
      | last :: rest when family last <> None -> (List.rev rest, family last)
      | _ -> (items, None)
    in
    let plist, pfam = split_family (split_list " & " prods) in
    let blist, bfam = split_family (split_list ", " blks) in
    let block b =
      let f, (i, tail) = named_group b in
      if tail <> "" then bad "a bound block is FAMILY[index]";
      (f, expr i)
    in
    let products = List.map (target families) plist in
    let blocks = List.map block blist in
    let pfam = Option.map (fun (v, lo, hi, t) -> (v, lo, hi, target families t)) pfam in
    let bfam =
      Option.map
        (fun (v, lo, hi, b) ->
          let f, i = block b in
          (v, lo, hi, f, i))
        bfam
    in
    List.iter
      (fun x -> if family x <> None then bad "a surgery family is the last item of its list")
      (List.filteri (fun i _ -> i < List.length plist) (split_list " & " prods));
    Stmt
      (Surgery
         {
           sys;
           wname;
           products;
           blocks;
           pfam;
           bfam;
           sanc = band "ancilla" anc;
           sout = band "c" out;
           scommuting = commuting comm;
           sdistinct = commuting dist;
         })
  end
  else if List.length (split " = catmeasure " t) = 2 then begin
    (* `CAT W = catmeasure P0 & P1 .. on F[e] with ancilla[..) rounds=R -> c[..) commuting=.. disjoint=..`
       `CATF+CATG W = catmeasure P0 & .. on F[e], G[e'] stitch=K with ancilla[..) ..` *)
    let names, rest = pair " = catmeasure " t in
    let cats, wname =
      match Machine_decl.words names with
      | [ c; w ] -> (List.map identifier (String.split_on_char '+' c), identifier w)
      | _ -> bad "expected `CAT NAME = catmeasure ...`"
    in
    let prods, rest = pair " on " rest in
    let blk, rest = pair " with " rest in
    let anc, rest = pair " rounds=" rest in
    let rounds, rest = pair " -> " rest in
    let out, rest = pair " commuting=" rest in
    let comm, disj = pair " disjoint=" rest in
    let disj, via =
      match split " via " disj with
      | [ d; "frame" ] -> (d, true)
      | [ _; _ ] -> bad "a cat-state measurement is made `via frame` or as it is"
      | _ -> (disj, false)
    in
    let blk, stitch =
      match split " stitch=" blk with
      | [ b; k ] -> (
          match int_of_string_opt (String.trim k) with
          | Some k when k > 0 -> (b, k)
          | _ -> bad "`stitch=K` takes a positive number of Bell pairs")
      | _ -> (blk, 0)
    in
    let block b =
      let f, (i, tail) = named_group b in
      if tail <> "" then bad "a measured block is FAMILY[index]";
      (f, expr i)
    in
    Stmt
      (CatMeasure
         {
           cmcats = cats;
           cmname = wname;
           cmproducts = List.map (target families) (split_list " & " prods);
           cmblocks = List.map block (split_list ", " blk);
           cmstitch = stitch;
           cmanc = band "ancilla" anc;
           cmrounds = expr rounds;
           cmout = band "c" out;
           cmcommuting = commuting comm;
           cmdisjoint = commuting disj;
           cmvia = via;
         })
  end
  else if prefix "extract surgery " t then begin
    let name, rest = pair " rounds=" (drop 16 t) in
    let rounds, rest = pair " using " rest in
    let anc, syn = pair " -> " rest in
    Stmt (ExtractSurgery (identifier name, expr rounds, band "ancilla" anc, band "syndrome" syn))
  end
  else if List.length (split " = split " t) = 2 && List.length (split " -> c[" t) = 2 then begin
    let prods, rest = pair " = split " t in
    let name, out = pair " -> " rest in
    let items = split_list " & " prods in
    let plist, pfam =
      match List.rev items with
      | last :: rest when prefix "ALL " last ->
          let head, body = pair " . " (drop 4 last) in
          let v, range = pair " from " head in
          let lo, hi = pair " to " range in
          (List.rev rest, Some (identifier (trim v), expr lo, expr hi, target families body))
      | _ -> (items, None)
    in
    if List.exists (prefix "ALL ") plist then bad "a split family is the last item of its list";
    Stmt (SplitSurgery (List.map (target families) plist, pfam, identifier name, band "c" out))
  end
  else if List.length (split " = merge " t) = 2 then begin
    if !active <> None then bad "a canonical merge is already active in this block";
    let names, rest = pair " = merge " t in
    let mty, mname =
      match Machine_decl.words names with
      | [ ty; name ] -> (identifier ty, identifier name)
      | _ -> bad "expected template and merge name"
    in
    if List.exists (function FFam (_, _, name) -> name = mname | _ -> false) families then
      bad "merge name shadows a declared family";
    let base, count =
      match List.assoc_opt mty templates with
      | Some x -> x
      | None -> bad ("undeclared canonical product template `" ^ mty ^ "`")
    in
    let factors, rest = pair " with " rest in
    (* `<fixed factors> * PROD v from lo to hi if mask . <factor>`: a family. *)
    let factors, mfan =
      match split " * PROD " factors with
      | [ f ] -> (f, None)
      | [ f; family ] ->
          let v, rest = pair " from " family in
          let lo, rest = pair " to " rest in
          let hi, rest = pair " if " rest in
          let mask, member = pair " . " rest in
          (* `... . FACTOR mask=input`: the selection bits are host input (Qec_ast.fan.finput) *)
          (* `... . FACTOR mask=record c[E]`: the selection bits are records of this unit (Qec_ast.fan.frec) *)
          let member, frec =
            match split " mask=record c[" member with
            | [ m ] -> (m, None)
            | [ m; r ] when P.ends_with "]" r -> (m, Some (expr (String.sub r 0 (String.length r - 1))))
            | _ -> bad "expected `. FACTOR mask=record c[E]`"
          in
          let member, finput, fsrc =
            match split " mask=input" member with
            | [ m ] -> (m, false, None)
            | [ m; "" ] -> (m, true, None)
            | [ m; s ] when prefix "source c[" s && P.ends_with "]" s ->
                (m, true, Some (expr (String.sub s 9 (String.length s - 10))))
            | _ -> bad "expected `. FACTOR [mask=input [source c[E]]]`"
          in
          let member =
            match target families member with [ f ] -> f | _ -> bad "a merge family names one factor"
          in
          let fmask = expr mask in
          if finput && not (reads_array fmask) then
            bad "`mask=input` on a family whose mask reads no array: its selection is a compile-time value";
          ( f,
            Some
              {
                fbinder = identifier v;
                flo = expr lo;
                fhi = expr hi;
                fmask;
                ffactor = member;
                finput;
                fsrc;
                frec;
              } )
      | _ -> bad "a merge target has at most one family"
    in
    let tgt = target families factors in
    if List.length tgt <> count then bad "merge factor count differs from its template";
    List.iter
      (fun f ->
        if
          not
            (List.exists
               (function
                 | FFam (ty, _, name) -> (
                     ((ty = base || base = Qec_families.operand_base) && name = f.lfam)
                     (* a block of `LogicalAncilla@CODE`: declared by `LogicalAncilla`, its code CODE *)
                     || name = Qec_ast.lanc
                        &&
                        match Qec_ast.lanc_code f.lfam with
                        | Some code -> code = base || base = Qec_families.operand_base
                        | None -> false)
                 | _ -> false)
               families)
        then bad "merge operand code differs from its template base")
      tgt;
    let anc, rest = pair " checks " rest in
    let checks, rest = pair " -> " rest in
    let output, proof = pair " commuting=" rest in
    let m =
      {
        mty;
        mname;
        manc = band "ancilla" anc;
        mcheck_anc = band "ancilla" checks;
        mout = band "c" output;
        mcommuting = commuting proof;
        mfan;
      }
    in
    active := Some (m, tgt);
    Stmt (MergeOp (tgt, Some m))
  end
  else if List.length (split " = mergebatch " t) = 2 then begin
    if !active <> None then bad "a canonical merge is already active in this block";
    let names, rest = pair " = mergebatch " t in
    let mty, mname =
      match Machine_decl.words names with
      | [ ty; name ] -> (identifier ty, identifier name)
      | _ -> bad "expected template and batch name"
    in
    let _, count =
      match List.assoc_opt mty templates with
      | Some x -> x
      | None -> bad ("undeclared canonical batch template `" ^ mty ^ "`")
    in
    let products, rest = pair " with " rest in
    let rec products_of s =
      match split " & " s with [ p; rest ] -> p :: products_of rest | _ -> [ trim s ]
    in
    let tgts = List.map (target families) (products_of products) in
    if List.length tgts <> count then bad "batch product count differs from its template";
    let anc, rest = pair " checks " rest in
    let checks, rest = pair " -> " rest in
    let output, proof = pair " commuting=" rest in
    let m =
      {
        mty;
        mname;
        manc = band "ancilla" anc;
        mcheck_anc = band "ancilla" checks;
        mout = band "c" output;
        mcommuting = commuting proof;
        mfan = None;
      }
    in
    active := Some (m, List.concat tgts);
    Stmt (MergeBatch (tgts, Some m))
  end
  else if List.length (split " = split " t) = 2 then begin
    let factors, name = pair " = split " t in
    let yields = target families factors in
    (match !active with
    | Some (m, tgt) when m.mname = name && tgt = yields -> active := None
    | _ -> bad "split does not return the active merge's exact operands");
    Stmt (Split (Some { sblk = identifier name; yields }))
  end
  else if prefix "ppmrot(" t then begin
    let angle, rest = group '(' ')' (drop 6 t) in
    let rneg, angle = if prefix "-" angle then (true, drop 1 angle) else (false, angle) in
    if not (prefix "pi/2^" angle) then bad "expected a dyadic Pauli rotation angle";
    let raxis, rest = pair " with " rest in
    let rmagic, rest = pair " magic states rounds=" rest in
    let rrounds, rest = pair " ancilla[" rest in
    let ranc, rest = pair " c[" ("ancilla[" ^ rest) in
    let rbits, proof = pair " requires=commuting_factors(P) commuting=" ("c[" ^ rest) in
    Stmt
      (PpmRot
         {
           rneg;
           rexp = expr (drop 5 angle);
           raxis = target families raxis;
           rmagic = expr rmagic;
           rrounds = expr rrounds;
           ranc = band "ancilla" ranc;
           rbits = band "c" rbits;
           rcommuting = commuting proof;
         })
  end
  else if List.length (split " magic " t) = 2 then begin
    let count, rest = pair " magic " t in
    let species, dst = pair " -> " rest in
    let kind =
      match species with
      | "|T>" -> MTState
      | "|CCZ>" -> MCczState
      | "|AutoCCZ>" -> MAutoCczState
      | _ -> bad "unknown magic state species"
    in
    Stmt (Magic (kind, expr count, Some (band "LogicalAncilla" dst)))
  end
  else if prefix "extract " t then begin
    let addr, rest = pair " rounds=" (drop 8 t) in
    (* `extract ADDR phase=NAME rounds=...`: one declared check phase of the block's code
       (YOKED_COLD_STORAGE_PROPOSAL.md, P1); without it, every declared check. *)
    let addr, ephase =
      match split " phase=" addr with
      | [ a ] -> (a, None)
      | [ a; p ] when a <> "" -> (a, Some (identifier p))
      | _ -> bad "expected `extract ADDR [phase=NAME] rounds=...`"
    in
    (* `extract ADDR over FAM[PLO,PHI) rounds=...`: a family merge extracted per block of its
       members' block range (`Qec_ast.extract_site.erange`). *)
    let addr, erange_text =
      match split " over " addr with
      | [ a ] -> (a, None)
      | [ a; r ] when a <> "" -> (a, Some r)
      | _ -> bad "expected `extract ADDR [over FAM[PLO,PHI)] rounds=...`"
    in
    let rounds, rest = pair " using " rest in
    let anc, dst = pair " -> " rest in
    let fam, _ = named_group addr in
    let a, parents =
      match !active with
      | Some (m, tgt) when fam = m.mname ->
          (* A merge extraction measures every check of every parent block; with `phase=`, that
             phase of every parent whose code declares check phases and every check of a parent
             whose code declares none (`Code.parent_phase`): a copy between a yoked block and a
             plain patch runs on the block's every-round phase, its other phases staying on their
             own period (YOKED_COLD_STORAGE_PROPOSAL.md, P4). *)
          (match ephase with
          | None -> ()
          | Some p ->
              let code_of (f : lfactor) =
                Option.bind
                  (List.find_map (function FFam (ty, _, n) when n = f.lfam -> Some ty | _ -> None) families)
                  (fun ty -> List.find_opt (fun (c : Code.block) -> c.Code.name = ty) !declared_codes)
              in
              let selected =
                List.filter_map
                  (fun (f : lfactor) ->
                    match code_of f with
                    | None -> None
                    | Some c -> ( try Code.parent_phase c ephase with Failure msg -> bad msg))
                  tgt
              in
              if selected = [] then
                bad ("`phase=" ^ p ^ "` on a merge none of whose parents' codes declares check phases"));
          let a = address (FFam (m.mty, Lit 1, m.mname) :: families) addr in
          if a.blk <> Lit 0 || a.log <> Lit 0 then bad "a merge is addressed at [0][0]";
          (a, tgt)
      | _ ->
          let a = address families addr in
          ( a,
            [
              {
                lfam = a.fam;
                patch = a.blk;
                logical = a.log;
                lkind = Qppm_ast.Z;
                bound_depth = 0;
                lsel = None;
              };
            ] )
    in
    let erange =
      match erange_text with
      | None -> None
      | Some r ->
          let r = trim r in
          let f =
            match String.index_opt r '[' with
            | Some i when i > 0 -> identifier (trim (String.sub r 0 i))
            | _ -> bad "expected `over FAM[PLO,PHI)`"
          in
          let member_family =
            match !active with
            | Some (m, _) when fam = m.mname -> (
                match m.mfan with
                | Some fn -> fn.ffactor.lfam
                | None -> bad "`over` is allowed only on the extraction of a `* PROD` family merge")
            | _ -> bad "`over` is allowed only on the extraction of a `* PROD` family merge"
          in
          if f <> member_family then
            bad
              ("`over " ^ f ^ "[..)` names a family other than the merge's members' family `" ^ member_family
             ^ "`");
          if List.exists (fun (p : lfactor) -> p.lfam = f) parents then
            bad
              ("`over " ^ f ^ "[..)`: a fixed parent of the merge is in family `" ^ f
             ^ "`, so its block could be extracted twice in one round");
          Some (f, band f r)
    in
    (match ephase with
    | None -> ()
    (* a merge's phase is checked above, parent by parent *)
    | Some _ when match !active with Some (m, _) -> fam = m.mname | None -> false -> ()
    | Some p -> (
        let code =
          List.find_map (function FFam (ty, _, f) when f = a.fam -> Some ty | _ -> None) families
        in
        match
          Option.bind code (fun ty ->
              List.find_opt (fun (c : Code.block) -> c.Code.name = ty) !declared_codes)
        with
        | None -> bad ("`phase=" ^ p ^ "` on family `" ^ a.fam ^ "`, whose code is not a declared code block")
        | Some c ->
            if not (List.exists (fun (ph : Code.phase) -> ph.Code.pname = p) c.Code.phases) then
              bad ("code `" ^ c.Code.name ^ "` declares no check phase `" ^ p ^ "`")));
    Stmt
      (Extract
         ( expr rounds,
           Some
             {
               eblk = a;
               eblocks = List.length parents;
               eparents = Some parents;
               eanc = Some (band "ancilla" anc);
               edst = band "syndrome" dst;
               ephase;
               erange;
             } ))
  end
  else if prefix "decode rounds=" t then begin
    let rest = drop 14 t in
    let rg, name, rounds, dst =
      match split " syndrome[" rest with
      | [ r; b ] -> (CSyn, "syndrome", r, "syndrome[" ^ b)
      | _ ->
          let r, b = pair " c[" rest in
          (CRec, "c", r, "c[" ^ b)
    in
    Stmt (Decode (expr rounds, Some (rg, band name dst)))
  end
  else if prefix "measure " t then
    let f, dst = pair " -> " (drop 8 t) in
    Stmt (MeasLogical (factor families f, band "c" dst))
    (* `transversal CX|CZ|XCX F[e1] F[e2]` or `transversal H|S|Sdg F[e]` (docs/design/TRANSVERSAL_GATES.md);
     `transversal CX F[e] X[G[b][j]] ..` or `transversal CX Z[G[b][j]] .. F[e]`, a block and the
     logical rows it is laid over (docs/design/COVER_ACCESS_PROPOSAL.md) *)
  else if prefix "transversal " t && split " PROD " t <> [ t ] then begin
    (* `transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]`: a block laid over the union of
       a family's rows (docs/design/COVER_ACCESS_PROPOSAL.md, D), the family written as in a merge *)
    if !active <> None then bad "a transversal gate inside an active merge";
    let form = "`transversal CX F[a] PROD v from LO to HI if MASK . X[G[b][j]]`" in
    let head, family =
      match split " PROD " (drop 12 t) with
      | [ h; f ] -> (h, f)
      | _ -> bad ("a block laid over a family of rows is " ^ form)
    in
    let cover =
      match List.filter (fun w -> w <> "") (P.split_top ' ' head) with
      | [ "CX"; b ] ->
          let f, (i, tail) = named_group b in
          if tail <> "" then bad ("the covering block is FAMILY[index]: " ^ form);
          block_factor f (expr i)
      | _ -> bad ("a block laid over a family of rows is " ^ form)
    in
    let v, rest = pair " from " family in
    let lo, rest = pair " to " rest in
    let hi, rest = pair " if " rest in
    let mask, member = pair " . " rest in
    let member =
      match target families member with
      | [ f ] when f.lkind = Qppm_ast.X && f.lsel = None -> f
      | _ -> bad ("the family names one X row: " ^ form)
    in
    Stmt
      (TransversalFan
         {
           ugate = "CX";
           ucover = cover;
           ufan =
             {
               fbinder = identifier v;
               flo = expr lo;
               fhi = expr hi;
               fmask = expr mask;
               ffactor = member;
               finput = false;
               fsrc = None;
               frec = None;
             };
         })
  end
  else if prefix "transversal " t then begin
    if !active <> None then bad "a transversal gate inside an active merge";
    match List.filter (fun w -> w <> "") (P.split_top ' ' (drop 12 t)) with
    | gate :: blist ->
        let block b =
          let f, (i, tail) = named_group b in
          if tail <> "" then bad "a transversal gate acts on blocks FAMILY[index]";
          block_factor f (expr i)
        in
        (* a row is written as a Pauli factor, `X[F[e][l]]`: its letter, then one bracket group *)
        let is_row b = String.length b > 2 && b.[1] = '[' && (b.[0] = 'X' || b.[0] = 'Y' || b.[0] = 'Z') in
        let rows bs = target families (String.concat " " bs) in
        let one_letter k (fs : lfactor list) =
          List.for_all (fun (f : lfactor) -> f.lkind = k && f.lsel = None) fs
        in
        let cover_form = "`transversal CX F[a] X[G[b][j]] ..` or `transversal CX Z[G[b][j]] .. F[a]`" in
        let tblocks =
          if not (List.exists is_row blist) then begin
            let tblocks = List.map block blist in
            (match (gate, List.length tblocks) with
            | ("CX" | "CZ" | "XCX"), 2 | ("H" | "S" | "Sdg"), 1 -> ()
            | _ -> bad "a transversal gate is `transversal CX|CZ|XCX F[a] F[b]` or `transversal H|S|Sdg F[a]`");
            tblocks
          end
          else begin
            if gate <> "CX" then bad ("a block and logical rows take `transversal CX`: " ^ cover_form);
            match (blist, List.rev blist) with
            | cover :: (_ :: _ as rs), _ when (not (is_row cover)) && List.for_all is_row rs ->
                let rs = rows rs in
                if not (one_letter Qppm_ast.X rs) then
                  bad ("after the block, the rows are X rows: " ^ cover_form);
                Qec_ast.cover_operands (block cover) Qppm_ast.X rs
            | _, cover :: (_ :: _ as rs) when (not (is_row cover)) && List.for_all is_row rs ->
                let rs = rows (List.rev rs) in
                if not (one_letter Qppm_ast.Z rs) then
                  bad ("before the block, the rows are Z rows: " ^ cover_form);
                Qec_ast.cover_operands (block cover) Qppm_ast.Z rs
            | _ -> bad ("a transversal gate on logical rows is " ^ cover_form)
          end
        in
        Stmt (Transversal { tgate = gate; tblocks })
    | [] -> bad "a transversal gate names its gate and its blocks"
  end
  else if prefix "frame clifford on " t then begin
    (* `frame clifford on F[b] [-]P`: every factor of P on F[b] *)
    let blk, rest =
      match P.split_top ' ' (drop 18 t) |> List.map trim |> List.filter (( <> ) "") with
      | b :: rest -> (b, String.concat " " rest)
      | [] -> bad "`frame clifford on` names a block"
    in
    let f, (i, tail) = named_group blk in
    if tail <> "" then bad "the block of a Clifford frame is FAMILY[index]";
    let neg, axis = if prefix "-" rest then (true, drop 1 rest) else (false, rest) in
    let axis = target families axis in
    if axis = [] then bad "a Clifford frame has a Pauli product";
    List.iter
      (fun (x : lfactor) ->
        if x.lfam <> f || fold x.patch <> fold (expr i) then
          bad ("every factor of a Clifford frame is on its block " ^ blk))
      axis;
    Stmt (CliffordFrame { cfneg = neg; cfaxis = axis })
  end
  else if prefix "frame on " t then conditional_frame families (drop 9 t)
  else if prefix "frame " t then Stmt (Frame (target families (drop 6 t)))
  else begin
    let reverse, t = if prefix "uncompute " t then (true, trim (drop 10 t)) else (false, t) in
    match String.index_opt t '(' with
    | Some i ->
        if !active <> None then bad "gadget call crosses an active merge boundary";
        let name = identifier (trim (String.sub t 0 i)) in
        let args, tail = group '(' ')' (drop i t) in
        if tail <> "" then bad "trailing text after gadget call";
        Call
          ( (if reverse then Qec_ast.rev_prefix ^ name else name),
            if trim args = "" then [] else List.map expr (P.split_top ',' args) )
    | None -> bad ("unsupported QEC instruction `" ^ t ^ "`")
  end

(* The line of the innermost statement is the one to read: a block keeps the line that a statement in it has named. *)
let at (line : P.line) action =
  let named m = String.length m > 5 && prefix "line " m && m.[5] >= '0' && m.[5] <= '9' in
  try action ()
  with Error m | P.Parse_error m | Failure m | Machine_decl.Bad m ->
    bad (if named m then m else Printf.sprintf "line %d: %s" line.ln m)

let rec block families templates indentation lines =
  let active = ref None in
  let rec read acc = function
    | (l : P.line) :: rest when l.ind >= indentation ->
        if l.ind <> indentation then at l (fun () -> bad "unexpected indentation");
        let p, rest =
          at l (fun () ->
              if prefix "for " l.txt then begin
                if !active <> None then bad "loop crosses an active merge boundary";
                if not (P.ends_with ":" l.txt) then bad "loop must end with `:`";
                let lo, r = pair " <= " (P.drop_r 1 (drop 4 l.txt)) in
                let v, hi = pair " < " r in
                let body, rest =
                  match rest with
                  | c :: _ when c.P.ind > l.ind -> block families templates c.ind rest
                  | _ -> bad "loop has no body"
                in
                (ForRange (identifier v, expr lo, expr hi, body), rest)
              end
              else if prefix "when " l.txt then begin
                if !active <> None then bad "guard crosses an active merge boundary";
                if not (P.ends_with ":" l.txt) then bad "guard must end with `:`";
                let reads = selectors (P.drop_r 1 (drop 5 l.txt)) in
                let body, rest =
                  match rest with
                  | c :: _ when c.P.ind > l.ind -> block families templates c.ind rest
                  | _ -> bad "guard has no body"
                in
                (Guard (reads, body), rest)
              end
              else (leaf families templates active l.txt, rest))
        in
        read (p :: acc) rest
    | rest ->
        if !active <> None then bad "unclosed canonical merge at end of block";
        (seq_all (List.rev acc), rest)
  in
  read [] lines

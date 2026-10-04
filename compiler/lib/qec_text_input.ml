(** Strict text entry for declared-code extraction and canonical product surgery.
    This reader never invokes R1 or selects a replacement code. Unsupported
    constructs are errors, including constructs whose hidden binding metadata
    cannot yet be reconstructed. R2 remains the sole lowering implementation. *)
open Qec_ast
open Gexpr
module P = Qppm_parse

exception Error of string
let bad text = raise (Error text)
let trim = String.trim
let prefix = P.starts_with
let drop = P.drop
let identifier s =
  let char = function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '!' -> true | _ -> false in
  if s = "" || (s.[0] >= '0' && s.[0] <= '9') || not (String.for_all char s)
  then bad ("invalid identifier `" ^ s ^ "`"); s
(* Target indices include generated rv_ binders, remainder and table maxima.
   Feeding them back through the QPPM source grammar rejects valid compiler output. *)
let expr s = Resource_expr.parse ~tables:true (trim s)
let split sep s = List.map trim (P.split_top_str sep s)
let pair sep s = match split sep s with
  | [a;b] when a <> "" && b <> "" -> a,b
  | _ -> bad ("expected two operands separated by `" ^ sep ^ "`")

(* Consume one balanced bracket group and retain, rather than discard, its tail. *)
let group left right s =
  let s = trim s in
  if s = "" || s.[0] <> left then bad ("expected " ^ String.make 1 left);
  let rec close i depth =
    if i = String.length s then bad "unclosed delimiter";
    let d = if s.[i] = left then depth+1 else if s.[i] = right then depth-1 else depth in
    if d = 0 then i else close (i+1) d in
  let j = close 0 0 in
  String.sub s 1 (j-1), trim (drop (j+1) s)

let named_group s = match String.index_opt s '[' with
  | None -> bad "expected a named bracket group"
  | Some i -> identifier (trim (String.sub s 0 i)), group '[' ']' (drop i s)

let band name s =
  if not (prefix (name ^ "[") s) || not (P.ends_with ")" s) then
    bad ("expected " ^ name ^ "[lo,hi)");
  let inside = String.sub s (String.length name+1) (String.length s-String.length name-2) in
  match P.split_top ',' inside with
  | [lo;hi] -> {lo=expr lo;hi=expr hi}
  | _ -> bad "expected a half-open band with exactly two endpoints"

let address families s =
  let fam,(blk,tail) = named_group s in
  let log,tail = group '[' ']' tail in
  if tail <> "" then bad "trailing text after QEC address";
  if not (List.exists (function FFam(_,_,f) -> f=fam | _ -> false) families) then
    bad ("undeclared data family `" ^ fam ^ "` (merged parents need explicit reconstruction)");
  {fam;blk=expr blk;log=expr log}

let factor families s =
  let kind,tail = match String.index_opt s '[' with
    | Some i -> String.sub s 0 i, drop i s | None -> bad "expected a Pauli factor" in
  let inside,tail = group '[' ']' tail in
  if tail <> "" then bad "expected exactly one Pauli factor";
  let a = address families inside in
  let k = match kind with "X" -> Qppm_ast.X | "Y" -> Qppm_ast.Y
    | "Z" -> Qppm_ast.Z | _ -> bad "expected X, Y, or Z" in
  {lfam=a.fam;patch=a.blk;logical=a.log;lkind=k;bound_depth=0}

(* Keep each half-open parity band separate: commas inside a band are not
   conjunctions, and overlapping/empty groups must not be deduplicated. *)
let selectors s =
  if trim s = "" then [] else
  List.map (fun item ->
    let item=trim item in
    if prefix "c[" item then SelBits(CRec,band "c" item,0)
    else if prefix "syndrome[" item then SelBits(CSyn,band "syndrome" item,0)
    else bad "expected an explicit c[lo,hi) or syndrome[lo,hi) selector")
    (P.split_top ',' s)

let target families s =
  let parts=P.split_top ' ' s |> List.map trim |> List.filter ((<>) "") in
  if parts=[] then bad "expected at least one Pauli factor";
  List.map (factor families) parts

let conditional_frame families s =
  let parts=P.split_top ' ' s |> List.map trim |> List.filter ((<>) "") in
  let rec separate rev = function
    | [] -> bad "conditional frame has no Pauli target"
    | word::rest when List.exists (fun head -> prefix head word) ["X[";"Y[";"Z["] ->
        selectors (String.concat " " (List.rev rev)),
        target families (String.concat " " (word::rest))
    | word::rest -> separate (word::rev) rest in
  let reads,axis=separate [] parts in
  Stmt(CondFrame(reads,axis))

let formal s =
  let s=trim s in
  if String.contains s '[' then
    let ty,(count,name) = named_group s in FFam(ty,expr count,identifier name)
  else FIdx(identifier s)

let signature s =
  let fields,tail = group '[' ']' s in
  let args,tail = group '(' ')' tail in
  if tail <> ":" then bad "declaration must end with `:`";
  let bindings = P.split_top ',' fields |> List.map (pair ":") in
  let canonical = List.map (fun (k,v) ->
    (match k with "q" -> "LogicData" | "anc" -> "ancilla" | _ -> k),expr v) bindings in
  let keys=List.map fst canonical in
  if List.sort String.compare keys <> ["LogicData";"ancilla";"c"] then
    bad "declaration requires exactly LogicData, c, and ancilla bounds";
  let totals={t_qubits=List.assoc "LogicData" canonical;t_bits=List.assoc "c" canonical;
    t_anc=List.assoc "ancilla" canonical} in
  totals,(if trim args = "" then [] else List.map formal (P.split_top ',' args))

let commuting = function
  | "proved" -> true | "required" -> false
  | _ -> bad "expected commuting=proved or commuting=required"

(* The code blocks of the file being read, for the `phase=` check of an extraction. *)
let declared_codes : Code.block list ref = ref []

(* A surgery binding is local to this straight-line lexical block. R2 also has
   one active merge; crossing a loop/guard/call boundary needs a separate protocol. *)
let leaf families templates active t =
  if t="skip" then Skip
  else if prefix "alloc " t then
    let s=drop 6 t in
    if prefix "LogicalAncilla[" s then Stmt(Alloc(ALogical,band "LogicalAncilla" s))
    else Stmt(Alloc(APhys,band "ancilla" s))
  else if prefix "prepare |+> -> " t then Stmt(PrepPlus(band "ancilla" (drop 15 t)))
  else if prefix "prepare |Y+> -> " t then
    Stmt(PrepState(PSYPlus,band "LogicalAncilla" (drop 16 t)))
  else if List.length (split " = merge " t)=2 then begin
    if !active<>None then bad "a canonical merge is already active in this block";
    let names,rest=pair " = merge " t in
    let mty,mname=match Machine_decl.words names with
      | [ty;name] -> identifier ty,identifier name | _ -> bad "expected template and merge name" in
    if List.exists (function FFam(_,_,name) -> name=mname | _ -> false) families then
      bad "merge name shadows a declared family";
    let base,count=match List.assoc_opt mty templates with
      | Some x -> x | None -> bad ("undeclared canonical product template `" ^ mty ^ "`") in
    let factors,rest=pair " with " rest in
    let tgt=target families factors in
    if List.length tgt<>count then bad "merge factor count differs from its template";
    List.iter (fun f -> if not(List.exists (function
      | FFam(ty,_,name) -> (ty=base || base=Qec_families.operand_base) && name=f.lfam | _ -> false) families) then
      bad "merge operand code differs from its template base") tgt;
    let anc,rest=pair " checks " rest in
    let checks,rest=pair " -> " rest in
    let output,proof=pair " commuting=" rest in
    let m={mty;mname;manc=band "ancilla" anc;mcheck_anc=band "ancilla" checks;
      mout=band "c" output;mcommuting=commuting proof} in
    active:=Some(m,tgt);Stmt(MergeOp(tgt,Some m))
  end else if List.length (split " = split " t)=2 then begin
    let factors,name=pair " = split " t in
    let yields=target families factors in
    (match !active with
     | Some(m,tgt) when m.mname=name && tgt=yields -> active:=None
     | _ -> bad "split does not return the active merge's exact operands");
    Stmt(Split(Some{sblk=identifier name;yields}))
  end else if prefix "ppmrot(" t then begin
    let angle,rest=group '(' ')' (drop 6 t) in
    let rneg,angle=if prefix "-" angle then true,drop 1 angle else false,angle in
    if not(prefix "pi/2^" angle) then bad "expected a dyadic Pauli rotation angle";
    let raxis,rest=pair " with " rest in
    let rmagic,rest=pair " magic states rounds=" rest in
    let rrounds,rest=pair " ancilla[" rest in
    let ranc,rest=pair " c[" ("ancilla[" ^ rest) in
    let rbits,proof=pair " requires=commuting_factors(P) commuting=" ("c[" ^ rest) in
    Stmt(PpmRot{rneg;rexp=expr(drop 5 angle);raxis=target families raxis;
      rmagic=expr rmagic;rrounds=expr rrounds;ranc=band "ancilla" ranc;
      rbits=band "c" rbits;rcommuting=commuting proof})
  end else if List.length (split " magic " t)=2 then begin
    let count,rest=pair " magic " t in
    let species,dst=pair " -> " rest in
    let kind=match species with "|T>" -> MTState | "|CCZ>" -> MCczState
      | _ -> bad "unknown magic state species" in
    Stmt(Magic(kind,expr count,Some(band "LogicalAncilla" dst)))
  end
  else if prefix "extract " t then begin
    let addr,rest=pair " rounds=" (drop 8 t) in
    (* `extract ADDR phase=NAME rounds=...`: one declared check phase of the block's code
       (YOKED_COLD_STORAGE_PROPOSAL.md, P1); without it, every declared check. *)
    let addr,ephase=match split " phase=" addr with
      | [a] -> a,None
      | [a;p] when a<>"" -> a,Some(identifier p)
      | _ -> bad "expected `extract ADDR [phase=NAME] rounds=...`" in
    let rounds,rest=pair " using " rest in
    let anc,dst=pair " -> " rest in
    let fam,_=named_group addr in
    let a,parents=match !active with
      | Some(m,tgt) when fam=m.mname ->
          (* A merge extraction measures every check of every parent block: a phase selects
             checks of one declared code block, not of a merged one. *)
          if ephase<>None then bad "a merge extraction measures every parent check; `phase=` is not allowed on it";
          let a=address (FFam(m.mty,Lit 1,m.mname)::families) addr in
          if a.blk<>Lit 0 || a.log<>Lit 0 then bad "a merge is addressed at [0][0]";
          a,tgt
      | _ -> let a=address families addr in
          a,[{lfam=a.fam;patch=a.blk;logical=a.log;lkind=Qppm_ast.Z;bound_depth=0}] in
    (match ephase with
     | None -> ()
     | Some p ->
         let code=List.find_map (function FFam(ty,_,f) when f=a.fam -> Some ty | _ -> None) families in
         match Option.bind code (fun ty -> List.find_opt (fun (c:Code.block) -> c.Code.name=ty) !declared_codes) with
         | None -> bad ("`phase=" ^ p ^ "` on family `" ^ a.fam ^ "`, whose code is not a declared code block")
         | Some c ->
             if not (List.exists (fun (ph:Code.phase) -> ph.Code.pname=p) c.Code.phases) then
               bad ("code `" ^ c.Code.name ^ "` declares no check phase `" ^ p ^ "`"));
    Stmt(Extract(expr rounds,Some {eblk=a;eblocks=List.length parents;eparents=Some parents;
      eanc=Some(band "ancilla" anc);edst=band "syndrome" dst; ephase}))
  end else if prefix "decode rounds=" t then begin
    let rest=drop 14 t in
    let rg,name,rounds,dst = match split " syndrome[" rest with
      | [r;b] -> CSyn,"syndrome",r,"syndrome[" ^ b
      | _ -> let r,b=pair " c[" rest in CRec,"c",r,"c[" ^ b in
    Stmt(Decode(expr rounds,Some(rg,band name dst)))
  end else if prefix "measure " t then
    let f,dst=pair " -> " (drop 8 t) in Stmt(MeasLogical(factor families f,band "c" dst))
  else if prefix "frame on " t then conditional_frame families (drop 9 t)
  else if prefix "frame " t then Stmt(Frame (target families (drop 6 t)))
  else begin
    let reverse,t = if prefix "uncompute " t then true,trim(drop 10 t) else false,t in
    match String.index_opt t '(' with
    | Some i ->
        if !active<>None then bad "gadget call crosses an active merge boundary";
        let name=identifier(trim(String.sub t 0 i)) in
        let args,tail=group '(' ')' (drop i t) in
        if tail <> "" then bad "trailing text after gadget call";
        Call((if reverse then Qec_ast.rev_prefix ^ name else name),
          if trim args="" then [] else List.map expr (P.split_top ',' args))
    | None -> bad ("unsupported QEC instruction `" ^ t ^ "`")
  end

let at (line:P.line) action =
  try action () with
  | Error m | P.Parse_error m | Failure m | Machine_decl.Bad m ->
      bad (Printf.sprintf "line %d: %s" line.ln m)

let rec block families templates indentation lines =
  let active=ref None in
  let rec read acc = function
    | (l:P.line)::rest when l.ind >= indentation ->
        if l.ind <> indentation then at l (fun () -> bad "unexpected indentation");
        let p,rest = at l (fun () ->
          if prefix "for " l.txt then begin
            if !active<>None then bad "loop crosses an active merge boundary";
            if not (P.ends_with ":" l.txt) then bad "loop must end with `:`";
            let lo,r = pair " <= " (P.drop_r 1 (drop 4 l.txt)) in
            let v,hi=pair " < " r in
            let body,rest = match rest with
              | c::_ when c.P.ind > l.ind -> block families templates c.ind rest
              | _ -> bad "loop has no body" in
            ForRange(identifier v,expr lo,expr hi,body),rest
          end else if prefix "when " l.txt then begin
            if !active<>None then bad "guard crosses an active merge boundary";
            if not (P.ends_with ":" l.txt) then bad "guard must end with `:`";
            let reads=selectors (P.drop_r 1 (drop 5 l.txt)) in
            let body,rest=match rest with
              | c::_ when c.P.ind>l.ind -> block families templates c.ind rest
              | _ -> bad "guard has no body" in
            Guard(reads,body),rest
          end else leaf families templates active l.txt,rest) in
        read (p::acc) rest
    | rest ->
        if !active<>None then bad "unclosed canonical merge at end of block";
        seq_all(List.rev acc),rest in
  read [] lines

let parse text =
  let params=ref [] and witness=ref [] and codes=ref [] and gadgets=ref [] in
  let merged=ref [] in
  let program=ref None and seen=Hashtbl.create 8 in
  let once key = if Hashtbl.mem seen key then bad ("duplicate " ^ key);
    Hashtbl.add seen key () in
  declared_codes:=[];
  let rec top = function
    | [] -> ()
    | (l:P.line)::rest ->
      let remaining=at l (fun () ->
        if l.ind <> 0 then bad "unexpected top-level indentation";
        if prefix "params " l.txt then begin
          once "params"; params:=List.map (fun s -> identifier(trim s))
            (String.split_on_char ',' (drop 7 l.txt));rest
        end else if prefix "witness " l.txt then begin
          once "witness"; witness:=List.map (fun s -> let k,v=pair "=" s in
            match int_of_string_opt v with Some n when n>=0 -> identifier k,n
            | _ -> bad "witness must contain natural-number literals")
            (String.split_on_char ',' (drop 8 l.txt));rest
        end else if l.txt="codes:" then begin
          once "codes";
          let rec take acc = function c::cs when c.P.ind>0 -> take(c::acc)cs
            | cs -> List.rev acc,cs in
          let rows,rest=take [] rest in
          let templates,rows=List.partition (fun c ->
            List.length(split " = canonical_product base=" c.P.txt)=2) rows in
          codes:=P.parse_codes_block rows;
          declared_codes:= !codes;
          if List.exists(fun c->c.Code.name=Qec_families.operand_base) !codes then
            bad "reserved operand-code descriptor name";
          merged:=List.map (fun (row:P.line) -> at row (fun () ->
            let name,rest=pair " = canonical_product base=" row.txt in
            let base,rest=pair " factors=" rest in
            let count,suffix=pair " requires=" rest in
            let expected="commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 " ^
              "k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 " ^
              "checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes " ^
              "check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z" in
            if suffix<>expected then bad "unsupported canonical product specification";
            let name=identifier name and base=identifier base in
            once ("code " ^ name);
            if base<>Qec_families.operand_base && not(List.exists (fun c -> c.Code.name=base) !codes) then
              bad "canonical product base code is undeclared";
            if List.exists (fun c -> c.Code.name=name) !codes then
              bad "canonical product shadows a base code";
            match int_of_string_opt count with
            | Some n when n>0 -> name,base,n | _ -> bad "factor count must be positive")) templates;
          if !codes=[] then bad "empty codes declaration";rest
        end else if prefix "program[" l.txt || prefix "gadget " l.txt then begin
          let is_program=prefix "program[" l.txt in
          let name,sigtext=if is_program then (once "program";"program",drop 7 l.txt)
            else let s=drop 7 l.txt in match String.index_opt s '[' with
              | Some i -> identifier(trim(String.sub s 0 i)),drop i s
              | None -> bad "gadget requires declared bounds" in
          let totals,formals=signature sigtext in
          let templates=List.map (fun (n,b,k) -> n,(b,k)) !merged in
          let body,rest=match rest with c::_ when c.P.ind>0 -> block formals templates c.ind rest
            | _ -> bad "declaration has no body (write skip explicitly for an empty program)" in
          if is_program then program:=Some(totals,formals,body)
          else gadgets:={gname=name;gformals=formals;gbody=body;gtotals=totals}::!gadgets;
          rest
        end else bad ("unsupported top-level QEC declaration `" ^ l.txt ^ "`")) in
      top remaining in
  top(P.layout text);
  let totals,formals,body=match !program with Some p -> p | None -> bad "missing program" in
  if !codes=[] then bad "missing code specification";
  let gs=List.rev !gadgets in
  let inferred=Qec_ast.totals_env gs body in
  {params= !params;witness= !witness;codes= !codes;merged_decls= !merged;gadgets=gs;
   prog_formals=formals;prog_q=Some totals.t_qubits;prog_c=Some totals.t_bits;
   prog_anc=Some totals.t_anc;body;
   ftotals={totals with t_bits=Qec_ast.max_idx totals.t_bits inferred.t_bits}}

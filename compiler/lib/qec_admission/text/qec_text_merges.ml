(* The .qec reader: the canonical merges, one product or a batch, and their splits. *)

open Qec_ast
module P = Qppm_parse
open Qec_text_operands
open Qec_text_scope

(* The member of a family and where its selection bits come from: `FACTOR`, `FACTOR mask=record c[E]` (records
   of this unit, Qec_ast.fan.frec) or `FACTOR mask=input [source c[E]]` (host input, Qec_ast.fan.finput). *)
let family_member (scope : t) (text : string) =
  let text, frec =
    match split " mask=record c[" text with
    | [ m ] -> (m, None)
    | [ m; r ] when P.ends_with "]" r -> (m, Some (expr (String.sub r 0 (String.length r - 1))))
    | _ -> bad "expected `. FACTOR mask=record c[E]`"
  in
  let text, finput, fsrc =
    match split " mask=input" text with
    | [ m ] -> (m, false, None)
    | [ m; "" ] -> (m, true, None)
    | [ m; s ] when prefix "source c[" s && P.ends_with "]" s ->
        (m, true, Some (expr (String.sub s 9 (String.length s - 10))))
    | _ -> bad "expected `. FACTOR [mask=input [source c[E]]]`"
  in
  match target scope.families text with
  | [ factor ] -> (factor, finput, fsrc, frec)
  | _ -> bad "a merge family names one factor"

(* `<fixed factors> * PROD v from lo to hi if mask . <member>` *)
let fixed_and_family (scope : t) (factors : string) : string * fan option =
  match split " * PROD " factors with
  | [ fixed ] -> (fixed, None)
  | [ fixed; family ] ->
      let v, rest = pair " from " family in
      let lo, rest = pair " to " rest in
      let hi, rest = pair " if " rest in
      let mask, member = pair " . " rest in
      let ffactor, finput, fsrc, frec = family_member scope member in
      let fmask = expr mask in
      if finput && not (reads_array fmask) then
        bad "`mask=input` on a family whose mask reads no array: its selection is a compile-time value";
      ( fixed,
        Some { fbinder = identifier v; flo = expr lo; fhi = expr hi; fmask; ffactor; finput; fsrc; frec } )
  | _ -> bad "a merge target has at most one family"

(* A factor's family has the template's base code, or is an encoded ancilla block of that code. *)
let has_base_code (scope : t) ~(base : string) (f : lfactor) : bool =
  let any = base = Qec_families.operand_base in
  List.exists
    (function
      | FFam (ty, _, name) -> (
          ((ty = base || any) && name = f.lfam)
          || name = Qec_ast.lanc
             && match Qec_ast.lanc_code f.lfam with Some code -> code = base || any | None -> false)
      | _ -> false)
    scope.families

(* `ancilla[..) checks ancilla[..) -> c[..) commuting=..`, the end of every merge *)
let merged ~(mty : string) ~(mname : string) ~(mfan : fan option) (text : string) : merged_blk =
  let anc, rest = pair " checks " text in
  let checks, rest = pair " -> " rest in
  let output, proof = pair " commuting=" rest in
  {
    mty;
    mname;
    manc = band "ancilla" anc;
    mcheck_anc = band "ancilla" checks;
    mout = band "c" output;
    mcommuting = commuting proof;
    mfan;
  }

let template (scope : t) ~(kind : string) (mty : string) : string * int =
  match List.assoc_opt mty scope.templates with
  | Some template -> template
  | None -> bad (Printf.sprintf "undeclared canonical %s template `%s`" kind mty)

(* `TEMPLATE NAME = merge <factors> with ..` *)
let merge (scope : t) (text : string) : prog =
  no_open_merge scope "a canonical merge is already active in this block";
  let names, rest = pair " = merge " text in
  let mty, mname = binding ~expected:"expected template and merge name" names in
  if List.exists (function FFam (_, _, name) -> name = mname | _ -> false) scope.families then
    bad "merge name shadows a declared family";
  let base, count = template scope ~kind:"product" mty in
  let factors, rest = pair " with " rest in
  let fixed, mfan = fixed_and_family scope factors in
  let operands = target scope.families fixed in
  if List.length operands <> count then bad "merge factor count differs from its template";
  if not (List.for_all (has_base_code scope ~base) operands) then
    bad "merge operand code differs from its template base";
  let m = merged ~mty ~mname ~mfan rest in
  scope.merge <- Some (m, operands);
  Stmt (MergeOp (operands, Some m))

(* `TEMPLATE NAME = mergebatch <product> & <product> .. with ..` *)
let merge_batch (scope : t) (text : string) : prog =
  no_open_merge scope "a canonical merge is already active in this block";
  let names, rest = pair " = mergebatch " text in
  let mty, mname = binding ~expected:"expected template and batch name" names in
  let _, count = template scope ~kind:"batch" mty in
  let products, rest = pair " with " rest in
  let products = List.map (target scope.families) (split_list " & " products) in
  if List.length products <> count then bad "batch product count differs from its template";
  let m = merged ~mty ~mname ~mfan:None rest in
  scope.merge <- Some (m, List.concat products);
  Stmt (MergeBatch (products, Some m))

(* `<factors> = split NAME`, which closes the open merge *)
let split_merge (scope : t) (text : string) : prog =
  let factors, name = pair " = split " text in
  let yields = target scope.families factors in
  (match scope.merge with
  | Some (m, operands) when m.mname = name && operands = yields -> scope.merge <- None
  | _ -> bad "split does not return the active merge's exact operands");
  Stmt (Split (Some { sblk = identifier name; yields }))

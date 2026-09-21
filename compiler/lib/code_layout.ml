(* Fixed logical-wire assignments are compilation inputs, not new PPM operations. *)
open Gexpr

type family = { name : string; code : Code.block; lo : int; hi : int }
type t = family list
exception Invalid of string
let bad fmt = Printf.ksprintf (fun s -> raise (Invalid s)) fmt
let blocks f = checked_add (f.hi-f.lo) (f.code.Code.k-1) / f.code.Code.k
let formals fs = List.map (fun f -> Qec_ast.FFam(f.code.name,Lit(blocks f),f.name)) fs
let block_count fs = List.fold_left (fun n f -> checked_add n (blocks f)) 0 fs
let codes fs = List.sort_uniq (fun a b -> compare a.Code.name b.Code.name)
  (List.map (fun f -> f.code) fs)

let validate fs =
  if fs=[] then bad "layout: at least one family is required";
  ignore(List.fold_left (fun finish f ->
    let valid_name s = s<>"" && not(s.[0]>='0' && s.[0]<='9') &&
      String.for_all (function 'a'..'z'|'A'..'Z'|'0'..'9'|'_' -> true|_->false) s in
    if not(valid_name f.name) || f.name="LogicalAncilla" || Qppm_parse.starts_with "rv_" f.name then
      bad "layout: invalid or reserved family `%s`" f.name;
    if f.lo<>finish || f.hi<=f.lo then
      bad "layout: ranges must be contiguous, ordered and disjoint (expected wire %d)" finish;
    if f.code.d<=0 || f.code.k<=0 || f.code.name="operand_codes" then bad "layout: invalid or reserved code";
    let wf=Code.check_wf f.code in
    if not wf.wf_ok then bad "layout: invalid code %s: %s" f.code.name (String.concat "; " wf.wf_notes);
    f.hi) 0 fs);
  if List.length fs<>List.length(List.sort_uniq compare (List.map (fun f->f.name) fs)) then
    bad "layout: duplicate family name";
  List.iter (fun f -> List.iter (fun other ->
    if f.code.name=other.code.name && f.code<>other.code then bad "layout: inconsistent code %s" f.code.name) fs) fs

let parse ~declared text =
  let family line = match Machine_decl.words (String.trim line) with
    | [name;code;distance;range] ->
        let value prefix s =
          if not(Qppm_parse.starts_with prefix s) then bad "layout: expected %s" prefix;
          Qppm_parse.drop (String.length prefix) s in
        let valid_name s = s<>"" && not(s.[0]>='0' && s.[0]<='9') &&
          String.for_all (function 'a'..'z'|'A'..'Z'|'0'..'9'|'_' -> true|_->false) s in
        if not(valid_name name) || name="LogicalAncilla" || Qppm_parse.starts_with "rv_" name then
          bad "layout: invalid or reserved family `%s`" name;
        let d=try int_of_string(value "d=" distance) with Failure _ -> bad "layout: invalid distance" in
        let span=value "wires=[" range in
        if not(Qppm_parse.ends_with ")" span) then bad "layout: expected wires=[lo,hi)";
        let lo,hi=match String.split_on_char ',' (String.sub span 0 (String.length span-1)) with
          | [a;b] -> (try int_of_string a,int_of_string b with Failure _ -> bad "layout: integer wire endpoints required")
          | _ -> bad "layout: expected two wire endpoints" in
        let code=try Code.resolve ~declared code d with Failure s -> bad "layout: %s" s in
        if d<=0 || code.d<>d || code.k<=0 || lo<0 || hi<=lo then bad "layout: invalid code or wire range";
        let wf=Code.check_wf code in
        if not wf.wf_ok then bad "layout: invalid code %s: %s" code.name (String.concat "; " wf.wf_notes);
        {name;code;lo;hi}
    | _ -> bad "layout: expected FAMILY CODE d=D wires=[LO,HI)" in
  let fs=String.split_on_char '\n' text |> List.map String.trim |> List.filter ((<>) "")
    |> List.map family in
  validate fs;
  fs

let validate_width fs = function
  | Some e when fold(of_gexpr e)=Lit((List.hd(List.rev fs)).hi) -> ()
  | _ -> bad "layout: program logical width must equal the fixed mapping's complete wire range"

(* Interval reasoning is universal over loop binders, never based on a witness. *)
let rec interval binders expression =
  let expression=fold expression in
  let pair a b f = match interval binders a,interval binders b with
    | Some(a,b),Some(c,d) -> Some(f a b c d) | _ -> None in
  match expression with
  | Lit n when n>=0 -> Some(n,n)
  | Var v -> (match List.assoc_opt v binders with
      | Some(lo,hi) -> (match interval (List.remove_assoc v binders) lo,
          interval (List.remove_assoc v binders) hi with
          | Some(a,_),Some(_,d) when d>a -> Some(a,d-1) | _ -> None)
      | None -> None)
  | Add(a,b) -> pair a b (fun a b c d -> checked_add a c,checked_add b d)
  | Sub(a,b) -> pair a b (fun a b c d -> max 0 (a-d),max 0 (b-c))
  | Mul(a,b) -> pair a b (fun a b c d -> checked_mul a c,checked_mul b d)
  | Div(a,Lit d) when d>0 -> Option.map (fun(a,b)->a/d,b/d) (interval binders a)
  | Mod(a,Lit d) when d>0 -> Option.map (fun _ -> 0,d-1) (interval binders a)
  | _ -> None

let resolve fs ~binders wire =
  let binders=List.map (fun(v,lo,hi)->v,(lo,hi)) binders in
  match interval binders wire with
  | Some(lo,hi) -> (match List.find_opt (fun f -> lo>=f.lo && hi<f.hi) fs with
      | Some f -> let local=fold(Sub(wire,Lit f.lo)) in
          f.name,fold(Div(local,Lit f.code.k)),fold(Mod(local,Lit f.code.k))
      | None -> bad "layout: wire expression %s crosses a family boundary or is out of range" (pp wire))
  | None -> bad "layout: cannot establish a single code family for wire %s; use a fixed range or bounded loop" (pp wire)

let code_for fs ~ancilla family =
  if family="LogicalAncilla" then ancilla else
  match List.find_opt (fun f->f.name=family) fs with
  | Some f -> f.code | None -> bad "layout: unknown family %s" family

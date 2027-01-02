(* The .qec reader: names, bands, addresses and selectors. *)

open Qec_ast
module P = Qppm_parse

exception Error of string

let bad text = raise (Error text)
let trim = String.trim
let prefix = P.starts_with
let drop = P.drop

let identifier s =
  let char = function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '!' -> true | _ -> false in
  (* `LogicalAncilla@CODE`, the family of the encoded ancilla blocks of a declared code *)
  let name = match Qec_ast.lanc_code s with Some code -> code | None -> s in
  if name = "" || (name.[0] >= '0' && name.[0] <= '9') || not (String.for_all char name) then
    bad ("invalid identifier `" ^ s ^ "`");
  s

(* Target indices include generated rv_ binders, remainder and table maxima.
   Feeding them back through the QPPM source grammar rejects valid compiler output. *)
let expr s = Resource_expr.parse ~tables:true (trim s)
let split sep s = List.map trim (P.split_top_str sep s)

(* every top-level operand of a list (`split` cuts at the first separator only) *)
let rec split_list sep s = match split sep s with [ a; b ] -> a :: split_list sep b | l -> l

let pair sep s =
  match split sep s with
  | [ a; b ] when a <> "" && b <> "" -> (a, b)
  | _ -> bad ("expected two operands separated by `" ^ sep ^ "`")

(* Consume one balanced bracket group and retain, rather than discard, its tail. *)
let group left right s =
  let s = trim s in
  if s = "" || s.[0] <> left then bad ("expected " ^ String.make 1 left);
  let rec close i depth =
    if i = String.length s then bad "unclosed delimiter";
    let d = if s.[i] = left then depth + 1 else if s.[i] = right then depth - 1 else depth in
    if d = 0 then i else close (i + 1) d
  in
  let j = close 0 0 in
  (String.sub s 1 (j - 1), trim (drop (j + 1) s))

let named_group s =
  match String.index_opt s '[' with
  | None -> bad "expected a named bracket group"
  | Some i -> (identifier (trim (String.sub s 0 i)), group '[' ']' (drop i s))

let band name s =
  if (not (prefix (name ^ "[") s)) || not (P.ends_with ")" s) then bad ("expected " ^ name ^ "[lo,hi)");
  let inside = String.sub s (String.length name + 1) (String.length s - String.length name - 2) in
  match P.split_top ',' inside with
  | [ lo; hi ] -> { lo = expr lo; hi = expr hi }
  | _ -> bad "expected a half-open band with exactly two endpoints"

(* `LogicalAncilla@CODE[lo,hi)`: the code and the band *)
let typed_band s =
  match String.index_opt s '[' with
  | Some i when P.ends_with ")" s ->
      let fam = identifier (trim (String.sub s 0 i)) in
      Option.map (fun code -> (code, band fam s)) (Qec_ast.lanc_code fam)
  | _ -> None

let address families s =
  let fam, (blk, tail) = named_group s in
  let log, tail = group '[' ']' tail in
  if tail <> "" then bad "trailing text after QEC address";
  (* `LogicalAncilla@CODE` is declared by `LogicalAncilla`, in whose frame its blocks are numbered *)
  let declared = if Qec_ast.lanc_code fam <> None then Qec_ast.lanc else fam in
  if not (List.exists (function FFam (_, _, f) -> f = declared | _ -> false) families) then
    bad ("undeclared data family `" ^ fam ^ "` (merged parents need explicit reconstruction)");
  { fam; blk = expr blk; log = expr log }

let magic_kind = function
  | "|T>" -> MTState
  | "|CCZ>" -> MCczState
  | "|AutoCCZ>" -> MAutoCczState
  | _ -> bad "unknown magic state species"

(* One cell of a source record register: `source c[i]` or `source m[i]`. *)
let source_cell s =
  let s = trim s in
  if not (prefix "source " s) then bad "expected source c[i] or source m[i]";
  let rest = trim (drop 7 s) in
  let reg =
    if prefix "c[" rest then Qppm_ast.C
    else if prefix "m[" rest then Qppm_ast.M
    else bad "expected source c[i] or source m[i]"
  in
  let inside, tail = group '[' ']' (drop 1 rest) in
  if trim tail <> "" then bad "expected source c[i] or source m[i]";
  (reg, expr inside)

(* Keep each half-open parity band separate: commas inside a band are not
   conjunctions, and overlapping/empty groups must not be deduplicated. *)
let selectors s =
  if trim s = "" then []
  else
    let rec one item =
      let item = trim item in
      if prefix "c[" item then SelBits (CRec, band "c" item, 0)
      else if prefix "syndrome[" item then SelBits (CSyn, band "syndrome" item, 0)
      else if prefix "source " item then
        let r, i = source_cell item in
        SelSrc (r, i) (* `\xc2\xac` is the negation sign; a negated selector is never nested. *)
      else if prefix "\xc2\xac" item then
        match one (drop 2 item) with
        | SelNot _ -> bad "a negated selector is not negated again"
        | s -> SelNot s
      else bad "expected an explicit c[lo,hi), syndrome[lo,hi) or source selector, optionally negated"
    in
    List.map one (P.split_top ',' s)

let factor families s =
  let kind, tail =
    match String.index_opt s '[' with
    | Some i -> (String.sub s 0 i, drop i s)
    | None -> bad "expected a Pauli factor"
  in
  let inside, tail = group '[' ']' tail in
  (* Scratch: `^c[lo,hi)` selects the factor by that band's parity
     (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md). *)
  let lsel =
    if tail = "" then None
    else if prefix "^" tail then
      match selectors (drop 1 tail) with [ s ] -> Some s | _ -> bad "a factor has exactly one selector"
    else bad "expected exactly one Pauli factor"
  in
  let a = address families inside in
  let k =
    match kind with
    | "X" -> Qppm_ast.X
    | "Y" -> Qppm_ast.Y
    | "Z" -> Qppm_ast.Z
    | _ -> bad "expected X, Y, or Z"
  in
  { lfam = a.fam; patch = a.blk; logical = a.log; lkind = k; bound_depth = 0; lsel }

(* `source c[i]` / `source m[i]`: a cell of the source record register. *)

let target families s =
  let parts = P.split_top ' ' s |> List.map trim |> List.filter (( <> ) "") in
  if parts = [] then bad "expected at least one Pauli factor";
  (* A factor under a source cell, `Z[..]^source c[i]`, has a space of its own. *)
  let ends w part =
    let n = String.length part and k = String.length w in
    n >= k && String.sub part (n - k) k = w
  in
  let rec joined = function
    | a :: b :: rest when ends "^source" a || ends "^\xc2\xacsource" a -> (a ^ " " ^ b) :: joined rest
    | a :: rest -> a :: joined rest
    | [] -> []
  in
  List.map (factor families) (joined parts)

let conditional_frame families s =
  let parts = P.split_top ' ' s |> List.map trim |> List.filter (( <> ) "") in
  let rec separate rev = function
    | [] -> bad "conditional frame has no Pauli target"
    | word :: rest when List.exists (fun head -> prefix head word) [ "X["; "Y["; "Z[" ] ->
        (selectors (String.concat " " (List.rev rev)), target families (String.concat " " (word :: rest)))
    | word :: rest -> separate (word :: rev) rest
  in
  let reads, axis = separate [] parts in
  Stmt (CondFrame (reads, axis))

let formal s =
  let s = trim s in
  if String.contains s '[' then
    let ty, (count, name) = named_group s in
    FFam (ty, expr count, identifier name)
  else FIdx (identifier s)

let signature s =
  let fields, tail = group '[' ']' s in
  let args, tail = group '(' ')' tail in
  if tail <> ":" then bad "declaration must end with `:`";
  let bindings = P.split_top ',' fields |> List.map (pair ":") in
  let canonical =
    List.map
      (fun (k, v) -> ((match k with "q" -> "LogicData" | "anc" -> "ancilla" | _ -> k), expr v))
      bindings
  in
  let keys = List.map fst canonical in
  if List.sort String.compare keys <> [ "LogicData"; "ancilla"; "c" ] then
    bad "declaration requires exactly LogicData, c, and ancilla bounds";
  let totals =
    {
      t_qubits = List.assoc "LogicData" canonical;
      t_bits = List.assoc "c" canonical;
      t_anc = List.assoc "ancilla" canonical;
    }
  in
  (totals, if trim args = "" then [] else List.map formal (P.split_top ',' args))

(* High-rate surgery (Qec_ast.surgery_decl and the surgery statements) *)
let nat s =
  match int_of_string_opt (trim s) with
  | Some n when n >= 0 -> n
  | _ -> bad ("expected a natural number, got `" ^ s ^ "`")

let pletter c =
  match c with
  | 'X' -> Qppm_ast.X
  | 'Y' -> Qppm_ast.Y
  | 'Z' -> Qppm_ast.Z
  | _ -> bad "expected a Pauli letter X, Y or Z"

(* "Z[0]X[a.1]" -> [(Z,"0"); (X,"a.1")] *)
let letter_groups w =
  let n = String.length w in
  let rec go i acc =
    if i >= n then List.rev acc
    else begin
      let l = pletter w.[i] in
      if i + 1 >= n || w.[i + 1] <> '[' then bad ("expected L[..] in `" ^ w ^ "`");
      let j = match String.index_from_opt w (i + 2) ']' with Some j -> j | None -> bad "unclosed `[`" in
      go (j + 1) ((l, String.sub w (i + 2) (j - i - 2)) :: acc)
    end
  in
  go 0 []

(* "a[lo,hi)" with the given name *)
let nat_band name s =
  let s = trim s in
  if (not (prefix (name ^ "[") s)) || not (P.ends_with ")" s) then bad ("expected " ^ name ^ "[lo,hi)");
  let inside = String.sub s (String.length name + 1) (String.length s - String.length name - 2) in
  match String.split_on_char ',' inside with [ a; b ] -> (nat a, nat b) | _ -> bad "expected two endpoints"

let indexed name s =
  (* "name[k]" -> k *)
  let s = trim s in
  if (not (prefix (name ^ "[") s)) || not (P.ends_with "]" s) then bad ("expected " ^ name ^ "[k]");
  nat (String.sub s (String.length name + 1) (String.length s - String.length name - 2))

let dotted s =
  (* "s.rest" -> s, rest *)
  match String.index_opt s '.' with
  | Some i -> (nat (String.sub s 0 i), String.sub s (i + 1) (String.length s - i - 1))
  | None -> bad ("expected `slot.item` in `" ^ s ^ "`")

let words s = List.filter (( <> ) "") (String.split_on_char ' ' (trim s))

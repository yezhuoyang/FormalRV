(** Strict text entry for declared-code extraction and canonical product surgery. This reader never invokes R1
    or selects a replacement code. Unsupported constructs are errors, including constructs whose hidden
    binding metadata cannot yet be reconstructed. *)
open Qec_ast

open Gexpr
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

let part_row t =
  match words t with
  | "init" :: "|0>" :: [ b ] ->
      let lo, hi = nat_band "a" b in
      PrInit (lo, hi)
  | "new" :: rest ->
      let neg, rest = match rest with "-" :: r -> (true, r) | r -> (false, r) in
      let site = ref None and anc = ref [] in
      List.iter
        (fun w ->
          List.iter
            (fun (l, c) ->
              if prefix "a." c then (
                if l <> Qppm_ast.X then bad "a new check acts on its ancilla qubits by X";
                anc := nat (drop 2 c) :: !anc)
              else (
                if !site <> None then bad "a new check has at most one data site";
                site := Some (l, nat c)))
            (letter_groups w))
        rest;
      PrNew (neg, !site, List.rev !anc)
  | "flux" :: rest ->
      PrFlux
        (List.concat_map
           (fun w ->
             List.map
               (fun (l, c) ->
                 if l <> Qppm_ast.Z || not (prefix "a." c) then
                   bad "a flux check acts on part ancilla qubits by Z";
                 nat (drop 2 c))
               (letter_groups w))
           rest)
  | [ "deform"; i; z ] -> (
      match letter_groups z with
      | [ (Qppm_ast.Z, c) ] when prefix "a." c -> PrDeform (nat i, nat (drop 2 c))
      | _ -> bad "expected `deform i Z[a.k]`")
  | g :: rest when prefix "gives[" g ->
      let lhs, rhs = pair " = " (String.concat " " rest) in
      let neg, lhs = if prefix "-" lhs then (true, drop 1 lhs) else (false, lhs) in
      let ops = List.map (fun (l, c) -> (l, nat c)) (letter_groups (trim lhs)) in
      let news, bases =
        match split " base " rhs with
        | [ n ] -> (n, "")
        | [ n; b ] -> (n, b)
        | _ -> bad "one `base` list at most"
      in
      PrGives (indexed "gives" g, neg, ops, List.map (indexed "new") (words news), List.map nat (words bases))
  | "by" :: op :: bits ->
      PrBy (List.map (fun (l, c) -> (l, nat c)) (letter_groups op), List.map (indexed "a") bits)
  | [ "read"; "Z"; b ] ->
      let lo, hi = nat_band "a" b in
      PrRead (lo, hi)
  | _ -> bad ("unsupported part row `" ^ t ^ "`")

let system_row t =
  match words t with
  | [ "slot"; r; part ] ->
      let lo, hi =
        match split ".." r with
        | [ a ] -> (nat a, nat a + 1)
        | [ a; b ] -> (nat a, nat b)
        | _ -> bad "expected `slot lo[..hi] PART`"
      in
      if hi <= lo then bad "an empty slot range";
      SrSlot (lo, hi, identifier part)
  | g :: rest when prefix "product[" g ->
      SrProduct
        ( indexed "product" g,
          List.map
            (fun w ->
              let s, r = dotted w in
              (s, indexed "gives" r))
            rest )
  | g :: rest when prefix "bridge[" g ->
      SrBridge
        ( indexed "bridge" g,
          List.map
            (fun w ->
              let s, r = dotted w in
              (s, indexed "new" r))
            rest )
  | g :: rest when prefix "flux[" g ->
      let o = indexed "flux" g in
      let ancs =
        List.filter_map
          (fun w ->
            if prefix "bridge[" w then None
            else
              let s, r = dotted w in
              if s <> o then bad "a flux row names the part ancilla of its own slot only"
              else Some (indexed "a" r))
          rest
      in
      SrFlux
        ( o,
          ancs,
          List.filter_map (fun w -> if prefix "bridge[" w then Some (indexed "bridge" w) else None) rest )
  | "by" :: op :: bits ->
      let ops =
        List.map
          (fun (l, c) ->
            let s, r = dotted c in
            (s, l, nat r))
          (letter_groups op)
      in
      SrBy
        ( ops,
          List.map
            (fun w ->
              if prefix "bridge[" w then SbBridge (indexed "bridge" w)
              else
                let s, r = dotted w in
                SbAnc (s, indexed "a" r))
            bits )
  | _ -> bad ("unsupported system row `" ^ t ^ "`")

(* A `part` or `system` block of the codes section: its header line and its deeper rows. A row
   `ALL s < m . ROW` is a family : the seed row and its images under the declared
   symmetry, s = 0 .. m - 1, in order; the reader expands it, so the declaration holds literal rows. *)
let surgery_decl ?(syms : code_symmetry list = []) (hdr : string) (rows : string list) : surgery_decl =
  if not (P.ends_with ":" hdr) then bad "a part/system header ends with `:`";
  let hdr = String.sub hdr 0 (String.length hdr - 1) in
  let sym name =
    match List.find_opt (fun y -> y.yname = name) syms with
    | Some y -> y
    | None -> bad ("undeclared symmetry `" ^ name ^ "` (declare it before the part)")
  in
  let family m expand parse rows =
    List.concat_map
      (fun t ->
        let t = trim t in
        if prefix "ALL s < " t then begin
          let n, row = pair " . " (drop 8 t) in
          if nat n <> m then bad ("a family runs over s < " ^ string_of_int m ^ ", the symmetry's order");
          let seed = parse row in
          List.init m (fun s -> expand seed s)
        end
        else [ parse t ])
      rows
  in
  let no_family rows =
    List.iter
      (fun t ->
        if prefix "ALL s < " (trim t) then bad "a family row needs `symmetry=NAME cyclic=..` in its header")
      rows
  in
  match words hdr with
  | "part" :: name :: "on" :: code :: s :: a :: k :: extra
    when prefix "sites=" s && prefix "ancilla=" a && prefix "cokernel=" k ->
      let pfamily, prows =
        match extra with
        | [] ->
            no_family rows;
            (None, List.map part_row rows)
        | [ y; c ] when prefix "symmetry=" y && prefix "cyclic=" c ->
            let y = sym (identifier (drop 9 y)) in
            let a_cyc, g_cyc =
              match String.split_on_char ',' (drop 7 c) with
              | [ x; z ] -> (nat x, nat z)
              | _ -> bad "expected `cyclic=A,G`"
            in
            if a_cyc mod y.yorder <> 0 || g_cyc mod y.yorder <> 0 then
              bad "cyclic bounds are whole blocks of the symmetry's order";
            ( Some (y.yname, a_cyc, g_cyc),
              family y.yorder (expand_part_row ~m:y.yorder ~c:y.ystride ~a_cyc ~g_cyc) part_row rows )
        | _ -> bad ("unsupported part header `" ^ hdr ^ "`")
      in
      SPart
        {
          pname = identifier name;
          pcode = identifier code;
          psites = nat (drop 6 s);
          pancilla = nat (drop 8 a);
          pcokernel = nat (drop 9 k);
          prows;
          pfamily;
        }
  | "system" :: name :: m :: b :: extra when prefix "measures=" m && prefix "bridges=" b ->
      let sfamily, srows =
        match extra with
        | [] ->
            no_family rows;
            (None, List.map system_row rows)
        | [ y; c ] when prefix "symmetry=" y && prefix "cyclic=" c ->
            let y = sym (identifier (drop 9 y)) in
            let g_cyc = nat (drop 7 c) in
            if g_cyc mod y.yorder <> 0 then bad "cyclic bounds are whole blocks of the symmetry's order";
            (Some (y.yname, g_cyc), family y.yorder (expand_system_row ~m:y.yorder ~g_cyc) system_row rows)
        | _ -> bad ("unsupported system header `" ^ hdr ^ "`")
      in
      SSystem
        { sname = identifier name; smeasures = nat (drop 9 m); sbridges = nat (drop 8 b); srows; sfamily }
  | [ "cat"; name; "on"; code; w; m ] when prefix "weight=" w && prefix "verify=" m ->
      (* rows `gives[g] L[l].. = [-] P[q]..` *)
      let row t =
        match words t with
        | g :: logical :: "=" :: rest when prefix "gives[" g ->
            let neg, physical =
              match rest with
              | [ "-"; p ] -> (true, p)
              | [ p ] -> (false, p)
              | _ -> bad "expected `gives[g] L[l].. = [-] P[q]..`"
            in
            {
              cgindex = indexed "gives" g;
              cglogical = List.map (fun (l, c) -> (l, nat c)) (letter_groups logical);
              cgnegative = neg;
              cgphysical = List.map (fun (l, c) -> (l, nat c)) (letter_groups physical);
            }
        | _ -> bad ("unsupported cat row `" ^ t ^ "`")
      in
      no_family rows;
      let cweight = nat (drop 7 w) and cverify = nat (drop 7 m) in
      if cweight < 1 then bad "a cat state has weight at least 1";
      SCat { cname = identifier name; ccode = identifier code; cweight; cverify; crows = List.map row rows }
  | _ -> bad ("unsupported part/system header `" ^ hdr ^ "`")

(* `symmetry NAME of CODE shift=m labels=c` *)
let symmetry_decl (t : string) : surgery_decl =
  match words t with
  | [ "symmetry"; name; "of"; code; m; c ] when prefix "shift=" m && prefix "labels=" c ->
      let yorder = nat (drop 6 m) and ystride = nat (drop 7 c) in
      if yorder < 2 || ystride < 1 then bad "a symmetry has order >= 2 and stride >= 1";
      SSym { yname = identifier name; ycode = identifier code; yorder; ystride }
  | _ -> bad ("expected `symmetry NAME of CODE shift=m labels=c`, got `" ^ t ^ "`")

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

let at (line : P.line) action =
  try action ()
  with Error m | P.Parse_error m | Failure m | Machine_decl.Bad m ->
    bad (Printf.sprintf "line %d: %s" line.ln m)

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

(* The same codes-section reader serves complete QEC files and external catalogs.
   Keep canonical templates separate: a catalog must not silently discard them. *)
let code_declarations rows =
  let surgery = ref [] in
  let rows =
    match rows with
    | [] -> []
    | r0 :: _ ->
        let ind0 = r0.P.ind in
        let rec sep keep = function
          | [] -> List.rev keep
          | (c : P.line) :: cs when c.ind = ind0 && prefix "symmetry " c.txt ->
              surgery := at c (fun () -> symmetry_decl c.txt) :: !surgery;
              sep keep cs
          | (c : P.line) :: cs
            when c.ind = ind0 && (prefix "part " c.txt || prefix "system " c.txt || prefix "cat " c.txt) ->
              let rec take acc = function
                | (d : P.line) :: ds when d.ind > ind0 -> take (d :: acc) ds
                | ds -> (List.rev acc, ds)
              in
              let body, more = take [] cs in
              let syms = List.filter_map (function SSym y -> Some y | _ -> None) !surgery in
              surgery :=
                at c (fun () -> surgery_decl ~syms c.txt (List.map (fun (d : P.line) -> d.txt) body))
                :: !surgery;
              sep keep more
          | c :: cs -> sep (c :: keep) cs
        in
        sep [] rows
  in
  let templates, rows =
    List.partition
      (fun c ->
        List.length (split " = canonical_product base=" c.P.txt) = 2
        || List.length (split " = canonical_batch base=" c.P.txt) = 2)
      rows
  in
  let codes = P.parse_codes_block rows in
  if codes = [] then bad "empty codes declaration";
  if List.exists (fun c -> c.Code.name = Qec_families.operand_base) codes then
    bad "reserved operand-code descriptor name";
  (codes, List.rev !surgery, templates)

(** Exactly one declarations-only codes section; no program, settings, or canonical merge templates are
    inferred or discarded. *)
let parse_catalog text =
  match P.layout text with
  | (header : P.line) :: rows
    when header.ind = 0 && header.txt = "codes:" && List.for_all (fun (row : P.line) -> row.ind > 0) rows ->
      at header (fun () ->
          let codes, surgery, templates = code_declarations rows in
          if templates <> [] then bad "declarations-only catalog cannot contain canonical merge templates";
          (codes, surgery))
  | _ -> bad "declarations-only catalog requires exactly one codes section"

let parse text =
  let params = ref [] and witness = ref [] and codes = ref [] and gadgets = ref [] in
  let merged = ref [] in
  let surgery = ref [] in
  let program = ref None and seen = Hashtbl.create 8 in
  let once key =
    if Hashtbl.mem seen key then bad ("duplicate " ^ key);
    Hashtbl.add seen key ()
  in
  declared_codes := [];
  let rec top = function
    | [] -> ()
    | (l : P.line) :: rest ->
        let remaining =
          at l (fun () ->
              if l.ind <> 0 then bad "unexpected top-level indentation";
              if prefix "params " l.txt then begin
                once "params";
                params := List.map (fun s -> identifier (trim s)) (String.split_on_char ',' (drop 7 l.txt));
                rest
              end
              else if prefix "witness " l.txt then begin
                once "witness";
                witness :=
                  List.map
                    (fun s ->
                      let k, v = pair "=" s in
                      match int_of_string_opt v with
                      | Some n when n >= 0 -> (identifier k, n)
                      | _ -> bad "witness must contain natural-number literals")
                    (String.split_on_char ',' (drop 8 l.txt));
                rest
              end
              else if l.txt = "codes:" then begin
                once "codes";
                let rec take acc = function
                  | c :: cs when c.P.ind > 0 -> take (c :: acc) cs
                  | cs -> (List.rev acc, cs)
                in
                let rows, rest = take [] rest in
                let parsed_codes, parsed_surgery, templates = code_declarations rows in
                codes := parsed_codes;
                surgery := List.rev parsed_surgery;
                declared_codes := !codes;
                merged :=
                  List.map
                    (fun (row : P.line) ->
                      at row (fun () ->
                          (* A joint-measurement template (SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B). *)
                          if List.length (split " = canonical_batch base=" row.txt) = 2 then begin
                            let name, rest = pair " = canonical_batch base=" row.txt in
                            let base, rest = pair " products=" rest in
                            let count, suffix = pair " requires=" rest in
                            let expected =
                              "commuting_products(P) blocks=union(family,block) ancillas=products "
                              ^ "checks=(base_checks,P_i*X[a_i],X[a_i]) check_signs=decoded_outcomes "
                              ^ "check_prepare=|+> check_read=X split=Z"
                            in
                            if suffix <> expected then bad "unsupported canonical batch specification";
                            let name = identifier name and base = identifier base in
                            once ("code " ^ name);
                            if
                              base <> Qec_families.operand_base
                              && not (List.exists (fun c -> c.Code.name = base) !codes)
                            then bad "canonical batch base code is undeclared";
                            match int_of_string_opt count with
                            | Some n when n > 0 -> (name, base, n)
                            | _ -> bad "product count must be positive"
                          end
                          else
                            let name, rest = pair " = canonical_product base=" row.txt in
                            let base, rest = pair " factors=" rest in
                            let count, suffix = pair " requires=" rest in
                            let expected =
                              "commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 "
                              ^ "k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 "
                              ^ "checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes "
                              ^ "check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z"
                            in
                            if suffix <> expected then bad "unsupported canonical product specification";
                            let name = identifier name and base = identifier base in
                            once ("code " ^ name);
                            if
                              base <> Qec_families.operand_base
                              && not (List.exists (fun c -> c.Code.name = base) !codes)
                            then bad "canonical product base code is undeclared";
                            if List.exists (fun c -> c.Code.name = name) !codes then
                              bad "canonical product shadows a base code";
                            match int_of_string_opt count with
                            | Some n when n > 0 -> (name, base, n)
                            | _ -> bad "factor count must be positive"))
                    templates;
                if !codes = [] then bad "empty codes declaration";
                rest
              end
              else if prefix "program[" l.txt || prefix "gadget " l.txt then begin
                let is_program = prefix "program[" l.txt in
                let name, sigtext =
                  if is_program then (
                    once "program";
                    ("program", drop 7 l.txt))
                  else
                    let s = drop 7 l.txt in
                    match String.index_opt s '[' with
                    | Some i -> (identifier (trim (String.sub s 0 i)), drop i s)
                    | None -> bad "gadget requires declared bounds"
                in
                (* `gadget NAME[..](..) magic_in |K> -> LogicalAncilla[lo,hi) ...:` (Qec_ast.gadget.gmagic_in) *)
                let sigtext, gmagic_in =
                  if is_program then (sigtext, [])
                  else
                    (* a plain split: the half-open band `[lo,hi)` does not balance as brackets *)
                    let rec plain s =
                      let w = " magic_in " in
                      let k = String.length w and n = String.length s in
                      let rec find i =
                        if i + k > n then None else if String.sub s i k = w then Some i else find (i + 1)
                      in
                      match find 0 with
                      | None -> [ trim s ]
                      | Some i -> trim (String.sub s 0 i) :: plain (String.sub s (i + k) (n - i - k))
                    in
                    match plain sigtext with
                    | [ s ] -> (s, [])
                    | s :: clauses ->
                        let n = List.length clauses in
                        let clause i c =
                          let c = trim c in
                          let c =
                            if i = n - 1 then
                              if P.ends_with ":" c then String.sub c 0 (String.length c - 1)
                              else bad "declaration must end with `:`"
                            else c
                          in
                          let kind, dst = pair " -> " c in
                          let kind =
                            match trim kind with
                            | "|T>" -> MTState
                            | "|CCZ>" -> MCczState
                            | "|AutoCCZ>" -> MAutoCczState
                            | _ -> bad "unknown magic state species in `magic_in`"
                          in
                          (kind, band "LogicalAncilla" (trim dst))
                        in
                        (s ^ ":", List.mapi clause clauses)
                    | [] -> (sigtext, [])
                in
                let totals, formals = signature sigtext in
                let templates = List.map (fun (n, b, k) -> (n, (b, k))) !merged in
                (* A gadget's carried precondition (`requires …`, Requires): its first body line. *)
                let requires, rest =
                  match rest with
                  | c :: more when c.P.ind > 0 && (not is_program) && prefix "requires " c.txt ->
                      (Requires.parse (drop 9 c.txt), more)
                  | _ -> (Requires.empty, rest)
                in
                let body, rest =
                  match rest with
                  | c :: _ when c.P.ind > 0 -> block formals templates c.ind rest
                  | _ -> bad "declaration has no body (write skip explicitly for an empty program)"
                in
                if is_program then program := Some (totals, formals, body)
                else
                  gadgets :=
                    {
                      gname = name;
                      gformals = formals;
                      gbody = body;
                      gtotals = totals;
                      grequires = requires;
                      gmagic_in;
                    }
                    :: !gadgets;
                rest
              end
              else bad ("unsupported top-level QEC declaration `" ^ l.txt ^ "`"))
        in
        top remaining
  in
  top (P.layout text);
  let totals, formals, body = match !program with Some p -> p | None -> bad "missing program" in
  if !codes = [] then bad "missing code specification";
  let gs = List.rev !gadgets in
  let inferred = Qec_totals.totals_env gs body in
  {
    params = !params;
    witness = !witness;
    codes = !codes;
    fsurgery = List.rev !surgery;
    merged_decls = !merged;
    gadgets = gs;
    prog_formals = formals;
    prog_q = Some totals.t_qubits;
    prog_c = Some totals.t_bits;
    prog_anc = Some totals.t_anc;
    body;
    ftotals = { totals with t_bits = Qec_totals.max_idx totals.t_bits inferred.t_bits };
  }

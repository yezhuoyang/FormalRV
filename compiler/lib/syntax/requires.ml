(* A gadget's precondition, carried from its `.qppm` spec into the `.qec`.
   The staged compiler proves block disjointness from these facts instead of
   assuming blocks named by different parameters may alias.

   A spec's `requires` is a conjunction.  Each conjunct is read as a clause
   `∀ v1 < B1 . … ∀ vk < Bk . P1 ∧ … ∧ Pm → A1 ∨ … ∨ An`: comparisons (`<`, `≤`, `≠`, `=`,
   `>`, `≥`, and their ASCII spellings) between index expressions, with the source's simple
   `define`s expanded (`posWire(…)`).  A conjunct that does not read (a recursive definition, a
   predicate) is dropped, since a weaker precondition is always sound; a clause is kept only
   whole, since dropping a disjunct or a premise would strengthen it. *)

open Gexpr

type rel = Lt | Le | Ne | Eq
type atom = { rel : rel; lhs : idx; rhs : idx }

type clause = {
  qvars : (string * idx) list (* ∀ v < bound, outermost first *);
  premise : atom list (* a conjunction; empty when the clause has no `→` *);
  disj : atom list (* a disjunction *);
}

type t = clause list

let empty : t = []
let forall = "\xe2\x88\x80"
let conj = "\xe2\x88\xa7"
let disj_s = "\xe2\x88\xa8"
let implies = "\xe2\x86\x92"

(* Occurrences of `sep` outside parentheses and brackets. *)
let split_top (sep : string) (s : string) : string list =
  let n = String.length s and k = String.length sep in
  let parts = ref [] and depth = ref 0 and start = ref 0 and i = ref 0 in
  while !i < n do
    let c = s.[!i] in
    if c = '(' || c = '[' then (
      incr depth;
      incr i)
    else if c = ')' || c = ']' then (
      decr depth;
      incr i)
    else if !depth = 0 && !i + k <= n && String.sub s !i k = sep then begin
      parts := String.sub s !start (!i - !start) :: !parts;
      i := !i + k;
      start := !i
    end
    else incr i
  done;
  List.rev (String.sub s !start (n - !start) :: !parts)

(* `( … )` around the whole text, when the parentheses match each other. *)
let rec strip_parens (s : string) : string =
  let s = String.trim s in
  let n = String.length s in
  if n >= 2 && s.[0] = '(' && s.[n - 1] = ')' then begin
    let depth = ref 0 and whole = ref true in
    String.iteri
      (fun i c ->
        if c = '(' then incr depth
        else if c = ')' then (
          decr depth;
          if !depth = 0 && i < n - 1 then whole := false))
      s;
    if !whole then strip_parens (String.sub s 1 (n - 2)) else s
  end
  else s

let starts_with p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p

(* Definitions: `define NAME(p1, …, pk) = body`, non-recursive, expanded textually *)

type define = { dparams : string list; dbody : string }

let is_ident_char c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\''

(* Replace whole identifiers of `s` by the texts of `env`. *)
let replace_idents (env : (string * string) list) (s : string) : string =
  let b = Buffer.create (String.length s) and n = String.length s and i = ref 0 in
  while !i < n do
    if is_ident_char s.[!i] && (!i = 0 || not (is_ident_char s.[!i - 1])) then begin
      let j = ref !i in
      while !j < n && is_ident_char s.[!j] do
        incr j
      done;
      let w = String.sub s !i (!j - !i) in
      Buffer.add_string b (match List.assoc_opt w env with Some r -> "(" ^ r ^ ")" | None -> w);
      i := !j
    end
    else (
      Buffer.add_char b s.[!i];
      incr i)
  done;
  Buffer.contents b

(* Expand every application `NAME(args)` of a definition, innermost arguments first. *)
let rec expand (defs : (string * define) list) (s : string) : string =
  let n = String.length s in
  let rec find i =
    if i >= n then None
    else if is_ident_char s.[i] && (i = 0 || not (is_ident_char s.[i - 1])) then begin
      let j = ref i in
      while !j < n && is_ident_char s.[!j] do
        incr j
      done;
      let w = String.sub s i (!j - i) in
      match List.assoc_opt w defs with
      | Some d when !j < n && s.[!j] = '(' ->
          let depth = ref 0 and k = ref !j and close = ref (-1) in
          while !close < 0 && !k < n do
            if s.[!k] = '(' then incr depth
            else if s.[!k] = ')' then (
              decr depth;
              if !depth = 0 then close := !k);
            incr k
          done;
          if !close < 0 then None else Some (i, !close, d, String.sub s (!j + 1) (!close - !j - 1))
      | _ -> find !j
    end
    else find (i + 1)
  in
  match find 0 with
  | None -> s
  | Some (i, close, d, args) ->
      let args = List.map (fun a -> expand defs (String.trim a)) (split_top "," args) in
      if List.length args <> List.length d.dparams then s
      else
        let body = replace_idents (List.combine d.dparams args) d.dbody in
        expand defs
          (String.sub s 0 i ^ "(" ^ body ^ ")" ^ String.sub s (close + 1) (String.length s - close - 1))

let defines_of_text (text : string) : (string * define) list =
  let clauses =
    List.filter_map
      (fun l ->
        let t = String.trim l in
        if starts_with "define " t then
          match (String.index_opt t '(', String.index_opt t '=') with
          | Some i, Some e when i < e ->
              let name = String.trim (String.sub t 7 (i - 7)) in
              let close = String.index_from t i ')' in
              let ps =
                String.sub t (i + 1) (close - i - 1) |> String.split_on_char ',' |> List.map String.trim
              in
              let body = String.trim (String.sub t (e + 1) (String.length t - e - 1)) in
              (* only simple definitions: plain parameters (identifiers: a numeral or `n+1` is a
             pattern of a clause-by-clause definition), a body that does not recurse *)
              let plain =
                List.for_all
                  (fun p -> p <> "" && (not (p.[0] >= '0' && p.[0] <= '9')) && String.for_all is_ident_char p)
                  ps
              in
              let recursive = replace_idents [ (name, "") ] body <> body in
              let ok = plain && (not recursive) && close < e in
              Some (name, ok, { dparams = ps; dbody = body })
          | _ -> None
        else None)
      (String.split_on_char '\n' text)
  in
  (* a name defined by several clauses (`f(0, x) = …` / `f(n+1, x) = …`) is one definition
     by cases: expanding one clause alone would carry a different function, so none is *)
  List.filter_map
    (fun (name, ok, d) ->
      if ok && List.length (List.filter (fun (n, _, _) -> n = name) clauses) = 1 then Some (name, d) else None)
    clauses

(* Clauses *)

let relations =
  [
    ("\xe2\x89\xa4", Le, false);
    ("<=", Le, false);
    ("\xe2\x89\xa5", Le, true);
    (">=", Le, true);
    ("\xe2\x89\xa0", Ne, false);
    ("!=", Ne, false);
    ("<", Lt, false);
    (">", Lt, true);
    ("=", Eq, false);
  ]

(* `//` is the source's floor division, `/` the index language's. *)
let normalize_ops (s : string) : string =
  let b = Buffer.create (String.length s) and n = String.length s and i = ref 0 in
  while !i < n do
    if !i + 1 < n && s.[!i] = '/' && s.[!i + 1] = '/' then (
      Buffer.add_char b '/';
      i := !i + 2)
    else (
      Buffer.add_char b s.[!i];
      incr i)
  done;
  Buffer.contents b

let expr (s : string) : idx option =
  try Some (fold (Resource_expr.parse ~tables:true (String.trim (normalize_ops s)))) with _ -> None

let parse_atom (s : string) : atom option =
  let s = strip_parens s in
  let rec go = function
    | [] -> None
    | (op, rel, flip) :: rest -> (
        match split_top op s with
        | [ l; r ] -> (
            match (expr l, expr r) with
            | Some a, Some b -> Some (if flip then { rel; lhs = b; rhs = a } else { rel; lhs = a; rhs = b })
            | _ -> None)
        | _ -> go rest)
  in
  go relations

let atoms_all (parts : string list) : atom list option =
  let xs = List.map parse_atom parts in
  if xs <> [] && List.for_all Option.is_some xs then Some (List.map Option.get xs) else None

(* One conjunct: its clauses (a quantified conjunction gives one clause per conjunct). *)
let rec parse_clause (qvars : (string * idx) list) (s : string) : clause list option =
  let s = strip_parens s in
  if starts_with forall s then begin
    let rest = String.sub s (String.length forall) (String.length s - String.length forall) in
    match split_top "." rest with
    | head :: body when body <> [] -> (
        match split_top "<" head with
        | [ v; b ] -> (
            let v = String.trim v in
            match expr b with
            | Some bound when v <> "" && String.for_all is_ident_char v ->
                parse_clause (qvars @ [ (v, bound) ]) (String.concat "." body)
            | _ -> None)
        | _ -> None)
    | _ -> None
  end
  else
    match split_top implies s with
    | [ p; q ] -> (
        match
          (atoms_all (split_top conj (strip_parens p)), atoms_all (split_top disj_s (strip_parens q)))
        with
        | Some premise, Some disj -> Some [ { qvars; premise; disj } ]
        | _ -> None)
    | [ _ ] -> (
        match split_top conj s with
        | [ _ ] -> Option.map (fun disj -> [ { qvars; premise = []; disj } ]) (atoms_all (split_top disj_s s))
        | parts ->
            (* a conjunction under a quantifier: each part its own clause, kept part by part *)
            Some (List.concat (List.filter_map (parse_clause qvars) parts)))
    | _ -> None

let parse_with ?(on_drop = fun (_ : string) -> ()) (defs : (string * define) list) (text : string) : t =
  List.concat
    (List.filter_map
       (fun c ->
         match parse_clause [] (expand defs c) with
         | Some r -> Some r
         | None ->
             on_drop (String.trim c);
             None)
       (split_top conj text))

let parse (text : string) : t = parse_with [] text

(* Printing (the `.qec` form, which `parse` reads back) *)

let rel_text = function Lt -> "<" | Le -> "\xe2\x89\xa4" | Ne -> "\xe2\x89\xa0" | Eq -> "="
let atom_text a = pp a.lhs ^ " " ^ rel_text a.rel ^ " " ^ pp a.rhs

let clause_text (c : clause) : string =
  let q = String.concat "" (List.map (fun (v, b) -> forall ^ " " ^ v ^ " < " ^ pp b ^ " . ") c.qvars) in
  let pre =
    if c.premise = [] then ""
    else String.concat (" " ^ conj ^ " ") (List.map atom_text c.premise) ^ " " ^ implies ^ " "
  in
  let body = String.concat (" " ^ disj_s ^ " ") (List.map atom_text c.disj) in
  if c.qvars = [] && c.premise = [] && List.length c.disj = 1 then body else "(" ^ q ^ pre ^ body ^ ")"

let to_string (r : t) : string = String.concat (" " ^ conj ^ " ") (List.map clause_text r)

(* Capture-avoiding for the clause's own bound variables. *)
let subst (env : (string * idx) list) (r : t) : t =
  if env = [] then r
  else
    List.map
      (fun c ->
        let bound = List.map fst c.qvars in
        let env' = List.filter (fun (v, _) -> not (List.mem v bound)) env in
        let s e = fold (subst_idx env' e) in
        let at a = { a with lhs = s a.lhs; rhs = s a.rhs } in
        (* bounds see the outer variables and the earlier bound ones *)
        let qvars = List.map (fun (v, b) -> (v, s b)) c.qvars in
        { qvars; premise = List.map at c.premise; disj = List.map at c.disj })
      r

(* The `requires` of every `spec NAME:` block of a `.qppm` text, by NAME: the `requires` line
   and its continuation lines, up to the spec's next field.  Only these are read; the rest of
   a spec is the verifier's. *)
let of_qppm_text ?(on_drop = fun (_ : string) (_ : string) -> ()) (text : string) : (string * t) list =
  let defs = defines_of_text text in
  let lines = String.split_on_char '\n' text in
  let indented l = String.length l > 0 && (l.[0] = ' ' || l.[0] = '\t') in
  let fields = [ "assumes"; "ensures"; "outcomes"; "resource"; "noise"; "requires" ] in
  let rec go acc = function
    | [] -> List.rev acc
    | l :: rest ->
        let t = String.trim l in
        let n = String.length t in
        if (not (indented l)) && n > 6 && String.sub t 0 5 = "spec " && t.[n - 1] = ':' then begin
          let name = String.trim (String.sub t 5 (n - 6)) in
          (* the spec's lines *)
          let rec body lines = function
            | l :: rest when indented l || String.trim l = "" -> body (String.trim l :: lines) rest
            | rest -> (List.rev lines, rest)
          in
          let blines, rest = body [] rest in
          (* requires and its continuation lines *)
          let rec collect acc inside = function
            | [] -> List.rev acc
            | t :: more ->
                if starts_with "requires" t then
                  collect (String.sub t 8 (String.length t - 8) :: acc) true more
                else if inside && (not (List.exists (fun f -> starts_with f t) fields)) && t <> "" then
                  collect (t :: acc) true more
                else if inside then List.rev acc
                else collect acc false more
          in
          let text = String.concat " " (collect [] false blines) in
          let reqs = if String.trim text = "" then [] else parse_with ~on_drop:(on_drop name) defs text in
          go (if reqs = [] then acc else (name, reqs) :: acc) rest
        end
        else go acc rest
  in
  go [] lines

(* The placement variables of every `spec NAME:` block of a `.qppm` text, by NAME: the names its
   header quantifies below `dim` (`∀ base < dim . ∀α .`), read from the spec's lines before its
   first field.  A spec states its registers at `q[base + ...]` for every such base; a call
   `g(...) @ shift(e)` is the spec at base = e, which the lowered gadget receives as its data base
   (`Qec_shift.data_base_formal`).  Nothing else of a header is read. *)
let placement_binders (text : string) : (string * string list) list =
  let lines = String.split_on_char '\n' text in
  let indented l = String.length l > 0 && (l.[0] = ' ' || l.[0] = '\t') in
  let fields = [ "assumes"; "ensures"; "outcomes"; "resource"; "noise"; "requires" ] in
  (* the names v of every `∀ v < dim` of a header line *)
  let binders (t : string) : string list =
    let n = String.length t and f = String.length forall in
    let rec skip i = if i < n && t.[i] = ' ' then skip (i + 1) else i in
    let rec ident i = if i < n && is_ident_char t.[i] then ident (i + 1) else i in
    let rec go i acc =
      if i + f > n then List.rev acc
      else if String.sub t i f = forall then begin
        let a = skip (i + f) in
        let b = ident a in
        let c = skip b in
        let d = if c < n && t.[c] = '<' then skip (c + 1) else n in
        let e = ident d in
        if b > a && e > d && String.sub t d (e - d) = "dim" then go e (String.sub t a (b - a) :: acc)
        else go (i + f) acc
      end
      else go (i + 1) acc
    in
    go 0 []
  in
  let rec go acc = function
    | [] -> List.rev acc
    | l :: rest ->
        let t = String.trim l in
        let n = String.length t in
        if (not (indented l)) && n > 6 && String.sub t 0 5 = "spec " && t.[n - 1] = ':' then begin
          let name = String.trim (String.sub t 5 (n - 6)) in
          let rec header acc = function
            | l :: rest when indented l || String.trim l = "" ->
                let t = String.trim l in
                if List.exists (fun f -> starts_with f t) fields then (acc, l :: rest)
                else header (acc @ binders t) rest
            | rest -> (acc, rest)
          in
          let vs, rest = header [] rest in
          go (if vs = [] then acc else (name, vs) :: acc) rest
        end
        else go acc rest
  in
  go [] lines

(* prog_parser.ml — the reader of `.prog` (FormalRV/QParamSpec/QParam/GRAMMAR.md, §9).

   Recursive descent over the tokens of one unit.  `amps`, `define`, `code`, `witness`, `machine` and the `spec` blocks
   are not read here: `Prog_blocks` takes them out of the file as text. *)

open Gexpr
open Prog_ast
open Prog_lexer

type cursor = {
  tokens : (token * line) array;
  mutable at : int;
  mutable sites : (circ * line) list;  (** the statements that were read, the last one first *)
}

let cursor tokens = { tokens; at = 0; sites = [] }
let peek c = fst c.tokens.(c.at)
let here c = snd c.tokens.(c.at)
let after c = if c.at + 1 < Array.length c.tokens then fst c.tokens.(c.at + 1) else End
let skip c = c.at <- c.at + 1
let expected c what = fail (here c) "expected %s, found %s" what (describe (peek c))

let accept c symbol =
  let found = peek c = Symbol symbol in
  if found then skip c;
  found

let require c symbol = if not (accept c symbol) then expected c (Printf.sprintf "`%s`" symbol)

let accept_name c name =
  let found = peek c = Name name in
  if found then skip c;
  found

let name c what =
  match peek c with
  | Name n ->
      skip c;
      n
  | _ -> expected c what

(** `item, item, …` up to the bracket [close], which is read too. The list may be empty and may end with a
    comma. *)
let list_until c close item =
  let rec go found =
    if accept c close then List.rev found
    else
      let x = item c in
      if accept c "," then go (x :: found)
      else begin
        if not (accept c close) then expected c (Printf.sprintf "`,` or `%s`" close);
        List.rev (x :: found)
      end
  in
  go []

(* 1. Numbers *)

(** Words with a meaning of their own, which name nothing. (`ctrl` is a wire of several shipped programs.) *)
let keywords = [ "if"; "then"; "else"; "mod"; "not"; "for"; "when"; "measure"; "uncompute"; "headfirst" ]

let rec number c : gexpr =
  let rec more left =
    if accept c "+" then more (Add (left, product c))
    else if accept c "-" then more (Sub (left, product c))
    else left
  in
  more (product c)

and product c =
  let rec more left =
    if accept c "*" then more (Mul (left, power c))
    else if accept c "//" || accept c "/" then more (Div (left, power c))
    else if accept c "%" || accept_name c "mod" then more (Mod (left, power c))
    else left
  in
  more (power c)

and power c =
  let base = atom c in
  if accept c "^" then Pow (base, power c) else base

and atom c =
  match peek c with
  | Number n ->
      skip c;
      Lit n
  | Symbol "(" ->
      skip c;
      let e = number c in
      require c ")";
      e
  | Name "if" ->
      skip c;
      let x = number c in
      if not (accept c "<") then expected c "`<`: the test of an `if` inside a number is `x < y`";
      let y = number c in
      if not (accept_name c "then") then expected c "`then`";
      let yes = number c in
      if not (accept_name c "else") then expected c "`else`";
      IfLt (x, y, yes, number c)
  | Name (("max" | "min") as f) when after c = Symbol "(" -> (
      let l = here c in
      skip c;
      skip c;
      match list_until c ")" number with
      | [ a; b ] -> if f = "max" then IfLt (a, b, b, a) else IfLt (a, b, a, b)
      | args -> fail l "`%s` takes two numbers, not %d" f (List.length args))
  | Name n when List.mem n keywords -> expected c "a number"
  | Name n -> (
      let l = here c in
      skip c;
      match peek c with
      | Symbol "[" ->
          skip c;
          let i = number c in
          require c "]";
          Arr (n, i)
      | Symbol "(" ->
          fail l "`%s(…)`: a `define` belongs to the specifications and has no value in a program" n
      | _ -> Var n)
  | _ -> expected c "a number"

let slot c : gexpr =
  if not (peek c = Name "c" && after c = Symbol "[") then expected c "a record slot `c[k]`";
  skip c;
  skip c;
  let k = number c in
  require c "]";
  Add (Var rec_base_var, k)

(* 2. Conditions *)

(** `(e >> k) % 2`, if it stands here. The parser goes back if something else does. *)
let bit c : (gexpr * gexpr) option =
  let start = c.at in
  let read () =
    require c "(";
    let e = number c in
    require c ">>";
    let k = number c in
    require c ")";
    require c "%";
    (e, k)
  in
  match read () with
  | bit when peek c = Number 2 ->
      skip c;
      Some bit
  | _ -> fail (here c) "a bit is read as `(e >> k) %% 2`"
  | exception Perr _ ->
      c.at <- start;
      None

(** A condition of an `if`, and whether it is negated. Subtraction stops at zero, so `a < b` is `b - a ≠ 0`.
*)
let rec condition c : gpred * bool =
  if accept_name c "not" then
    let p, negated = condition c in
    (p, not negated)
  else
    match bit c with
    | Some (e, k) -> (
        let equal =
          if accept c "=" then true else if accept c "!=" then false else expected c "`= 1` or `= 0`"
        in
        match peek c with
        | Number ((0 | 1) as v) ->
            skip c;
            (PTestBit (e, k), equal = (v = 0))
        | _ -> expected c "`0` or `1`")
    | None -> (
        let a = number c in
        let compare holds =
          skip c;
          (holds (number c), false)
        in
        let difference a b = match b with Lit 0 -> a | _ -> Add (Sub (a, b), Sub (b, a)) in
        match peek c with
        | Symbol "=" -> compare (fun b -> PIsZero (difference a b))
        | Symbol "!=" -> compare (fun b -> PNonzero (difference a b))
        | Symbol "<" -> compare (fun b -> PNonzero (Sub (b, a)))
        | Symbol ">" -> compare (fun b -> PNonzero (Sub (a, b)))
        | Symbol "<=" -> compare (fun b -> PIsZero (Sub (a, b)))
        | Symbol ">=" -> compare (fun b -> PIsZero (Sub (b, a)))
        | _ -> expected c "a comparison")

(* 3. Placements *)

let numbers c =
  require c "(";
  list_until c ")" number

let placement (maps : mapdef list) c : mapx =
  let l = here c in
  let f = name c "the name of a map" in
  let args = numbers c in
  match List.find_opt (fun m -> m.mname = f) maps with
  | None when f = "id" && args = [] -> fail l "the placement `id()` needs its declaration `map id()(i) = i`"
  | None -> fail l "`%s` is not a map: declare it with `map %s(…)(i) = …` before the first gadget" f f
  | Some m -> (
      if List.length m.mparams <> List.length args then
        fail l "map `%s` takes %d numbers, not %d" f (List.length m.mparams) (List.length args);
      let given = List.combine m.mparams args in
      (* folded, so that a shift by 0 is `id()`, as in Lean's reader *)
      let at e = reader_norm_e (subst_e given e) in
      match m.mbody with MGen e -> MGen (at e) | MTable es -> MTable (List.map at es))

(* 4. Statements *)

let gates = "the gates are X, Z, H, CX, CZ, CCX and Rz"

let gate l name (args : gexpr list) : circ =
  let wrong n = fail l "`%s` takes %s, not %d" name n (List.length args) in
  match (name, args) with
  | "X", [ q ] -> CX_ q
  | "H", [ q ] -> CH q
  | "Z", [ q ] -> CRz (q, Lit 0)
  | "Rz", [ q; k ] -> CRz (q, k)
  | "CX", [ a; b ] -> CCXg (a, b)
  | "CZ", [ a; b ] -> CCtrl (a, CRz (b, Lit 0))
  | "CCX", [ a; b; t ] -> CCCX (a, b, t)
  | ("X" | "H" | "Z"), _ -> wrong "one wire"
  | ("CX" | "CZ"), _ -> wrong "two wires"
  | "Rz", _ -> wrong "a wire and an index"
  | "CCX", _ -> wrong "three wires"
  | _ ->
      fail l "`%s` is not a gate (%s), and the call of a gadget needs its placement: `%s(…) @ id()`" name
        gates name

let rec block (maps : mapdef list) c ~(of_ : string) : circ =
  let opening = here c in
  if peek c = Newline then skip c
  else expected c "the end of the line: the block goes on the next lines, indented";
  if peek c <> Indent then fail opening "%s has no statements: indent them under it" of_;
  skip c;
  let body = statements maps c in
  if peek c <> Dedent then expected c "a statement";
  skip c;
  body

and statements maps c : circ =
  match peek c with
  | Dedent | End -> CSkip
  | _ -> (
      let first = statement maps c in
      match statements maps c with CSkip -> first | rest -> CSeq (first, rest))

and statement maps c : circ =
  let l = here c in
  let read = statement_at l maps c in
  c.sites <- (read, l) :: c.sites;
  read

and statement_at l maps c : circ =
  let finish x =
    if peek c = Newline then skip c else expected c "the end of the line";
    x
  in
  let body of_ =
    require c ":";
    block maps c ~of_
  in
  match peek c with
  | Name "measure" ->
      skip c;
      let wire = number c in
      if not (accept c "->") then expected c "`↦ c[k]`, the slot that takes the outcome";
      finish (CMeasure (wire, slot c))
  | Name "for" ->
      skip c;
      loop maps c l
  | Name "when" ->
      skip c;
      if accept c "⊕" then parity maps c
      else
        let k = slot c in
        CCif (k, body "the `when`")
  | Name "ctrl" ->
      skip c;
      let wire = number c in
      CCtrl (wire, body "the `ctrl`")
  | Name "if" ->
      skip c;
      let p, negated = condition c in
      let yes = body "the `if`" in
      let no = if accept_name c "else" then body "the `else`" else CSkip in
      if negated then CIte (p, no, yes) else CIte (p, yes, no)
  | Name "else" -> fail l "this `else` belongs to no `if`"
  | Name "elif" -> fail l "there is no `elif`: put an `if` under an `else:`"
  | Name "uncompute" ->
      skip c;
      let g = name c "the name of a gadget" in
      let args = numbers c in
      if not (accept c "@") then expected c "a placement: `uncompute g(…) @ id()`";
      finish (call_rev g args (placement maps c))
  | Name g when after c = Symbol "(" ->
      skip c;
      let args = numbers c in
      finish (if accept c "@" then CCall (g, args, placement maps c) else gate l g args)
  | Indent -> fail l "this line is indented, and no block begins here"
  | _ -> expected c "a statement"

and loop maps c l =
  let first = number c in
  let body () =
    require c ":";
    block maps c ~of_:"the `for`"
  in
  let variable () = name c "the loop variable" in
  match peek c with
  | Symbol ">" ->
      skip c;
      let v = variable () in
      if not (accept c ">=" && peek c = Number 0) then fail l "a loop that counts down is `for hi > v ≥ 0:`";
      skip c;
      CForRangeDown (v, first, body ())
  | Symbol (("<=" | "<") as from) ->
      skip c;
      let v = variable () in
      if not (accept c "<") then expected c "`<`: a loop is `for lo ≤ v < hi:`";
      let stop = number c in
      let first = if from = "<" then Add (first, Lit 1) else first in
      if accept_name c "headfirst" then CForRangeH (v, first, stop, body ())
      else CForRange (v, first, stop, body ())
  | _ -> fail l "a loop is `for lo ≤ v < hi:` or `for hi > v ≥ 0:`"

(** `⊕ v < n . (c[e] ∧ P):`, after its `⊕`. *)
and parity maps c =
  let v = name c "the variable of the parity" in
  require c "<";
  let count = number c in
  require c ".";
  let bracketed = accept c "(" in
  let k = slot c in
  require c "∧";
  let l = here c in
  let selected, negated = condition c in
  if negated then fail l "the condition of a parity cannot be negated";
  if bracketed then require c ")";
  require c ":";
  CCifPar (v, count, k, selected, block maps c ~of_:"the `when`")

(* 5. Units and declarations *)

let cursor_of (lines : line array) first =
  let tokens, next = unit_ lines first in
  (cursor tokens, next)

(** `[q: W, c: K]`. The slots of a unit stand above its base (`rec_base_var`). *)
let registers c : gexpr * gexpr =
  let wires = ref (Lit 0) and slots = ref (Lit 0) in
  if accept c "[" then
    List.iter ignore
      (list_until c "]" (fun c ->
           let l = here c in
           let register = name c "`q: …` or `c: …`" in
           require c ":";
           let size = number c in
           match register with
           | "q" -> wires := size
           | "c" -> slots := Add (Var rec_base_var, size)
           | r -> fail l "a unit declares its wires `q: …` and its record slots `c: …`, not `%s`" r));
  (!wires, !slots)

let formal c = name c "a formal"

let gadget maps c : gadget_decl =
  skip c;
  let dname = name c "the name of the gadget" in
  let dwidth, dcwidth = registers c in
  require c "(";
  let dparams = list_until c ")" formal in
  require c ":";
  { dname; dparams; dwidth; dcwidth; dbody = block maps c ~of_:(Printf.sprintf "gadget `%s`" dname) }

let program maps c : prog_decl =
  skip c;
  let pname =
    match peek c with
    | Name n ->
        skip c;
        n
    | _ -> "program"
  in
  if peek c <> Symbol "[" then expected c "the registers of the program, `[q: …]`";
  let pqubits, precords = registers c in
  require c ":";
  { pname; pqubits; precords; pbody = block maps c ~of_:(Printf.sprintf "program `%s`" pname) }

(** A declaration on one line or, inside brackets, on several. *)
let declaration (lines : line list) : cursor =
  let last = List.nth lines (List.length lines - 1) in
  let tokens = List.concat_map (fun l -> List.map (fun t -> (t, l)) (tokens_of_line l)) lines in
  cursor (Array.of_list (tokens @ [ (End, last) ]))

let finished c x = if peek c = End then x else expected c "the end of the declaration"

let parse_expr (text : string) : gexpr =
  let c = declaration [ { file = ""; number = 1; text } ] in
  finished c (number c)

let parse_statement (maps : mapdef list) (text : string) : circ =
  let c = declaration [ { file = ""; number = 1; text } ] in
  let newline = (Newline, snd c.tokens.(0)) in
  let c =
    {
      c with
      tokens =
        Array.append
          (Array.sub c.tokens 0 (Array.length c.tokens - 1))
          [| newline; c.tokens.(Array.length c.tokens - 1) |];
    }
  in
  finished c (statement maps c)

let map_ c : mapdef =
  skip c;
  let mname = name c "the name of the map" in
  require c "(";
  let mparams = list_until c ")" formal in
  let binder =
    if accept c "(" then begin
      let v = name c "the variable of the map" in
      require c ")";
      Some v
    end
    else None
  in
  require c "=";
  match binder with
  | None ->
      if not (accept c "[") then expected c "the variable of the map, `map f(…)(i) = …`, or a table `[…]`";
      finished c { mname; mparams; mbody = MTable (list_until c "]" number) }
  | Some v ->
      let e = number c in
      if List.mem v mparams then fail (here c) "`%s` is a parameter of the map and its variable" v;
      finished c { mname; mparams; mbody = MGen (subst_e [ (v, Var idx_var) ] e) }

(** Declarations that `Prog_blocks` reads as text. *)
let textual = [ "arrays"; "amps"; "define"; "code"; "witness"; "machine"; "spec" ]

let parse_lines (lines : line list) : prog_file =
  let lines = Array.of_list lines in
  let count = Array.length lines in
  let rec end_of_block i = if i < count && not (starts_block lines.(i)) then end_of_block (i + 1) else i in
  let word (l : line) =
    match tokens_of_line { l with text = List.hd (String.split_on_char ' ' (trim l.text)) } with
    | Name n :: _ -> n
    | _ | (exception Perr _) -> ""
  in
  let rec go i (f : prog_file) =
    if i >= count then f
    else
      let l = lines.(i) in
      if is_blank l then go (i + 1) f
      else if not (starts_block l) then fail l "this line is indented, and no unit begins above it"
      else
        let header () =
          if f.fgadgets <> [] || f.fprograms <> [] then
            fail l "`%s` stands after a unit: declarations come before the first gadget" (word l)
        in
        let rec closing depth j =
          if j >= count then fail l "`{` is never closed"
          else
            let depth = depth + Prog_blocks.count '{' lines.(j).text - Prog_blocks.count '}' lines.(j).text in
            if depth <= 0 then j + 1 else closing depth (j + 1)
        in
        let next = end_of_block (if word l = "machine" then closing 0 i else i + 1) in
        let written =
          List.filter (fun l -> not (is_blank l)) (Array.to_list (Array.sub lines i (next - i)))
        in
        let block () = declaration written in
        match word l with
        | "params" ->
            header ();
            (* as Lean and the later layers read it *)
            Option.iter
              (fun l ->
                fail l "the parameters of one `params` stand on its line: begin this line with `params` too")
              (List.nth_opt written 1);
            let c = block () in
            skip c;
            let names =
              list_until
                {
                  c with
                  tokens =
                    Array.append
                      (Array.sub c.tokens 0 (Array.length c.tokens - 1))
                      [| (Symbol ")", l); (End, l) |];
                }
                ")" formal
            in
            go next { f with fparams = f.fparams @ List.filter (fun n -> not (List.mem n f.fparams)) names }
        | "map" ->
            header ();
            go next { f with fmaps = f.fmaps @ [ map_ (block ()) ] }
        | "gadget" ->
            let c, next = cursor_of lines i in
            let g = gadget f.fmaps c in
            go next { f with fgadgets = f.fgadgets @ [ g ]; fsites = c.sites @ f.fsites }
        | "program" ->
            (match f.fprograms with
            | first :: _ -> fail l "a second program after `%s`: a file has one" first.pname
            | [] -> ());
            let c, next = cursor_of lines i in
            let p = program f.fmaps c in
            go next { f with fprograms = f.fprograms @ [ p ]; fsites = c.sites @ f.fsites }
        | "spec" ->
            if not (ends_with ":" (trim l.text)) then
              fail l "a specification starts with `spec <unit>:` on a line of its own";
            go next f
        | w when List.mem w textual ->
            header ();
            go next f
        | "use" -> fail l "`use` stands before every declaration, one file on each line"
        | _ -> fail l "`%s` begins neither a declaration nor a unit" (trim l.text)
  in
  go 0 empty_prog_file

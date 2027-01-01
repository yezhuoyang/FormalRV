(* The .sysprog reader: text in, the existing `Sys_ast` types out.

   It reads exactly what `Sys_render.render` prints (`op_line`, `prog_lines`, the gadget and
   program headers) and the hand-written dialect of the older examples (a gadget header with no
   register bracket, `program:`).  No second AST: a body is a `Sys_ast.prog`, so every consumer
   of the compiler's listings can consume a printed one.

   What is and is not recovered from the text:
   - a gadget's register bracket is the exported one (`gadget_totals_for_export`, bases
     included) and its body is the exported body (`gadget_body_for_export`, bases explicit);
     re-rendering a parsed file with `Sys_render.render` would add those bases a second time.
     `Sys_lines.prog_lines` of a parsed body reprints the body's lines.
   - `consumes` is not printed, so it is empty; `mhdr` is empty (the `#` header is gone).
   - a streamed decode is read as `DecodeSyndromeStreamed`.
   - a request's `patch` flag is read back as an axis on its one site (`op_line` prints the flag
     from that axis).
   - a band `reg[lo:hi]` is read back to the `rbase`/`rlen` that `band_endpoints` prints as
     `lo`/`hi`; when no such pair is found the band keeps `rbase = lo`, `rlen = hi + 1 - lo`.
   Stage folders are joined by `Artifact_io.read_file` (`read`). *)

open Gexpr
open Sys_ast
open Sys_render

exception Parse_error of int * string

type t = {
  file : sys_file;
  machine : (string * string) list (* key -> value text: "gate2q_ns" -> "80 ns" *);
  tables : (string * int array) list;
      (* top-level lines `Sys_ast.sys_file` has no field for, kept as written: the round call of the
       listing (`maintenance explicit g(0, 0, 0)`) and bare words (`maintenance background`) *)
  directives : string list;
}

let current_line = ref 0
let fail fmt = Printf.ksprintf (fun s -> raise (Parse_error (!current_line, s))) fmt

(* Strings. *)

let trim = String.trim
let starts_with p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p

let ends_with p s =
  let n = String.length s and k = String.length p in
  n >= k && String.sub s (n - k) k = p

let drop n s = if n >= String.length s then "" else String.sub s n (String.length s - n)
let drop_r n s = if n >= String.length s then "" else String.sub s 0 (String.length s - n)

let is_ident_char c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\''

let opens c = c = '(' || c = '[' || c = '{'
let closes c = c = ')' || c = ']' || c = '}'

(* The first (or last) occurrence of [sep] outside every bracket pair, at or after [from]. *)
let at_pos s i sep =
  let k = String.length sep in
  i + k <= String.length s
  &&
  let rec eq j = j >= k || (String.unsafe_get s (i + j) = String.unsafe_get sep j && eq (j + 1)) in
  eq 0

let find_top ?(from = 0) ?(last = false) sep s =
  let n = String.length s in
  let depth = ref 0 and found = ref None and i = ref 0 in
  while !i < n && (last || !found = None) do
    if !depth = 0 && !i >= from && at_pos s !i sep then found := Some !i;
    let c = s.[!i] in
    if opens c then incr depth else if closes c then decr depth;
    incr i
  done;
  !found

let split_top sep s =
  let k = String.length sep in
  let rec go start acc =
    match find_top ~from:start sep s with
    | None -> List.rev (String.sub s start (String.length s - start) :: acc)
    | Some i -> go (i + k) (String.sub s start (i - start) :: acc)
  in
  go 0 []

(* The index of the bracket closing the one that opens at [i]. *)
let matching s i =
  let n = String.length s in
  let rec go j depth =
    if j >= n then fail "unbalanced brackets in `%s`" s
    else if opens s.[j] then go (j + 1) (depth + 1)
    else if closes s.[j] then if depth = 1 then j else go (j + 1) (depth - 1)
    else go (j + 1) depth
  in
  go i 0

(* Expressions: the grammar `Gexpr.pp_prec` prints. *)

let sigma = "\xce\xa3 "

(* The top-level binary operators of [s] among [ops], left to right.  A `-` with no operand
   before it is a sign, not an operator.  One pass, so a long sum is parsed in linear time. *)
let top_operators ops s =
  let n = String.length s in
  let depth = ref 0 and found = ref [] in
  for i = 0 to n - 1 do
    let c = s.[i] in
    if opens c then incr depth
    else if closes c then decr depth
    else if !depth = 0 && List.mem c ops then begin
      let j = ref (i - 1) in
      while !j >= 0 && s.[!j] = ' ' do
        decr j
      done;
      if !j >= 0 && (is_ident_char s.[!j] || closes s.[!j]) then found := (i, c) :: !found
    end
  done;
  List.rev !found

(* Left-associated: `a - b + c` is `(a - b) + c`, as `Gexpr.pp_prec` prints it. *)
let rec expr s =
  let s = trim s in
  if s = "" then fail "empty index expression";
  match top_operators [ '+'; '-' ] s with
  | [] -> term s
  | ps -> fold_ops s ps term (fun op a b -> if op = '+' then Add (a, b) else Sub (a, b))

and term s =
  match top_operators [ '*'; '/'; '%' ] s with
  | [] -> power s
  | ps ->
      fold_ops s ps power (fun op a b ->
          match op with '*' -> Mul (a, b) | '/' -> Div (a, b) | _ -> Mod (a, b))

and power s =
  match find_top "^" s with Some i -> Pow (expr (String.sub s 0 i), expr (drop (i + 1) s)) | None -> atom s

(* The segments between the operators at [positions], combined left to right. *)
and fold_ops s positions operand combine =
  let segs = ref [] and start = ref 0 in
  List.iter
    (fun (i, op) ->
      segs := (op, String.sub s !start (i - !start)) :: !segs;
      start := i + 1)
    positions;
  let last = String.sub s !start (String.length s - !start) in
  match List.rev !segs with
  | [] -> operand last
  | (op0, first) :: rest ->
      let v, pending =
        List.fold_left (fun (v, op) (op', seg) -> (combine op v (operand seg), op')) (operand first, op0) rest
      in
      combine pending v (operand last)

and atom s =
  let s = trim s in
  let n = String.length s in
  if n = 0 then fail "empty index atom";
  if s.[0] = '(' && matching s 0 = n - 1 then
    let inner = trim (String.sub s 1 (n - 2)) in
    if starts_with sigma inner then sum (drop (String.length sigma) inner) else expr inner
  else if s.[0] = '-' && n > 1 && String.for_all (fun c -> c >= '0' && c <= '9') (drop 1 s) then
    Lit (int_of_string s)
  else if String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some v -> Lit v | None -> fail "literal out of range: `%s`" s
  else if starts_with "tablemax(" s && ends_with ")" s then
    match split_top "," (String.sub s 9 (n - 10)) with
    | [ nm; e ] -> TableMax (trim nm, expr e)
    | _ -> fail "malformed `tablemax`: `%s`" s
  else
    match String.index_opt s '[' with
    | Some k when ends_with "]" s && matching s k = n - 1 ->
        let nm = String.sub s 0 k in
        if nm = "" || not (String.for_all is_ident_char nm) then fail "malformed array read `%s`" s;
        Arr (nm, expr (String.sub s (k + 1) (n - k - 2)))
    | _ -> if String.for_all is_ident_char s then Var s else fail "unparseable index expression `%s`" s

(* `w < n . body`, the inside of `(Σ w < n . body)`. *)
and sum s =
  match find_top " < " s with
  | None -> fail "malformed sum `%s`" s
  | Some i -> (
      let w = trim (String.sub s 0 i) and rest = drop (i + 3) s in
      match find_top " . " rest with
      | None -> fail "malformed sum `%s`" s
      | Some j -> Sum (w, expr (String.sub rest 0 j), expr (drop (j + 3) rest)))

(* Sites and record bands. *)

let bracketed s =
  match String.index_opt s '[' with
  | Some k when ends_with "]" s -> (String.sub s 0 k, String.sub s (k + 1) (String.length s - k - 2))
  | _ -> fail "expected `register[index]`, got `%s`" s

let site s =
  let s = trim s in
  let axis, rest =
    if String.length s > 2 && s.[1] = ' ' then
      match s.[0] with
      | 'X' -> (Some PaX, drop 2 s)
      | 'Y' -> (Some PaY, drop 2 s)
      | 'Z' -> (Some PaZ, drop 2 s)
      | _ -> (None, s)
    else (None, s)
  in
  let reg, inner = bracketed rest in
  let sreg =
    match reg with
    | "data" -> RData
    | "ancilla" -> RAnc
    | "syndrome" -> RSyn
    | r -> fail "unknown site register `%s`" r
  in
  match find_top ":" inner with
  | Some i ->
      { sreg; sidx = expr (String.sub inner 0 i); shi = Some (expr (drop (i + 1) inner)); spauli = axis }
  | None -> { sreg; sidx = expr inner; shi = None; spauli = axis }

let sites s = if trim s = "" then [] else List.map site (split_top ", " s)

(* A deterministic stand-in value for every name, so that two expressions can be compared at a few
   points. *)
let probe seed name = 50 + (Hashtbl.hash (seed, name) mod 200)

(* Only expressions without sums and table reads are evaluated: a sum's bound and a table's
   index at a probe value would make one evaluation cost up to that value times its body. *)
let rec evaluable = function
  | Lit _ | Var _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> evaluable a && evaluable b
  | _ -> false

(* The pairs agree at three probe points; pairs that cannot be evaluated cheaply are accepted on
   the construction alone (the candidates below are built to have these endpoints). *)
let same_at_probes pairs =
  if not (List.for_all (fun (a, b) -> evaluable a && evaluable b) pairs) then true
  else
    try
      List.for_all
        (fun seed -> List.for_all (fun (a, b) -> idx_eval (probe seed) a = idx_eval (probe seed) b) pairs)
        [ 1; 2; 3 ]
    with _ -> false

(* The linear form `c + Σ k·atom` of an index (where the band is non-empty, which the probe check
   then confirms).  Non-linear subterms are atoms, keyed by
   their printed text, in order of first appearance. *)
let linear e =
  let terms = ref [] and const = ref 0 in
  let add_atom k a =
    let key = pp a in
    match List.assoc_opt key !terms with
    | Some (k0, a0) -> terms := (key, (k0 + k, a0)) :: List.remove_assoc key !terms
    | None -> terms := !terms @ [ (key, (k, a)) ]
  in
  (* `-` is read as subtraction only on the endpoint's own additive spine and before a literal;
     below a scaling it is monus, and `(b - c) + (c - b)` there is |b - c|, an atom. *)
  let rec go top k = function
    | Lit n -> const := !const + (k * n)
    | Add (a, b) ->
        go top k a;
        go top k b
    | Sub (a, Lit n) ->
        go top k a;
        const := !const - (k * n)
    | Sub (a, b) when top ->
        go top k a;
        go false (-k) b
    | Mul (Lit c, x) when not (is_sub x) -> go false (k * c) x
    | Mul (x, Lit c) when not (is_sub x) -> go false (k * c) x
    | a -> add_atom k a
  and is_sub = function Sub _ -> true | _ -> false in
  go true 1 e;
  (!const, List.map snd !terms)

let of_linear (c, terms) =
  let terms = List.filter (fun (k, _) -> k <> 0) terms in
  if List.exists (fun (k, _) -> k < 0) terms then None
  else
    let term (k, a) = if k = 1 then a else Mul (Lit k, a) in
    let body =
      match terms with
      | [] -> None
      | t :: ts -> Some (List.fold_left (fun acc t' -> Add (acc, term t')) (term t) ts)
    in
    match body with
    | None -> if c >= 1 then Some (Lit c) else None
    | Some b -> Some (if c > 0 then Add (b, Lit c) else if c < 0 then Sub (b, Lit (-c)) else b)

(* The additive terms of an `Add` spine, left to right. *)
let rec spine = function Add (a, b) -> spine a @ [ b ] | e -> [ e ]
let of_spine = function [] -> Lit 0 | x :: xs -> List.fold_left (fun a b -> Add (a, b)) x xs

(* `band_endpoints` prints `lo = base + (1 - len)` and `hi = base + len - 1`, folded (the `1 - len`
   vanishes where the folder sees `len >= 1`).  Recover a `(base, len)` whose endpoints have the
   parsed values; the reprint is the printer's spelling of them. *)
let invert_band lo_s hi_s =
  let lo = expr lo_s and hi = expr hi_s in
  (* the endpoints `band_endpoints` prints, before folding: base + (1 - len), base + len - 1 *)
  let fits (base, len) =
    same_at_probes [ (Add (base, Sub (Lit 1, len)), lo); (Sub (Add (base, len), Lit 1), hi) ]
  in
  let guarded () =
    let rec pick before = function
      | [] -> None
      | (Sub (Lit 1, len) as t) :: after ->
          let base = of_spine (List.rev_append before after) in
          if fits (base, len) then Some (base, len) else pick (t :: before) after
      | t :: after -> pick (t :: before) after
    in
    pick [] (spine lo)
  in
  let solved () =
    let c_hi, t_hi = linear hi and c_lo, t_lo = linear lo in
    let neg = List.map (fun (k, a) -> (-k, a)) t_lo in
    let merged =
      List.fold_left
        (fun acc (k, a) ->
          let key = pp a in
          match List.partition (fun (_, a') -> pp a' = key) acc with
          | [ (k0, a0) ], rest -> rest @ [ (k0 + k, a0) ]
          | _ -> acc @ [ (k, a) ])
        t_hi neg
    in
    match of_linear (c_hi + 1 - c_lo, merged) with
    | Some len when fits (lo, len) -> Some (lo, len)
    | _ -> None
  in
  match guarded () with
  | Some r -> r
  | None -> ( match solved () with Some r -> r | None -> (lo, fold (Sub (Add (hi, Lit 1), lo))))

let band s =
  let s = trim s in
  let rreg, rest =
    if starts_with "source " s then
      let r = drop 7 s in
      let reg, _ = bracketed r in
      ( (match reg with
        | "c" -> CSrc Qppm_ast.C
        | "m" -> CSrc Qppm_ast.M
        | x -> fail "unknown source record register `%s`" x),
        r )
    else
      let reg, _ = bracketed s in
      ((match reg with "syndrome" -> CSyn | "c" -> CRec | x -> fail "unknown record register `%s`" x), s)
  in
  let _, inner = bracketed rest in
  match find_top ":" inner with
  | None -> { rreg; rbase = expr inner; rlen = Lit 1 }
  | Some i ->
      let rbase, rlen = invert_band (String.sub inner 0 i) (drop (i + 1) inner) in
      { rreg; rbase; rlen }

let bands s = if trim s = "" then [] else List.map band (split_top ", " s)

(* One instruction line. *)

let two_qubit = [ "CNOT"; "CX"; "CZ"; "CY"; "SWAP"; "ISWAP"; "XCX" ]

let key_value f =
  match String.index_opt f '=' with
  | Some i when i > 0 && String.for_all (fun c -> (c >= 'a' && c <= 'z') || c = '_') (String.sub f 0 i) ->
      Some (String.sub f 0 i, drop (i + 1) f)
  | _ -> None

let strip_ns v =
  let v = trim v in
  if ends_with " ns" v then trim (drop_r 3 v) else v

let magic_kind = function
  | "|T>" -> 0
  | "|CCZ>" -> 1
  | "|AutoCCZ>" -> 2
  | "|Y+>" -> 3
  | s when starts_with "|?" s && ends_with ">" s -> (
      match int_of_string_opt (String.sub s 2 (String.length s - 3)) with
      | Some k -> k
      | None -> fail "unknown magic state `%s`" s)
  | s -> fail "unknown magic state `%s`" s

(* `⊕ v < N . (band ∧ … ∧ mask)` *)
let parity_body s =
  let s = trim (drop (String.length "\xe2\x8a\x95 ") s) in
  match find_top " < " s with
  | None -> fail "malformed parity `%s`" s
  | Some i -> (
      let v = trim (String.sub s 0 i) and rest = drop (i + 3) s in
      match find_top " . " rest with
      | None -> fail "malformed parity `%s`" s
      | Some j -> (
          let n = expr (String.sub rest 0 j) and inner = trim (drop (j + 3) rest) in
          if not (starts_with "(" inner && ends_with ")" inner) then fail "malformed parity `%s`" s;
          let parts = split_top " \xe2\x88\xa7 " (String.sub inner 1 (String.length inner - 2)) in
          match List.rev parts with
          | mask :: rbands when rbands <> [] -> (v, n, List.rev_map band rbands, expr mask)
          | _ -> fail "malformed parity `%s`" s))

let parse_call at rest =
  let rest = trim (drop 5 rest) in
  let reversed = starts_with "uncompute " rest in
  let rest = if reversed then trim (drop 10 rest) else rest in
  match String.index_opt rest '(' with
  | Some k when ends_with ")" rest ->
      let nm = String.sub rest 0 k in
      let inner = trim (String.sub rest (k + 1) (String.length rest - k - 2)) in
      let args = if inner = "" then [] else List.map expr (split_top "," inner) in
      Call ((if reversed then Prog.rev_prefix ^ nm else nm), args, at)
  | _ -> fail "malformed call `%s`" rest

(* A time `E unit` in nanoseconds.  The printer writes `ns`; hand-written listings also use `us`,
   `µs`, `ms` and `s` (`SystemAudit/time_units`), which reprint as `ns`. *)
let units = [ (" ns", 1); (" \xc2\xb5s", 1000); (" us", 1000); (" ms", 1_000_000); (" s", 1_000_000_000) ]
let scaled e k = if k = 1 then e else match fold e with Lit v -> Lit (v * k) | e -> Mul (e, Lit k)

(* `E unit rest` -> (E in ns, rest).  `ns` wins when present, so a name `s` in E is not a unit. *)
let split_time (s : string) : idx * string =
  let s = s ^ " " in
  let hit (u, k) = Option.map (fun i -> (i, u, k)) (find_top (u ^ " ") s) in
  let found =
    match hit (List.hd units) with
    | Some h -> Some h
    | None ->
        List.fold_left
          (fun best u ->
            match (best, hit u) with
            | None, h -> h
            | Some (i, _, _), Some (j, v, k) when j < i -> Some (j, v, k)
            | b, _ -> b)
          None (List.tl units)
  in
  match found with
  | Some (i, u, k) -> (scaled (expr (String.sub s 0 i)) k, trim (drop (i + String.length u + 1) s))
  | None -> fail "expected `<time> ns` in `%s`" (trim s)

let parse_op (line : string) : prog =
  let at, rest = split_time (drop 1 line) in
  if starts_with "call " rest then parse_call at rest
  else
    let fields = List.filter (( <> ) "") (List.map trim (split_top "  " rest)) in
    match fields with
    | [] -> fail "empty instruction"
    | head :: tail ->
        let reads, head =
          match find_top " -> " head with
          | Some i -> (bands (String.sub head 0 i), trim (drop (i + 4) head))
          | None -> ([], head)
        in
        let lead, opcode =
          match find_top ~last:true " " head with
          | Some i -> (sites (String.sub head 0 i), trim (drop (i + 1) head))
          | None -> ([], head)
        in
        let writes = ref [] and work = ref [] and patch = ref false and streamed = ref false in
        let params = ref [] and operands = ref None and par = ref None in
        List.iter
          (fun f ->
            if starts_with "-> " f then writes := bands (drop 3 f)
            else if starts_with "with " f then work := sites (drop 5 f)
            else if f = "patch" then patch := true
            else if f = "streamed" then streamed := true
            else if starts_with "\xe2\x8a\x95 " f then par := Some (parity_body f)
            else
              match key_value f with
              | Some kv -> params := kv :: !params
              | None ->
                  if !operands <> None then fail "two operand lists in `%s`" line;
                  operands := Some (sites f))
          tail;
        let param key =
          match List.assoc_opt key !params with
          | Some v -> v
          | None -> fail "`%s` needs `%s=` in `%s`" opcode key line
        in
        let eparam key = expr (strip_ns (param key)) in
        let sts =
          match (lead, !operands) with
          | [], Some s -> s
          | l, None -> l
          | _ :: _, Some _ -> fail "operands on both sides of `%s`" opcode
        in
        let kind =
          match opcode with
          | "measure" -> (
              match param "basis" with
              | "X" -> Measure BX
              | "Z" -> Measure BZ
              | b -> fail "unknown basis `%s`" b)
          | "route" -> Route
          | "request_ancilla" -> RequestAncilla (eparam "count")
          | "release_ancilla" -> ReleaseAncilla (eparam "count")
          | "pauli_frame_update" -> PauliFrameUpdate
          | "decode_syndrome" ->
              let r = eparam "rounds" in
              if !streamed then DecodeSyndromeStreamed (r, eparam "bits", eparam "window_ns")
              else if List.mem_assoc "input_ns" !params then DecodeSyndromeInput (r, eparam "input_ns")
              else DecodeSyndrome r
          | "parity" -> (
              match !par with
              | Some (v, n, bd, m) -> ParityRecord (v, n, m, bd, eparam "bits")
              | None -> fail "parity without its `\xe2\x8a\x95` term: `%s`" line)
          | "request_magic" -> RequestMagic (magic_kind (param "state"))
          | "idle_extract" -> IdleExtract (eparam "patches", eparam "rounds")
          | "ppm_rotate" ->
              let a = trim (param "angle") in
              let pneg = starts_with "-" a in
              let a = if pneg then drop 1 a else a in
              if not (starts_with "pi/2^" a) then fail "malformed angle `%s`" a;
              PpmRotate
                {
                  pneg;
                  pexp = expr (drop 5 a);
                  pmagic = eparam "magic";
                  prounds = eparam "rounds";
                  pbits = eparam "bits";
                }
          | g when List.mem g two_qubit -> Gate2q g
          | g when g <> "" && String.for_all is_ident_char g -> (
              match sts with [ { shi = None; _ }; { shi = None; _ } ] -> Gate2q g | _ -> Gate1q g)
          | g -> fail "unknown instruction `%s`" g
        in
        let sts =
          match (kind, sts) with
          | (RequestAncilla _ | ReleaseAncilla _), [ s ] when !patch -> [ { s with spauli = Some PaZ } ]
          | _, _ when !patch -> fail "`patch` on an instruction that is not one request: `%s`" line
          | _ -> sts
        in
        Op (mk ~at ~sites:sts ~writes:!writes ~reads ~work:!work kind)

(* Blocks. *)

type line = { no : int; ind : int; text : string; raw : string }

(* A balanced sequence: deep right-nested chains make recursive consumers overflow. *)
let rec seq_of = function
  | [] -> Skip
  | [ p ] -> p
  | ps ->
      let n = List.length ps in
      let rec split k acc = function
        | x :: xs when k > 0 -> split (k - 1) (x :: acc) xs
        | rest -> (List.rev acc, rest)
      in
      let l, r = split (n / 2) [] ps in
      Seq (seq_of l, seq_of r)

let parse_for t =
  let t = drop 4 t in
  if not (ends_with ":" t) then fail "a loop header ends `:`: `for %s`" t;
  let t = drop_r 1 t in
  match find_top " <= " t with
  | None -> fail "malformed loop header `for %s`" t
  | Some i -> (
      let lo = expr (String.sub t 0 i) and rest = drop (i + 4) t in
      match find_top " < " rest with
      | None -> fail "malformed loop header `for %s`" t
      | Some j -> (
          let v = trim (String.sub rest 0 j) and rest = drop (j + 3) rest in
          let cut =
            match (find_top ~last:true " every " rest, find_top ~last:true " step " rest) with
            | Some a, Some b -> Some (max a b)
            | Some a, None | None, Some a -> Some a
            | None, None -> None
          in
          match cut with
          | None -> fail "a loop header names `every` or `step`: `for %s`" t
          | Some c ->
              let hi = expr (String.sub rest 0 c) and per_text = trim (drop (c + 1) rest) in
              let per_text = if starts_with "every " per_text then drop 6 per_text else drop 5 per_text in
              (v, lo, hi, fst (split_time per_text))))

let rec block ind (ls : line list) : prog * line list =
  let acc = ref [] and rest = ref ls and go = ref true in
  while !go do
    match !rest with
    | l :: tl when l.ind = ind ->
        let p, tl = stmt l tl in
        acc := p :: !acc;
        rest := tl
    | l :: _ when l.ind > ind ->
        current_line := l.no;
        fail "unexpected indentation"
    | _ -> go := false
  done;
  (seq_of (List.rev !acc), !rest)

and nonempty_block l ind tl =
  let p, tl' = block ind tl in
  if tl' == tl then (
    current_line := l.no;
    fail "`%s` has no body" l.text);
  (p, tl')

and stmt l tl =
  current_line := l.no;
  let t = l.text in
  if t = "skip" then (Skip, tl)
  else if t.[0] = '@' then (parse_op t, tl)
  else if starts_with "for " t then
    let v, lo, hi, per = parse_for t in
    let body, tl = nonempty_block l (l.ind + 1) tl in
    (ForRange (v, lo, hi, per, body), tl)
  else if starts_with "case " t && ends_with ":" t then begin
    let sel = expr (drop_r 1 (drop 5 t)) in
    let arms = ref [] and rest = ref tl and go = ref true in
    while !go do
      match !rest with
      | a :: atl when a.ind = l.ind + 1 && ends_with ":" a.text && int_of_string_opt (drop_r 1 a.text) <> None
        ->
          current_line := a.no;
          let k = int_of_string (drop_r 1 a.text) in
          let body, atl = nonempty_block a (l.ind + 2) atl in
          arms := (k, body) :: !arms;
          rest := atl
      | _ -> go := false
    done;
    (Case (sel, List.rev !arms), !rest)
  end
  else if starts_with "when " t && ends_with ":" t then (
    let parts = List.map trim (split_top ", " (drop_r 1 (drop 5 t))) in
    let neg = "\xc2\xac" in
    let negated = List.for_all (starts_with neg) parts in
    if (not negated) && List.exists (starts_with neg) parts then
      fail "a guard mixes negated and plain bands: `%s`" t;
    let bds = List.map (fun p -> band (if negated then drop (String.length neg) p else p)) parts in
    let body, tl = nonempty_block l (l.ind + 1) tl in
    ((if negated then GuardNot (bds, body) else Guard (bds, body)), tl))
  else fail "unknown statement `%s`" t

(* Headers. *)

let zero_totals = { t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 }

let totals s =
  List.fold_left
    (fun t field ->
      match String.index_opt field ':' with
      | None -> fail "malformed register bound `%s`" field
      | Some i -> (
          let e = expr (drop (i + 1) field) in
          match trim (String.sub field 0 i) with
          | "data" | "q" -> { t with t_data = e }
          | "ancilla" -> { t with t_anc = e }
          | "c" -> { t with t_c = e }
          | "syndrome" -> { t with t_syn = e }
          | k -> fail "unknown register bound `%s`" k))
    zero_totals (split_top ", " s)

(* `[data: …](f1, f2)` or `(f1, f2)`; returns the totals and what follows the formals. *)
let bracket_and_formals s =
  let s = trim s in
  let tot, s =
    if starts_with "[" s then
      let j = matching s 0 in
      (totals (String.sub s 1 (j - 1)), drop (j + 1) s)
    else (zero_totals, s)
  in
  if not (starts_with "(" s) then fail "expected the formal list in `%s`" s;
  let j = matching s 0 in
  let inner = trim (String.sub s 1 (j - 1)) in
  let formals = if inner = "" then [] else List.map trim (split_top "," inner) in
  (tot, formals, trim (drop (j + 1) s))

let parse_gadget_header t =
  let t = drop 7 t in
  let k =
    match (String.index_opt t '[', String.index_opt t '(') with
    | Some a, Some b -> min a b
    | Some a, None | None, Some a -> a
    | None, None -> fail "malformed gadget header"
  in
  let name = trim (String.sub t 0 k) in
  let tot, formals, rest = bracket_and_formals (drop k t) in
  if not (starts_with "spans " rest && ends_with " ns:" rest) then
    fail "a gadget header ends `spans <time> ns:`";
  (name, tot, formals, expr (drop_r 4 (drop 6 rest)))

let key_values inner =
  List.filter_map
    (fun f ->
      match String.index_opt f ':' with
      | Some i -> Some (trim (String.sub f 0 i), trim (drop (i + 1) f))
      | None -> None)
    (split_top ", " inner)

(* The file. *)

let strip_comment s = match String.index_opt s '#' with Some i -> String.sub s 0 i | None -> s

let lines_of text =
  let n = ref 0 in
  List.filter_map
    (fun raw ->
      incr n;
      let raw = if ends_with "\r" raw then drop_r 1 raw else raw in
      let code = strip_comment raw in
      let len = String.length code in
      let i = ref 0 in
      while !i < len && code.[!i] = ' ' do
        incr i
      done;
      let text = trim code in
      if text = "" then None
      else begin
        if !i mod 2 = 1 then (
          current_line := !n;
          fail "odd indentation");
        Some { no = !n; ind = !i / 2; text; raw }
      end)
    (String.split_on_char '\n' text)

let parse (text : string) : t =
  with_render_cache (fun () ->
      let mblock = ref [] and sblock = ref [] and params = ref [] and witness = ref [] in
      let tables = ref [] and machine = ref [] and gadgets = ref [] and directives = ref [] in
      let body = ref None and ftotals = ref zero_totals in
      let rec indented acc = function
        | l :: tl when l.ind > 0 -> indented (l :: acc) tl
        | ls -> (List.rev acc, ls)
      in
      let rec top = function
        | [] -> ()
        | l :: tl ->
            current_line := l.no;
            let t = l.text in
            if l.ind > 0 then fail "indented line outside a block: `%s`" t
            else if starts_with "resource {" t || starts_with "resource{" t then top tl
            else if starts_with "machine" t && String.contains t '{' then begin
              let rec gather acc ls text =
                if String.contains text '}' then (List.rev acc, ls, text)
                else
                  match ls with
                  | x :: xs -> gather (x :: acc) xs (text ^ " " ^ x.text)
                  | [] -> fail "unterminated machine block"
              in
              let more, tl, joined = gather [] tl t in
              mblock := !mblock @ List.map (fun x -> x.raw) (l :: more);
              let a = String.index joined '{' and b = String.rindex joined '}' in
              machine := !machine @ key_values (String.sub joined (a + 1) (b - a - 1));
              top tl
            end
            else if starts_with "spec " t then begin
              let inner, tl = indented [] tl in
              sblock := !sblock @ (l.raw :: List.map (fun x -> x.raw) inner);
              top tl
            end
            else if starts_with "params " t then begin
              params := !params @ List.map trim (String.split_on_char ',' (drop 7 t));
              top tl
            end
            else if starts_with "table " t then begin
              (match find_top " = " t with
              | Some i ->
                  let nm = trim (String.sub t 6 (i - 6)) and v = trim (drop (i + 3) t) in
                  if not (starts_with "[" v && ends_with "]" v) then fail "malformed table `%s`" nm;
                  let inner = trim (String.sub v 1 (String.length v - 2)) in
                  let entries =
                    if inner = "" then [||]
                    else
                      Array.of_list
                        (List.map (fun x -> int_of_string (trim x)) (String.split_on_char ',' inner))
                  in
                  tables := !tables @ [ (nm, entries) ]
              | None -> fail "malformed table line");
              top tl
            end
            else if starts_with "witness " t then begin
              witness :=
                !witness
                @ List.map
                    (fun kv ->
                      match String.split_on_char '=' (trim kv) with
                      | [ k; v ] -> (trim k, int_of_string (trim v))
                      | _ -> fail "malformed witness `%s`" kv)
                    (String.split_on_char ',' (drop 8 t));
              top tl
            end
            else if starts_with "gadget " t then begin
              let gname, gtotals, gformals, gspan = parse_gadget_header t in
              let gbody, tl = block 1 tl in
              gadgets := { gname; gformals; gspan; gbody; gtotals } :: !gadgets;
              top tl
            end
            else if starts_with "program" t && ends_with ":" t then begin
              if !body <> None then fail "a second program";
              let head = trim (drop_r 1 (drop 7 t)) in
              if head <> "" then begin
                if not (starts_with "[" head && ends_with "]" head) then fail "malformed program header";
                ftotals := totals (String.sub head 1 (String.length head - 2))
              end;
              let b, tl = block 1 tl in
              body := Some b;
              top tl
            end
            else if
              (t.[0] = '@'
              || starts_with "for " t || starts_with "when " t || starts_with "case " t || t = "skip")
              && !body = None
            then begin
              (* the older dialect: the program's statements at column 0, with no `program:` header *)
              let b, tl = block 0 (l :: tl) in
              body := Some b;
              top tl
            end
            else if
              String.for_all (fun c -> (c >= 'a' && c <= 'z') || c = '_' || c = ' ') t
              || starts_with "maintenance explicit " t
            then begin
              directives := !directives @ [ t ];
              top tl
            end
            else fail "unknown top-level line `%s`" t
      in
      top (lines_of text);
      {
        file =
          {
            mhdr = [];
            mblock = !mblock;
            sblock = !sblock;
            params = !params;
            witness = !witness;
            gadgets = List.rev !gadgets;
            body = Option.value ~default:Skip !body;
            ftotals = !ftotals;
          };
        machine = !machine;
        tables = !tables;
        directives = !directives;
      })

let read (path : string) : t = parse (Artifact_io.read_file path)

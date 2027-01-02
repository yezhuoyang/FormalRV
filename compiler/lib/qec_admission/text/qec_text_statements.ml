(* The .qec reader: the statements of a gadget and the blocks they stand in. *)

open Qec_ast
module P = Qppm_parse
open Qec_text_operands
open Qec_text_scope

(* `alloc ancilla[..)`, `alloc LogicalAncilla[..)` or `alloc LogicalAncilla@CODE[..)` *)
let alloc (text : string) : prog =
  let region = drop 6 text in
  if prefix "LogicalAncilla[" region then Stmt (Alloc (ALogical, band "LogicalAncilla" region))
  else if prefix "LogicalAncilla@" region then
    match typed_band region with
    | Some (code, b) -> Stmt (Alloc (ALogicalOf code, b))
    | None -> bad "expected `alloc LogicalAncilla@CODE[lo,hi)`"
  else Stmt (Alloc (APhys, band "ancilla" region))

(* `prepare STATE -> LogicalAncilla[lo,hi)` on a fresh block, or `prepare STATE -> F[b][l]` on an existing
   logical qubit *)
let prepare (scope : t) (text : string) : prog =
  let state, dest = pair " -> " (drop 8 text) in
  let state =
    match state with
    | "|0>" -> PSZero
    | "|+>" -> PSPlus
    | "|Y+>" -> PSYPlus
    | _ -> bad "unsupported QEC instruction"
  in
  if prefix "LogicalAncilla[" dest && P.ends_with ")" dest then
    Stmt (PrepState (state, PFresh (band "LogicalAncilla" dest)))
  else if prefix "LogicalAncilla@" dest then
    match typed_band dest with
    | Some (code, b) -> Stmt (PrepState (state, PFreshOf (code, b)))
    | None -> bad "expected `prepare STATE -> LogicalAncilla@CODE[lo,hi)`"
  else
    let letter = Qppm_ast.pkind_pretty (pstate_pauli state) in
    Stmt (PrepState (state, prep_factor state (factor scope.families (letter ^ "[" ^ dest ^ "]"))))

(* `source c[i] <- SELECTOR` *)
let store_source (text : string) : prog =
  let dst, rhs = pair " <- " text in
  let register, index = source_cell dst in
  match selectors rhs with
  | [ selector ] -> Stmt (StoreSrc (register, index, selector))
  | _ -> bad "a source store reads one selector"

(* `N magic |K> -> LogicalAncilla[lo,hi)` *)
let magic (text : string) : prog =
  let count, rest = pair " magic " text in
  let species, dst = pair " -> " rest in
  let kind = magic_kind species in
  Stmt (Magic (kind, expr count, Some (band "LogicalAncilla" dst)))

(* `decode rounds=R syndrome[lo,hi)` or `decode rounds=R c[lo,hi)` *)
let decode (text : string) : prog =
  let text = drop 14 text in
  match split " syndrome[" text with
  | [ rounds; b ] -> Stmt (Decode (expr rounds, Some (CSyn, band "syndrome" ("syndrome[" ^ b))))
  | _ ->
      let rounds, b = pair " c[" text in
      Stmt (Decode (expr rounds, Some (CRec, band "c" ("c[" ^ b))))

(* `GADGET(arguments)`, or its inverse `uncompute GADGET(arguments)` *)
let call (scope : t) (text : string) : prog =
  let reverse, text = if prefix "uncompute " text then (true, trim (drop 10 text)) else (false, text) in
  match String.index_opt text '(' with
  | None -> bad ("unsupported QEC instruction `" ^ text ^ "`")
  | Some i ->
      no_open_merge scope "gadget call crosses an active merge boundary";
      let name = identifier (trim (String.sub text 0 i)) in
      let args, tail = group '(' ')' (drop i text) in
      if tail <> "" then bad "trailing text after gadget call";
      Call
        ( (if reverse then Qec_ast.rev_prefix ^ name else name),
          if trim args = "" then [] else List.map expr (P.split_top ',' args) )

(* A statement of one line, told by its first word or by the operator it holds. *)
let leaf (scope : t) (text : string) : prog =
  let starts word = prefix word text and holds operator = List.length (split operator text) = 2 in
  if text = "skip" then Skip
  else if starts "alloc " then alloc text
  else if starts "parity c[" then Qec_text_measurements.record_parity text
  else if starts "source " then store_source text
  else if starts "prepare |+> -> ancilla[" then Stmt (PrepPlus (band "ancilla" (drop 15 text)))
  else if starts "prepare " then prepare scope text
  else if holds " = surgery " then Qec_text_measurements.bound_surgery scope text
  else if holds " = catmeasure " then Qec_text_measurements.cat_measure scope text
  else if starts "extract surgery " then Qec_text_measurements.extract_surgery text
  else if holds " = split " && holds " -> c[" then Qec_text_measurements.split_surgery scope text
  else if holds " = merge " then Qec_text_merges.merge scope text
  else if holds " = mergebatch " then Qec_text_merges.merge_batch scope text
  else if holds " = split " then Qec_text_merges.split_merge scope text
  else if starts "ppmrot(" then Qec_text_measurements.ppm_rotation scope text
  else if holds " magic " then magic text
  else if starts "extract " then Qec_text_extraction.extract scope text
  else if starts "decode rounds=" then decode text
  else if starts "measure " then
    let f, dst = pair " -> " (drop 8 text) in
    Stmt (MeasLogical (factor scope.families f, band "c" dst))
  else if starts "transversal " then
    if split " PROD " text <> [ text ] then Qec_text_transversal.gate_over_family scope text
    else Qec_text_transversal.gate scope text
  else if starts "frame clifford on " then Qec_text_transversal.clifford_frame scope text
  else if starts "frame on " then conditional_frame scope.families (drop 9 text)
  else if starts "frame " then Stmt (Frame (target scope.families (drop 6 text)))
  else call scope text

(* The line of the innermost statement is the one to read: a block keeps the line that a statement in it has named. *)
let at (line : P.line) action =
  let named m = String.length m > 5 && prefix "line " m && m.[5] >= '0' && m.[5] <= '9' in
  try action ()
  with Error m | P.Parse_error m | Failure m | Machine_decl.Bad m ->
    bad (if named m then m else Printf.sprintf "line %d: %s" line.ln m)

(* The statements from here to the end of the indentation, and the lines after them. *)
let rec block (scope : t) (indentation : int) (lines : P.line list) : prog * P.line list =
  let scope = { scope with merge = None } in
  (* the head of a loop or a guard without its first word and its colon, and the block below it *)
  let compound (l : P.line) rest ~word ~kind =
    no_open_merge scope (kind ^ " crosses an active merge boundary");
    if not (P.ends_with ":" l.txt) then bad (kind ^ " must end with `:`");
    let head = P.drop_r 1 (drop (String.length word) l.txt) in
    match rest with
    | (c : P.line) :: _ when c.ind > l.ind -> (head, fun () -> block scope c.ind rest)
    | _ -> (head, fun () -> bad (kind ^ " has no body"))
  in
  let statement (l : P.line) rest =
    if prefix "for " l.txt then
      let head, body = compound l rest ~word:"for " ~kind:"loop" in
      let lo, range = pair " <= " head in
      let v, hi = pair " < " range in
      let body, rest = body () in
      (ForRange (identifier v, expr lo, expr hi, body), rest)
    else if prefix "when " l.txt then
      let head, body = compound l rest ~word:"when " ~kind:"guard" in
      let reads = selectors head in
      let body, rest = body () in
      (Guard (reads, body), rest)
    else (leaf scope l.txt, rest)
  in
  let rec read acc = function
    | (l : P.line) :: rest when l.ind >= indentation ->
        if l.ind <> indentation then at l (fun () -> bad "unexpected indentation");
        let p, rest = at l (fun () -> statement l rest) in
        read (p :: acc) rest
    | rest ->
        no_open_merge scope "unclosed canonical merge at end of block";
        (seq_all (List.rev acc), rest)
  in
  read [] lines

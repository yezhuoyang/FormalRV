(* The .qec reader: measurements of Pauli products other than by a canonical merge. *)

open Qec_ast
open Qec_text_operands
open Qec_text_scope

(* `SYS W = surgery P0 & P1 .. on B0, B1 .. with ancilla[..) -> c[..) commuting=.. distinct=..` *)
let bound_surgery (scope : t) (text : string) : prog =
  let names, rest = pair " = surgery " text in
  let sys, wname = binding ~expected:"expected `SYSTEM NAME = surgery ...`" names in
  let products, rest = pair " on " rest in
  let blocks, rest = pair " with " rest in
  let anc, rest = pair " -> " rest in
  let out, rest = pair " commuting=" rest in
  let commute, distinct = pair " distinct=" rest in
  let misplaced = "a surgery family is the last item of its list" in
  let products, pfam = with_family ~misplaced (split_list " & " products) in
  let blocks, bfam = with_family ~misplaced (split_list ", " blocks) in
  let block = block_address ~expected:"a bound block is FAMILY[index]" in
  let member (v, lo, hi, b) =
    let family, index = block b in
    (v, lo, hi, family, index)
  in
  Stmt
    (Surgery
       {
         sys;
         wname;
         products = List.map (target scope.families) products;
         blocks = List.map block blocks;
         pfam = Option.map (fun (v, lo, hi, p) -> (v, lo, hi, target scope.families p)) pfam;
         bfam = Option.map member bfam;
         sanc = band "ancilla" anc;
         sout = band "c" out;
         scommuting = commuting commute;
         sdistinct = commuting distinct;
       })

(* `P0 & P1 .. = split NAME -> c[..)`, the end of a bound surgery *)
let split_surgery (scope : t) (text : string) : prog =
  let products, rest = pair " = split " text in
  let name, out = pair " -> " rest in
  let products, family =
    with_family ~misplaced:"a split family is the last item of its list" (split_list " & " products)
  in
  Stmt
    (SplitSurgery
       ( List.map (target scope.families) products,
         Option.map (fun (v, lo, hi, p) -> (v, lo, hi, target scope.families p)) family,
         identifier name,
         band "c" out ))

(* `extract surgery NAME rounds=R using ancilla[..) -> syndrome[..)` *)
let extract_surgery (text : string) : prog =
  let name, rest = pair " rounds=" (drop 16 text) in
  let rounds, rest = pair " using " rest in
  let anc, syndrome = pair " -> " rest in
  Stmt (ExtractSurgery (identifier name, expr rounds, band "ancilla" anc, band "syndrome" syndrome))

(* `CAT W = catmeasure P0 & P1 .. on F[e] with ancilla[..) rounds=R -> c[..) commuting=.. disjoint=..`, or
   `CATF+CATG W = catmeasure P0 & .. on F[e], G[e'] stitch=K with ancilla[..) ..` *)
let cat_measure (scope : t) (text : string) : prog =
  let names, rest = pair " = catmeasure " text in
  let cmcats, cmname =
    match Machine_decl.words names with
    | [ c; w ] -> (List.map identifier (String.split_on_char '+' c), identifier w)
    | _ -> bad "expected `CAT NAME = catmeasure ...`"
  in
  let products, rest = pair " on " rest in
  let blocks, rest = pair " with " rest in
  let anc, rest = pair " rounds=" rest in
  let rounds, rest = pair " -> " rest in
  let out, rest = pair " commuting=" rest in
  let commute, disjoint = pair " disjoint=" rest in
  let disjoint, cmvia =
    match split " via " disjoint with
    | [ d; "frame" ] -> (d, true)
    | [ _; _ ] -> bad "a cat-state measurement is made `via frame` or as it is"
    | _ -> (disjoint, false)
  in
  let blocks, cmstitch =
    match split " stitch=" blocks with
    | [ b; k ] -> (
        match int_of_string_opt (trim k) with
        | Some k when k > 0 -> (b, k)
        | _ -> bad "`stitch=K` takes a positive number of Bell pairs")
    | _ -> (blocks, 0)
  in
  Stmt
    (CatMeasure
       {
         cmcats;
         cmname;
         cmproducts = List.map (target scope.families) (split_list " & " products);
         cmblocks =
           List.map (block_address ~expected:"a measured block is FAMILY[index]") (split_list ", " blocks);
         cmstitch;
         cmanc = band "ancilla" anc;
         cmrounds = expr rounds;
         cmout = band "c" out;
         cmcommuting = commuting commute;
         cmdisjoint = commuting disjoint;
         cmvia;
       })

(* `ppmrot([-]pi/2^K) AXIS with N magic states rounds=R ancilla[..) c[..) requires=commuting_factors(P)
   commuting=..` *)
let ppm_rotation (scope : t) (text : string) : prog =
  let angle, rest = group '(' ')' (drop 6 text) in
  let rneg, angle = if prefix "-" angle then (true, drop 1 angle) else (false, angle) in
  if not (prefix "pi/2^" angle) then bad "expected a dyadic Pauli rotation angle";
  let axis, rest = pair " with " rest in
  let magic, rest = pair " magic states rounds=" rest in
  let rounds, rest = pair " ancilla[" rest in
  let anc, rest = pair " c[" ("ancilla[" ^ rest) in
  let bits, proof = pair " requires=commuting_factors(P) commuting=" ("c[" ^ rest) in
  Stmt
    (PpmRot
       {
         rneg;
         rexp = expr (drop 5 angle);
         raxis = target scope.families axis;
         rmagic = expr magic;
         rrounds = expr rounds;
         ranc = band "ancilla" anc;
         rbits = band "c" bits;
         rcommuting = commuting proof;
       })

(* `parity c[..) <- XOR v < n . (SEL AND .. AND MASK)`: every term but the last is a selector *)
let record_parity (text : string) : prog =
  let dst, rhs = pair " <- " (drop 7 text) in
  if not (prefix "\xe2\x8a\x95" rhs) then bad "a record parity reads `XOR i < n . (c[lo,hi) AND mask)`";
  let range, term = pair " . " (drop 3 rhs) in
  let v, n = pair " < " range in
  let term =
    if prefix "(" term && Qppm_parse.ends_with ")" term then trim (String.sub term 1 (String.length term - 2))
    else term
  in
  let rec terms s =
    let sep = " \xe2\x88\xa7 " in
    let k = String.length sep and n = String.length s in
    let rec find i = if i + k > n then None else if String.sub s i k = sep then Some i else find (i + 1) in
    match find 0 with None -> [ s ] | Some i -> String.sub s 0 i :: terms (drop (i + k) s)
  in
  match List.rev (terms term) with
  | [] | [ _ ] -> bad "a record parity reads `(c[lo,hi) AND ... AND mask)`"
  | mask :: reversed ->
      let selector s =
        match selectors s with [ s ] -> s | _ -> bad "each record-parity term reads one selector family"
      in
      Stmt (ParityRec (identifier v, expr n, expr mask, List.rev_map selector reversed, band "c" dst))

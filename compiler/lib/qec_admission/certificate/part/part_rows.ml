(* The rows of one part and the checks that they stand for, as Pauli strings on the data qubits of its code and
   then its own ancilla; A-S1: every index is in range and every ancilla is initialised and read once. *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal

type new_check = {
  negative : bool;
  site : (Qppm_ast.pkind * int) option; (* its one data letter *)
  anc : int list; (* the part ancilla that it has X on *)
}

type t = {
  part : surgery_part;
  code : Code.block;
  width : int; (* data qubits + part ancilla *)
  news : new_check array;
  deforms : (int * int) list; (* (base check, the ancilla whose Z it gains) *)
  gained : int list array; (* of each base check: those ancilla; none for a kept check *)
  base : ps array;
  new_strings : ps array;
  incidence : Bytes.t array; (* of each new check: its ancilla as bits *)
}

let kept rows i = rows.gained.(i) = []
let code_named codes name = List.find_opt (fun (c : Code.block) -> c.name = name) codes

let check_tiled (part : surgery_part) name ranges =
  let a = part.pancilla in
  let cover = Array.make a 0 in
  List.iter
    (fun (lo, hi) ->
      if lo > hi || hi > a then refuse_part part "%s range [%d,%d) outside [0,%d)" name lo hi a;
      for k = lo to hi - 1 do
        cover.(k) <- cover.(k) + 1
      done)
    ranges;
  Array.iteri
    (fun k times ->
      if times <> 1 then refuse_part part "ancilla a.%d is %s %d times (exactly once required)" k name times)
    cover

let check_in_range (part : surgery_part) n { site; anc; _ } =
  (match site with
  | Some (_, q) when q >= n -> refuse_part part "data site %d outside the code's %d qubits" q n
  | _ -> ());
  List.iter (fun k -> if k >= part.pancilla then refuse_part part "X[a.%d] outside the ancilla" k) anc

let string_of_new n width { negative; site; anc } =
  let p = mk width in
  Option.iter (fun (l, q) -> add_letter p q (code_pauli l)) site;
  List.iter (fun k -> add_letter p (n + k) Code.PX) anc;
  if negative then p.e <- (p.e + 2) land 3;
  p

(* A base check with the Z letters that it gains. *)
let deformed_string rows i =
  let p = copy rows.base.(i) in
  List.iter (fun k -> add_letter p (rows.code.n + k) Code.PZ) rows.gained.(i);
  p

let read (codes : Code.block list) (part : surgery_part) : t =
  let code =
    match code_named codes part.pcode with
    | Some c -> c
    | None -> refuse "part `%s` names undeclared code `%s`" part.pname part.pcode
  in
  let select f = List.filter_map f part.prows in
  check_tiled part "initialised" (select (function PrInit (lo, hi) -> Some (lo, hi) | _ -> None));
  check_tiled part "read" (select (function PrRead (lo, hi) -> Some (lo, hi) | _ -> None));
  let news = select (function PrNew (negative, site, anc) -> Some { negative; site; anc } | _ -> None) in
  let deforms = select (function PrDeform (i, k) -> Some (i, k) | _ -> None) in
  let gained =
    try group_deformations ~checks:(List.length code.stabs) ~ancilla:part.pancilla deforms
    with Invalid_argument m -> refuse_part part "%s" m
  in
  List.iter (check_in_range part code.n) news;
  let width = code.n + part.pancilla in
  let news = Array.of_list news in
  {
    part;
    code;
    width;
    news;
    deforms;
    gained;
    base = Array.of_list (List.map (of_oper width) code.stabs);
    new_strings = Array.map (string_of_new code.n width) news;
    incidence = Array.map (fun { anc; _ } -> bits_of part.pancilla anc) news;
  }

(* Whether [r] anticommutes with the one-qubit Pauli [l] at [q], read off its letter there. *)
let anticommutes_at (r : ps) (l : Qppm_ast.pkind) q =
  let x = get r.x q and z = get r.z q in
  match l with X -> z | Z -> x | Y -> x <> z

(* The new checks that a data string flips: those whose data letter anticommutes with it. *)
let flips rows (r : ps) : Bytes.t =
  let b = bv (Array.length rows.news) in
  Array.iteri
    (fun i { site; _ } -> match site with Some (l, q) when anticommutes_at r l q -> flip b i | _ -> ())
    rows.news;
  b

(* The new checks on each ancilla, the last first. *)
let news_on rows : int list array =
  let on = Array.make rows.part.pancilla [] in
  Array.iteri (fun i { anc; _ } -> List.iter (fun k -> on.(k) <- i :: on.(k)) anc) rows.news;
  on

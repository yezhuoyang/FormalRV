(* Linear forms, their terms: an index as a sum of literal multiples of atoms. *)

open Gexpr

(* The name of an opaque atom: its expression printed with the operands of every sum and
   product in one fixed order, so that `1280 - 6*x` and `1280 - x*6` (the same natural, built
   by two passes) are one atom.  Equal names still denote equal naturals. *)
let rec commute (e : idx) : idx =
  let pair mk a b =
    let a = commute a and b = commute b in
    if compare a b <= 0 then mk a b else mk b a
  in
  match e with
  | Add (a, b) -> pair (fun x y -> Add (x, y)) a b
  | Mul (a, b) -> pair (fun x y -> Mul (x, y)) a b
  | Sub (a, b) -> Sub (commute a, commute b)
  | Pow (a, b) -> Pow (commute a, commute b)
  | Div (a, b) -> Div (commute a, commute b)
  | Mod (a, b) -> Mod (commute a, commute b)
  | Arr (t, a) -> Arr (t, commute a)
  | TableMax (t, a) -> TableMax (t, commute a)
  | e -> e

(* Atom names and signatures shared: equal ones are one string (a weak set, the main domain's).  An
   atom's name prints its expression and a signature joins names, so they can be kilobytes; unshared,
   each computed again after a memo is emptied is a new copy, and the prover's memos keyed by them
   (`geq_by`, `separated`, `farkas`, `along`) hold a copy for each key (IonQ's P6). *)
module Sigs = Weak.Make (struct
  type t = string

  let equal = String.equal
  let hash = Hashtbl.hash
end)

let sigs = Sigs.create 4096
let intern (s : string) : string = if Domain.is_main_domain () then Sigs.merge sigs s else s

(* the prover's memos keyed by linear forms (`geq_by`, `separated`, `farkas`, `along`): a key holds a
   form's terms, hundreds of bytes to kilobytes, and 1,000,000 of each hold gigabytes (IonQ's P6) *)
let prover_memo_cap = 250_000
let atom_name (e : idx) : string = intern ("(" ^ pp (commute e) ^ ")")

let rec terms (e : idx) : (string * int) list * int =
  match e with
  | Lit n -> ([], n)
  | Add (a, b) ->
      let ta, ca = terms a and tb, cb = terms b in
      (merge ta tb, ca + cb)
  | Mul (Lit k, a) | Mul (a, Lit k) ->
      let t, c = terms a in
      (List.map (fun (v, x) -> (v, k * x)) t, k * c)
  | Var v -> ([ (v, 1) ], 0)
  | e -> ([ (atom_name e, 1) ], 0)

(* The sum of two term lists: each atom's coefficients added, zeros dropped, sorted by atom
   (the atoms are distinct, so by `compare` on the pairs).  A sort and one pass: the prover
   adds forms millions of times (`two_facts` tries every pair of facts). *)
and merge a b =
  let l = List.stable_sort (fun (x, _) (y, _) -> compare (x : string) y) (List.rev_append (List.rev a) b) in
  let rec go acc = function
    | [] -> List.rev acc
    | (v, k) :: rest ->
        let rec sum k = function (v', k') :: rest when v' = v -> sum (k + k') rest | rest -> (k, rest) in
        let k, rest = sum k rest in
        go (if k = 0 then acc else (v, k) :: acc) rest
  in
  go [] l

let split_terms (e : idx) : string * int =
  let t, c = terms (fold e) in
  (String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t), c)

(* [lo, lo + len) with a literal length, or the whole signature when the length
   is symbolic. *)
type span = { sig_ : string; lo : int; len : int option }

let split_ref : (idx -> string * int) ref = ref split_terms
let split e = !split_ref e

let span_of (base : idx) (len : idx) : span =
  let s, c = split base in
  { sig_ = s; lo = c; len = (match fold len with Lit n -> Some n | _ -> None) }

let point (e : idx) : span =
  let s, c = split e in
  { sig_ = s; lo = c; len = Some 1 }

(* A signature's terms `k*atom`, split at the top level (an atom may contain `+` inside its
   parentheses). *)
let sig_terms_memo : (string, (string * int) list) Hashtbl.t = Hashtbl.create 1024

let rec sig_terms (s : string) : (string * int) list =
  match Hashtbl.find_opt sig_terms_memo s with
  | Some t -> t
  | None ->
      let t = sig_terms_uncached s in
      if Hashtbl.length sig_terms_memo > 200_000 then Hashtbl.reset sig_terms_memo;
      Hashtbl.replace sig_terms_memo s t;
      t

and sig_terms_uncached (s : string) : (string * int) list =
  if s = "" then []
  else begin
    let parts = ref [] and depth = ref 0 and start = ref 0 in
    String.iteri
      (fun i c ->
        if c = '(' then incr depth
        else if c = ')' then decr depth
        else if c = '+' && !depth = 0 then (
          parts := String.sub s !start (i - !start) :: !parts;
          start := i + 1))
      s;
    parts := String.sub s !start (String.length s - !start) :: !parts;
    List.map
      (fun p ->
        match String.index_opt p '*' with
        | Some i -> (String.sub p (i + 1) (String.length p - i - 1), int_of_string (String.sub p 0 i))
        | None -> (p, 1))
      !parts
  end

let reset () =
  Hashtbl.reset sig_terms_memo;
  Sigs.clear sigs

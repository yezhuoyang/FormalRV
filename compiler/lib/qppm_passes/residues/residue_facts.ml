(* What the calls of a gadget establish about its formals, and an expression rewritten by it: a formal is a number,
   a residue, or an expression of the program's parameters. *)

open Gexpr

type fact =
  | Number of int
  | Residue of int * int  (** modulus, residue *)
  | Parameters of expr  (** an expression of the program's parameters alone *)

(** one fact a formal, sorted by name *)
type t = (string * fact) list

(** Where an expression stands. *)
type scope = {
  facts : t;
  ranges : (string * (int * int)) list;  (** first and last number of the loops that have literal bounds *)
  local : string list;
      (** the gadget's formals and the variables of the loops: no parameters of the program, whatever their
          names (a gadget may name its formals after the parameters it is passed) *)
}

(** The body of a loop over [v]; [range]: its bounds, when they are to be used. *)
let in_loop ?range (v : string) (s : scope) : scope =
  let ranges = List.remove_assoc v s.ranges in
  {
    facts = List.remove_assoc v s.facts;
    local = v :: s.local;
    ranges =
      (match range with Some (Lit lo, Lit hi) when lo < hi -> (v, (lo, hi - 1)) :: ranges | _ -> ranges);
  }

(** The facts in the name of a copy. *)
let name (facts : t) : string =
  let one (x, fact) =
    match fact with
    | Number n -> Printf.sprintf "%s_v%d" x n
    | Residue (k, r) -> Printf.sprintf "%s_r%dm%d" x r k
    (* a conditional (`min` of the source) is named through its index image *)
    | Parameters e -> Printf.sprintf "%s_e%x" x (Hashtbl.hash (pp (of_gexpr e)) land 0xffffff)
  in
  String.concat "_" (List.map one facts)

(** The moduli of the remainders that are decided. *)
let decided_modulus k = k >= 2 && k <= 8

(** One modulus that decides the remainders by every one of [moduli]: their least common multiple, or the
    largest of them if that is above 24. 0 if there is none. *)
let common_modulus (moduli : int list) : int =
  let most = 24 in
  let multiple = List.fold_left (fun l k -> if l > most then l else l / Integers.gcd l k * k) 1 moduli in
  if moduli <> [] && multiple <= most then multiple else List.fold_left max 0 moduli

(* [b <= a] at every trip of the loops around: then `a - b` does not stop at 0 *)
let exact_difference (s : scope) a b =
  let ranges = List.map (fun (v, (first, last)) -> (v, (Lit first, Lit (last + 1)))) s.ranges in
  let interval e = try Code_layout.interval ranges e with Refused _ -> None in
  match (interval a, interval b) with Some (least, _), Some (_, most) -> most <= least | _ -> false

(** The residue of [e] modulo [k], if the facts decide it. A difference that does not stop at 0 is the
    difference of the residues (the GCD's descending group `134 - (2u + s + 2)` of a loop unrolled by 2). *)
let rec residue (s : scope) (k : int) (e : expr) : int option =
  let ctx = new_poly_ctx () in
  let modulo n = ((n mod k) + k) mod k in
  let atom i =
    match Hashtbl.find ctx.terms i with
    | Lit n -> Some (n mod k)
    | Var v -> (
        match List.assoc_opt v s.facts with
        | Some (Number n) -> Some (n mod k)
        | Some (Residue (k', r)) when k' mod k = 0 -> Some (r mod k)
        | Some (Parameters e) -> residue { s with facts = [] } k e
        | _ -> None)
    | Sub (a, b) when exact_difference s a b -> (
        match (residue s k a, residue s k b) with Some ra, Some rb -> Some (modulo (ra - rb)) | _ -> None)
    | _ -> None
  in
  let times product i = match (product, atom i) with Some p, Some r -> Some (p * r mod k) | _ -> None in
  let plus factors c sum =
    match sum with
    | Some n when modulo c <> 0 ->
        Option.map (fun p -> (n + p) mod k) (List.fold_left times (Some (modulo c)) factors)
    | _ -> sum
  in
  Option.bind (poly_of ctx (fun _ -> false) (Stream_accesses.fold e)) (fun p -> Mono.fold plus p (Some 0))

(* the facts put in, and the remainders that they decide as numbers *)
let rec put_in (s : scope) (e : expr) : expr =
  match e with
  | Var v -> (
      match List.assoc_opt v s.facts with Some (Number n) -> Lit n | Some (Parameters x) -> x | _ -> e)
  | Mod (a, b) -> (
      let a = put_in s a and b = put_in s b in
      match Stream_accesses.fold b with
      | Lit k when decided_modulus k -> ( match residue s k a with Some r -> Lit r | None -> Mod (a, b))
      | _ -> Mod (a, b))
  | Sum (v, n, body) -> Sum (v, put_in s n, put_in { s with facts = List.remove_assoc v s.facts } body)
  | _ -> map_children (put_in s) e

(** [e] with the facts put in. *)
let simplified (s : scope) (e : expr) : expr = Stream_accesses.fold (put_in s e)

(** [e] with the facts put in, for the body of a copy. One that overflows with them (`2^2086` in a copy made
    at the paper's point) keeps the formals, which have the same values at every call of the copy. *)
let rewritten (s : scope) (e : expr) : expr = try fold (put_in s e) with Refused _ -> e

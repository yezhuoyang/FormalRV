(* The prover, its data: monomials, polynomials, linear forms, and a context of known bounds. *)

open Gexpr

module Mono = Map.Make (struct
  type t = string list

  let compare = compare
end)

type poly = int Mono.t

let padd (a : poly) (b : poly) : poly =
  Mono.union
    (fun _ x y ->
      let s = x + y in
      if s = 0 then None else Some s)
    a b

let pscale k (a : poly) : poly = if k = 0 then Mono.empty else Mono.map (fun x -> k * x) a
let pneg a = pscale (-1) a
let psub a b = padd a (pneg b)
let pconst n : poly = if n = 0 then Mono.empty else Mono.singleton [] n
let patom k : poly = Mono.singleton [ k ] 1

let pmul (a : poly) (b : poly) : poly =
  Mono.fold
    (fun ma ca acc ->
      Mono.fold (fun mb cb acc -> padd acc (Mono.singleton (List.sort compare (ma @ mb)) (ca * cb))) b acc)
    a Mono.empty

let pkey (p : poly) : string =
  if Mono.is_empty p then "0"
  else
    String.concat " + "
      (List.map
         (fun (m, c) ->
           if m = [] then string_of_int c
           else (if c = 1 then "" else string_of_int c ^ "*") ^ String.concat "*" m)
         (Mono.bindings p))

let nonneg (p : poly) = Mono.for_all (fun _ c -> c >= 0) p

(* One expression per atom key, and the operands of every truncated subtraction kept as an
   atom (as polynomials of the context that made it). *)
let atom_expr : (string, idx) Hashtbl.t = Hashtbl.create 1024
let monus_atoms : (string, poly * poly) Hashtbl.t = Hashtbl.create 256

(* A context's memo of normal forms, by identity with bounded chains (Gexpr.BoundedIndexMemo, as
   Exact_forms.PhysMemo): a table hashed by `Hashtbl.hash`, which reads the first ten values of a node,
   keeps similar expressions in one growing chain (IonQ's C5).  A miss computes the same form again. *)
module Phys = struct
  type 'a t = 'a Gexpr.BoundedIndexMemo.t

  let create (n : int) : 'a t = Gexpr.BoundedIndexMemo.create n
  let find_opt (m : 'a t) (e : idx) : 'a option = Gexpr.BoundedIndexMemo.find_opt m e

  let replace (m : 'a t) (e : idx) (v : 'a) : unit =
    if Hashtbl.length m >= 1 lsl 18 then Hashtbl.reset m;
    Gexpr.BoundedIndexMemo.add m e v
end

let form_of (p : poly) : Linear_facts.form =
  Mono.fold (fun m c (t, k) -> if m = [] then (t, k + c) else ((String.concat "*" m, c) :: t, k)) p ([], 0)

(* `zeros`: monomials the context forces to 0.  A fact `-(c1*m1 + ... + ck*mk) >= 0` with
   every c positive and no constant makes each m zero, since each is a natural.
   `forms`: the facts as the simplex reads them, `form_of` of each of `ge` in its order; an
   extension converts its one fact and keeps its parent's (every question of the context read
   them all again: GidneyEkera2021's early round-block judgement, 1.6 million questions of 19
   facts). *)
type ctx = {
  ge : poly list;
  zeros : string list list;
  values : (string * int) list;
  memo : poly Phys.t;
  forms : Linear_facts.form list;
}

let empty () = { ge = []; zeros = []; values = []; memo = Phys.create 256; forms = [] }

(* A fact over integers: `g*(c1*m1 + ...) + k >= 0` gives `c1*m1 + ... + floor(k/g) >= 0`,
   every monomial being an integer. *)
let tighten (p : poly) : poly =
  let rec gcd a b = if b = 0 then abs a else gcd b (a mod b) in
  let g = Mono.fold (fun m k acc -> if m = [] then acc else gcd acc k) p 0 in
  if g <= 1 then p
  else
    let fdiv a b = if a >= 0 then a / b else -((-a + b - 1) / b) in
    Mono.filter_map
      (fun m k ->
        let q = if m = [] then fdiv k g else k / g in
        if q = 0 then None else Some q)
      p

let extend (c : ctx) (p : poly) =
  let p = tighten p in
  let forced =
    if (not (Mono.is_empty p)) && Mono.for_all (fun m k -> m <> [] && k < 0) p then
      List.map fst (Mono.bindings p)
    else []
  in
  { c with ge = p :: c.ge; zeros = forced @ c.zeros; memo = Phys.create 256; forms = form_of p :: c.forms }

(* A monomial that contains every atom of a zero monomial (with multiplicity) is zero. *)
let rec contains (m : string list) (z : string list) : bool =
  match (m, z) with
  | _, [] -> true
  | [], _ -> false
  | x :: m', y :: z' -> if x = y then contains m' z' else if x < y then contains m' z else false

(* `values`: atoms the context fixes to a literal (a case of a bounded atom). *)
let drop_zeros (c : ctx) (p : poly) : poly =
  let p =
    if c.values = [] then p
    else
      Mono.fold
        (fun m k acc ->
          let k =
            List.fold_left (fun k a -> match List.assoc_opt a c.values with Some v -> k * v | None -> k) k m
          in
          let m = List.filter (fun a -> not (List.mem_assoc a c.values)) m in
          padd acc (if k = 0 then Mono.empty else Mono.singleton m k))
        p Mono.empty
  in
  if c.zeros = [] then p else Mono.filter (fun m _ -> not (List.exists (contains m) c.zeros)) p

(* The case `atom = v`. *)
let fix (c : ctx) (a : string) (v : int) : ctx =
  let c = extend (extend c (psub (patom a) (pconst v))) (psub (pconst v) (patom a)) in
  { c with values = (a, v) :: c.values }

let reset () =
  Hashtbl.reset atom_expr;
  Hashtbl.reset monus_atoms

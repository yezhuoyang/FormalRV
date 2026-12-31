(* A small prover for the listing checkers: equalities and inequalities between natural
   index expressions, at every valuation.

   An expression is normalized to a polynomial with integer coefficients over atoms.  An atom
   is a variable or a node that is not a sum, a product or a literal power; every atom
   denotes a natural.  A truncated subtraction `a - b` is the polynomial difference when the
   context proves a >= b, zero when it proves b >= a, and an atom otherwise.

   A context is a list of polynomials known to be nonnegative.  `p >= 0` holds in a context
   when p has no negative coefficient, or when p minus a nonnegative combination of the
   context's polynomials has none (a Farkas certificate over the monomials, found by
   `Farkas_certificates.farkas`; every monomial is a product of naturals, so it is nonnegative).

   A goal that is not proved outright is split on one undecided truncated subtraction
   `a - b` of its expressions: the case a >= b + 1 and the case b >= a.  The two cases
   cover every valuation, so a goal proved in both holds.  A 0/1 presence `1 - (1 - x)` is
   decided this way: `1 - x` is 0 where x >= 1 and 1 - x where x = 0.

   Everything here is sound and incomplete: `false` means "not proved". *)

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

(* Floor quotients by a positive literal: the atom q of `a / g` satisfies
   g*q <= a <= g*q + g - 1, and `a % g` is a - g*q. *)
let div_atoms : (string, poly * int) Hashtbl.t = Hashtbl.create 64

let atoms_of (ps : poly list) : (string, unit) Hashtbl.t =
  let t = Hashtbl.create 32 in
  List.iter (fun p -> Mono.iter (fun m _ -> List.iter (fun k -> Hashtbl.replace t k ()) m) p) ps;
  t

(* The floor facts of the quotients among the atoms [seen] (`atoms_of` of the polynomials). *)
let floor_facts (seen : (string, unit) Hashtbl.t) : poly list =
  Hashtbl.fold
    (fun k () acc ->
      match Hashtbl.find_opt div_atoms k with
      | Some (pa, g) ->
          let gq = pscale g (patom k) in
          psub pa gq :: padd (psub gq pa) (pconst (g - 1)) :: acc
      | None -> acc)
    seen []

(* Sums split monomial by monomial whose body has a negative monomial: the split form is the
   sum of a natural body, so it is >= 0.  One fact per split, filed under each sum atom it
   names; context-free (recorded only for a body normalized in the empty context). *)
let sum_split_facts : (string, poly) Hashtbl.t = Hashtbl.create 64

let sum_facts (seen : (string, unit) Hashtbl.t) : poly list =
  let out = Hashtbl.create 8 in
  Hashtbl.iter
    (fun k () -> List.iter (fun f -> Hashtbl.replace out (pkey f) f) (Hashtbl.find_all sum_split_facts k))
    seen;
  Hashtbl.fold (fun _ f acc -> f :: acc) out []

(* Powers of two kept as atoms: key -> the exponent's polynomial. *)
let pow_atoms : (string, poly) Hashtbl.t = Hashtbl.create 64

(* Table reads kept as atoms: `t[j]` -> (t, j), `tablemax(t, b)` -> (t, b), the largest of t[0..b). *)
let arr_atoms : (string, string * poly) Hashtbl.t = Hashtbl.create 64
let tmax_atoms : (string, string * poly) Hashtbl.t = Hashtbl.create 64

(* `strong`: also the facts about powers of two and the products of facts (costly; a caller
   sets it for a second attempt). *)
let strong = ref false

(* `pow_products`, with `strong`: a fact times `2^e - 1` is a fact too, for a power of two the
   goal reads (it is at least 1).  The products of two facts are formed for at most 12 facts;
   this one is formed wherever a fact times an atom is.  Set by the round-block check (L2b) for
   a goal that reads a power of two: `(k - j - 1)*(2^(k-1) - 1) >= 0` puts the j-th of k rows of
   `2^(k-1) - 1` blocks below the end of the rows. *)
let pow_products = ref false

(* A nested proof inside the strong facts (a table fact's side condition, a sum's term by term
   domination): `geq` with extra facts `a >= b`, set once `geq` exists; at most two levels deep. *)
let aux_ge : (ctx -> (idx * idx) list -> idx -> idx -> bool) ref = ref (fun _ _ _ _ -> false)
let aux_depth = ref 0

let aux (c : ctx) (facts : (idx * idx) list) (a : idx) (b : idx) : bool =
  !aux_depth < 2
  &&
  (incr aux_depth;
   Fun.protect ~finally:(fun () -> decr aux_depth) (fun () -> !aux_ge c facts a b))

(* When false, `a -. b <= a` is not a base fact: a 0/1 presence `1 -. (1 -. y)` then stays an
   atom instead of the polynomial `1 - m`, and a product of presences keeps a nonnegative
   coefficient (as the polynomial it would need a product of facts).  `geq` tries the goal
   both ways. *)
let use_monus_facts = ref true

(* `atom-bounds` (off unless named; Sysc.compile_once): an atom of the goal or the context whose
   expression has a literal interval over the naturals (Sysc_box.eval, every name in [0, inf)) gives
   its bounds as facts: `2^(4 -. q) <= 16`, so `(2^(4 -. q) -. 1) -. 1 <= 14`, and a table maximum is
   at most its table's largest value.  Beverland2022's powerProductRelease separates its trips only
   with the first.  An atom's interval is context-free, so it is kept per atom; a bound above 2^40
   is not used (the certificates' arithmetic stays far from overflow). *)
let atom_bounds = ref false

(* the option asks for it in the listing checks only (C5, and C6 after P6: `in_checks`): a check's
   prover may be stronger than the scheduler's, and the listing is the one without it *)
let atom_bounds_checks = ref false

let in_checks (k : unit -> 'a) : 'a =
  let saved = !atom_bounds in
  atom_bounds := !atom_bounds_checks;
  Fun.protect ~finally:(fun () -> atom_bounds := saved) k

let bound_memo : (string, poly list) Hashtbl.t = Hashtbl.create 256

let bound_facts (seen : (string, unit) Hashtbl.t) : poly list =
  if not !atom_bounds then []
  else
    Hashtbl.fold
      (fun k () acc ->
        let fs =
          match Hashtbl.find_opt bound_memo k with
          | Some fs -> fs
          | None ->
              let small n = n >= 0 && n <= 1 lsl 40 in
              let fs =
                match Hashtbl.find_opt atom_expr k with
                | None -> []
                | Some e -> (
                    match try Some (Sysc_box.eval [] e) with _ -> None with
                    | Some (lo, hi) ->
                        (* a table maximum is at least the largest entry below its index's least value
                        (Sysc_box's interval starts at 0: its lower ends are never printed) *)
                        let lo =
                          match e with
                          | TableMax (t, b) -> (
                              match
                                ( Hashtbl.find_opt Sys_ast.listing_tables t,
                                  try Some (fst (Sysc_box.eval [] b)) with _ -> None )
                              with
                              | Some entries, Some lb ->
                                  let m = ref 0 in
                                  for k = 0 to min lb (Array.length entries) - 1 do
                                    m := max !m entries.(k)
                                  done;
                                  max lo !m
                              | _ -> lo)
                          | _ -> lo
                        in
                        (match hi with Some h when small h -> [ psub (pconst h) (patom k) ] | _ -> [])
                        @ if lo > 0 && small lo then [ psub (patom k) (pconst lo) ] else []
                    | None -> [])
              in
              Hashtbl.replace bound_memo k fs;
              fs
        in
        fs @ acc)
      seen []

let ge0 (c : ctx) (p : poly) : bool =
  nonneg p
  ||
  (* the context's facts and [more], in that order: the context's are read as kept (`forms`) *)
  let certified more q =
    (c.ge <> [] || more <> [])
    && try Farkas_certificates.farkas (c.forms @ List.map form_of more) (form_of q) with _ -> false
  in
  (* the atoms of the question and of the context: one table, read by each kind of fact below
      (each built its own, the same) *)
  let seen = atoms_of (p :: c.ge) in
  (* a truncated subtraction a -. b is at most a (a presence 1 -. y at most 1) *)
  let monus_facts =
    if not !use_monus_facts then []
    else
      Hashtbl.fold
        (fun k () acc ->
          match Hashtbl.find_opt monus_atoms k with Some (pa, _) -> psub pa (patom k) :: acc | None -> acc)
        seen []
  in
  let base = floor_facts seen @ monus_facts @ sum_facts seen @ bound_facts seen in
  certified base p
  || !strong
     &&
     (* Facts about the powers of two the goal reads: 2^e >= 1, 2^e >= e + 1, and 2^e2 >= 2^e1
      (or twice it) where the base facts give e2 >= e1 (or e1 + 1). *)
     let pows =
       Hashtbl.fold
         (fun k () acc -> match Hashtbl.find_opt pow_atoms k with Some e -> (k, e) :: acc | None -> acc)
         seen []
     in
     let holds q = nonneg q || certified base q in
     let pow_facts =
       List.map (fun (k, _) -> psub (patom k) (pconst 1)) pows
       @ List.map (fun (k, e) -> psub (patom k) (padd e (pconst 1))) pows
       @ List.concat_map
           (fun (k1, e1) ->
             List.filter_map
               (fun (k2, e2) ->
                 if k1 = k2 then None
                 else
                   let d = psub e2 e1 in
                   if holds (psub d (pconst 1)) then Some (psub (patom k2) (pscale 2 (patom k1)))
                   else if holds d then Some (psub (patom k2) (patom k1))
                   else None)
               pows)
           pows
     in
     (* tablemax(t, b) >= t[j] where j + 1 <= b *)
     let arrs =
       Hashtbl.fold
         (fun k () acc -> match Hashtbl.find_opt arr_atoms k with Some x -> (k, x) :: acc | None -> acc)
         seen []
     in
     let tmaxs =
       Hashtbl.fold
         (fun k () acc -> match Hashtbl.find_opt tmax_atoms k with Some x -> (k, x) :: acc | None -> acc)
         seen []
     in
     (* the side condition j + 1 <= b by the base facts, else by a nested proof on the index
      expressions (an index that is itself a table read) *)
     let index_of k =
       match Hashtbl.find_opt atom_expr k with
       | Some (Arr (_, x)) | Some (TableMax (_, x)) -> Some x
       | _ -> None
     in
     (* (the ones by the base facts, and the ones by a nested proof: the latter are kept out of the
      pool that products are formed from, which is capped) *)
     let table_pairs =
       List.concat_map
         (fun (ka, (t, j)) ->
           List.filter_map
             (fun (km, (t', b)) ->
               if t <> t' then None
               else if holds (psub (psub b j) (pconst 1)) then Some (true, psub (patom km) (patom ka))
               else if
                 match (index_of km, index_of ka) with
                 | Some bx, Some jx -> aux c [] bx (Add (jx, Lit 1))
                 | _ -> false
               then Some (false, psub (patom km) (patom ka))
               else None)
             tmaxs)
         arrs
     in
     let table_facts = List.filter_map (fun (direct, f) -> if direct then Some f else None) table_pairs in
     let nested_facts = List.filter_map (fun (direct, f) -> if direct then None else Some f) table_pairs in
     (* a sum over at least as many terms, each at least the other's, is at least the other sum *)
     let sums =
       Hashtbl.fold
         (fun k () acc ->
           match Hashtbl.find_opt atom_expr k with Some (Sum (w, n, b)) -> (k, w, n, b) :: acc | _ -> acc)
         seen []
     in
     let sum_facts =
       if List.length sums > 6 then []
       else
         List.concat_map
           (fun (k1, w1, n1, b1) ->
             List.filter_map
               (fun (k2, w2, n2, b2) ->
                 if k1 = k2 then None
                 else
                   let r = "rv_dom" ^ string_of_int !aux_depth in
                   let b1' = subst_idx [ (w1, Var r) ] b1 and b2' = subst_idx [ (w2, Var r) ] b2 in
                   if aux c [] n2 n1 && aux c [ (Sub (n1, Lit 1), Var r); (n1, Lit 1) ] b2' b1' then
                     Some (psub (patom k2) (patom k1))
                   else None)
               sums)
           sums
     in
     let pow_facts = pow_facts @ table_facts in
     let facts = base @ pow_facts @ nested_facts @ sum_facts in
     ((pow_facts <> [] || nested_facts <> [] || sum_facts <> []) && certified facts p)
     ||
     (* Products: a fact times an atom of the goal is a fact (atoms are naturals). *)
     let atoms = Hashtbl.fold (fun k () acc -> k :: acc) (atoms_of [ p ]) [] in
     let linear0 = List.filter (fun g -> Mono.for_all (fun m _ -> List.length m <= 1) g) (c.ge @ pow_facts) in
     (* under `atom-bounds`: the goal's atoms' bounds and its quotients' floor facts first, then the
      facts on the goal's atoms, at most 24 in all, are the facts multiplied by an atom: `(2046 - m)*T`
      bounds a product m*T of two bounded atoms, and `T*((x + 1) - 2048*q)` is a remainder times an
      atom (Beverland2022's word walk at the point, under a long carried precondition) *)
     let linear =
       if not !atom_bounds then linear0
       else begin
         let goal = atoms_of [ p ] in
         let on_goal g = Mono.exists (fun m _ -> List.exists (Hashtbl.mem goal) m) g in
         List.filteri (fun i _ -> i < 24) (bound_facts goal @ floor_facts goal @ List.filter on_goal linear0)
       end
     in
     List.length atoms <= 16
     && List.length linear <= 24
     && linear <> []
     &&
     let by_atoms = List.concat_map (fun a -> List.map (fun g -> pmul (patom a) g) linear) atoms in
     (* `pow_products`: and times 2^e - 1, for a power of two of the goal *)
     let by_atoms =
       if not !pow_products then by_atoms
       else
         by_atoms
         @ List.concat_map
             (fun a ->
               if Hashtbl.mem pow_atoms a then List.map (fun g -> pmul (psub (patom a) (pconst 1)) g) linear
               else [])
             atoms
     in
     certified (facts @ by_atoms) p
     (* and the product of two facts *)
     || List.length linear <= 12
        && certified
             (facts @ by_atoms
             @ List.concat
                 (List.mapi
                    (fun i g -> List.filteri (fun j _ -> j >= i) linear |> List.map (fun h -> pmul g h))
                    linear))
             p

(* A deadline in processor seconds (`Sys.time`) for a replay tool's check of one unit (None: none):
   the normal form, read every 4096 new nodes, raises [Deadline] once it has passed.  The compiler
   sets none. *)
exception Deadline

let deadline : float option ref = ref None
let deadline_ticks = ref 0

let check_deadline () =
  match !deadline with
  | None -> ()
  | Some t ->
      incr deadline_ticks;
      if !deadline_ticks land 4095 = 0 && Sys.time () > t then raise Deadline

let atom (k : string) (e : idx) : poly =
  if not (Hashtbl.mem atom_expr k) then Hashtbl.replace atom_expr k e;
  patom k

let poly_cap = 2048

(* Sums: one atom per class of sums over one bound whose bodies are provably equal at every
   valuation (context-free, so a class holds in every context).  `sum_bodies_equal` is the
   prover itself, set below. *)
let sum_classes : (string, (string * idx * string) list) Hashtbl.t = Hashtbl.create 64
let sum_bodies_equal : (idx -> idx -> bool) ref = ref (fun _ _ -> false)

(* The nesting depth of sums, for a binder name no inner sum uses. *)
let rec sum_depth (e : idx) : int =
  match e with
  | Sum (_, n, b) -> 1 + max (sum_depth n) (sum_depth b)
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      max (sum_depth a) (sum_depth b)
  | Arr (_, a) | TableMax (_, a) -> sum_depth a
  | _ -> 0

let rec poly (c : ctx) (e : idx) : poly =
  match e with
  | Lit n -> pconst n
  | Var v -> atom v e
  | _ -> (
      match Phys.find_opt c.memo e with
      | Some p -> p
      | None ->
          check_deadline ();
          let p = drop_zeros c (poly_uncached c e) in
          Phys.replace c.memo e p;
          p)

and poly_uncached (c : ctx) (e : idx) : poly =
  let opaque () = atom ("{" ^ pp e ^ "}") e in
  match e with
  | Lit n -> pconst n
  | Var v -> atom v e
  | Add (a, b) -> padd (poly c a) (poly c b)
  | Mul (a, b) ->
      let pa = poly c a and pb = poly c b in
      if Mono.cardinal pa * Mono.cardinal pb > poly_cap then opaque () else pmul pa pb
  | Sub (a, b) ->
      let pa = poly c a and pb = poly c b in
      let d = drop_zeros c (psub pa pb) in
      (* b >= a first: the difference is then exactly 0 *)
      if ge0 c (pneg d) then Mono.empty
      else if ge0 c d then d
      else begin
        let k = "(" ^ pkey pa ^ " -. " ^ pkey pb ^ ")" in
        Hashtbl.replace monus_atoms k (pa, pb);
        atom k e
      end
  | Pow (a, Lit k) when k >= 0 && k <= 8 -> (
      let pa = poly c a in
      let r = ref (pconst 1) in
      try
        for _ = 1 to k do
          if Mono.cardinal !r * Mono.cardinal pa > poly_cap then raise Exit;
          r := pmul !r pa
        done;
        !r
      with Exit -> opaque ())
  | Pow (Lit 2, b) ->
      (* 2^(k + rest) = 2^k * 2^rest for a literal k and a rest that is a sum of naturals *)
      let pb = poly c b in
      let k = Option.value ~default:0 (Mono.find_opt [] pb) in
      let rest = Mono.remove [] pb in
      if k >= 1 && k <= 30 && nonneg rest then
        if Mono.is_empty rest then pconst (1 lsl k)
        else begin
          let key = "(2 ^ " ^ pkey rest ^ ")" in
          Hashtbl.replace pow_atoms key rest;
          pscale (1 lsl k) (atom key (Pow (Lit 2, Sub (b, Lit k))))
        end
      else begin
        let key = "(2 ^ " ^ pkey pb ^ ")" in
        Hashtbl.replace pow_atoms key pb;
        atom key e
      end
  | Pow (a, b) -> atom ("(" ^ pkey (poly c a) ^ " ^ " ^ pkey (poly c b) ^ ")") e
  | Div (a, Lit g) when g >= 1 -> quotient c a g e
  | Mod (a, Lit g) when g >= 1 && !use_monus_facts ->
      let pa = poly c a in
      psub pa (pscale g (quotient c a g (Div (a, Lit g))))
  (* the second attempt (`geq`): a remainder kept as an atom, a natural, so that its products keep a
     nonnegative coefficient (as the polynomial `a - g (a / g)` it would need a product of facts) *)
  | Mod (a, Lit g) when g >= 1 -> atom ("(" ^ pkey (poly c a) ^ " % " ^ string_of_int g ^ ")") e
  | Div (a, b) -> atom ("(" ^ pkey (poly c a) ^ " / " ^ pkey (poly c b) ^ ")") e
  | Mod (a, b) -> atom ("(" ^ pkey (poly c a) ^ " % " ^ pkey (poly c b) ^ ")") e
  | Arr (t, a) ->
      let pa = poly c a in
      let k = t ^ "[" ^ pkey pa ^ "]" in
      Hashtbl.replace arr_atoms k (t, pa);
      atom k e
  | TableMax (t, a) ->
      let pa = poly c a in
      let k = "tablemax(" ^ t ^ "," ^ pkey pa ^ ")" in
      Hashtbl.replace tmax_atoms k (t, pa);
      atom k e
  | Sum (v, n, b) -> (
      (* the binder renamed to one that depends only on the sum's shape *)
      let w = "\xcf\x83" ^ string_of_int (sum_depth e) in
      let b' = if v = w then b else subst_idx [ (v, Var w) ] b in
      let pn = poly c n in
      let nk = pkey pn in
      (* the atom of the sum of `body` (an expression over w), by its class *)
      let sum_atom (bk : string) (body : idx) : poly =
        (* the binder by the body's own depth: a part of a deeper sum's body (one monomial of
           its split) is the same sum as the one written with that body directly *)
        let wc = "\xcf\x83" ^ string_of_int (1 + sum_depth body) in
        let w, body, bk =
          if wc = w then (w, body, bk)
          else
            let body' = subst_idx [ (w, Var wc) ] body in
            (wc, body', pkey (poly c body'))
        in
        let key = "{sum " ^ w ^ " < " ^ nk ^ " . " ^ bk ^ "}" in
        let known = Option.value ~default:[] (Hashtbl.find_opt sum_classes nk) in
        match List.find_opt (fun (k, b0, w') -> k = key || (w' = w && !sum_bodies_equal b0 body)) known with
        | Some (k, _, _) -> atom k (Sum (w, n, body))
        | None ->
            Hashtbl.replace sum_classes nk ((key, body, w) :: known);
            atom key (Sum (w, n, body))
      in
      let pb = poly c b' in
      (* Linearity: the body's polynomial is summed monomial by monomial.  In a monomial the
         atoms that do not read the index leave the sum; the others are summed as one body.
         A monomial with no atom reading the index is taken `n` times. *)
      let reads a =
        a = w
        || match Hashtbl.find_opt atom_expr a with Some x -> List.mem w (Sysc_ir.expr_vars x) | None -> true
      in
      (* A body with a negative monomial (`x % 2` is `x - 2*(x/2)`; a presence `1 - (1 -. y)`
         is `1 - m`) is not a sum of naturals monomial by monomial: its parts are unrelated
         atoms and the sum's own nonnegativity would be lost.  In the empty context the split
         is kept and that nonnegativity is recorded as a fact (`sum_split_facts`); in a
         context the sum stays one atom. *)
      let negative = Mono.exists (fun _ k -> k < 0) pb in
      let free_ctx = c.ge = [] && c.zeros = [] && c.values = [] in
      if Mono.cardinal pb > 64 || (negative && not free_ctx) then sum_atom (pkey pb) b'
      else
        try
          let split =
            Mono.fold
              (fun m k acc ->
                let dep, free = List.partition reads m in
                let outer = List.fold_left (fun p a -> pmul p (patom a)) (pconst k) free in
                let inner =
                  match dep with
                  | [] -> pn
                  | a :: rest ->
                      let ex a = match Hashtbl.find_opt atom_expr a with Some x -> x | None -> raise Exit in
                      sum_atom (String.concat "*" dep)
                        (List.fold_left (fun acc a -> Mul (acc, ex a)) (ex a) rest)
                in
                if Mono.cardinal outer * Mono.cardinal inner > poly_cap then raise Exit;
                padd acc (pmul outer inner))
              pb Mono.empty
          in
          if negative then begin
            let fk = pkey split in
            Hashtbl.iter
              (fun a () ->
                if not (List.exists (fun f -> pkey f = fk) (Hashtbl.find_all sum_split_facts a)) then
                  Hashtbl.add sum_split_facts a split)
              (atoms_of [ split ])
          end;
          split
        with Exit -> sum_atom (pkey pb) b')
  | IfLt _ | RecBand _ -> opaque ()

(* `a / g` for a literal g >= 1: exact when g divides every coefficient, else an atom with
   its floor facts. *)
(* with `exact-quotients` (Exact_forms.exact_quotients): (g*Q + r)/g = Q + r/g, every coefficient of Q
   a multiple of g and r a natural *)
and quotient (c : ctx) (a : idx) (g : int) (e : idx) : poly =
  let pa = poly c a in
  let r = Option.value ~default:0 (Mono.find_opt [] pa) in
  if Mono.for_all (fun _ k -> k mod g = 0) pa then Mono.map (fun k -> k / g) pa
  else if !Exact_forms.exact_quotients && r > 0 && Mono.for_all (fun m k -> m = [] || k mod g = 0) pa then
    padd (Mono.map (fun k -> k / g) (Mono.remove [] pa)) (pconst (r / g))
  else begin
    let k = "(" ^ pkey pa ^ " / " ^ string_of_int g ^ ")" in
    Hashtbl.replace div_atoms k (pa, g);
    atom k e
  end

(* Goals *)

(* An undecided truncated subtraction among the atoms of the polynomials: the one with the
   shortest key, so an inner subtraction is decided before one that contains it. *)
let pick_key (ps : poly list) : (string * (poly * poly)) option =
  let best = ref None in
  let seen = Hashtbl.create 32 in
  (* every atom of the polynomials, and of the operands of the subtractions and quotients
     among them: a subtraction is decided only after those inside it *)
  let rec visit (p : poly) =
    Mono.iter
      (fun m _ ->
        List.iter
          (fun k ->
            if not (Hashtbl.mem seen k) then begin
              Hashtbl.replace seen k ();
              (match Hashtbl.find_opt monus_atoms k with
              | Some ((pa, pb) as ab) -> (
                  visit pa;
                  visit pb;
                  match !best with
                  | Some (k', _) when String.length k' <= String.length k -> ()
                  | _ -> best := Some (k, ab))
              | None -> ());
              match Hashtbl.find_opt div_atoms k with Some (pa, _) -> visit pa | None -> ()
            end)
          m)
      p
  in
  List.iter visit ps;
  !best

let pick (ps : poly list) : (poly * poly) option = Option.map snd (pick_key ps)
let splits = ref 0
let tracing = ref false

(* The case splits the goals under `with_split_fuel` may still take (None: the depth alone bounds
   the search).  A goal whose fuel has run out is not proved, as one at the depth limit. *)
let split_fuel : int option ref = ref None

let with_split_fuel (n : int) (f : unit -> 'a) : 'a =
  let saved = !split_fuel in
  split_fuel := Some n;
  Fun.protect ~finally:(fun () -> split_fuel := saved) f

let spend () =
  incr splits;
  match !split_fuel with Some k -> split_fuel := Some (k - 1) | None -> ()

let out_of_fuel () = match !split_fuel with Some k -> k <= 0 | None -> false

(* Prove `goal` in the context, splitting on at most `depth` nested subtractions.  `goal`
   returns the polynomials it compared when it fails. *)
let rec prove ?(depth = 8) (c : ctx) (goal : ctx -> bool * poly list) : bool =
  let ok, ps = goal c in
  ok
  ||
  let trace why =
    if !tracing || Sys.getenv_opt "SYSC_PROVE_TRACE" = Some "1" then
      Printf.eprintf "[prove] open leaf (%s): %s\n  under: %s\n%!" why
        (String.concat " ; " (List.map pkey ps))
        (String.concat " ; " (List.map pkey c.ge));
    false
  in
  if depth = 0 then trace "depth"
  else if out_of_fuel () then trace "fuel"
  else
    (* the two cases of a subtraction k = a -. b, each with k's value, so that a context fact
      that reads k is decided with it: a >= b + 1 and k = a - b, or b >= a and k = 0 *)
    (* (k's value only for a context atom: the goal is evaluated again in each case anyway, and
      every fact more in the context counts against the capped pool of products) *)
    let split ?(value = false) (k, (pa, pb)) =
      spend ();
      let d = psub pa pb and pk = patom k in
      let c1 = extend c (psub d (pconst 1)) and c2 = extend c (pneg d) in
      let c1 = if value then extend (extend c1 (psub pk d)) (psub d pk) else c1
      and c2 = if value then extend c2 (pneg pk) else c2 in
      prove ~depth:(depth - 1) c1 goal && prove ~depth:(depth - 1) c2 goal
    in
    (* nothing left to split in the goal: a subtraction of the context (a contradiction among
      the facts can hang on it), after the small values below *)
    let context_split () =
      match pick_key c.ge with Some kab -> split ~value:true kab | None -> trace "nothing to split"
    in
    match pick_key ps with
    | None -> (
        (* no subtraction left: an atom of the goal the context bounds by a small literal
          takes each of its values in turn *)
        let atoms =
          List.sort_uniq compare (List.concat_map (fun p -> Mono.fold (fun m _ acc -> m @ acc) p []) ps)
        in
        let bounded =
          List.find_map
            (fun a ->
              if List.mem_assoc a c.values then None
              else
                List.find_opt (fun k -> ge0 c (psub (pconst k) (patom a))) [ 1; 2; 3 ]
                |> Option.map (fun k -> (a, k)))
            atoms
        in
        match bounded with
        | None -> context_split ()
        | Some (a, k) ->
            spend ();
            List.for_all (fun v -> prove ~depth:(depth - 1) (fix c a v) goal) (List.init (k + 1) Fun.id)
            || context_split ())
    | Some kab -> split kab

(* Prover control (SYSC_PROVE_CHECK=1): every context-free verdict "proved" is evaluated at
   random small valuations; a counterexample is a bug of this module and stops the run. *)
let controls = ref 0

(* `Gexpr.idx_eval` with a step budget: a sum with an exponential bound is skipped. *)
let eval_bounded (env : string -> int) (e : idx) : int =
  let fuel = ref 200_000 in
  let rec go env e =
    decr fuel;
    if !fuel < 0 then failwith "budget";
    match e with
    | Lit n -> n
    | Var v -> env v
    | Add (a, b) -> checked_add (go env a) (go env b)
    | Sub (a, b) -> max 0 (go env a - go env b)
    | Mul (a, b) -> checked_mul (go env a) (go env b)
    | Pow (a, b) -> checked_pow (go env a) (go env b)
    | Div (a, b) ->
        let x = go env a and y = go env b in
        if y = 0 then failwith "division by zero" else x / y
    | Mod (a, b) ->
        let x = go env a and y = go env b in
        if y = 0 then failwith "remainder by zero" else x mod y
    | Arr (nm, i) -> env (Printf.sprintf "%s[%d]" nm (go env i))
    | TableMax (nm, bound) ->
        let upper = go env bound in
        if upper > 4096 then failwith "budget";
        let r = ref 0 in
        for i = 0 to upper - 1 do
          r := max !r (env (Printf.sprintf "%s[%d]" nm i))
        done;
        !r
    | Sum (w, n, b) ->
        let upper = go env n in
        if upper > 100_000 then failwith "budget";
        let r = ref 0 in
        for i = 0 to upper - 1 do
          r := checked_add !r (go (fun x -> if x = w then i else env x) b)
        done;
        !r
    | IfLt _ | RecBand _ -> failwith "no index image"
  in
  go env e

let control (what : string) (holds : int -> int -> bool) (a : idx) (b : idx) : unit =
  if Sys.getenv_opt "SYSC_PROVE_CHECK" = Some "1" then begin
    let rng = Random.State.make [| Hashtbl.hash (pp a); Hashtbl.hash (pp b) |] in
    for trial = 1 to 24 do
      let range = if trial <= 8 then 2 else if trial <= 16 then 4 else 9 in
      let memo = Hashtbl.create 16 in
      let env v =
        match Hashtbl.find_opt memo v with
        | Some x -> x
        | None ->
            let x = Random.State.int rng (range + 1) in
            Hashtbl.replace memo v x;
            x
      in
      match try Some (eval_bounded env a, eval_bounded env b) with _ -> None with
      | Some (x, y) ->
          incr controls;
          if not (holds x y) then begin
            Printf.eprintf "[prove] UNSOUND %s: %s versus %s evaluates to %d versus %d at %s\n%!" what (pp a)
              (pp b) x y
              (String.concat ", " (Hashtbl.fold (fun k v acc -> Printf.sprintf "%s=%d" k v :: acc) memo []));
            exit 3
          end
      | None -> ()
    done
  end

(* A valuation where a < b, among random small ones (a diagnostic for a goal that is not
   proved: a hit shows the goal is false, no hit shows nothing). *)
let sample_violation ?(trials = 200) (a : idx) (b : idx) : string option =
  let rng = Random.State.make [| Hashtbl.hash (pp a); Hashtbl.hash (pp b); 17 |] in
  let found = ref None and evaluated = ref 0 in
  (try
     for trial = 1 to trials do
       let range = if trial <= 50 then 2 else if trial <= 120 then 5 else 40 in
       let memo = Hashtbl.create 16 in
       let env v =
         match Hashtbl.find_opt memo v with
         | Some x -> x
         | None ->
             let x = Random.State.int rng (range + 1) in
             Hashtbl.replace memo v x;
             x
       in
       match try Some (eval_bounded env a, eval_bounded env b) with _ -> None with
       | Some (x, y) ->
           incr evaluated;
           if x < y then begin
             found :=
               Some
                 (Printf.sprintf "%d < %d at %s" x y
                    (String.concat ", "
                       (List.sort compare
                          (Hashtbl.fold (fun k v acc -> Printf.sprintf "%s=%d" k v :: acc) memo []))));
             raise Exit
           end
       | None -> ()
     done
   with Exit -> ());
  match !found with
  | Some m -> Some m
  | None -> if !evaluated = 0 then Some "no valuation could be evaluated" else None

(* a >= b at every valuation the context allows. *)
let geq ?depth ?ctx ?(retry = false) (a : idx) (b : idx) : bool =
  (* an attempt with the presences and remainders kept as atoms reads the goal afresh: a polynomial is
     memoized in its context, normalized as the attempt that put it there did (a caller's tier with
     `use_monus_facts` off met the polynomials its first tier memoized) *)
  let attempt ?(fresh = false) () =
    prove ?depth
      (match ctx with
      | Some c -> if fresh || not !use_monus_facts then { c with memo = Phys.create 64 } else c
      | None -> empty ())
      (fun c ->
        let d = psub (poly c a) (poly c b) in
        (ge0 c d, [ d ]))
  in
  let r =
    attempt ()
    (* a context-free goal not proved (or any, with [retry]): once more with the presences and the
       remainders kept as atoms *)
    || (ctx = None || retry)
       && !use_monus_facts
       &&
       (use_monus_facts := false;
        Fun.protect ~finally:(fun () -> use_monus_facts := true) (attempt ~fresh:true))
  in
  if r && ctx = None then control ">=" ( >= ) a b;
  r

let equal ?depth ?ctx (a : idx) (b : idx) : bool =
  a == b
  ||
  let r =
    prove ?depth
      (match ctx with Some c -> c | None -> empty ())
      (fun c ->
        let d = psub (poly c a) (poly c b) in
        (Mono.is_empty d || (ge0 c d && ge0 c (pneg d)), [ d ]))
  in
  if r && ctx = None then control "=" ( = ) a b;
  r

(* The context restricted to the facts over the goal's atoms only: fewer facts, so that the
   strong products (capped at 24 linear facts) still form when a unit carries many requires.
   Dropping facts only weakens the context.  `~touching:true` keeps the facts that name at least
   one of the goal's atoms instead (more facts, for a goal whose bound needs one more step). *)
let restrict ?(touching = false) (c : ctx) (es : idx list) : ctx =
  let goal = atoms_of (List.map (poly c) es) in
  let keep p =
    if touching then Hashtbl.fold (fun k () ok -> ok || Hashtbl.mem goal k) (atoms_of [ p ]) false
    else Hashtbl.fold (fun k () ok -> ok && Hashtbl.mem goal k) (atoms_of [ p ]) true
  in
  List.fold_left extend (empty ()) (List.rev (List.filter keep c.ge))

(* The quotients by non-literal divisors named by fresh variables (one quotient, one variable),
   for the goal and the facts of `order_facts` alike: an atom's key depends on the context its
   divisor is normalized in (a truncated exponent `lg - 1 - j` is exact under the loop's facts,
   an atom without them), so the facts would not meet the goal's atoms otherwise. *)
let quotient_abstract () : idx -> idx =
  let names : (idx * string) list ref = ref [] in
  let name e =
    match List.assoc_opt e !names with
    | Some x -> x
    | None ->
        let x = Printf.sprintf "rv_quot%d" (List.length !names) in
        names := (e, x) :: !names;
        x
  in
  let rec go (e : idx) : idx =
    match e with
    | Div (a, (Lit _ as b)) -> Div (go a, b)
    | Div (Lit 0, _) -> Lit 0 (* 0/d = 0 (Lean `Nat.zero_div`) *)
    | Div _ -> Var (name e)
    | Add (a, b) -> Add (go a, go b)
    | Sub (a, b) -> Sub (go a, go b)
    | Mul (a, b) -> Mul (go a, go b)
    | Mod (a, b) -> Mod (go a, go b)
    | Pow (a, b) -> Pow (go a, go b)
    | TableMax (t, b) -> TableMax (t, go b)
    | Arr (t, j) -> Arr (t, go j)
    | e -> e
  in
  fun e -> go (fold e)

(* Order facts about the quotients and prefix maxima the expressions read (a quotient by a
   non-literal divisor, such as n/2^s, is an atom the base facts say nothing of; the strong facts
   relate a prefix maximum to entries only), as pairs (big, small) through `abs`
   (`quotient_abstract`, the one the goal is read through):
   - x/d <= x (Lean `ProverFacts.quot_le_self`), and d*(x/d) <= x (`quot_mul_le`);
   - x/d1 <= x/d2 for one numerator where ctx proves d1 >= d2 >= 1 (`quot_anti`);
   - x1/d <= x2/d for one divisor where ctx and the facts above prove x2 >= x1 (`floor_mono`);
   - tablemax(t, b1) <= tablemax(t, b2) where they prove b2 >= b1 (`tableMaximum_mono`).
   The quotients' side conditions are proved with the strong facts (2^s >= 2 from s >= 1).  At most 12
   quotients and 12 prefix maxima are related (pairs grow as their square). *)
let order_facts ?(tables = true) ~(ctx : ctx) ~(abs : idx -> idx) (es : idx list) : (idx * idx) list =
  let divs = ref [] and tmaxs = ref [] in
  let rec go (e : idx) =
    match e with
    | Div (x, d) ->
        if not (List.mem e !divs) then divs := e :: !divs;
        go x;
        go d
    | TableMax (t, b) ->
        if not (List.mem (t, b) !tmaxs) then tmaxs := (t, b) :: !tmaxs;
        go b
    | Arr (_, j) -> go j
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Mod (a, b) | Pow (a, b) ->
        go a;
        go b
    | _ -> ()
  in
  List.iter (fun e -> go (fold e)) es;
  let divs = List.filter_map (function Div (x, d) -> Some (x, d) | _ -> None) !divs in
  let tmaxs = if tables then !tmaxs else [] in
  if (divs = [] && tmaxs = []) || List.length divs > 12 || List.length tmaxs > 12 then []
  else begin
    let saved = !strong in
    strong := true;
    Fun.protect ~finally:(fun () -> strong := saved) @@ fun () ->
    let ge c a b = try geq ~depth:4 ~ctx:c a b with _ -> false in
    let pair (a, b) = (abs a, abs b) in
    let self = List.concat_map (fun (x, d) -> [ pair (x, Div (x, d)); pair (x, Mul (d, Div (x, d))) ]) divs in
    let anti =
      List.concat_map
        (fun (x1, d1) ->
          List.filter_map
            (fun (x2, d2) ->
              if x1 = x2 && d1 <> d2 && ge ctx d1 d2 && ge ctx d2 (Lit 1) then
                Some (pair (Div (x2, d2), Div (x1, d1)))
              else None)
            divs)
        divs
    in
    let ctx' = List.fold_left (fun c (a, b) -> extend c (psub (poly c a) (poly c b))) ctx (self @ anti) in
    let mono =
      List.concat_map
        (fun (x1, d1) ->
          List.filter_map
            (fun (x2, d2) ->
              if d1 = d2 && x1 <> x2 && ge ctx' (abs x2) (abs x1) then
                Some (pair (Div (x2, d2), Div (x1, d1)))
              else None)
            divs)
        divs
    in
    let ctx'' = List.fold_left (fun c (a, b) -> extend c (psub (poly c a) (poly c b))) ctx' mono in
    (* (bounds are compared without the strong facts: linear in practice, and many pairs) *)
    let ge_plain c a b =
      strong := false;
      Fun.protect ~finally:(fun () -> strong := true) (fun () -> ge c a b)
    in
    let tables =
      List.concat_map
        (fun (t1, b1) ->
          List.filter_map
            (fun (t2, b2) ->
              if
                t1 = t2 && b1 <> b2
                && (Polynomial_forms.geq (abs b2) (abs b1) || ge_plain ctx'' (abs b2) (abs b1))
              then Some (pair (TableMax (t2, b2), TableMax (t1, b1)))
              else None)
            tmaxs)
        tmaxs
    in
    self @ anti @ mono @ tables
  end

(* Two sum bodies that evaluate apart at one valuation are never proved equal: a context-free
   "proved" holds at every valuation, the variables and the table entries arbitrary naturals (what
   the prover control above evaluates, SYSC_PROVE_CHECK).  A sum's class is looked up by comparing
   its body with every known body of its bound, and those comparisons are many and mostly apart (an
   LP24 lookup's L2 demand: 54,628 comparisons, none equal, 337 s of its 339 s).  A valuation where
   the two differ answers one at once, and the pair is remembered; any other pair goes to the
   prover.  Invariant: `eval_bounded` reads every operation as the prover does (truncated
   subtraction, floor division and remainder, a table entry or a variable any natural, a table
   maximum over the entries it names); a valuation it cannot evaluate (a division by zero, a
   budget, an overflow) decides nothing.  Were the two to disagree, a pair the prover proves equal
   could be answered apart: sound still, but a lost sharing that changes the listing. *)
let apart_pairs : (string * string, unit) Hashtbl.t = Hashtbl.create 1024

let apart (a : idx) (b : idx) : bool =
  let key = (pp a, pp b) in
  Hashtbl.mem apart_pairs key
  ||
  let rng = Random.State.make [| Hashtbl.hash key; 29 |] in
  let rec trial k =
    k <= 24
    && ((let range = if k <= 8 then 1 else if k <= 16 then 3 else 40 in
         let memo = Hashtbl.create 16 in
         let env v =
           match Hashtbl.find_opt memo v with
           | Some x -> x
           | None ->
               let x = Random.State.int rng (range + 1) in
               Hashtbl.replace memo v x;
               x
         in
         match (eval_bounded env a, eval_bounded env b) with x, y -> x <> y | exception _ -> false)
       || trial (k + 1))
  in
  let r = trial 1 in
  if r then Hashtbl.replace apart_pairs key ();
  r

let () = sum_bodies_equal := fun a b -> (not (apart a b)) && equal ~depth:6 a b

let () =
  aux_ge :=
    fun c facts a b ->
      let c0 = empty () in
      let c = List.fold_left (fun c (x, y) -> extend c (psub (poly c0 x) (poly c0 y))) c facts in
      prove ~depth:4 c (fun c ->
          let d = psub (poly c a) (poly c b) in
          (ge0 c d, [ d ]))

(* Sums *)

let rec mentions_var (w : string) (e : idx) : bool = List.mem w (Sysc_ir.expr_vars e)

(* A natural expression with the polynomial's value, when every negative part is dominated
   (the polynomial is the normal form of a natural, so `positive - negative` never truncates). *)
let idx_of_poly (p : poly) : idx =
  let term m k =
    let prod =
      List.fold_left
        (fun acc a ->
          let e = match Hashtbl.find_opt atom_expr a with Some e -> e | None -> Var a in
          match acc with None -> Some e | Some x -> Some (Mul (x, e)))
        None m
    in
    match prod with None -> Lit k | Some x -> if k = 1 then x else Mul (Lit k, x)
  in
  let pos = Mono.fold (fun m k acc -> if k > 0 then Add (acc, term m k) else acc) p (Lit 0)
  and neg = Mono.fold (fun m k acc -> if k < 0 then Add (acc, term m (-k)) else acc) p (Lit 0) in
  fold (if fold neg = Lit 0 then pos else Sub (pos, neg))

(* From some small trip K on, the body no longer depends on the index (a 0/1 test of the
   index against a literal): then the sum is the first K trips, each present where the range
   reaches it, plus the remaining `n - K` trips of the constant body. *)
let threshold (w : string) (n : idx) (body : idx) : idx option =
  List.find_map
    (fun k ->
      let w' = w ^ "+" in
      let p = poly (empty ()) (fold (subst_idx [ (w, Add (Lit k, Var w')) ] body)) in
      let free =
        Mono.for_all
          (fun m _ ->
            List.for_all
              (fun a ->
                a <> w'
                &&
                match Hashtbl.find_opt atom_expr a with
                | Some e -> not (List.mem w' (Sysc_ir.expr_vars e))
                | None -> true)
              m)
          p
      in
      if not free then None
      else
        let head =
          List.init k (fun i -> Mul (Sub (Lit 1, Sub (Lit 1, Sub (n, Lit i))), subst_idx [ (w, Lit i) ] body))
        in
        Some (fold (List.fold_left (fun acc x -> Add (acc, x)) (Mul (Sub (n, Lit k), idx_of_poly p)) head)))
    [ 1; 2; 3 ]

(* Nested presences, exactly over the naturals: a presence (`1 - x`, or `1 - (1 - x)`) is 0 or
   1, so a presence minus 1 is 0, `1 - (1 - (1 - x))` is `1 - x`, a presence of a presence is
   itself, and 1 minus something at least 1 is 0.  (How a peeled loop's guards nest.) *)
let presence_step (e : idx) : idx =
  let presence = function Sub (Lit 1, _) -> true | _ -> false in
  match fold e with
  | Sub (p, Lit 1) when presence p -> Lit 0
  | (Sub (Lit 1, Add (_, Lit k)) | Sub (Lit 1, Add (Lit k, _))) when k >= 1 -> Lit 0
  | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Sub (Lit 1, x)
  | Sub (Lit 1, Sub (Lit 1, p)) when presence p -> p
  | e -> e

let rec simp_presence (e : idx) : idx =
  presence_step
    (match e with
    | Add (a, b) -> Add (simp_presence a, simp_presence b)
    | Mul (a, b) -> Mul (simp_presence a, simp_presence b)
    | Sub (a, b) -> Sub (simp_presence a, simp_presence b)
    | e -> e)

(* The same rules at every depth, in a sum's bound and body and under a quotient, a remainder, a
   power and a table index too, each shared node once (`Work_demand.census_form`).  Pinnacle's
   listing writes a bit-count presence p = 1 - (1 - y) of pnLoop1's census as
   1 - ((p - 1) + (1 - (1 - (1 - y)))), which is p again.  A node is matched as rewritten, not
   folded (one fold at the end: folding each node walks its DAG again), and a node whose
   children are unchanged is kept, so that the caches by node still meet it. *)
let simp_presence_deep (e : idx) : idx =
  let presence = function Sub (Lit 1, _) -> true | _ -> false in
  let step (e : idx) : idx =
    match e with
    | Sub (p, Lit 1) when presence p -> Lit 0
    | (Sub (Lit 1, Add (_, Lit k)) | Sub (Lit 1, Add (Lit k, _))) when k >= 1 -> Lit 0
    | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Sub (Lit 1, x)
    | Sub (Lit 1, Sub (Lit 1, p)) when presence p -> p
    | Add (Lit 0, x) | Add (x, Lit 0) -> x
    | e -> e
  in
  let memo = Gexpr.IndexNodes.create 64 in
  let rec go (e : idx) : idx =
    match Gexpr.IndexNodes.find_opt memo e with
    | Some r -> r
    | None ->
        let two make a b =
          let a' = go a and b' = go b in
          if a' == a && b' == b then e else make a' b'
        in
        let one make a =
          let a' = go a in
          if a' == a then e else make a'
        in
        let r =
          match e with
          | Lit _ | Var _ | IfLt _ | RecBand _ -> e
          | Add (a, b) -> step (two (fun a b -> Add (a, b)) a b)
          | Sub (a, b) -> step (two (fun a b -> Sub (a, b)) a b)
          | Mul (a, b) -> step (two (fun a b -> Mul (a, b)) a b)
          | Pow (a, b) -> two (fun a b -> Pow (a, b)) a b
          | Div (a, b) -> two (fun a b -> Div (a, b)) a b
          | Mod (a, b) -> two (fun a b -> Mod (a, b)) a b
          | Arr (t, a) -> one (fun a -> Arr (t, a)) a
          | TableMax (t, a) -> one (fun a -> TableMax (t, a)) a
          | Sum (w, n, b) -> two (fun n b -> Sum (w, n, b)) n b
        in
        Gexpr.IndexNodes.add memo e r;
        r
  in
  fold (go e)

(* The number of w in [0, n) with X - (w + c) >= 1, X and c free of w: the w below X - c,
   min(n, X - c) = n - (n - (X - c)) over the naturals. *)
let presence_count (w : string) (n : idx) (body : idx) : idx option =
  match simp_presence body with
  | Sub (Lit 1, Sub (Lit 1, Sub (x, b))) when (not (mentions_var w x)) && mentions_var w b ->
      let c = fold (subst_idx [ (w, Lit 0) ] b) in
      (* b is w + c exactly: its linear form has w with coefficient 1 and the rest is c's *)
      let tb, kb = Exact_forms.exact b and tc, kc = Exact_forms.exact c in
      if kb = kc && List.sort compare tb = List.sort compare ((w, 1) :: tc) && not (mentions_var w c) then
        Some (fold (Sub (n, Sub (n, Sub (x, c)))))
      else None
  | _ -> None

(* The sum over w in [0, n) of `body`, with what does not depend on w taken out. *)
let rec sum (w : string) (n : idx) (body : idx) : idx =
  let body = fold body in
  if not (mentions_var w body) then fold (Mul (n, body))
  else
    match fold n with
    | Lit k when k <= 64 ->
        fold
          (List.fold_left
             (fun acc i -> Add (acc, subst_idx [ (w, Lit i) ] body))
             (Lit 0)
             (List.init (max k 0) Fun.id))
    | n when Sysc_ir.upper n = Some 1 || Sysc_ir.upper n = Some 0 ->
        (* at most one trip: the trip w = 0 *)
        fold (Mul (n, subst_idx [ (w, Lit 0) ] body))
    | n -> (
        match body with
        | Add (a, b) -> fold (Add (sum w n a, sum w n b))
        | Mul (a, b) when not (mentions_var w a) -> fold (Mul (a, sum w n b))
        | Mul (a, b) when not (mentions_var w b) -> fold (Mul (sum w n a, b))
        | _ -> (
            match presence_count w n body with
            | Some e -> e
            | None -> ( match threshold w n body with Some e -> e | None -> Sum (w, n, body))))

(* The sum over v in [lo, hi) of `body`. *)
let sum_range (v : string) (lo : idx) (hi : idx) (body : idx) : idx =
  if not (mentions_var v body) then fold (Mul (Sub (hi, lo), body))
  else
    match fold lo with
    | Lit 0 -> sum v hi body
    | lo ->
        let w = v ^ "'" in
        sum w (fold (Sub (hi, lo))) (subst_idx [ (v, Add (lo, Var w)) ] body)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  split_fuel := None;
  deadline := None;
  deadline_ticks := 0;
  Hashtbl.reset atom_expr;
  Hashtbl.reset monus_atoms;
  Hashtbl.reset div_atoms;
  Hashtbl.reset sum_split_facts;
  Hashtbl.reset pow_atoms;
  Hashtbl.reset arr_atoms;
  Hashtbl.reset tmax_atoms;
  strong := false;
  pow_products := false;
  aux_depth := 0;
  use_monus_facts := true;
  atom_bounds := false;
  atom_bounds_checks := false;
  Hashtbl.reset bound_memo;
  Hashtbl.reset sum_classes;
  splits := 0;
  tracing := false;
  controls := 0;
  Hashtbl.reset apart_pairs

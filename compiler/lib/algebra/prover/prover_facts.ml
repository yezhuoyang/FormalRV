(* The prover, facts: what division, sums, powers, tables and `max` say about their atoms, and the search over them. *)

open Gexpr
open Prover_context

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

let with_strong (f : unit -> 'a) : 'a =
  let saved = !strong in
  strong := true;
  Fun.protect ~finally:(fun () -> strong := saved) f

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

let reset () =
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
  Hashtbl.reset bound_memo

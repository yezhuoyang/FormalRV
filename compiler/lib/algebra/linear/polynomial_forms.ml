(* Linear forms, a polynomial normal form with truncated subtractions as atoms. *)

open Gexpr
open Linear_facts
open Exact_forms

(* A polynomial normal form with monus atoms

   `poly e` is a map from monomials (sorted lists of atom keys) to integer
   coefficients.  Addition and multiplication are those of polynomials, so
   commutativity, associativity and distribution are built in.  An atom is a
   variable, or a node that is not a polynomial operation; its key is printed
   from the normal forms of its children, so it too is independent of operand
   order.  A monus `a - b` is the polynomial difference when that difference
   has only nonnegative coefficients (then it never truncates), and an atom
   otherwise.  Equal normal forms denote equal naturals at every valuation. *)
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

let pmul (a : poly) (b : poly) : poly =
  Mono.fold
    (fun ma ca acc ->
      Mono.fold (fun mb cb acc -> padd acc (Mono.singleton (List.sort compare (ma @ mb)) (ca * cb))) b acc)
    a Mono.empty

let pconst n : poly = if n = 0 then Mono.empty else Mono.singleton [] n
let patom k : poly = Mono.singleton [ k ] 1

let pkey (p : poly) : string =
  if Mono.is_empty p then "0"
  else
    String.concat " + "
      (List.map
         (fun (m, c) ->
           if m = [] then string_of_int c
           else (if c = 1 then "" else string_of_int c ^ "*") ^ String.concat "*" m)
         (Mono.bindings p))

(* An atom's key is printed from the normal forms of its children, so equal keys
   denote equal naturals; `atom_expr` keeps one expression per key, from which
   `normalize` rebuilds.  Shared nodes are analysed once (physical identity). *)
let atom_expr : (string, idx) Hashtbl.t = Hashtbl.create 1024

(* a truncated subtraction's atom key -> the normal forms of its two sides *)
let monus_parts : (string, poly * poly) Hashtbl.t = Hashtbl.create 1024
let poly_memo : poly PhysMemo.t = PhysMemo.create ()

let atom (k : string) (e : idx) : poly =
  if not (Hashtbl.mem atom_expr k) then Hashtbl.replace atom_expr k e;
  patom k

(* A node whose normal form would exceed `poly_cap` monomials stays an opaque atom,
   keyed by its structure: the analysis loses merging there, never soundness.  Equal
   nodes share one key, by identity first and then by exact structural equality: a
   substitution rebuilds a node, and two keys of one record cell (C2's expected last
   check pair and the rounds' writes, Beverland2022's large symbolic bands) must agree. *)
let poly_cap = 256
let node_ids : int Phys.t = Phys.create 1024
let opaque_ids : (idx, int) Hashtbl.t = Hashtbl.create 1024

let opaque (e : idx) : poly =
  let id =
    match Phys.find_opt node_ids e with
    | Some i -> i
    | None when not !opaque_keys ->
        let i = Phys.length node_ids in
        Phys.replace node_ids e i;
        i
    | None ->
        let i =
          match Hashtbl.find_opt opaque_ids e with
          | Some i -> i
          | None ->
              let i = Hashtbl.length opaque_ids in
              Hashtbl.replace opaque_ids e i;
              i
        in
        Phys.replace node_ids e i;
        i
  in
  atom ("#" ^ string_of_int id) e

let rec poly (e : idx) : poly =
  match e with
  | Lit n -> pconst n
  | Var v -> patom v
  | _ -> (
      match PhysMemo.find_opt poly_memo e with
      | Some p -> p
      | None ->
          let p = poly_uncached e in
          PhysMemo.replace poly_memo e p;
          p)

and poly_uncached (e : idx) : poly =
  match e with
  | Lit n -> pconst n
  | Var v -> patom v
  | Add (a, b) ->
      let pa = poly a and pb = poly b in
      if Mono.cardinal pa + Mono.cardinal pb > poly_cap then opaque e else padd pa pb
  | Mul (a, b) ->
      let pa = poly a and pb = poly b in
      if Mono.cardinal pa * Mono.cardinal pb > poly_cap then opaque e else pmul pa pb
  | Sub (a, b) when not !normal_keys ->
      let pa = poly a and pb = poly b in
      let d = padd pa (pscale (-1) pb) in
      if Mono.for_all (fun _ c -> c >= 0) d then d else atom ("(" ^ pkey pa ^ " -. " ^ pkey pb ^ ")") e
  | Sub (a, b) -> monus e (poly a) (poly b)
  | Pow (a, Lit k) when k >= 0 && k <= 8 ->
      let pa = poly a in
      let r = ref (pconst 1) in
      for _ = 1 to k do
        r := pmul !r pa
      done;
      !r
  | Pow (a, b) when not !normal_keys -> atom ("(" ^ pkey (poly a) ^ " ^ " ^ pkey (poly b) ^ ")") e
  | Pow (a, b) -> (
      let pa = poly a and pb = poly b in
      let small_pow n c =
        let rec go acc c =
          if c = 0 then Some acc else if acc > max_int / n then None else go (acc * n) (c - 1)
        in
        go 1 c
      in
      let terms = Mono.bindings pb in
      match Mono.bindings pa with
      | [ ([], n) ]
        when n >= 2 && terms <> []
             && List.length terms <= 4
             && List.for_all (fun (m, c) -> c >= 1 && if m = [] then c <= 30 else c <= 8) terms
             && not (match terms with [ (_ :: _, 1) ] -> true | _ -> false) -> (
          (* a literal base to a sum: n^(c0 + sum ci mi) = n^c0 * prod (n^mi)^ci on the naturals,
             each n^mi the atom `n ^ mi` reads as.  `(2^w3)*(2^w3)` and `2^(2*w3)` are one natural
             with one key (the allocated program and P6 spell a Pinnacle |Y+> address these two
             ways); a single power `n^m` keeps its atom *)
          let mono_expr m =
            List.fold_left
              (fun acc k -> Mul (acc, match Hashtbl.find_opt atom_expr k with Some x -> x | None -> Var k))
              (Lit 1) m
          in
          try
            List.fold_left
              (fun acc (m, c) ->
                if m = [] then match small_pow n c with Some v -> pmul acc (pconst v) | None -> raise Exit
                else begin
                  let base =
                    atom
                      ("(" ^ string_of_int n ^ " ^ " ^ pkey (Mono.singleton m 1) ^ ")")
                      (Pow (a, mono_expr m))
                  in
                  let r = ref acc in
                  for _ = 1 to c do
                    r := pmul !r base
                  done;
                  !r
                end)
              (pconst 1) terms
          with Exit -> atom ("(" ^ pkey pa ^ " ^ " ^ pkey pb ^ ")") e)
      | _ -> atom ("(" ^ pkey pa ^ " ^ " ^ pkey pb ^ ")") e)
  | Div (a, b) -> atom ("(" ^ pkey (poly a) ^ " / " ^ pkey (poly b) ^ ")") e
  | Mod (a, b) -> atom ("(" ^ pkey (poly a) ^ " % " ^ pkey (poly b) ^ ")") e
  | Arr (t, a) -> atom (t ^ "[" ^ pkey (poly a) ^ "]") e
  | TableMax (t, a) -> atom ("tablemax(" ^ t ^ "," ^ pkey (poly a) ^ ")") e
  | e -> atom ("{" ^ pp e ^ "}") e

(* a - b truncated, as the normal form of `e` (pa, pb: the normal forms of a and b) *)
and monus (e : idx) (pa : poly) (pb : poly) : poly =
  (* (x - y) - b truncated is x - (y + b) truncated at every valuation (both 0 when x < y): a
     minuend that is one truncated subtraction takes b into its subtrahend.  The allocated
     program keeps Pinnacle's `(D - (1 + q)) - 1` where P6 prints `D - (2 + q)` *)
  let pa, pb =
    match Mono.bindings pa with
    | [ ([ k ], 1) ] -> (
        match Hashtbl.find_opt monus_parts k with Some (x, y) -> (x, padd y pb) | None -> (pa, pb))
    | _ -> (pa, pb)
  in
  let d = padd pa (pscale (-1) pb) in
  if Mono.for_all (fun _ c -> c >= 0) d then d
  else begin
    (* the part both sides hold cancels: every normal form has nonnegative coefficients, so
       with m their termwise minimum, a = a' + m and b = b' + m with a', b', m naturals, and
       (a' + m) - b' - m truncated is a' - b' truncated.  `2*w3 - (1 + w3)` and `w3 - 1`
       are one natural with one key (P6 and the allocated program spell Pinnacle's
       `2*w3 - 2*w3/2 - 1` these two ways); with nothing left of a, the value is 0 *)
    let m =
      Mono.merge
        (fun _ x y -> match (x, y) with Some x, Some y when x > 0 && y > 0 -> Some (min x y) | _ -> None)
        pa pb
    in
    let pa' = padd pa (pscale (-1) m) and pb' = padd pb (pscale (-1) m) in
    if Mono.is_empty pa' then Mono.empty
    else
      match Mono.bindings pa' with
      | [ ([ k ], 1) ] when (not (Mono.is_empty m)) && Hashtbl.mem monus_parts k ->
          (* what is left of a is one truncated subtraction: it takes b' as above.  P6 prints
             Pinnacle's `((D - 1 - q) + 1) - 2`, the allocated program `D - 1 - q - 1`: the common
             1 cancels and leaves `(D - (1 + q)) - 1`, which is `D - (2 + q)`.  Each step reads
             the parts of an atom built before it, so this ends *)
          monus e pa' pb'
      | _ ->
          let k = "(" ^ pkey pa' ^ " -. " ^ pkey pb' ^ ")" in
          if not (Hashtbl.mem monus_parts k) then Hashtbl.replace monus_parts k (pa', pb');
          atom k e
  end

let canon_key (e : idx) : string = pkey (poly e)

(* The same natural as `e`, as a sum of monomials over its atoms (each atom one of
   the expressions it was read from), when that sum has at most `limit` monomials;
   otherwise `e`.  A clock built by adding spans is kept this way, so repeated
   spans collapse into coefficients instead of a growing chain of sums. *)
(* simplify_exact's memo (below); normalize's outputs are recorded in it as fixed points *)
let simp_memo : idx PhysMemo.t = PhysMemo.create ()

(* The nodes `normalize ~share:true` builds, one node per shape: a node is the one already built with
   the same constructor and the same children (the same node, or the same literal or variable).  P5
   keeps a cursor at every group it places, each a sum of up to 128 terms; built again at each step,
   every base holds its own copy of every term (IonQ: about 0.8 GB a unit of 340,000 operations).  The
   expression is the same; only its nodes are shared.  Emptied at 2^20 nodes. *)
module Shape = Hashtbl.Make (struct
  type t = idx

  let leaf a b =
    a == b || match (a, b) with Lit x, Lit y -> x = y | Var x, Var y -> String.equal x y | _ -> false

  let equal a b =
    match (a, b) with Add (x, y), Add (u, v) | Mul (x, y), Mul (u, v) -> leaf x u && leaf y v | _ -> false

  let hash = Gexpr.index_node_hash
end)

let shapes : idx Shape.t = Shape.create 4096

let shape (e : idx) : idx =
  match Shape.find_opt shapes e with
  | Some x -> x
  | None ->
      if Shape.length shapes >= 1 lsl 20 then Shape.reset shapes;
      Shape.replace shapes e e;
      e

(* `~fold:Gexpr.fold_shared` (P5) gives the same expression and keeps its atoms shared; `~share:true`
   builds its sums and products as shared shapes *)
let normalize ?(limit = 48) ?(fold = Gexpr.fold) ?(share = false) (e : idx) : idx =
  let p = poly (fold e) in
  if Mono.cardinal p > limit then e
  else
    let mk x = if share then shape x else x in
    let atom_of k = match Hashtbl.find_opt atom_expr k with Some x -> x | None -> Var k in
    let term m c =
      match m with
      | [] -> Lit c
      | a :: rest ->
          let prod = List.fold_left (fun acc k -> mk (Mul (acc, atom_of k))) (atom_of a) rest in
          if c = 1 then prod else mk (Mul (Lit c, prod))
    in
    let const = match Mono.find_opt [] p with Some c -> c | None -> 0 in
    let sum =
      Mono.fold
        (fun m c acc ->
          if m = [] then acc
          else match acc with None -> Some (term m c) | Some s -> Some (mk (Add (s, term m c))))
        p None
    in
    let r =
      match sum with None -> Lit const | Some s -> fold (if const = 0 then s else mk (Add (s, Lit const)))
    in
    r

(* a >= b at every natural valuation: every atom is a natural, so a polynomial
   difference with nonnegative coefficients is nonnegative. *)
let geq ?(fold = Gexpr.fold) (a : idx) (b : idx) : bool =
  let d = padd (poly (fold a)) (pscale (-1) (poly (fold b))) in
  Mono.for_all (fun _ c -> c >= 0) d

(* An exactly equal index with every truncated subtraction `a - b` that provably
   truncates (b >= a at every valuation) replaced by 0.  A presence `1 - (1 - x)`
   with x provably >= 1 so becomes 1.  Shared nodes are rewritten once. *)
let rec simplify_exact ?(fold = Gexpr.fold) (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | _ -> (
      match PhysMemo.find_opt simp_memo e with
      | Some r -> r
      | None ->
          let s = simplify_exact ~fold in
          (* a node whose children are kept is kept, not built again: the same expression, and a
             later call on it, or `poly` on it, finds it in the memos (otherwise IonQ's P5 simplifies
             every cursor's atoms again at each step, each time into a new copy).  The children are
             simplified in the order a constructor evaluates them, right to left *)
          let two mk a b =
            let b' = s b in
            let a' = s a in
            if a' == a && b' == b then e else mk a' b'
          in
          let r =
            match e with
            | Add (a, b) -> two (fun x y -> Add (x, y)) a b
            | Mul (a, b) -> two (fun x y -> Mul (x, y)) a b
            | Sub (a0, b0) ->
                let a = s a0 and b = s b0 in
                if geq ~fold b a then Lit 0 else if a == a0 && b == b0 then e else Sub (a, b)
            | Div (a, b) -> two (fun x y -> Div (x, y)) a b
            | Mod (a, b) -> two (fun x y -> Mod (x, y)) a b
            | Pow (a, b) -> two (fun x y -> Pow (x, y)) a b
            | Arr (t, a) ->
                let a' = s a in
                if a' == a then e else Arr (t, a')
            | TableMax (t, a) ->
                let a' = s a in
                if a' == a then e else TableMax (t, a')
            | e -> e
          in
          let r = fold r in
          PhysMemo.replace simp_memo e r;
          r)

let equal (a : idx) (b : idx) : bool = canon_key a = canon_key b || equal a b

(* An index with the same value, simplified through the exact linear form when
   that form uses only variables; otherwise the folded original. *)
let simplify (e : idx) : idx =
  let t, c = exact (fold e) in
  if List.exists (fun (v, _) -> String.length v > 0 && v.[0] = '(') t then fold e
  else if c < 0 || List.exists (fun (_, k) -> k < 0) t then fold e
  else fold (List.fold_left (fun acc (v, k) -> Add (acc, Mul (Lit k, Var v))) (Lit c) t)

let reset () =
  Hashtbl.reset atom_expr;
  Hashtbl.reset monus_parts;
  PhysMemo.reset poly_memo;
  Phys.reset node_ids;
  Hashtbl.reset opaque_ids;
  PhysMemo.reset simp_memo;
  Shape.reset shapes

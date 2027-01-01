(* The prover, normal forms: the polynomial of an expression, within a deadline and a budget of case splits. *)

open Gexpr
open Prover_context
open Prover_facts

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

let reset () =
  split_fuel := None;
  deadline := None;
  deadline_ticks := 0;
  Hashtbl.reset sum_classes;
  splits := 0;
  tracing := false

(* C6, spans: the declared span of a unit bounds its execution. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Canonical_keys
open Operation_keys
open Trip_order
open Allocation_overlap

(* C6, spans (item 3 of the plan): a unit's declared span bounds its execution

   Every operation of a unit ends by the unit's declared span: an operation at its time plus
   its duration; a loop's operations in its last trip, the trip-0 end plus (trips - 1) periods;
   a call at its time plus the callee's declared span at the arguments.  Inside an arm `n:` of
   a dispatch `case e:` the fact e = n holds (exactly that arm runs).  Proved for every
   valuation (`Sysc_prove`, the strong attempt second); a loop with a declared step (a trip
   clock) is not compared.

   A self-recursive unit declares its span as a formal its callers pass (`spans rv_span ns`,
   design 4.6).  It is checked by induction on a formal its self calls decrease: a closed form
   S of the formals is read off a self call (its span argument, the decreasing formals shifted
   back), and then
   - every call of the unit, its self calls included, passes S at its arguments;
   - every self call passes a value of the decreasing formal below the unit's own;
   - every end of the body, a self call ending at its time plus S at its arguments, is at most
     S at the formals.
   So at every rank the execution lasts at most S, which is what each caller passes.  S is a
   candidate only: the three checks decide. *)

type span_report = {
  mutable span_proved : int;
  mutable span_not_compared : int;
  mutable span_open : string list;
}

(* A bound written as a choice: summands weighted by the presence [X >= 1] (sum A) or by its
   complement [1 - X >= 1] (sum B), with X = B - A, is A when B > A and B otherwise: min(A, B).
   (How the .qec writes `min`; Linear_bounds.choice reads two summands, this any number.) *)
(* A sum of terms weighted by the two presences of one x0, [x0 >= 1] and [x0 = 0]: x0 and the
   two weights, a where x0 >= 1 and b where x0 = 0.  [deep]: a term is any product with one
   presence factor (`5*(k*p)`), not only `c*p`. *)
let presence_split ?(deep = false) (e : idx) : (idx * idx * idx) option =
  let rec summands e = match e with Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let classify t =
    let pres = function
      | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Some (x, false)
      | Sub (Lit 1, Sub (Lit 1, x)) -> Some (x, true)
      | _ -> None
    in
    let rec factors e = match e with Mul (a, b) -> factors a @ factors b | e -> [ e ] in
    if deep then
      match List.partition (fun f -> pres f <> None) (factors t) with
      | [ p ], rest ->
          Option.map
            (fun (x, s) -> (x, s, fold (List.fold_left (fun a f -> Mul (a, f)) (Lit 1) rest)))
            (pres p)
      | _ -> None
    else
      match t with
      | Mul (c, p) when pres p <> None -> Option.map (fun (x, s) -> (x, s, c)) (pres p)
      | Mul (p, c) when pres p <> None -> Option.map (fun (x, s) -> (x, s, c)) (pres p)
      | p -> Option.map (fun (x, s) -> (x, s, Lit 1)) (pres p)
  in
  let ts = List.map classify (summands (fold e)) in
  if List.exists Option.is_none ts then None
  else
    match List.map Option.get ts with
    | [] -> None
    | (x0, _, _) :: _ as ts ->
        if not (List.for_all (fun (x, _, _) -> ck x = ck x0) ts) then None
        else
          let sum s =
            List.fold_left (fun acc (_, s', c) -> if s' = s then fold (Add (acc, c)) else acc) (Lit 0) ts
          in
          Some (x0, sum true, sum false)

(* A minimum written with presences: a where b - a >= 1, else b. *)
let min_arms ?deep (e : idx) : (idx * idx) option =
  match presence_split ?deep e with
  | Some (x0, a, b) when Sysc_prove.equal x0 (Sub (b, a)) -> Some (a, b)
  | _ -> None

(* A maximum written with presences: a where a - b >= 1, else b. *)
let max_arms ?deep (e : idx) : (idx * idx) option =
  match presence_split ?deep e with
  | Some (x0, a, b) when Sysc_prove.equal x0 (Sub (a, b)) -> Some (a, b)
  | _ -> None

(* `lo <= v < hi` has no trip when an arm of hi (a minimum, or hi itself) is an arm of lo (a
   maximum, or lo itself): hi <= X <= lo.  Beverland2022's residue split leaves such loops.
   C6 reads it under `empty-ranges`. *)
let never_runs (lo : idx) (hi : idx) : bool =
  let arms f e = match (f e : (idx * idx) option) with Some (a, b) -> [ a; b ] | None -> [ fold e ] in
  let los = List.map ck (arms (max_arms ~deep:true) lo) in
  List.exists (fun x -> List.mem (ck x) los) (arms (min_arms ~deep:true) hi)

(* The end and the step as one template T at two arguments: the end reads the loop index only
   through one subterm J (end = T(J)), the step is T(K) for the K found where the step differs
   from T's argument, T never decreases in its argument (`nondecreasing`), and J <= K is proved;
   then end = T(J) <= T(K) = step (Lean `Monotone.nondecreasing_sound`, T's argument as the
   variable).  J is tried among the subterms of the end that read the index, largest first. *)
(* 0 / x and 0 mod x are 0 for every natural x (`NExpr.eval`: a / 0 = 0, a % 0 = a) *)
let rec zero_quotients (a : idx) : idx =
  match a with
  | Div (Lit 0, _) | Mod (Lit 0, _) -> Lit 0
  | Add (a1, a2) -> fold (Add (zero_quotients a1, zero_quotients a2))
  | Sub (a1, a2) -> fold (Sub (zero_quotients a1, zero_quotients a2))
  | Mul (a1, a2) -> fold (Mul (zero_quotients a1, zero_quotients a2))
  | Div (a1, a2) -> fold (Div (zero_quotients a1, zero_quotients a2))
  | Mod (a1, a2) -> fold (Mod (zero_quotients a1, zero_quotients a2))
  | _ -> a

(* An upper (lower) bound of an expression: each remainder `x % k` replaced by k - 1 (by 0) and
   each presence `1 - (1 - x)` by 1 (by 0), the sides swapped under the subtracted operand of a
   truncated subtraction, through the bodies of sums (a sum never decreases in its body) and the
   numerators of quotients. *)
let rec bound_mods ~(upper : bool) (e : idx) : idx =
  match e with
  | Mod (_, Lit k) when k >= 1 -> Lit (if upper then k - 1 else 0)
  | Sub (Lit 1, Sub (Lit 1, _)) -> Lit (if upper then 1 else 0)
  | Add (a, b) -> Add (bound_mods ~upper a, bound_mods ~upper b)
  | Mul (a, b) -> Mul (bound_mods ~upper a, bound_mods ~upper b)
  | Sub (a, b) -> Sub (bound_mods ~upper a, bound_mods ~upper:(not upper) b)
  | Div (a, (Lit _ as k)) -> Div (bound_mods ~upper a, k)
  | Sum (w, n, b) -> Sum (w, n, bound_mods ~upper b)
  | e -> e

(* a >= b when the direct proof fails: a's lower bound against b's upper bound (`bound_mods`),
   else by cases on the remainders `x % 2` outside sums (each 0 or 1, the same value on both
   sides; at most 3, 8 cases) *)
let geq_by_bounds (geq : idx -> idx -> bool) (a : idx) (b : idx) : bool =
  let a = fold a and b = fold b in
  (let a' = fold (bound_mods ~upper:false a) and b' = fold (bound_mods ~upper:true b) in
   (a' <> a || b' <> b) && geq a' b')
  ||
  let atoms = ref [] in
  let rec go (e : idx) =
    match e with
    | Mod (_, Lit 2) -> if not (List.mem e !atoms) then atoms := e :: !atoms
    | Add (x, y) | Sub (x, y) | Mul (x, y) | Div (x, y) | Mod (x, y) | Pow (x, y) ->
        go x;
        go y
    | _ -> ()
  in
  go a;
  go b;
  let ms = List.rev !atoms in
  let k = List.length ms in
  k >= 1 && k <= 3
  && List.for_all
       (fun mask ->
         let assign = List.mapi (fun i m -> (m, (mask lsr i) land 1)) ms in
         let put e = fold (Record_discipline.put_indicators assign e) in
         geq (put a) (put b))
       (List.init (1 lsl k) Fun.id)

let template_fit (v : string) (e : idx) (per : idx) (le_ : idx -> idx -> bool) : bool =
  let x = "rv_tmpl" in
  let rec subterms acc a =
    let acc = if Gexpr.mentions v a then a :: acc else acc in
    match a with
    | Add (a1, a2) | Sub (a1, a2) | Mul (a1, a2) | Div (a1, a2) | Mod (a1, a2) | Pow (a1, a2) ->
        subterms (subterms acc a1) a2
    | TableMax (_, a1) -> subterms acc a1
    | Sum (_, n1, b1) -> subterms (subterms acc n1) b1
    | _ -> acc
  in
  let rec size a =
    match a with
    | Add (a1, a2) | Sub (a1, a2) | Mul (a1, a2) | Div (a1, a2) | Mod (a1, a2) | Pow (a1, a2) ->
        1 + size a1 + size a2
    | TableMax (_, a1) -> 1 + size a1
    | Sum (_, n1, b1) -> 1 + size n1 + size b1
    | _ -> 1
  in
  let cands =
    List.sort_uniq
      (fun a b -> compare (size b, ck a) (size a, ck b))
      (List.filter (fun a -> (not (a == e)) && match a with Var _ -> false | _ -> true) (subterms [] e))
  in
  List.exists
    (fun j ->
      let rec put a =
        if Gexpr.equal_shared a j then Var x
        else
          match a with
          | Add (a1, a2) -> Add (put a1, put a2)
          | Sub (a1, a2) -> Sub (put a1, put a2)
          | Mul (a1, a2) -> Mul (put a1, put a2)
          | Div (a1, a2) -> Div (put a1, put a2)
          | Mod (a1, a2) -> Mod (put a1, put a2)
          | Pow (a1, a2) -> Pow (put a1, put a2)
          | TableMax (n, a1) -> TableMax (n, put a1)
          | Sum (w, n1, b1) -> Sum (w, put n1, put b1)
          | _ -> a
      in
      let t = put e in
      let tr = Sys.getenv_opt "SYSC_TEMPLATE_TRACE" = Some "1" in
      if tr then
        Printf.eprintf "[tmpl] J=%s: T reads v %b, nondecreasing %b\n%!" (pp j) (Gexpr.mentions v t)
          (nondecreasing x t);
      (not (Gexpr.mentions v t))
      && nondecreasing x t
      &&
      (* K: what the step has where T has its argument, the same at every place *)
      let k = ref None and ok = ref true in
      let rec walk a b =
        if !ok then
          match (a, b) with
          | Var y, _ when y = x -> (
              match !k with
              | None -> k := Some b
              | Some k0 -> if not (Gexpr.equal_shared k0 b) then ok := false)
          | Add (a1, a2), Add (b1, b2)
          | Sub (a1, a2), Sub (b1, b2)
          | Mul (a1, a2), Mul (b1, b2)
          | Div (a1, a2), Div (b1, b2)
          | Mod (a1, a2), Mod (b1, b2)
          | Pow (a1, a2), Pow (b1, b2) ->
              walk a1 b1;
              walk a2 b2
          | TableMax (n, a1), TableMax (m, b1) when n = m -> walk a1 b1
          | Sum (w, n1, b1), Sum (w', n2, b2) when w = w' ->
              walk n1 n2;
              walk b1 b2
          | _ -> if not (Gexpr.equal_shared a b) then ok := false
      in
      walk t per;
      if tr then
        Printf.eprintf "[tmpl]   step matches %b, K=%s\n%!" !ok (match !k with Some k -> pp k | None -> "-");
      !ok
      &&
      match !k with
      | Some k ->
          (not (Gexpr.mentions v k))
          &&
          let r = le_ j (zero_quotients k) in
          if tr then Printf.eprintf "[tmpl]   J <= K %b\n%!" r;
          r
      | None -> false)
    (List.filteri (fun i _ -> i < 24) cands)

let span_formal = "rv_span"

(* SYSC_SPAN_TRACE=<unit> (or `*`): each obligation of that unit and why a scope is not compared *)
let span_tracing (name : string) =
  match Sys.getenv_opt "SYSC_SPAN_TRACE" with Some u -> u = name || u = "*" | None -> false

(* `point-ends`: C6 compares an end and a span that are closed at --point by their values (sums and the listing's
   tables read).  `closed-spans` does this too, but it also packs every call whose span is closed, which on a Σ-heavy
   program costs gigabytes; this option changes no schedule.  It proves the span at the point alone, as `with_point`
   does for the rest of C6. *)
let point_ends = ref false

let closed_at_point (e : idx) (span : idx) : bool =
  let saved = !Sysc_ir.closed_spans in
  Sysc_ir.closed_spans := true;
  let r =
    Fun.protect
      ~finally:(fun () -> Sysc_ir.closed_spans := saved)
      (fun () -> match (closed_value e, closed_value span) with Some x, Some y -> x <= y | _ -> false)
  in
  r

let c6_span ~(dur : S.op -> idx) ~(span_of : string -> idx list -> idx option)
    ?(at_call : string -> idx list -> Sysc_prove.ctx -> unit = fun _ _ _ -> ()) ?(check_ends = true)
    (rep : span_report) (name : string) (span : idx) (body : S.prog) : unit =
  let c0 = Sysc_prove.empty () in
  let ctx = ref c0 in
  (* inside an arm where a variable x >= 1, x is read as x + 1 over the naturals (the same
     valuations), so that `x - 1` is exact and `2^(x - 1)` a power the prover relates to 2^x;
     where x <= 0, x is 0 *)
  let shifted : (string * idx) list ref = ref [] in
  (* the dispatch arms around a statement, innermost first: they fix its context and its shifts *)
  let arms_in : (idx * int) list ref = ref [] in
  (* the arms' facts as expressions `a >= b`, for `point-checks` *)
  let src : (idx * idx) list ref = ref [] in
  let holds (k : unit -> bool) =
    k ()
    ||
    (Sysc_prove.strong := true;
     Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) k)
  in
  (* `point-checks`: [f sub c] with the unit's names of one value at the point replaced by [sub] and
     the arms' facts and [extra] rewritten by it in the context [c] (Sysc.compile_once sets the
     environments, as for C5) *)
  let at_point = !point_env name in
  let with_point (extra : (idx * idx) list) (f : (idx -> idx) -> Sysc_prove.ctx -> bool) : bool =
    match at_point with
    | None -> false
    | Some env ->
        let sub, ranged = point_subst env in
        (* a value that leaves the native integers at the point (a long loop's count times its period) is not
           proved there, not a failed compile *)
        let r =
          try f sub (ctx_of_facts (List.map (fun (a, b) -> (sub a, sub b)) (extra @ !src) @ ranged))
          with Gexpr.Refused _ -> false
        in
        if r then incr c6_point_proved;
        r
  in
  (* the end by its value at every call, where the arms around it are taken *)
  let within_at_every_call (e : idx) (span : idx) : bool =
    let arms = !arms_in and at = Table_numbers.value in
    let r =
      Point_instances.every name ~reads:(e :: span :: List.map fst arms) (fun values ->
          List.exists (fun (sel, n) -> at values sel <> n) arms || at values e <= at values span)
    in
    if r then incr c6_point_proved;
    r
  in
  let with_arm (sel : idx) (n : int) (k : unit -> 'a) : 'a =
    let saved = !ctx and saved_arms = !arms_in and saved_src = !src in
    src :=
      [ (sel, Lit n); (Lit n, sel) ]
      @ (match (fold sel, n) with
        | Sub (Lit 1, Sub (Lit 1, x)), 1 -> [ (x, Lit 1) ]
        | Sub (Lit 1, Sub (Lit 1, x)), 0 -> [ (Lit 0, x) ]
        | _ -> [])
      @ saved_src;
    let p = Sysc_prove.psub (Sysc_prove.poly c0 sel) (Sysc_prove.pconst n) in
    let c = Sysc_prove.extend (Sysc_prove.extend saved p) (Sysc_prove.pneg p) in
    (* a presence `1 - (1 - x)` (how the `.qec` writes x >= 1): arm 1 gives x >= 1, arm 0 x <= 0 *)
    let c =
      match (fold sel, n) with
      | Sub (Lit 1, Sub (Lit 1, x)), 1 ->
          Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.pconst 1))
      | Sub (Lit 1, Sub (Lit 1, x)), 0 -> Sysc_prove.extend c (Sysc_prove.pneg (Sysc_prove.poly c0 x))
      | _ -> c
    in
    let saved_shift = !shifted in
    (match (fold sel, n) with
    | Sub (Lit 1, Sub (Lit 1, Var x)), 1 when not (List.mem_assoc x !shifted) ->
        shifted := (x, Add (Var x, Lit 1)) :: !shifted
    | Sub (Lit 1, Sub (Lit 1, Var x)), 0 when not (List.mem_assoc x !shifted) ->
        shifted := (x, Lit 0) :: !shifted
    | _ -> ());
    ctx := c;
    arms_in := (sel, n) :: saved_arms;
    Fun.protect
      ~finally:(fun () ->
        ctx := saved;
        shifted := saved_shift;
        arms_in := saved_arms;
        src := saved_src)
      k
  in
  (* the survey below reads the ends once more: it says nothing *)
  let surveying = ref false in
  let trace m = if span_tracing name && not !surveying then Printf.eprintf "[span] %s: %s\n%!" name m in
  (* the trip clocks met while the ends of a scope are taken: each trip must fit its step *)
  let fits : (string * idx * idx * idx * idx * S.prog * idx list * string list) list ref = ref [] in
  let rec ends (binders : string list) (p : S.prog) : idx list option =
    let free e = not (List.exists (fun b -> List.mem b binders) (Sysc_ir.expr_vars e)) in
    let join a b = match (a, b) with Some x, Some y -> Some (x @ y) | _ -> None in
    match p with
    | S.Skip -> Some []
    (* a time that reads an enclosing loop's index (a trip whose statements follow a variable
       length one) is bounded by that loop, over its range, with every other end *)
    | S.Op o -> Some [ fold (Add (o.S.at, dur o)) ]
    | S.Seq _ -> List.fold_left (fun acc it -> join acc (ends binders it)) (Some []) (s_items p)
    (* a loop that never runs ends nothing *)
    | S.ForRange (_, lo, hi, _, _) when !empty_ranges && never_runs lo hi -> Some []
    (* `empty-ranges`: a loop of one trip at most is its body at its only index, each end weighted
       by the trip count (0 or 1); a loop inside it whose period read the index is then compared
       (Beverland2022's tail multiplication, `for t1 < numMults % 2`) *)
    | S.ForRange (v, lo, hi, _, b) when !empty_ranges && Sysc_ir.at_most_one lo hi && free lo ->
        let count = fold (Sub (hi, lo)) in
        Option.map
          (List.map (fun e -> fold (Mul (count, e))))
          (ends binders (S.map_indices (fun e -> fold (subst_idx [ (v, lo) ] e)) b))
    | S.ForRange (v, lo, hi, per, b) -> (
        (* one trip at most: the period plays no part *)
        let per = if Sysc_ir.at_most_one lo hi then Lit 0 else per in
        if S.declared_step v per && free lo && free hi then
          (* a declared trip clock: trip v's times are offset by the sum C(v) of the steps before
             it.  With every trip ending by B + its step, for a base B free of v, trip v ends by
             B + C(v + 1), so the loop ends by B + the sum of all its steps; B is the time its
             body starts at (a loop after other work starts there), any B being sound.  A trip's
             times may depend on v (they follow the trip's own variable-length statements): only
             the fit, which holds lo <= v <= hi - 1, reads them *)
          match ends binders b with
          | Some l -> (
              let rec first_start (p : S.prog) : idx option =
                match p with
                | S.Op o -> Some o.S.at
                | S.Call (_, _, at) -> Some at
                | S.Seq _ -> (
                    match List.filter (fun x -> x <> S.Skip) (s_items p) with
                    | x :: _ -> first_start x
                    | [] -> None)
                | S.ForRange (_, _, _, _, x) | S.Guard (_, x) | S.GuardNot (_, x) -> first_start x
                | _ -> None
              in
              let base =
                match first_start b with
                | Some t when free t && not (List.mem v (Sysc_ir.expr_vars t)) -> fold t
                | _ -> Lit 0
              in
              fits := (v, lo, hi, per, base, b, l, binders) :: !fits;
              let u = Printf.sprintf "rv_spanstep%d" (List.length binders) in
              (* a telescoping step (`dyadic-clocks`), summed over lo <= v < hi (Lean Spans.telescope):
                  - P(v) - P(v + 1), P never increasing in v: P(lo) - P(hi), each difference exact;
                  - F(v) - G(v) with G never decreasing, F(v) = G(v + 1) where a trip follows
                    (lo <= v <= hi - 2) and F >= G on the range: at most F(hi - 1) - G(lo) (equal
                    for a loop with a trip; an empty loop sums to 0);
                  - a part free of v: (hi - lo) times it *)
              let free_v e = not (List.mem v (Sysc_ir.expr_vars e)) in
              let at x e = fold (Gexpr.subst_idx [ (v, x) ] e) in
              let rec telescope (e : idx) : idx option =
                if free_v e then Some (Mul (Sub (hi, lo), e))
                else
                  match e with
                  | Add (a, c) -> (
                      match (telescope a, telescope c) with Some x, Some y -> Some (Add (x, y)) | _ -> None)
                  | Mul (c, a) when free_v c -> Option.map (fun x -> Mul (c, x)) (telescope a)
                  | Mul (a, c) when free_v c -> Option.map (fun x -> Mul (c, x)) (telescope a)
                  | Sub (p, q) ->
                      let next x = at (Add (Var v, Lit 1)) x in
                      if Loop_clocks.mono false v p && same (fold q) (next p) then
                        Some (Sub (at lo p, at hi p))
                      else if Loop_clocks.mono true v q then begin
                        (* the two side conditions, with the dyadic facts, their quotients named *)
                        let pv = Sysc_prove.poly c0 (Var v) in
                        let lower = Sysc_prove.extend !ctx (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)) in
                        let upto k =
                          Sysc_prove.extend lower
                            (Sysc_prove.psub
                               (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv)
                               (Sysc_prove.pconst k))
                        in
                        let proved c (rel : [ `Eq | `Ge ]) x y =
                          let equal a d = holds (fun () -> Sysc_prove.equal ~ctx:c a d) in
                          let facts = Loop_clocks.dyadic_facts ~equal [ x; y ] in
                          let abs =
                            Loop_clocks.dyadic_abstract
                              (x :: y :: List.concat_map (fun (a, d) -> [ a; d ]) facts)
                          in
                          let c =
                            List.fold_left
                              (fun c (a, d) ->
                                Sysc_prove.extend c
                                  (Sysc_prove.psub (Sysc_prove.poly c0 (abs a)) (Sysc_prove.poly c0 (abs d))))
                              c facts
                          in
                          holds (fun () ->
                              match rel with
                              | `Eq -> Sysc_prove.equal ~ctx:c (abs x) (abs y)
                              | `Ge -> Sysc_prove.geq ~ctx:c (abs x) (abs y))
                        in
                        if proved (upto 2) `Eq (fold p) (next q) && proved (upto 1) `Ge (fold p) (fold q) then
                          Some (Sub (at (Sub (hi, Lit 1)) p, at lo q))
                        else None
                      end
                      else None
                  | _ -> None
              in
              match telescope (fold per) with
              | Some closed -> Some [ fold (Add (base, closed)) ]
              | None ->
                  Some
                    [ fold (Add (base, Sum (u, Sub (hi, lo), Gexpr.subst_idx [ (v, Add (lo, Var u)) ] per))) ]
              )
          | None -> None
        else if S.declared_step v per || not (free per) then (
          trace ("a loop over " ^ v ^ " with a moving period");
          None)
        else
          match ends (v :: binders) b with
          | Some l ->
              (* the trip count, or an upper bound of it: a minimum in the bound is at most its
                shorter arm (as P6 bounds a period), so a count like min(g, u + 1) stays
                bounded by g when an enclosing loop over u is bounded *)
              let count =
                match min_arms hi with
                | Some (a, b) ->
                    (* an arm free of the enclosing indices, so that their loops bound it *)
                    let free_of e = not (List.exists (fun x -> List.mem x binders) (Sysc_ir.expr_vars e)) in
                    if free_of a then fold (Sub (a, lo))
                    else if free_of b then fold (Sub (b, lo))
                    else Span_bounds.count_bound lo hi
                | None -> Span_bounds.count_bound lo hi
              in
              let some = Sub (Lit 1, Sub (Lit 1, count)) in
              let tail = Mul (Sub (count, Lit 1), per) in
              (* an end that still depends on the index (an inner loop's trip count) is bounded
                over the range, as P5 bounds a trip's width; an empty loop ends nothing *)
              let bounded e =
                if not (List.mem v (Sysc_ir.expr_vars e)) then Some e
                else
                  (* a presence `1 - (1 - x)` or a remainder `x % k` of the index, where a larger
                  value only makes the end later (not under the subtracted side of a truncated
                  subtraction), is at most 1 or k - 1; on the subtracted side, at least 0 *)
                  let mentions_v e = List.mem v (Sysc_ir.expr_vars e) in
                  let rec up pos e =
                    match e with
                    (* a minimum written with presences is at most an arm free of the index *)
                    | Add _
                      when pos && mentions_v e
                           &&
                           match min_arms e with
                           | Some (a, b) -> (not (mentions_v a)) || not (mentions_v b)
                           | None -> false -> (
                        match min_arms e with Some (a, b) -> if not (mentions_v a) then a else b | None -> e)
                    | Sub (Lit 1, Sub (Lit 1, x)) when List.mem v (Sysc_ir.expr_vars x) -> (
                        if
                          (* at most the presence of x's largest value over the range (an inner loop
                        empty at every trip stays empty), else 1 *)
                          not pos
                        then Lit 0
                        else
                          match Gexpr.bound_over ~v ~lo ~hi x with
                          | Some b when not (List.mem v (Sysc_ir.expr_vars b)) -> Sub (Lit 1, Sub (Lit 1, b))
                          | _ -> Lit 1)
                    | Mod (x, Lit k) when k > 0 && List.mem v (Sysc_ir.expr_vars x) ->
                        Lit (if pos then k - 1 else 0)
                    | Add (a, b) -> Add (up pos a, up pos b)
                    | Mul (a, b) -> Mul (up pos a, up pos b)
                    | Sub (a, b) -> Sub (up pos a, up (not pos) b)
                    | e -> e
                  in
                  let e = fold (up true e) in
                  if not (List.mem v (Sysc_ir.expr_vars e)) then Some e
                  else
                    match Gexpr.bound_over ~v ~lo ~hi e with
                    | Some b when not (List.mem v (Sysc_ir.expr_vars b)) -> Some (fold b)
                    | _ ->
                        if span_tracing name && not !surveying then
                          Printf.eprintf "[span] %s: an end not bounded over %s: %s\n%!" name v (pp e);
                        None
              in
              let bounded e =
                match Table_numbers.longest_trip v lo hi e with
                | Some longest -> Some longest
                | None -> Option.map Table_numbers.settle (bounded e)
              in
              let l = List.map bounded l in
              if List.exists (fun x -> x = None) l then None
              else Some (List.map (fun e -> fold (Mul (some, Add (Option.get e, tail)))) l)
          | None -> None)
    | S.Guard (_, b) | S.GuardNot (_, b) -> ends binders b
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> join acc (ends binders b)) (Some []) arms
    | S.Call (n, args, at) -> (
        match span_of n args with
        | Some s -> Some [ fold (Add (at, s)) ]
        | None ->
            trace ("a call of " ^ n ^ " without a span");
            None)
  in
  let rec calls (p : S.prog) =
    match p with
    | S.Call (n, args, _) -> at_call n args !ctx
    | S.Seq _ -> List.iter calls (s_items p)
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> calls b
    | S.Case (sel, arms) -> List.iter (fun (n, b) -> with_arm sel n (fun () -> calls b)) arms
    | _ -> ()
  in
  calls body;
  if check_ends then begin
    (* The ends of a unit are few forms at many literals: the times of a body are sums over one
     base, and its scopes follow one another (GidneyEkera2021's unary lookup: 2,091 ends, 786
     after the grouping of a scope, 48 forms).  Two ends of one form (`exact_of`: the same terms)
     differ by a literal at every valuation, so the largest of a form within the span puts every
     end of that form within it, whatever scope it is in, when both stand under the same arms
     (the same context and shifts).  [largest]: per arms and form, the largest end of the unit,
     read before any is compared; [within]: whether it was proved within the span, asked once.
     A group takes that verdict only when its own largest literal is at most the surveyed one
     (it is, the survey having read the same ends: the test keeps the rule's soundness here and
     not in that). *)
    let largest : ((idx * int) list * (string * int) list, int * idx) Hashtbl.t = Hashtbl.create 64 in
    let within : ((idx * int) list * (string * int) list, bool) Hashtbl.t = Hashtbl.create 64 in
    let read e = if !shifted = [] then e else fold (Gexpr.subst_idx !shifted e) in
    (* back from `x + 1` to x, for a comparison at the values that the formals have *)
    let unread e =
      match List.filter_map (function x, Add _ -> Some (x, Sub (Var x, Lit 1)) | _ -> None) !shifted with
      | [] -> e
      | back -> fold (Gexpr.subst_idx back e)
    in
    let form e =
      let terms, c = exact_of e in
      (List.sort compare terms, c)
    in
    let rec survey (binders : string list) (p : S.prog) =
      match p with
      | S.Seq _ -> List.iter (survey binders) (s_items p)
      | S.Case (sel, arms) -> List.iter (fun (n, b) -> with_arm sel n (fun () -> survey binders b)) arms
      | _ -> (
          match ends binders p with
          | Some l ->
              List.iter
                (fun e ->
                  let e = read e in
                  let k, c = form e in
                  match Hashtbl.find_opt largest (!arms_in, k) with
                  | Some (top, _) when top >= c -> ()
                  | _ -> Hashtbl.replace largest (!arms_in, k) (c, e))
                l
          | None -> ())
    in
    surveying := true;
    Fun.protect
      ~finally:(fun () ->
        surveying := false;
        fits := [])
      (fun () -> survey [] body);
    (* scope by scope, so that one loop that is not compared leaves the rest compared; a
     dispatch arm by arm, under its fact *)
    let rec go (binders : string list) (p : S.prog) =
      match p with
      | S.Seq _ -> List.iter (go binders) (s_items p)
      | S.Case (sel, arms) -> List.iter (fun (n, b) -> with_arm sel n (fun () -> go binders b)) arms
      | _ -> (
          fits := [];
          match ends binders p with
          | Some l ->
              (* every trip of a clocked loop within its step: by the listing tables when the
               body dispatches on a table read at the step's own position (each arm's end
               literal), else by the prover with lo <= v <= hi - 1 *)
              List.iter
                (fun (v, lo, hi, per, base, b, l, bs) ->
                  let table_rule =
                    match (fold per, List.filter (fun x -> x <> S.Skip) (s_items b), fold base) with
                    | Arr (t, pos), [ S.Case (Arr (c, pos'), arms) ], Lit b0
                      when fold pos = fold pos'
                           && Hashtbl.mem S.listing_tables t && Hashtbl.mem S.listing_tables c ->
                        let arm_end (_, ab) =
                          match ends (v :: bs) ab with
                          | Some es ->
                              List.fold_left
                                (fun acc e ->
                                  match (acc, fold e) with Some m, Lit k -> Some (max m k) | _ -> None)
                                (Some 0) es
                          | None -> None
                        in
                        let ae = List.map (fun (n, ab) -> (n, arm_end (n, ab))) arms in
                        if List.exists (fun (_, x) -> x = None) ae then None
                        else begin
                          let steps = Hashtbl.find S.listing_tables t
                          and codes = Hashtbl.find S.listing_tables c in
                          let bad = ref None in
                          Array.iteri
                            (fun i code ->
                              let need = match List.assoc_opt code ae with Some (Some k) -> k | _ -> 0 in
                              if !bad = None && (i >= Array.length steps || b0 + steps.(i) < need) then
                                bad := Some i)
                            codes;
                          Some !bad
                        end
                    | _ -> None
                  in
                  if span_tracing name then
                    Printf.eprintf "[span] %s: trip clock over %s: %s\n%!" name v
                      (match table_rule with
                      | Some None -> "fits by the tables"
                      | Some (Some i) -> Printf.sprintf "table position %d too short" i
                      | None -> Printf.sprintf "%d trip ends against the step" (List.length l));
                  (* serial by fit (C6 trips reads it): the fit below proved, and every start of the
                 body at or after the base *)
                  let open0 = List.length rep.span_open in
                  let rec starts (p : S.prog) : idx list =
                    match p with
                    | S.Op o -> [ o.S.at ]
                    | S.Call (_, _, at) -> [ at ]
                    | S.Seq _ -> List.concat_map starts (s_items p)
                    | S.ForRange (_, _, _, _, x) | S.Guard (_, x) | S.GuardNot (_, x) -> starts x
                    | S.Case (_, arms) -> List.concat_map (fun (_, x) -> starts x) arms
                    | S.Skip -> []
                  in
                  let after_base () =
                    match fold base with
                    | Lit 0 -> true
                    | bs0 ->
                        List.for_all
                          (fun t ->
                            holds (fun () -> Sysc_prove.geq ~ctx:!ctx (fold t) bs0)
                            (* `point-checks`: at the parameter point, over lo <= v <= hi - 1 *)
                            || with_point
                                 [ (Var v, lo); (hi, Add (Var v, Lit 1)) ]
                                 (fun sub c ->
                                   holds (fun () -> Sysc_prove.geq ~ctx:c (sub (fold t)) (sub bs0))))
                          (starts b)
                  in
                  Fun.protect ~finally:(fun () ->
                      if span_tracing name then
                        Printf.eprintf
                          "[span] %s: serial by fit, loop over %s every %s: fit %b, starts after the base %b\n\
                           %!"
                          name v
                          (pp (fold per))
                          (List.length rep.span_open = open0)
                          (after_base ());
                      if List.length rep.span_open = open0 && after_base () then begin
                        let key = (name, v, pp (fold per)) in
                        Hashtbl.replace serial_fits key
                          (1 + Option.value ~default:0 (Hashtbl.find_opt serial_fits key))
                      end)
                  @@ fun () ->
                  match table_rule with
                  | Some None -> rep.span_proved <- rep.span_proved + 1
                  | Some (Some i) ->
                      rep.span_open <-
                        Printf.sprintf
                          "%s: the trip clock of the loop over `%s` is below a trip's end at table position \
                           %d"
                          name v i
                        :: rep.span_open
                  | None ->
                      let saved = !ctx in
                      let pv = Sysc_prove.poly c0 (Var v) in
                      ctx :=
                        Sysc_prove.extend
                          (Sysc_prove.extend saved (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
                          (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1));
                      Fun.protect
                        ~finally:(fun () -> ctx := saved)
                        (fun () ->
                          let per = fold (Add (base, per)) in
                          (* the facts between the dyadic quotients of the step and the ends
                       (`Loop_clocks.dyadic_facts`), their side conditions decided on the range *)
                          let dy_facts =
                            let equal a c = holds (fun () -> Sysc_prove.equal ~ctx:!ctx a c) in
                            Loop_clocks.dyadic_facts ~equal (per :: l)
                          in
                          (* the quotients named by fresh variables, in the step, the ends and the facts *)
                          let abs =
                            Loop_clocks.dyadic_abstract
                              ((per :: l) @ List.concat_map (fun (x, y) -> [ x; y ]) dy_facts)
                          in
                          List.iter
                            (fun (x, y) ->
                              ctx :=
                                Sysc_prove.extend !ctx
                                  (Sysc_prove.psub (Sysc_prove.poly c0 (abs x)) (Sysc_prove.poly c0 (abs y))))
                            dy_facts;
                          List.iter
                            (fun e ->
                              k6_where := Printf.sprintf "spans %s: a trip of the loop over %s" name v;
                              let ok =
                                holds (fun () -> Sysc_prove.geq ~ctx:!ctx per e)
                                (* with no context at all: a bound that holds everywhere holds on the
                           range, and the range's facts can make the prover split too deep *)
                                || holds (fun () -> Sysc_prove.geq per e)
                                || dy_facts <> []
                                   && holds (fun () -> Sysc_prove.geq ~ctx:!ctx (abs per) (abs e))
                                (* an end that never decreases in the loop index is at most its value at
                           the last trip, `hi - 1` (the context holds `lo <= v < hi`) *)
                                || nondecreasing v e
                                   && (not (Gexpr.mentions v hi))
                                   && holds (fun () ->
                                          Sysc_prove.geq ~ctx:!ctx per
                                            (fold (Gexpr.subst_idx [ (v, Sub (hi, Lit 1)) ] e)))
                                || template_fit v (fold e) per (fun j k ->
                                       holds (fun () -> Sysc_prove.geq ~ctx:!ctx k j))
                                || geq_by_bounds
                                     (fun x y -> holds (fun () -> Sysc_prove.geq ~ctx:!ctx x y))
                                     per e
                                (* `point-checks`: at the parameter point, over lo <= v <= hi - 1 *)
                                || with_point
                                     [ (Var v, lo); (hi, Add (Var v, Lit 1)) ]
                                     (fun sub c ->
                                       holds (fun () -> Sysc_prove.geq ~ctx:c (sub per) (sub e))
                                       ||
                                       match remainders_at_most (sub e) with
                                       | Some top -> holds (fun () -> Sysc_prove.geq ~ctx:c (sub per) top)
                                       | None -> false)
                                || Table_numbers.at_every_trip v lo hi (fun at ->
                                       holds (fun () -> Sysc_prove.geq ~ctx:!ctx (at per) (at e)))
                              in
                              if span_tracing name then
                                Printf.eprintf "[span] %s: trip of %s: %s <= step %s: %b\n%!" name v
                                  (pp (fold e))
                                  (pp (fold per))
                                  ok;
                              (* a goal not proved: a sampled valuation where the end exceeds the step, if any *)
                              if span_tracing name && not ok then
                                Printf.eprintf "[span]   sampled violation: %s\n%!"
                                  (match Sysc_prove.sample_violation per e with
                                  | None -> "none"
                                  | Some m -> m);
                              if ok then rep.span_proved <- rep.span_proved + 1
                              else
                                rep.span_open <-
                                  Printf.sprintf
                                    "%s: a trip of the loop over `%s` ends at %s, not proved within its step \
                                     %s"
                                    name v
                                    (pp (fold e))
                                    (pp (fold per))
                                  :: rep.span_open)
                            l))
                !fits;
              let span = read span in
              let check_end e =
                let c = if !shifted = [] then !ctx else c0 in
                let attempt c e =
                  (c == c0 && Polynomial_forms.geq span e)
                  || (match (closed_value e, closed_value span) with Some x, Some y -> x <= y | _ -> false)
                  || holds (fun () -> if c == c0 then Sysc_prove.geq span e else Sysc_prove.geq ~ctx:c span e)
                in
                (* p * x with p = [y >= 1] is 0 where y = 0 and x elsewhere: x within the span under
                 the fact y >= 1, when the prover splits too deep with the presence inside *)
                let rec strip facts e =
                  match e with
                  | Mul (Sub (Lit 1, Sub (Lit 1, y)), x) | Mul (x, Sub (Lit 1, Sub (Lit 1, y))) ->
                      strip (y :: facts) x
                  | e -> (facts, e)
                in
                let ok =
                  attempt c e
                  || (match strip [] (fold e) with
                     | [], _ -> false
                     | ys, x ->
                         attempt c x
                         ||
                         let vars = List.filter_map (function Var y -> Some y | _ -> None) ys in
                         (* y >= 1 for a variable y: y read as y + 1 (the same valuations) *)
                         let sh = List.map (fun y -> (y, Add (Var y, Lit 1))) vars in
                         let x' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sh x))
                         and span' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sh span)) in
                         let c' =
                           List.fold_left
                             (fun c y ->
                               match y with
                               | Var _ -> c
                               | y ->
                                   Sysc_prove.extend c
                                     (Sysc_prove.psub (Sysc_prove.poly c0 y) (Sysc_prove.pconst 1)))
                             c ys
                         in
                         (c' == c0 && Polynomial_forms.geq span' x')
                         || holds (fun () -> Sysc_prove.geq ~ctx:c' span' x'))
                  ||
                  (* a case split on the variables under presences, y = 0 or y >= 1 (read as
                             y + 1): exhaustive over the naturals, and each `y - 1` exact in its case *)
                  let rec pvars acc e =
                    match e with
                    | Sub (Lit 1, Sub (Lit 1, Var y)) -> if List.mem y acc then acc else y :: acc
                    | Add (a, b) | Mul (a, b) | Sub (a, b) -> pvars (pvars acc a) b
                    | _ -> acc
                  in
                  let ys = List.filteri (fun i _ -> i < 3) (List.rev (pvars [] (fold e))) in
                  ys <> []
                  &&
                  let rec cases sub = function
                    | [] ->
                        let e' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sub e))
                        and span' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sub span)) in
                        (c == c0 && Polynomial_forms.geq span' e')
                        || holds (fun () ->
                               if c == c0 then Sysc_prove.geq span' e' else Sysc_prove.geq ~ctx:c span' e')
                    | y :: rest ->
                        cases ((y, Lit 0) :: sub) rest && cases ((y, Add (Var y, Lit 1)) :: sub) rest
                  in
                  cases [] ys
                in
                if span_tracing name then
                  Printf.eprintf "[span] %s: %s <= %s: %b\n%!" name (pp (fold e)) (pp (fold span)) ok;
                ok
              in
              (* ends that differ by a literal at every valuation: the largest within the span puts
               every other within it: the unit's largest of the form (`largest`), else the
               scope's; an end of a group whose largest is not proved is compared on its own, as
               before *)
              let ends = List.map (fun e -> Table_numbers.settle (read e)) l in
              k6_where := Printf.sprintf "spans %s: %d ends against the span" name (List.length ends);
              let groups = Hashtbl.create 16 and order = ref [] in
              List.iter
                (fun e ->
                  let k, c = form e in
                  match Hashtbl.find_opt groups k with
                  | None ->
                      Hashtbl.replace groups k (c, e, [ e ]);
                      order := k :: !order
                  | Some (c0, e0, members) ->
                      Hashtbl.replace groups k
                        (if c > c0 then (c, e, e :: members) else (c0, e0, e :: members)))
                ends;
              let under_largest k c =
                match Hashtbl.find_opt largest (!arms_in, k) with
                | Some (most, e) when most >= c -> (
                    match Hashtbl.find_opt within (!arms_in, k) with
                    | Some r -> r
                    | None ->
                        let r = check_end e in
                        Hashtbl.replace within (!arms_in, k) r;
                        r)
                | _ -> false
              in
              List.iter
                (fun k ->
                  let c, top, members = Hashtbl.find groups k in
                  let members = List.rev members in
                  if under_largest k c || (List.length members > 1 && check_end top) then
                    rep.span_proved <- rep.span_proved + List.length members
                  else
                    List.iter
                      (fun e ->
                        if
                          check_end e
                          || with_point [] (fun sub c ->
                                 let sub e = sub (unread e) in
                                 holds (fun () -> Sysc_prove.geq ~ctx:c (sub span) (sub e))
                                 || (match remainders_at_most (sub e) with
                                    | Some top -> holds (fun () -> Sysc_prove.geq ~ctx:c (sub span) top)
                                    | None -> false)
                                 || (!point_ends && closed_at_point (sub e) (sub span)))
                          || within_at_every_call (unread e) (unread span)
                        then rep.span_proved <- rep.span_proved + 1
                        else
                          rep.span_open <-
                            Printf.sprintf
                              "%s: an operation ending at %s is not proved within the declared span %s" name
                              (pp (fold e))
                              (pp (fold span))
                            :: rep.span_open)
                      members)
                (List.rev !order)
          | None ->
              if span_tracing name then
                Printf.eprintf "[span] %s: not compared: %s\n%!" name
                  (match p with
                  | S.ForRange (v, lo, hi, per, _) ->
                      Printf.sprintf "for %s <= %s < %s every %s" (pp lo) v (pp hi) (pp per)
                  | S.Op o -> "operation at " ^ pp o.S.at
                  | S.Call (n, _, at) -> Printf.sprintf "call %s at %s" n (pp at)
                  | _ -> "a guard or dispatch");
              rep.span_not_compared <- rep.span_not_compared + 1)
    in
    go [] body
  end

(* Every unit of a listing.  For a self-recursive unit (its last formal its span), the
   closed form of the comment above. *)
let c6_spans ~(dur : S.op -> idx) ?(only : string list option) ?(program : S.prog option) (rep : span_report)
    (gadgets : S.gadget list) : unit =
  let by_name = Hashtbl.create 64 in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace by_name g.S.gname g) gadgets;
  let rec self_calls name (p : S.prog) =
    match p with
    | S.Call (n, args, _) when n = name -> [ args ]
    | S.Seq _ -> List.concat_map (self_calls name) (s_items p)
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> self_calls name b
    | S.Case (_, arms) -> List.concat_map (fun (_, b) -> self_calls name b) arms
    | _ -> []
  in
  let last l = List.nth l (List.length l - 1) in
  (* the closed form and the decreasing formals of a recursive unit; None when no self call
     reads as `f - k` for a formal f, or when the unit declares its span otherwise *)
  let closed : (string, (idx * string list) option) Hashtbl.t = Hashtbl.create 8 in
  List.iter
    (fun (g : S.gadget) ->
      let fs = g.S.gformals in
      if fs <> [] && last fs = span_formal && g.S.gspan = Var span_formal then
        Hashtbl.replace closed g.S.gname
          (match self_calls g.S.gname g.S.gbody with
          | args :: _ when List.length args = List.length fs ->
              let shifts =
                List.filter_map
                  (fun (f, a) ->
                    match fold a with Sub (Var f', Lit k) when f' = f && k > 0 -> Some (f, k) | _ -> None)
                  (List.combine fs args)
              in
              if shifts = [] then None
              else
                let back = List.map (fun (f, k) -> (f, Add (Var f, Lit k))) shifts in
                Some (fold (Gexpr.subst_idx back (last args)), List.map fst shifts)
          | _ -> None))
    gadgets;
  let s_at name args =
    match (Hashtbl.find_opt closed name, Hashtbl.find_opt by_name name) with
    | Some (Some (s, _)), Some g when List.length g.S.gformals = List.length args ->
        Some (fold (Gexpr.subst_idx (List.combine g.S.gformals args) s))
    | _ -> None
  in
  let holds (k : unit -> bool) =
    k ()
    ||
    (Sysc_prove.strong := true;
     Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) k)
  in
  (* the program has no declared span: only the span arguments of its calls are checked *)
  let program_unit =
    match program with
    | Some body when match only with None -> true | Some l -> List.mem "program" l -> [ ("program", body) ]
    | _ -> []
  in
  let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1" in
  List.iter
    (fun (gname, gspan, gbody) ->
      let t0 = Unix.gettimeofday () in
      Fun.protect ~finally:(fun () ->
          let dt = Unix.gettimeofday () -. t0 in
          if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   C6 spans %-22s %8.2f s\n%!" gname dt)
      @@ fun () ->
      let span_of n args =
        match Hashtbl.find_opt by_name n with
        | Some c when List.length c.S.gformals = List.length args ->
            Some (Table_numbers.settle (fold (Gexpr.subst_idx (List.combine c.S.gformals args) c.S.gspan)))
        | _ -> None
      in
      let at_call n args ctx =
        match Hashtbl.find_opt closed n with
        | None -> ()
        | Some None ->
            rep.span_open <-
              Printf.sprintf "%s: call `%s`: no closed form of its span is read off its self calls" gname n
              :: rep.span_open
        | Some (Some (_, dec)) ->
            let callee = Hashtbl.find by_name n in
            (match s_at n args with
            | Some s when holds (fun () -> Sysc_prove.equal ~ctx s (last args)) ->
                rep.span_proved <- rep.span_proved + 1
            | _ ->
                rep.span_open <-
                  Printf.sprintf
                    "%s: call `%s` passes the span %s, not proved equal to the unit's closed form" gname n
                    (pp (fold (last args)))
                  :: rep.span_open);
            if n = gname then
              List.iter
                (fun (f, a) ->
                  if List.mem f dec then
                    if holds (fun () -> Sysc_prove.geq ~ctx (Var f) (Add (a, Lit 1))) then
                      rep.span_proved <- rep.span_proved + 1
                    else
                      rep.span_open <-
                        Printf.sprintf "%s: a self call does not provably decrease `%s` (passes %s)" gname f
                          (pp (fold a))
                        :: rep.span_open)
                (List.combine callee.S.gformals args)
      in
      let span = match Hashtbl.find_opt closed gname with Some (Some (s, _)) -> s | _ -> gspan in
      if gname = "program" then c6_span ~dur ~span_of ~at_call ~check_ends:false rep gname span gbody
      else if match only with None -> true | Some l -> List.mem gname l then
        c6_span ~dur ~span_of ~at_call rep gname span gbody)
    (List.map (fun (g : S.gadget) -> (g.S.gname, g.S.gspan, g.S.gbody)) gadgets
    @ List.map (fun (n, b) -> (n, Lit 0, b)) program_unit)

let reset () = point_ends := false

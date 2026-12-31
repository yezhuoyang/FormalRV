(* P5 allocate: virtual groups become indices of the `ancilla` register and
   invented record groups become bands of `syndrome` or `c` (design 4.5).

   Three namespaces, three monotone cursors per unit, each relative to the
   unit's frame:
   - ancilla     frame `rv_anc` in a gadget, 0 in the program;
   - syndrome    invented bits, frame `rv_is` in a gadget, the program's .qec
                 record total in the program (above every .qec record);
   - c           invented bits, frame `rv_ic`, likewise.
   `.qec` records keep their `.qec` position in the unit's `.qec` frame
   (`rv_qsyn`/`rv_qrec` in a gadget, 0 in the program), so the source
   correspondence of every record is the identity.

   A loop lays each trip out at `origin + (v - lo) * W`, where the pitch W is a
   binder-free upper bound of the trip's width (Gexpr.bound_over), and advances
   the cursor by `(hi - lo) * W`.  A call receives the caller's current cursors
   as its three frame arguments and advances them by the callee's widths.  A
   round helper's ancillas are local (the printer adds `abase`). *)

open Gexpr
open Sysc_ir

let frame_anc = "rv_anc"
let frame_is = "rv_is"
let frame_ic = "rv_ic"
let frame_formals = [ frame_anc; frame_is; frame_ic ]

type widths = { w_anc : idx; w_is : idx; w_ic : idx }

(* Cursors are kept exactly simplified, as polynomials when small
   (Sysc_lin): a cursor built by adding widths otherwise grows into a chain that
   every address repeats.  `reserve` is the advance for one group or trip: its
   width with each remaining 0/1 presence (a block-aliasing indicator) bounded by 1.
   The structural widths and the placement use the same `reserve`, so every band
   still lies inside what its caller reserved, and bands stay disjoint. *)
let t_simp = ref 0.0
and t_norm = ref 0.0
and t_bound = ref 0.0
and t_fold = ref 0.0

let p5_level =
  match Sys.getenv_opt "SYSC_P5_STATS" with Some s -> ( try int_of_string s with _ -> 0) | None -> 0

let p5_stats = p5_level >= 1
let p5_last = ref 0.0
let p5_sizes_last = ref 0.0

let tick r f x =
  let t0 = Unix.gettimeofday () in
  let y = f x in
  r := !r +. (Unix.gettimeofday () -. t0);
  if p5_stats && t0 -. !p5_last > 60.0 then begin
    p5_last := t0;
    Printf.eprintf "[p5 stats] %s\n%!" (Sysc_lin.memo_stats ())
  end;
  y

(* `fold_shared` is `fold` keeping what is already folded: a cursor, a base and every address built on
   them share one copy instead of each holding its own (IonQ: unshared, the program's addresses hold a
   copy of their group's base each) *)
let exact (e : idx) : idx =
  let e = tick t_fold fold_shared e in
  let e = tick t_simp (Polynomial_forms.simplify_exact ~fold:fold_shared) e in
  tick t_norm (Polynomial_forms.normalize ~limit:128 ~fold:fold_shared ~share:true) e

(* While a self-recursive unit is laid out, the presences of its rank (its step and
   base-case guards) stay exact: the recurrence W(r) >= A + k W(r-1) bounds the layout only
   if the guard not taken reserves nothing (a guard charged at its bound puts the base case
   past two phantom children; the VM refuses the reuse, SSA_REALLOCATION). *)
let exact_ranks : string list ref = ref []

let reserve (e : idx) : idx =
  exact
    (tick t_bound
       (Sysc_ir.presence_rewrite (function
         | Sub (_, Sub (_, x)) -> not (List.exists (fun v -> List.mem v (expr_vars x)) !exact_ranks)
         | _ -> true))
       (exact e))

let zero = { w_anc = Lit 0; w_is = Lit 0; w_ic = Lit 0 }

(* An upper bound of two widths: the larger when one provably dominates, else the sum. *)
let wmax (a : idx) (b : idx) : idx =
  match (fold a, fold b) with
  | Lit x, Lit y -> Lit (max x y)
  | x, y -> if Polynomial_forms.geq x y then x else if Polynomial_forms.geq y x then y else exact (Add (x, y))

let add a b =
  {
    w_anc = exact (Add (a.w_anc, b.w_anc));
    w_is = exact (Add (a.w_is, b.w_is));
    w_ic = exact (Add (a.w_ic, b.w_ic));
  }

let map f a = { w_anc = f a.w_anc; w_is = f a.w_is; w_ic = f a.w_ic }

type table = {
  widths_of : (string, widths) Hashtbl.t (* per unit, in its own formals *);
  formals_of : (string, string list) Hashtbl.t;
  framed : (string, bool) Hashtbl.t;
}
(* takes the three frame arguments *)

let callee_widths (t : table) (name : string) (args : idx list) : widths =
  if not (Hashtbl.find t.framed name) then zero
  else
    let w =
      match Hashtbl.find_opt t.widths_of name with
      | Some w -> w
      | None -> refuse "call to `%s` before its widths are known (recursion is outside the staged core)" name
    in
    let fs = Hashtbl.find t.formals_of name in
    if List.length fs <> List.length args then
      refuse "call `%s`: %d arguments for %d formals" name (List.length args) (List.length fs);
    let env = List.combine fs args in
    map (fun e -> reserve (subst_idx env e)) w

let bound_over ~v ~lo ~hi (e : idx) : idx =
  if not (List.mem v (expr_vars e)) then e
  else
    match Gexpr.bound_over ~v ~lo ~hi e with
    | Some b when not (List.mem v (expr_vars b)) -> fold b
    | _ -> refuse "the per-trip width `%s` of loop `%s` has no binder-free bound" (pp e) v

(* `1 - (1 - e)`: the 0/1 presence of a positive `e`, as R1 prints it. *)
let is_presence (e : idx) = match fold e with Sub (Lit 1, Sub (Lit 1, _)) -> true | _ -> false

let rec widths ?(solving : string option) (t : table) (p : prog) : widths =
  let w = widths ?solving t in
  match p with
  | Skip | Op _ -> zero
  | Def (_, w, _) -> { zero with w_anc = reserve w }
  | IDef (_, w, Syn) -> { zero with w_is = reserve w }
  | IDef (_, w, Rec) -> { zero with w_ic = reserve w }
  | Seq _ -> List.fold_left (fun acc it -> add acc (w it)) zero (items p)
  | Guard (_, b) | GuardNot (_, b) -> w b
  | For (v, lo, hi, b) when solving <> None && fold lo = Lit 0 && is_presence hi ->
      map (bound_over ~v ~lo ~hi) (w b)
  | For (v, lo, hi, b) ->
      let trip = map (bound_over ~v ~lo ~hi) (w b) in
      map (fun x -> reserve (Mul (Sub (hi, lo), x))) trip
  | Call (name, _) when Some name = solving -> zero
  | Call (name, args) -> callee_widths t name args
  | Cases (_, alts) ->
      (* alternatives are exclusive: they share one layout, as wide as the widest *)
      List.fold_left
        (fun acc (_, b) ->
          let x = w b in
          { w_anc = wmax acc.w_anc x.w_anc; w_is = wmax acc.w_is x.w_is; w_ic = wmax acc.w_ic x.w_ic })
        zero alts

(* Self-recursion (design 4.5): the stationary per-level recurrence

   A unit that calls itself must decrease one formal, its rank, by exactly one at
   every self call, and every self call must sit under 0/1 presence loops only.  Its
   per-level width A (self calls counted as nothing, presence loops as taken) must
   not mention the rank, and every formal A mentions must be passed unchanged.  Then
   with k self calls per level the layout uses at most
     W(r) = (r + 1) A          (k = 1)
     W(r) = (2^(r+1) - 1) A    (k = 2)
   since A + k W(r - 1) <= W(r) in both cases.  R1 solves the .qec totals the same way
   (Recursive_contract). *)
type recursion = { rank : string; children : int }

let recursions : (string, recursion) Hashtbl.t = Hashtbl.create 8

let self_calls (u : unit_) : (idx list * bool) list =
  (* each self call's arguments, and whether only presence loops enclose it *)
  let rec go under_presence = function
    | Call (n, args) when n = u.uname -> [ (args, under_presence) ]
    | Seq _ as p -> List.concat_map (go under_presence) (items p)
    | For (_, lo, hi, b) -> go (under_presence && fold lo = Lit 0 && is_presence hi) b
    | Guard (_, b) | GuardNot (_, b) -> go under_presence b
    | Cases (_, alts) -> List.concat_map (fun (_, b) -> go under_presence b) alts
    | _ -> []
  in
  go true u.ubody

let analyze_recursion (u : unit_) : recursion option =
  match self_calls u with
  | [] -> None
  | calls -> (
      if List.exists (fun (_, ok) -> not ok) calls then
        refuse "gadget `%s`: a self call inside a loop with more than one trip" u.uname;
      let k = List.length calls in
      if k > 2 then refuse "gadget `%s`: %d self calls per level; only one or two are solved" u.uname k;
      let decreases f =
        List.for_all
          (fun (args, _) ->
            List.length args = List.length u.uformals
            && Polynomial_forms.equal (List.assoc f (List.combine u.uformals args)) (Sub (Var f, Lit 1)))
          calls
      in
      match List.find_opt decreases u.uformals with
      | None -> refuse "gadget `%s`: no formal decreases by one at every self call" u.uname
      | Some rank -> Some { rank; children = k })

let solve_recursion (t : table) (u : unit_) (r : recursion) : widths =
  (* every 0/1 presence (the rank's guard, a block-aliasing indicator) bounded by 1 *)
  let local = map (fun e -> fold (bound_all_presence (fold e))) (widths ~solving:u.uname t u.ubody) in
  List.iter
    (fun e ->
      if List.mem r.rank (expr_vars e) then
        refuse "gadget `%s`: its per-level width `%s` depends on the rank `%s`" u.uname (pp e) r.rank)
    [ local.w_anc; local.w_is; local.w_ic ];
  let mentioned = List.concat_map expr_vars [ local.w_anc; local.w_is; local.w_ic ] in
  List.iter
    (fun (args, _) ->
      List.iter2
        (fun f a ->
          if List.mem f mentioned && not (Polynomial_forms.equal a (Var f)) then
            refuse "gadget `%s`: a self call changes `%s`, which its per-level width depends on" u.uname f)
        u.uformals args)
    (self_calls u);
  let levels =
    match r.children with
    | 1 -> fold (Add (Var r.rank, Lit 1))
    | _ -> fold (Sub (Pow (Lit 2, Add (Var r.rank, Lit 1)), Lit 1))
  in
  map (fun a -> fold (Mul (levels, a))) local

(* The placement of one unit. *)
type place = {
  t : table;
  kinds : (string, ckind) Hashtbl.t (* invented record group -> register *);
  bases : (string, idx * idx) Hashtbl.t (* group -> absolute base, width *);
  qsyn : idx;
  qrec : idx;
  local_helper : bool;
  patch : string -> bool;
}
(* a group is a maintained patch (P3) *)

let base_of (pl : place) (g : string) : idx =
  match Hashtbl.find_opt pl.bases g with Some (b, _) -> b | None -> refuse "group `%s` has no placement" g

let subst_bases (pl : place) (e : idx) : idx =
  let env =
    List.filter_map
      (fun v ->
        if Expand_env.is_base_var v then Some (v, base_of pl (Expand_env.group_of_base_var v)) else None)
      (expr_vars e)
  in
  if env = [] then e else fold_shared (subst_idx env e)

let qubit (pl : place) : qubit -> qubit = function
  | QG (g, e) -> QA (fold_shared (Add (base_of pl g, e)))
  | q -> q

let band (pl : place) : band -> band = function
  | BQ (Syn, lo, len) -> BA (Syn, fold_shared (Add (pl.qsyn, lo)), len)
  | BQ (Rec, lo, len) -> BA (Rec, fold_shared (Add (pl.qrec, lo)), len)
  | BI (g, lo, len) ->
      let k =
        match Hashtbl.find_opt pl.kinds g with Some k -> k | None -> refuse "record group `%s` undefined" g
      in
      BA (k, fold_shared (Add (base_of pl g, lo)), len)
  | b -> b

(* Copy on write: an operation, or a list of operands, whose every operand maps to itself is returned as it was,
   so the placed program shares it with P4's (a representative helper's 1480 LP24 arms are not copied).  The
   operands are mapped in the order the constructors evaluated them (right to left; a list left to right), so a
   refusal names the same operand. *)
let map_same (f : 'a -> 'a) (l : 'a list) : 'a list =
  let l' = List.map f l in
  if List.for_all2 ( == ) l l' then l else l'

let op (pl : place) (o : op) : op =
  let q = qubit pl and b = band pl in
  let sites =
    map_same (fun ((x, a) as s) ->
        let x' = q x in
        if x' == x then s else (x', a))
  in
  match o with
  | G1 (g, x) ->
      let x' = q x in
      if x' == x then o else G1 (g, x')
  | G2 (g, x, y) ->
      let y' = q y in
      let x' = q x in
      if x' == x && y' == y then o else G2 (g, x', y')
  | Meas (k, x, r) ->
      let r' = b r in
      let x' = q x in
      if x' == x && r' == r then o else Meas (k, x', r')
  | Decode (r, bs, h) ->
      let bs' = map_same b bs in
      if bs' == bs then o else Decode (r, bs', h)
  | Frame (bs, s) ->
      let s' = sites s in
      let bs' = map_same b bs in
      if bs' == bs && s' == s then o else Frame (bs', s')
  | Parity (v, n, m, bs, d, bits) ->
      let d' = b d in
      let bs' = map_same b bs in
      if bs' == bs && d' == d then o else Parity (v, n, m, bs', d', bits)
  | Magic (k, out, work) ->
      let work' = map_same q work in
      let out' = map_same q out in
      if out' == out && work' == work then o else Magic (k, out', work')
  | Rotate (neg, e, m, r, bits, s) ->
      let s' = sites s in
      if s' == s then o else Rotate (neg, e, m, r, bits, s')
  | Route qs ->
      let qs' = map_same q qs in
      if qs' == qs then o else Route qs'
  | Premise (n, qs, bs) ->
      let qs' = map_same q qs in
      let bs' = map_same b bs in
      if qs' == qs && bs' == bs then o else Premise (n, qs', bs')
  | Req g ->
      let base, w = Hashtbl.find pl.bases g in
      ReqA (base, w, pl.patch g)
  | Rel g ->
      let base, w = Hashtbl.find pl.bases g in
      RelA (base, w, pl.patch g)
  | ReqA _ | RelA _ -> o

(* Place `p` with its first resources at `origin` (absolute cursors). *)
let rec place (pl : place) (origin : widths) (p : prog) : prog * widths =
  match p with
  | Skip -> (Skip, origin)
  | Def (g, w, _) ->
      Hashtbl.replace pl.bases g (origin.w_anc, w);
      (Skip, { origin with w_anc = exact (Add (origin.w_anc, reserve w)) })
  | IDef (g, w, k) -> (
      Hashtbl.replace pl.kinds g k;
      match k with
      | Syn ->
          Hashtbl.replace pl.bases g (origin.w_is, w);
          (Skip, { origin with w_is = exact (Add (origin.w_is, reserve w)) })
      | Rec ->
          Hashtbl.replace pl.bases g (origin.w_ic, w);
          (Skip, { origin with w_ic = exact (Add (origin.w_ic, reserve w)) }))
  | Op o ->
      let o' = op pl o in
      ((if o' == o then p else Op o'), origin)
  | Seq _ ->
      let out, o =
        List.fold_left
          (fun (acc, o) it ->
            let it', o' = place pl o it in
            (it' :: acc, o'))
          ([], origin) (items p)
      in
      (seq_all (List.rev out), o)
  | Guard (bs, b) ->
      let b, o = place pl origin b in
      (Guard (List.map (band pl) bs, b), o)
  | GuardNot (bs, b) ->
      let b, o = place pl origin b in
      (GuardNot (List.map (band pl) bs, b), o)
  | Cases (s, alts) ->
      ( Cases (subst_bases pl s, List.map (fun (j, b) -> (j, fst (place pl origin b))) alts),
        add origin (widths pl.t p) )
  | For (v, lo, hi, b) ->
      let trip = map (bound_over ~v ~lo ~hi) (widths pl.t b) in
      let start = map (fun w -> w) origin in
      (* A loop of at most one trip (a presence) runs its body only at v = lo: the trip
         is laid out at the origin, and no address mentions the binder. *)
      let single = Sysc_ir.at_most_one lo hi in
      let at w0 w = if single then w0 else exact (Add (w0, Mul (Sub (Var v, lo), w))) in
      let trip_origin =
        { w_anc = at start.w_anc trip.w_anc; w_is = at start.w_is trip.w_is; w_ic = at start.w_ic trip.w_ic }
      in
      let b, _ = place pl trip_origin b in
      (For (v, lo, hi, b), add origin (map (fun w -> reserve (Mul (Sub (hi, lo), w))) trip))
  | Call (name, args) ->
      let args = List.map (subst_bases pl) args in
      if Hashtbl.find pl.t.framed name then
        let w = callee_widths pl.t name args in
        (Call (name, args @ [ origin.w_anc; origin.w_is; origin.w_ic ]), add origin w)
      else (Call (name, args), origin)

(* Callees before callers; refuse a cycle. *)
let order (units : unit_ list) : unit_ list =
  let by_name = List.map (fun u -> (u.uname, u)) units in
  (* A self call is solved as a recurrence; any longer cycle is refused. *)
  let callees u =
    List.sort_uniq compare
      (fold_prog (fun acc -> function Call (n, _) when n <> u.uname -> n :: acc | _ -> acc) [] u.ubody)
  in
  let visited = Hashtbl.create 16 and out = ref [] in
  let rec visit stack u =
    if List.mem u.uname stack then
      refuse "gadget `%s` is recursive (%s); recursion is outside the staged core" u.uname
        (String.concat " -> " (List.rev (u.uname :: stack)));
    if not (Hashtbl.mem visited u.uname) then begin
      Hashtbl.add visited u.uname ();
      List.iter
        (fun n ->
          match List.assoc_opt n by_name with
          | Some c -> visit (u.uname :: stack) c
          | None -> refuse "call to undeclared unit `%s`" n)
        (callees u);
      out := u :: !out
    end
  in
  List.iter (visit []) units;
  List.rev !out

type result = {
  aunits : unit_ list (* in dependency order, formals final *);
  unit_widths : (string * widths) list;
}
(* each unit's relative widths *)

let file ?(maintain = false) ~(qec_syn : idx) ~(qec_rec : idx) (units : unit_ list) : result =
  Hashtbl.reset recursions;
  let t = { widths_of = Hashtbl.create 16; formals_of = Hashtbl.create 16; framed = Hashtbl.create 16 } in
  List.iter
    (fun u ->
      Hashtbl.replace t.framed u.uname ((not u.uprogram) && not (Expand_env.is_local_helper u.uname));
      Hashtbl.replace t.formals_of u.uname u.uformals)
    units;
  (* the encoded blocks P2 recorded, (unit, group), looked up once per request or release *)
  let ports = Hashtbl.create 1024 in
  List.iter (fun k -> Hashtbl.replace ports k ()) !Expand_env.port_groups;
  let placed =
    List.map
      (fun u ->
        let helper = Expand_env.is_local_helper u.uname in
        let pl =
          {
            t;
            kinds = Hashtbl.create 16;
            bases = Hashtbl.create 16;
            qsyn =
              (if List.mem Expand_env.qec_syn_frame u.uformals then Var Expand_env.qec_syn_frame else Lit 0);
            qrec =
              (if List.mem Expand_env.qec_rec_frame u.uformals then Var Expand_env.qec_rec_frame else Lit 0);
            local_helper =
              helper
              (* a copy of a loop body (`peel-first`, `presence-split`) holds renamed groups: an
                encoded block of the copy is one too (S11: printed without `patch`, the VM does
                not charge it and the round-block check does not see a held block) *);
            patch = (fun g -> maintain && Hashtbl.mem ports (u.uname, Sysc_ir.group_origin g));
          }
        in
        let origin =
          if u.uprogram then { w_anc = Lit 0; w_is = qec_syn; w_ic = qec_rec }
          else if helper then zero
          else { w_anc = Var frame_anc; w_is = Var frame_is; w_ic = Var frame_ic }
        in
        (match analyze_recursion u with
        | Some r ->
            Hashtbl.replace recursions u.uname r;
            Hashtbl.replace t.widths_of u.uname (solve_recursion t u r)
        | None -> ());
        (exact_ranks := match Hashtbl.find_opt recursions u.uname with Some r -> [ r.rank ] | None -> []);
        let t0 = Unix.gettimeofday () in
        let body, finish =
          Fun.protect ~finally:(fun () -> exact_ranks := []) (fun () -> place pl origin u.ubody)
        in
        if p5_stats then begin
          let t1 = Unix.gettimeofday () in
          let ops = fold_prog (fun n -> function Op _ -> n + 1 | _ -> n) 0 u.ubody in
          Printf.eprintf
            "[p5 unit] %s: %d ops, %.1f s, heap %d MB; so far fold %.0f s, simplify %.0f s, normalize %.0f \
             s, bound %.0f s\n\
             %!"
            u.uname ops (t1 -. t0)
            ((Gc.quick_stat ()).Gc.heap_words * 8 / 1048576)
            !t_fold !t_simp !t_norm !t_bound;
          if p5_level >= 3 && ops >= 50_000 then begin
            (* what the placed body reaches against P4's body, and the groups' bases alone *)
            let mb x = Obj.reachable_words (Obj.repr x) * 8 / 1048576 in
            let defs = Hashtbl.length pl.bases in
            let bases = Hashtbl.fold (fun _ (b, _) acc -> b :: acc) pl.bases [] in
            Printf.eprintf "[p5 reach] %s: placed %d MB, P4 body %d MB, %d groups whose bases reach %d MB\n%!"
              u.uname (mb body) (mb u.ubody) defs (mb bases)
          end;
          if p5_level >= 2 && t1 -. !p5_sizes_last > 600.0 then begin
            p5_sizes_last := t1;
            Printf.eprintf "[p5 sizes] %s\n%!" (Sysc_lin.memo_sizes ())
          end
        end;
        let rel =
          {
            w_anc = fold (Sub (finish.w_anc, origin.w_anc));
            w_is = fold (Sub (finish.w_is, origin.w_is));
            w_ic = fold (Sub (finish.w_ic, origin.w_ic));
          }
        in
        (* The relative width is also computed structurally; the two must agree. *)
        let structural =
          match Hashtbl.find_opt recursions u.uname with
          | Some _ -> Hashtbl.find t.widths_of u.uname
          | None -> widths t u.ubody
        in
        Hashtbl.replace t.widths_of u.uname structural;
        let framed = Hashtbl.find t.framed u.uname in
        ( { u with ubody = body; uformals = (if framed then u.uformals @ frame_formals else u.uformals) },
          ( u.uname,
            (ignore rel;
             structural) ) ))
      (order units)
  in
  if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
    Printf.eprintf "[sysc]   P5 arithmetic: fold %.1f s, simplify %.1f s, normalize %.1f s, bound %.1f s\n%!"
      !t_fold !t_simp !t_norm !t_bound;
  { aunits = List.map fst placed; unit_widths = List.map snd placed }

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  t_simp := 0.0;
  t_norm := 0.0;
  t_bound := 0.0;
  t_fold := 0.0;
  p5_last := 0.0;
  p5_sizes_last := 0.0;
  exact_ranks := [];
  Hashtbl.reset recursions

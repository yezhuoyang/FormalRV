(* `carry-ahead` (.qppm -> .qppm, optional): a ripple chain's trailing carry CNOTs run one cell late, so the
   next cell's Toffoli does not wait for them (GidneyEkera2021 F25, the UMA half of the Cuccaro adder).

   A loop `for k < n` whose trip calls one gadget B, B = T then a tail of CNOT blocks, and whose
   trip k + 1 meets trip k's tail only through Pauli products and frames, is rewritten so that trip
   k runs T_k, then the tail of trip k - 1:

     T_0; T_1'; tail_0; T_2'; tail_1; ...; T_(n-1)'; tail_(n-2); tail_(n-1)

   where T_k' is T_k with every product and frame taken through tail_(k-1) (Cnot_conj:
   CX(c -> t); M(P) equals M(CX P CX); CX(c -> t)).  In the UMA chain the tail is CX(cin -> a),
   CX(a -> b) and the next cell's cin is this cell's a, so its X coupling of the CCZ consumption
   becomes X_cin X_b of the cell before; the CNOTs then run beside the following Toffoli, on blocks
   it does not touch.  Each image grows by at most one factor per pending CNOT: nothing accumulates,
   since a tail is run, not carried.

   The trips become three copies of B: `B__ca_first` (T), `B__ca` (T', the previous trip's arguments
   as extra formals) and `B__ca_tail` (the tail, called with the previous trip's arguments, and once
   after the loop).  Every wire a
   copy compares is proved equal or apart at every trip that calls it, from the arguments, the trip
   range and the loop gadget's own `requires` (`X + E <= Y` separates [X, X + E) from [Y, ...));
   the trailing tail's records and ancillas must be disjoint from T's.  Whatever has another shape is
   left alone and the reason is logged.  The copies' specs are B's (`Code_layout.pre_clone_origin`):
   a copy is correct only inside the rewritten loop, which is the only thing that calls it.

   Off by default.  It replaces `pipeline-carry` on the loops it rewrites (that pass reads the
   loop's original trips), so the two are not selected together.  Test: compiler/test/qppm_passes/carry_ahead_tests.ml,
   on a state vector of the GidneyEkera2021 chain. *)
open Qppm_ast
open Gexpr

let enabled () = !(Optional_passes.carry_ahead.cell)

exception Skip = Cnot_conj.Skip

let skip = Cnot_conj.skip

(* Affine forms over the loop index, the bound and the formals *)

module L = struct
  (* constant, and coefficients by variable *)
  type t = int * (string * int) list

  let norm (c, m) = (c, List.filter (fun (_, a) -> a <> 0) (List.sort compare m))

  let add (c, m) (d, n) =
    let keys = List.sort_uniq compare (List.map fst m @ List.map fst n) in
    norm
      ( c + d,
        List.map
          (fun k ->
            (k, Option.value ~default:0 (List.assoc_opt k m) + Option.value ~default:0 (List.assoc_opt k n)))
          keys )

  let scale a (c, m) = norm (a * c, List.map (fun (k, b) -> (k, a * b)) m)
  let sub x y = add x (scale (-1) y)
  let coef v (_, m) = Option.value ~default:0 (List.assoc_opt v m)
  let drop v (c, m) = (c, List.filter (fun (k, _) -> k <> v) m)

  (* the form of [e], read with exact subtraction; the truncated subtractions it reads are returned,
     each as the form that must be nonnegative for the reading to be exact *)
  let rec of_expr (e : expr) : (t * t list) option =
    match e with
    | Lit n -> Some ((n, []), [])
    | Var v -> Some ((0, [ (v, 1) ]), [])
    | Add (a, b) -> (
        match (of_expr a, of_expr b) with Some (x, s), Some (y, t) -> Some (add x y, s @ t) | _ -> None)
    | Sub (a, b) -> (
        match (of_expr a, of_expr b) with
        | Some (x, s), Some (y, t) ->
            let d = sub x y in
            Some (d, (d :: s) @ t)
        | _ -> None)
    | Mul (Lit c, a) | Mul (a, Lit c) -> (
        match of_expr a with Some (x, s) -> Some (scale c x, s) | None -> None)
    | _ -> None
end

(* The trips a copy is called at: k in [lo, hi] with lo and hi affine in n, for every n >= n0. *)
type range = { k : string; n : string; lo : L.t; hi : L.t; n0 : int }

(* [f] >= 0 at every trip of [r].  Every variable is a natural number, so one other than k and n may appear
   with a nonnegative coefficient and is then dropped (it only adds).  What is left is affine in k, so its
   least value is at an end, and each end is affine in n. *)
let nonneg (r : range) (f : L.t) : bool =
  let others = List.filter (fun (v, _) -> v <> r.k && v <> r.n) (snd f) in
  List.for_all (fun (_, a) -> a >= 0) others
  &&
  let f = List.fold_left (fun f (v, _) -> L.drop v f) f others in
  List.for_all
    (fun e ->
      let g = L.add (L.drop r.k f) (L.scale (L.coef r.k f) e) in
      let b = L.coef r.n g and a = fst g in
      List.length (snd g) <= 1 && b >= 0 && a + (b * r.n0) >= 0)
    [ r.lo; r.hi ]

(* A requires conjunct `X + E <= Y`: the wires X + f, f < E, lie below the wires Y + g, g >= 0. *)
type sep = { below : string; width : L.t; above : string }

let seps_of (clauses : Requires.t) : sep list =
  List.filter_map
    (fun (c : Requires.clause) ->
      match (c.Requires.qvars, c.Requires.premise, c.Requires.disj) with
      | [], [], [ { Requires.rel = Requires.Le; lhs; rhs } ] -> (
          match (L.of_expr lhs, L.of_expr rhs) with
          | Some (l, []), Some ((0, [ (y, 1) ]), []) -> (
              match List.filter (fun (_, a) -> a = 1) (snd l) with
              | (x, _) :: _ when x <> y -> Some { below = x; width = L.drop x l; above = y }
              | _ -> None)
          | _ -> None)
      | _ -> None)
    clauses

(* Are [a] and [b] the same wire at every trip of [r], or different wires at every trip?  None: unknown. *)
let relation (r : range) (seps : sep list) (a : expr) (b : expr) : [ `Same | `Apart ] option =
  match (L.of_expr a, L.of_expr b) with
  | Some (x, sx), Some (y, sy) when List.for_all (nonneg r) (sx @ sy) ->
      let d = L.sub x y in
      if d = (0, []) then Some `Same
      else if nonneg r (L.add d (-1, [])) || nonneg r (L.add (L.scale (-1) d) (-1, [])) then Some `Apart
      else
        let split (f : L.t) base = if L.coef base f = 1 then Some (L.drop base f) else None in
        let sep_ok s lo hi =
          match (split lo s.below, split hi s.above) with
          | Some f, Some g -> nonneg r (L.sub (L.add s.width (-1, [])) f) && nonneg r g
          | _ -> false
        in
        if List.exists (fun s -> sep_ok s x y || sep_ok s y x) seps then Some `Apart else None
  | _ -> None

(* The gadget's shape: T, then CNOT blocks *)

let rec items = function App (a, b) -> items a @ items b | Nop -> [] | x -> [ x ]

(* T and the tail's CNOTs and tokens, in program order *)
let split_tail (g : gadget) : ast list * Cnot_conj.cnot list * ast list =
  (* The blocks are found on a copy whose wire formals are far-apart numbers, so the block reader
     (Carry_fold) can tell two formals apart; [split_tail]'s caller proves them distinct wires. *)
  let lit_of = List.mapi (fun i v -> (v, (i + 1) * 1_000_000)) g.gparams in
  let back e =
    match fold e with
    | Lit n -> (
        match List.find_opt (fun (_, m) -> m = n) lit_of with
        | Some (v, _) -> Var v
        | None -> skip "%s: a CNOT on a wire that is no formal" g.gname)
    | _ -> skip "%s: a CNOT on a wire that is no formal" g.gname
  in
  let numbered = map_exprs (Gexpr.subst_env (List.map (fun (v, n) -> (v, Lit n)) lit_of)) g.gbody in
  let toks = Carry_fold.tokens (items g.gbody) and lit_toks = Carry_fold.tokens (items numbered) in
  if List.length toks <> List.length lit_toks then skip "%s reads differently with numbered wires" g.gname;
  let why = ref "" in
  let rec peel toks blocks =
    match Carry_fold.tail_block toks with
    | exception Skip w ->
        why := w;
        (List.length toks, blocks)
    | before, c, targets ->
        let n = List.length before in
        let block = List.filteri (fun i _ -> i >= n) toks in
        if List.exists (function Carry_fold.O _ -> true | _ -> false) block then (List.length toks, blocks)
        else
          peel before
            ((List.map (fun t -> { Cnot_conj.ctrl = back c; targ = back t }) targets, List.length block)
            :: blocks)
  in
  let n_t, blocks = peel lit_toks [] in
  if blocks = [] then skip "%s ends with no CNOT block (%s)" g.gname !why;
  if n_t = 0 then skip "%s is only CNOTs" g.gname;
  let t = List.filteri (fun i _ -> i < n_t) toks and tail = List.filteri (fun i _ -> i >= n_t) toks in
  (List.concat_map Carry_fold.items_of t, List.concat_map fst blocks, List.concat_map Carry_fold.items_of tail)

(* the local records and ancillas an item list names *)
let rec locals (p : ast) : (string * expr) list =
  let site (s : csite) = if s.creg = M then [ ("m", s.cidx) ] else [] in
  let fac (f : pfactor) = if f.reg = Anc then [ ("anc", f.qubit) ] else [] in
  match p with
  | App (a, b) -> locals a @ locals b
  | Cond (s, q) | CondNot (s, q) -> site s @ locals q
  | MeasP (fs, r) -> site r @ List.concat_map fac fs
  | FrameP fs | FrameC fs -> List.concat_map fac fs
  | PrepMagic (_, a) -> [ ("anc", a) ]
  | ForRange (_, _, _, q) | ForRangeH (_, _, _, q) | ForRangeDown (_, _, q) | Embed (_, q) -> locals q
  | Ite (_, a, b) -> locals a @ locals b
  | _ -> []

let literal_locals what (l : ast list) =
  List.concat_map
    (fun x ->
      List.map
        (fun (k, e) ->
          match fold e with Lit n -> (k, n) | _ -> skip "%s names a local by a symbolic index" what)
        (locals x))
    l

(* The rewrite *)

let suffix = "__ca"
let subst_k k e x = Gexpr.subst_env [ (k, e) ] x
let call_of = function Call (g, args, MapId) -> Some (g, args) | _ -> None

(* The loop of a gadget body: index, bound, the guard that picks the special trip (true only at the last
   trip), the special and the regular arguments of the one gadget the trips call. *)
let loop_shape (body : ast) =
  match body with
  | ForRange (k, Lit 0, (Var _ as n), Ite (PIsZero e, sp, reg)) -> (
      match (call_of sp, call_of reg) with
      | Some (b, sa), Some (b', ra) when b = b' && List.length sa = List.length ra -> (
          (* e is zero exactly at k = n - 1: e is n - (k + 1) up to its reading *)
          match (L.of_expr (Gexpr.of_gexpr e), L.of_expr (Gexpr.of_gexpr n)) with
          | Some (f, _), Some ((0, [ (nv, 1) ]), [])
            when L.coef k f = -1 && L.coef nv f = 1 && fst f = -1 && List.length (snd f) = 2 ->
              Some (k, nv, e, b, sa, ra)
          | _ -> None)
      | _ -> None)
  | _ -> None

let rewrite_loop ~(specs : (string * Requires.t) list) (file : qppm_file) (lg : gadget) : gadget * gadget list
    =
  let k, nv, e, bname, sa, ra =
    match loop_shape lg.gbody with
    | Some s -> s
    | None -> skip "%s is not a loop of one gadget's trips" lg.gname
  in
  let b = match find_gadget file bname with Some g -> g | None -> skip "no gadget %s" bname in
  let t, pending, tail = split_tail b in
  (* the copy reads two distinct formals as distinct wires: B's own requires must say so *)
  let ne =
    List.concat_map
      (fun (c : Requires.clause) ->
        match (c.Requires.qvars, c.Requires.premise, c.Requires.disj) with
        | [], [], [ { Requires.rel = Requires.Ne; lhs = Var x; rhs = Var y } ] -> [ (x, y); (y, x) ]
        | _ -> [])
      (Option.value ~default:[] (List.assoc_opt bname specs))
  in
  let wires =
    List.sort_uniq compare
      (List.concat_map
         (fun x ->
           let rec q acc = function
             | App (a, c) | Ite (_, a, c) -> q (q acc a) c
             | Cond (_, p) | CondNot (_, p) | ForRange (_, _, _, p) -> q acc p
             | MeasP (fs, _) | FrameP fs | FrameC fs ->
                 List.fold_left (fun acc (f : pfactor) -> if f.reg = Q then f.qubit :: acc else acc) acc fs
             | _ -> acc
           in
           q [] x)
         (t @ tail))
  in
  List.iter
    (fun w -> match w with Var _ -> () | _ -> skip "%s names a wire q[%s], not a formal" bname (Gexpr.pp w))
    wires;
  List.iter
    (fun u ->
      List.iter
        (fun v ->
          match (u, v) with
          | Var x, Var y when x <> y && not (List.mem (x, y) ne) ->
              skip "%s's requires do not keep %s and %s apart" bname x y
          | _ -> ())
        wires)
    wires;
  (* the tail's locals must not be T's: the copy runs both *)
  let lt = literal_locals bname t and ltail = literal_locals bname tail in
  if List.exists (fun x -> List.mem x lt) ltail then
    skip "%s: its tail reuses a record or ancilla of its body" bname;
  let seps = seps_of (Option.value ~default:[] (List.assoc_opt lg.gname specs)) in
  let prev = List.map (subst_k k (Sub (Var k, Lit 1))) ra in
  let at_last = List.map (subst_k k (Sub (Var nv, Lit 1))) prev in
  let regular = { k; n = nv; lo = (1, []); hi = (-2, [ (nv, 1) ]); n0 = 3 }
  and special = { k; n = nv; lo = (-1, [ (nv, 1) ]); hi = (-1, [ (nv, 1) ]); n0 = 2 } in
  let sp_at = List.map (subst_k k (Sub (Var nv, Lit 1))) sa in
  (* For each formal of B, the formal of the trip before it equals, or none: the same at every trip. *)
  let formals = b.gparams in
  let decide r own prev =
    List.map
      (fun (y, py) ->
        let rel = List.map (fun (x, ox) -> (x, relation r seps ox py)) (List.combine formals own) in
        if List.exists (fun (_, r) -> r = None) rel then
          skip "%s: cannot tell the previous trip's %s from this trip's wires" lg.gname y;
        (y, List.find_map (fun (x, r) -> if r = Some `Same then Some x else None) rel))
      (List.combine formals prev)
  in
  let eq_reg = decide regular ra prev and eq_sp = decide special sp_at at_last in
  if eq_reg <> eq_sp then skip "%s: the last trip meets the one before differently" lg.gname;
  (* the copy's formals: B's, then the previous trip's that are no wire of its own *)
  let pname y = "p_" ^ y in
  let extra = List.filter_map (fun (y, same) -> if same = None then Some y else None) eq_reg in
  if List.exists (fun y -> List.mem (pname y) formals) extra then skip "%s: a formal named p_" bname;
  let rename =
    List.map (fun (y, same) -> (y, match same with Some x -> Var x | None -> Var (pname y))) eq_reg
  in
  let ren = Gexpr.subst_env rename in
  let ren_cnot { Cnot_conj.ctrl; targ } = { Cnot_conj.ctrl = ren ctrl; targ = ren targ } in
  let pend = List.map ren_cnot pending in
  (* in the copy, two distinct formals are distinct wires: B's requires keep its own apart, the trip
     before keeps its own apart, and [decide] proved the rest *)
  let apart a c = match (a, c) with Var u, Var v -> u <> v | _ -> false in
  let t' = List.map (Cnot_conj.item ~apart pend) t in
  let mk name params body = { gname = name; gparams = params; gbody = seq_all body } in
  let first = mk (bname ^ suffix ^ "_first") formals t
  and mid = mk (bname ^ suffix) (formals @ List.map pname extra) t'
  and last = mk (bname ^ suffix ^ "_tail") formals tail in
  let extra_args args =
    List.filter_map (fun (y, a) -> if List.mem y extra then Some a else None) (List.combine formals args)
  in
  let call g args = Call (g, args, MapId) in
  (* trip k: its body through the previous trip's tail, then that tail, as two calls *)
  let trip =
    Ite
      ( PIsZero (Var k),
        Ite (PIsZero e, call first.gname sa, call first.gname ra),
        App
          ( Ite (PIsZero e, call mid.gname (sa @ extra_args prev), call mid.gname (ra @ extra_args prev)),
            call last.gname prev ) )
  in
  let last_e = subst_k k (Sub (Var nv, Lit 1)) e in
  let tail_call =
    Ite
      ( PIsZero (Var nv),
        Nop,
        Ite
          ( PIsZero last_e,
            call last.gname sp_at,
            call last.gname (List.map (subst_k k (Sub (Var nv, Lit 1))) ra) ) )
  in
  let body = App (ForRange (k, Lit 0, Var nv, trip), tail_call) in
  ({ lg with gbody = body }, [ first; mid; last ])

let apply ~(source : string) (file : qppm_file) : qppm_file * string list =
  let specs = Requires.of_qppm_text source in
  let log = ref [] in
  let made : (gadget * string) list ref = ref [] in
  let gadgets =
    List.map
      (fun (g : gadget) ->
        match loop_shape g.gbody with
        | None -> g
        | Some _ -> (
            match rewrite_loop ~specs file g with
            | exception Skip why ->
                log := Printf.sprintf "%s left alone: %s" g.gname why :: !log;
                g
            | g', copies ->
                let origin = match loop_shape g.gbody with Some (_, _, _, b, _, _) -> b | None -> g.gname in
                let fresh =
                  List.filter
                    (fun (c : gadget) -> not (List.exists (fun ((d : gadget), _) -> d.gname = c.gname) !made))
                    copies
                in
                made := !made @ List.map (fun c -> (c, origin)) fresh;
                log :=
                  Printf.sprintf "%s: trips run the previous trip's tail after their own body (%s)" g.gname
                    (String.concat ", " (List.map (fun (c : gadget) -> c.gname) copies))
                  :: !log;
                g'))
      file.gadgets
  in
  List.iter
    (fun ((c : gadget), origin) ->
      Code_layout.pre_clone_origin := (c.gname, origin) :: !Code_layout.pre_clone_origin;
      Code_layout.clone_origin := (c.gname, origin) :: !Code_layout.clone_origin)
    !made;
  (* each copy right after its source, so callees still come before callers *)
  let gadgets =
    List.concat_map
      (fun (g : gadget) ->
        g :: List.filter_map (fun ((c : gadget), origin) -> if origin = g.gname then Some c else None) !made)
      gadgets
  in
  ({ file with gadgets }, List.rev !log)

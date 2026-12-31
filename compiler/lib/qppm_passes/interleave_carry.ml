(* `interleave-carry` (.qppm -> .qppm, optional): the four sweeps of Draper's carry tree run as two interleaved
   sweeps, so an addition takes about 4 log n Toffoli layers and not 8 log n (CainXu2026 F04).

   The tree (Draper, Kutin, Rains and Svore 2004) is four loops over levels, each trip one call of a level gadget:

     P(s), 1 <= s < H        (P level s from level s - 1)
     G(s), 1 <= s < H + 1    (G level s; reads P level s - 1)
     C(s), H > s >= 0        (C level s; reads P level s)
     P(s), H > s >= 1        (P level s uncomputed; reads P level s - 1)

   becomes

     for 1 <= u < H + 2:  { if u >= 2: G(u - 1) ;  if u < H: P(u) }
     for H > u >= 0:      { if u + 2 < H: P(u + 2) ;  C(u) }
     if 1 < H: P(1)

   Each move passes a level over levels it shares no wire with.  Forward, P(u) writes P level u and reads level
   u - 1, while G(k) for k < u writes the G band and reads P level k - 1 <= u - 2 (the operand band for k = 1).
   Back, C(s) reads P level s (the operand band for s = 0) and writes the C band; the uncomputed P(t), which writes
   P level t and reads level t - 1, follows C(t) and C(t - 1) and passes C(s) for s <= t - 2.  So the order is the
   same circuit, and the two levels of every trip touch disjoint wires: a scheduler may run each trip as one
   layer, H + 1 forward and H + 1 back, against the 4H - 2 levels of the four sweeps.

   Its inverse, P C' G' P' (C ascending, G descending), becomes

     for 1 <= u < H + 2:  { if u < H: P(u) ;  if u >= 2: C(u - 2) }
     for H + 1 > u >= 0:  { if u != 0: G(u) ;  if u + 1 < H: P(u + 1) }

   by the same reads.

   `pair-levels` (with this pass; off by default).  In a trip that has both levels, the two are one call of a
   gadget `ilvPairK` of the two level gadgets: the body of the first level, then the body of the second with
   its ancillas and scratch records moved past the first's.  A call is its body with the formals bound, and the second body's `anc` and
   `m` sites are renamed to sites the first never names, so the gadget is the two calls.  A trip with one level
   keeps that level's call.  The two loops are then
   statements of one unit, which `joint-windows` (Surgery_windows_pass) needs to measure their products on a
   shared block in one window.  A level whose body is not one loop from a literal of measurements, preparations
   and frames, with every `anc` and `m` index affine in the trip, keeps its call.

   Recognised by shape: a gadget whose body is exactly four calls, mapped by `id`, to gadgets whose bodies are
   those four loops, the first and last calling the same level gadget with the same arguments, with H read from
   the loop bounds.  Test: compiler/test/qppm_to_qec/interleave_carry_tests.ml (state vector on CainXu2026's own tree; wire
   disjointness of each trip's two levels).  Not proved in Lean. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.interleave_carry.cell)
let rec items = function App (a, b) -> items a @ items b | Nop -> [] | p -> [ p ]
let same a b = try fold (of_gexpr a) = fold (of_gexpr b) with Refused _ -> false

(* the body of a call's gadget with its formals bound to the call's arguments *)
let bind (file : qppm_file) (name : string) (args : gexpr list) : ast option =
  match List.find_opt (fun (g : gadget) -> g.gname = name) file.gadgets with
  | Some g when List.length g.gparams = List.length args ->
      let env = List.combine g.gparams args in
      Some (map_exprs (fun e -> subst_idx env e) g.gbody)
  | _ -> None

(* a loop body of one statement, through the sequencing other passes leave around it *)
let single b = match items b with [ x ] -> Some x | _ -> None

(* `for lo <= s < hi: L(args(s))` *)
let up_loop = function
  | ForRange (s, lo, hi, b) -> (
      match single b with Some (Call (l, args, MapId)) -> Some (s, lo, hi, l, args) | _ -> None)
  | _ -> None

(* `for hi > s >= 0: L(args(s))` *)
let down_loop = function
  | ForRangeDown (s, hi, b) -> (
      match single b with Some (Call (l, args, MapId)) -> Some (s, hi, l, args) | _ -> None)
  | _ -> None

(* `for hi > s >= 0: if s != 0: L(args(s))` *)
let down_loop_nonzero = function
  | ForRangeDown (s, hi, b) -> (
      let call x = match single x with Some (Call (l, args, MapId)) -> Some (l, args) | _ -> None in
      match single b with
      | Some (Ite (PNonzero (Var s'), x, y)) when s = s' && items y = [] ->
          Option.map (fun (l, args) -> (s, hi, l, args)) (call x)
      | Some (Ite (PIsZero (Var s'), y, x)) when s = s' && items y = [] ->
          Option.map (fun (l, args) -> (s, hi, l, args)) (call x)
      | _ -> None)
  | _ -> None

let at s e args = List.map (subst_idx [ (s, e) ]) args

(* `pair-levels`: the two levels of a trip as one gadget *)

let pairing () = !(Optional_passes.pair_levels.cell)

(* the slope and the value at r = lo of an index that is affine in r from lo on: it names no other variable, and
   a truncated subtraction takes a literal that its left side never goes below *)
let rec affine_from r lo (e : gexpr) : (int * int) option =
  match e with
  | Lit n -> Some (0, n)
  | Var v when v = r -> Some (1, lo)
  | Add (a, b) -> (
      match (affine_from r lo a, affine_from r lo b) with
      | Some (p, c), Some (q, d) -> Some (p + q, c + d)
      | _ -> None)
  | Mul (Lit k, a) when k >= 0 -> Option.map (fun (p, c) -> (k * p, k * c)) (affine_from r lo a)
  | Mul (a, Lit k) when k >= 0 -> Option.map (fun (p, c) -> (k * p, k * c)) (affine_from r lo a)
  | Sub (a, Lit k) -> (
      match affine_from r lo a with Some (p, c) when p >= 0 && c >= k -> Some (p, c - k) | _ -> None)
  | _ -> None

(* a magic state's qubits are consecutive ancillas from its site: no state of this tree has more *)
let state_width = 16

(* Two indices that every ancilla and every scratch record of `for lo <= r < hi: ..` lies below: with the
   greatest slope P and the greatest value C at r = lo among the sites, a site of trip r is at most
   P (r - lo) + C.  None unless the body is one such loop of measurements, preparations and frames. *)
let extents (body : ast) : (gexpr * gexpr) option =
  match items body with
  | [ ForRange (r, Lit lo, hi, inner) ] ->
      let ok = ref true and pa = ref 0 and ca = ref 0 and pm = ref 0 and cm = ref 0 in
      let see p c e =
        match affine_from r lo e with
        | Some (q, d) ->
            p := max !p q;
            c := max !c d
        | None -> ok := false
      in
      let site (s : csite) = if s.creg = M then see pm cm s.cidx in
      let fac (f : pfactor) =
        if f.reg = Anc then see pa ca f.qubit;
        Option.iter site f.sel
      in
      let rec walk = function
        | Nop -> ()
        | App (a, b) | Ite (_, a, b) ->
            walk a;
            walk b
        | Cond (c, b) | CondNot (c, b) ->
            site c;
            walk b
        | MeasP (fs, c) ->
            List.iter fac fs;
            site c
        | PrepMagic (_, d) -> see pa ca d
        | FrameP fs | FrameC fs -> List.iter fac fs
        | _ -> ok := false
      in
      walk inner;
      let below p c = Add (Mul (Lit p, Sub (hi, Lit lo)), Lit c) in
      if !ok then Some (below !pa (!ca + state_width), below !pm (!cm + 1)) else None
  | _ -> None

(* the body with every ancilla da further on and every scratch record dm further on ([extents] has refused
   every constructor that is not rewritten here) *)
let shift (da : gexpr) (dm : gexpr) (p : ast) : ast =
  let site (c : csite) = if c.creg = M then { c with cidx = Add (dm, c.cidx) } else c in
  let fac (f : pfactor) =
    { f with qubit = (if f.reg = Anc then Add (da, f.qubit) else f.qubit); sel = Option.map site f.sel }
  in
  let rec go = function
    | App (a, b) -> App (go a, go b)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, go b)
    | Ite (c, a, b) -> Ite (c, go a, go b)
    | Cond (c, b) -> Cond (site c, go b)
    | CondNot (c, b) -> CondNot (site c, go b)
    | MeasP (fs, c) -> MeasP (List.map fac fs, site c)
    | PrepMagic (sp, d) -> PrepMagic (sp, Add (da, d))
    | FrameP fs -> FrameP (List.map fac fs)
    | FrameC fs -> FrameC (List.map fac fs)
    | p -> p
  in
  go p

let rec binders = function
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) -> v :: binders b
  | App (a, b) | Ite (_, a, b) -> binders a @ binders b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> binders b
  | ParityC (v, _, _, _, _) -> [ v ]
  | _ -> []

(* the pair gadgets written for the gadget being rewritten, and the pair gadget of two level gadgets *)
let pairs : gadget list ref = ref []
let pair_of : (string * string, string) Hashtbl.t = Hashtbl.create 4

(* one level of a trip: its condition (none: every trip), its gadget and the arguments *)
type level = { cond : gexpr option; lname : string; largs : gexpr list }

(* The gadget of two level gadgets: the first body, then the second with its sites moved, on the formals of the
   first (each with `1` after its name) and then of the second (with `2`).  One gadget for the two levels wherever
   a tree pairs them, so the forward sweep of a tree and the back sweep of its inverse call the same one. *)
let pair_gadget (file : qppm_file) (lx : string) (ly : string) : string option =
  match Hashtbl.find_opt pair_of (lx, ly) with
  | Some name -> Some name
  | None -> (
      let find n = List.find_opt (fun (g : gadget) -> g.gname = n) file.gadgets in
      match (find lx, find ly) with
      | Some gx, Some gy -> (
          let formals tag (g : gadget) = List.map (fun v -> v ^ tag) g.gparams in
          let fx = formals "1" gx and fy = formals "2" gy in
          let body tag (g : gadget) =
            map_exprs (subst_idx (List.map (fun v -> (v, Var (v ^ tag))) g.gparams)) g.gbody
          in
          let bx = body "1" gx and by = body "2" gy in
          let name = Printf.sprintf "ilvPair%d" (Hashtbl.length pair_of + 1) in
          match (extents bx, extents by) with
          | Some (da, dm), Some _
            when (not (List.exists (fun v -> List.mem v (fx @ fy)) (binders bx @ binders by)))
                 && List.length (List.sort_uniq compare (fx @ fy)) = List.length (fx @ fy)
                 && find name = None ->
              pairs := { gname = name; gparams = fx @ fy; gbody = App (bx, shift da dm by) } :: !pairs;
              Hashtbl.replace pair_of (lx, ly) name;
              Some name
          | _ -> None)
      | _ -> None)

(* The two levels of a trip: two calls, or with `pair-levels` one call of the two levels' gadget in the trips
   that have both.  The conditions stay with the caller, where a copy of the tree for one size decides them. *)
let trip (file : qppm_file) (x : level) (y : level) : ast =
  let call (l : level) = Call (l.lname, l.largs, MapId) in
  let guard (l : level) b = match l.cond with Some e -> Ite (PNonzero e, b, Nop) | None -> b in
  match if pairing () then pair_gadget file x.lname y.lname else None with
  | None -> App (guard x (call x), guard y (call y))
  | Some name -> (
      let both = Call (name, x.largs @ y.largs, MapId) in
      match (x.cond, y.cond) with
      | Some e, Some f -> Ite (PNonzero e, Ite (PNonzero f, both, call x), Ite (PNonzero f, call y, Nop))
      | Some e, None -> Ite (PNonzero e, both, call y)
      | None, Some f -> Ite (PNonzero f, both, call x)
      | None, None -> both)

let fresh = ref 0

(* the interleaved body, or the reason it is left alone *)
let same_args si sp iargs pargs =
  List.length pargs = List.length iargs && List.for_all2 (fun a b -> same a b) pargs (at si (Var sp) iargs)

let names () =
  incr fresh;
  (Printf.sprintf "ilvUp%d" !fresh, Printf.sprintf "ilvDown%d" !fresh)

(* `if e != 0: L(args[s := x])` *)
let level_if e l s x args = Ite (PNonzero e, Call (l, at s x args, MapId), Nop)

(* the level `if e != 0: L(args[s := x])` of a trip *)
let level e l s x args = { cond = Some e; lname = l; largs = at s x args }

(* the tree, P G C P' *)
let forward_tree file pl gl cl il =
  match (up_loop pl, up_loop gl, down_loop cl, down_loop_nonzero il) with
  | ( Some (sp, plo, ph, lp, pargs),
      Some (sg, glo, gh, lg, gargs),
      Some (sc, ch, lc, cargs),
      Some (si, ih, li, iargs) ) ->
      if not (same plo (Lit 1) && same glo (Lit 1)) then Error "a forward sweep does not start at level 1"
      else if not (same gh (Add (ph, Lit 1))) then
        Error "the G sweep is not one level longer than the P sweep"
      else if not (same ch ih && same ih ph) then Error "the back sweeps do not span the P sweep's levels"
      else if lp <> li || not (same_args si sp iargs pargs) then Error "the P sweep and its uncompute differ"
      else begin
        let u, w = names () in
        let forward =
          ForRange
            ( u,
              Lit 1,
              Add (gh, Lit 1),
              trip file
                (level (Sub (Var u, Lit 1)) lg sg (Sub (Var u, Lit 1)) gargs)
                (level (Sub (ph, Var u)) lp sp (Var u) pargs) )
        in
        let back =
          App
            ( ForRangeDown
                ( w,
                  ch,
                  trip file
                    (level (Sub (ih, Add (Var w, Lit 2))) li si (Add (Var w, Lit 2)) iargs)
                    { cond = None; lname = lc; largs = at sc (Var w) cargs } ),
              level_if (Sub (ih, Lit 1)) li si (Lit 1) iargs )
        in
        Ok (App (forward, back))
      end
  | _ -> Error "a sweep is not one loop of one level call"

(* its inverse, P C' G' P'.  C(s) reads P level s, so it runs beside P(s + 2); G(s) reads P level s - 1, so the
   uncomputed P(s + 1) runs beside it. *)
let inverse_tree file pl cl gl il =
  match (up_loop pl, up_loop cl, down_loop_nonzero gl, down_loop_nonzero il) with
  | ( Some (sp, plo, ph, lp, pargs),
      Some (sc, clo, ch, lc, cargs),
      Some (sg, gh, lg, gargs),
      Some (si, ih, li, iargs) ) ->
      if not (same plo (Lit 1) && same clo (Lit 0)) then
        Error "the first sweeps do not start at levels 1 and 0"
      else if not (same ch ph && same ih ph) then
        Error "the C and uncompute sweeps do not span the P sweep's levels"
      else if not (same gh (Add (ph, Lit 1))) then
        Error "the G sweep is not one level longer than the P sweep"
      else if lp <> li || not (same_args si sp iargs pargs) then Error "the P sweep and its uncompute differ"
      else begin
        let u, w = names () in
        let first =
          ForRange
            ( u,
              Lit 1,
              Add (ph, Lit 2),
              trip file
                (level (Sub (ph, Var u)) lp sp (Var u) pargs)
                (level (Sub (Var u, Lit 1)) lc sc (Sub (Var u, Lit 2)) cargs) )
        in
        let second =
          ForRangeDown
            ( w,
              gh,
              trip file (level (Var w) lg sg (Var w) gargs)
                (level (Sub (ih, Add (Var w, Lit 1))) li si (Add (Var w, Lit 1)) iargs) )
        in
        Ok (App (first, second))
      end
  | _ -> Error "a sweep is not one loop of one level call"

(* the interleaved body, or the reason it is left alone *)
let interleave (file : qppm_file) (body : ast) : (ast, string) result =
  match items body with
  | [ Call (p, pa, MapId); Call (g, ga, MapId); Call (c, ca, MapId); Call (i, ia, MapId) ] -> (
      let one name args = match bind file name args with Some b -> items b | None -> [] in
      match (one p pa, one g ga, one c ca, one i ia) with
      | [ a ], [ b ], [ c ], [ d ] -> (
          match forward_tree file a b c d with
          | Ok t -> Ok t
          | Error why -> ( match inverse_tree file a b c d with Ok t -> Ok t | Error _ -> Error why))
      | _ -> Error "a sweep is not one loop")
  | _ -> Error "not four calls"

(* the file, and the gadgets rewritten *)
let apply (file : qppm_file) : qppm_file * string list =
  fresh := 0;
  Hashtbl.reset pair_of;
  let done_ = ref [] in
  (* a tree's pair gadgets go before it, as its level gadgets do *)
  let gadgets =
    List.concat_map
      (fun (g : gadget) ->
        pairs := [];
        match interleave file g.gbody with
        | Ok b ->
            done_ := g.gname :: !done_;
            List.rev !pairs @ [ { g with gbody = b } ]
        | Error _ -> [ g ])
      file.gadgets
  in
  ({ file with gadgets }, List.rev !done_)

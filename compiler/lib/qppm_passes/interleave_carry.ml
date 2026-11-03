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

   Recognised by shape: a gadget whose body is exactly four calls, mapped by `id`, to gadgets whose bodies are
   those four loops, the first and last calling the same level gadget with the same arguments, with H read from
   the loop bounds.  Test: compiler/test/interleave_carry.ml (state vector on CainXu2026's own tree; wire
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
  | ForRange (s, lo, hi, b) -> (match single b with Some (Call (l, args, MapId)) -> Some (s, lo, hi, l, args) | _ -> None)
  | _ -> None

(* `for hi > s >= 0: L(args(s))` *)
let down_loop = function
  | ForRangeDown (s, hi, b) -> (match single b with Some (Call (l, args, MapId)) -> Some (s, hi, l, args) | _ -> None)
  | _ -> None

(* `for hi > s >= 0: if s != 0: L(args(s))` *)
let down_loop_nonzero = function
  | ForRangeDown (s, hi, b) ->
      let call x = match single x with Some (Call (l, args, MapId)) -> Some (l, args) | _ -> None in
      (match single b with
       | Some (Ite (PNonzero (Var s'), x, y)) when s = s' && items y = [] ->
           Option.map (fun (l, args) -> (s, hi, l, args)) (call x)
       | Some (Ite (PIsZero (Var s'), y, x)) when s = s' && items y = [] ->
           Option.map (fun (l, args) -> (s, hi, l, args)) (call x)
       | _ -> None)
  | _ -> None

let at s e args = List.map (subst_idx [ (s, e) ]) args

let fresh = ref 0

(* the interleaved body, or the reason it is left alone *)
let same_args si sp iargs pargs =
  List.length pargs = List.length iargs && List.for_all2 (fun a b -> same a b) pargs (at si (Var sp) iargs)

let names () = incr fresh; (Printf.sprintf "ilvUp%d" !fresh, Printf.sprintf "ilvDown%d" !fresh)

(* `if e != 0: L(args[s := x])` *)
let level_if e l s x args = Ite (PNonzero e, Call (l, at s x args, MapId), Nop)

(* the tree, P G C P' *)
let forward_tree pl gl cl il =
  match up_loop pl, up_loop gl, down_loop cl, down_loop_nonzero il with
  | Some (sp, plo, ph, lp, pargs), Some (sg, glo, gh, lg, gargs), Some (sc, ch, lc, cargs), Some (si, ih, li, iargs) ->
      if not (same plo (Lit 1) && same glo (Lit 1)) then Error "a forward sweep does not start at level 1"
      else if not (same gh (Add (ph, Lit 1))) then Error "the G sweep is not one level longer than the P sweep"
      else if not (same ch ih && same ih ph) then Error "the back sweeps do not span the P sweep's levels"
      else if lp <> li || not (same_args si sp iargs pargs) then Error "the P sweep and its uncompute differ"
      else begin
        let u, w = names () in
        let forward =
          ForRange (u, Lit 1, Add (gh, Lit 1),
            App (level_if (Sub (Var u, Lit 1)) lg sg (Sub (Var u, Lit 1)) gargs,
                 level_if (Sub (ph, Var u)) lp sp (Var u) pargs)) in
        let back =
          App (ForRangeDown (w, ch,
                 App (level_if (Sub (ih, Add (Var w, Lit 2))) li si (Add (Var w, Lit 2)) iargs,
                      Call (lc, at sc (Var w) cargs, MapId))),
               level_if (Sub (ih, Lit 1)) li si (Lit 1) iargs) in
        Ok (App (forward, back))
      end
  | _ -> Error "a sweep is not one loop of one level call"

(* its inverse, P C' G' P'.  C(s) reads P level s, so it runs beside P(s + 2); G(s) reads P level s - 1, so the
   uncomputed P(s + 1) runs beside it. *)
let inverse_tree pl cl gl il =
  match up_loop pl, up_loop cl, down_loop_nonzero gl, down_loop_nonzero il with
  | Some (sp, plo, ph, lp, pargs), Some (sc, clo, ch, lc, cargs), Some (sg, gh, lg, gargs), Some (si, ih, li, iargs) ->
      if not (same plo (Lit 1) && same clo (Lit 0)) then Error "the first sweeps do not start at levels 1 and 0"
      else if not (same ch ph && same ih ph) then Error "the C and uncompute sweeps do not span the P sweep's levels"
      else if not (same gh (Add (ph, Lit 1))) then Error "the G sweep is not one level longer than the P sweep"
      else if lp <> li || not (same_args si sp iargs pargs) then Error "the P sweep and its uncompute differ"
      else begin
        let u, w = names () in
        let first =
          ForRange (u, Lit 1, Add (ph, Lit 2),
            App (level_if (Sub (ph, Var u)) lp sp (Var u) pargs,
                 level_if (Sub (Var u, Lit 1)) lc sc (Sub (Var u, Lit 2)) cargs)) in
        let second =
          ForRangeDown (w, gh,
            App (level_if (Var w) lg sg (Var w) gargs,
                 level_if (Sub (ih, Add (Var w, Lit 1))) li si (Add (Var w, Lit 1)) iargs)) in
        Ok (App (first, second))
      end
  | _ -> Error "a sweep is not one loop of one level call"

(* the interleaved body, or the reason it is left alone *)
let interleave (file : qppm_file) (body : ast) : (ast, string) result =
  match items body with
  | [ Call (p, pa, MapId); Call (g, ga, MapId); Call (c, ca, MapId); Call (i, ia, MapId) ] ->
      let one name args = match bind file name args with Some b -> items b | None -> [] in
      (match one p pa, one g ga, one c ca, one i ia with
       | [ a ], [ b ], [ c ], [ d ] ->
           (match forward_tree a b c d with
            | Ok t -> Ok t
            | Error why -> (match inverse_tree a b c d with Ok t -> Ok t | Error _ -> Error why))
       | _ -> Error "a sweep is not one loop")
  | _ -> Error "not four calls"

(* the file, and the gadgets rewritten *)
let apply (file : qppm_file) : qppm_file * string list =
  fresh := 0;
  let done_ = ref [] in
  let gadgets = List.map (fun (g : gadget) ->
      match interleave file g.gbody with
      | Ok b -> done_ := g.gname :: !done_; { g with gbody = b }
      | Error _ -> g) file.gadgets in
  ({ file with gadgets }, List.rev !done_)

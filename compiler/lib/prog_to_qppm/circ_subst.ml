(* circ_subst.ml — substitution in a circuit that captures no variable.

   An expression that enters the body of a loop must keep its meaning there: if it reads a variable that the loop
   binds, the binder of the loop is renamed. *)

open Gexpr
open Prog

let predicate f = function
  | PIsZero e -> PIsZero (f e)
  | PNonzero e -> PNonzero (f e)
  | PTestBit (a, b) -> PTestBit (f a, f b)

let map_through f = function MGen e -> MGen (f e) | MTable es -> MTable (List.map f es)

(** Does [v] occur free in the circuit? *)
let rec reads (v : string) (c : circ) : bool =
  let e = mentions_e v in
  let under binder b = binder <> v && reads v b in
  match c with
  | CSkip -> false
  | CX_ q | CH q -> e q
  | CRz (a, b) | CCXg (a, b) | CMeasure (a, b) -> e a || e b
  | CCCX (a, b, t) -> e a || e b || e t
  | CCtrl (q, b) | CCif (q, b) | CEmbed (q, b) -> e q || reads v b
  | CSeq (a, b) -> reads v a || reads v b
  | CIte (p, a, b) -> List.exists e (Prog_check.pred_exprs p) || reads v a || reads v b
  | CCifPar (binder, n, k, p, b) ->
      e n || (binder <> v && (e k || List.exists e (Prog_check.pred_exprs p))) || under binder b
  | CForRange (binder, lo, hi, b) | CForRangeH (binder, lo, hi, b) -> e lo || e hi || under binder b
  | CForRangeDown (binder, hi, b) -> e hi || under binder b
  | CCall (_, args, m) -> List.exists e args || List.exists e (Prog_check.map_exprs m)

(** A name for the renamed binder [v] that none of [exprs] reads and that does not occur in [body]. *)
let fresh (v : string) (exprs : gexpr list) (body : circ) : string =
  let taken w = List.exists (mentions_e w) exprs || reads w body in
  let rec go i =
    let w = Printf.sprintf "__%s%s" v (if i = 0 then "" else "_" ^ string_of_int i) in
    if taken w then go (i + 1) else w
  in
  go 0

(** The binder of a loop with body [body], and the substitution for that body, when [s] enters it. *)
let enter (s : (string * gexpr) list) (v : string) (body : circ) : string * (string * gexpr) list =
  let s = List.filter (fun (name, _) -> name <> v) s in
  let captured (name, e) = mentions_e v e && reads name body in
  if List.exists captured s then
    let w = fresh v (List.map snd s) body in
    (w, (v, Var w) :: s)
  else (v, s)

let rec subst_circ (s : (string * gexpr) list) (c : circ) : circ =
  let e = subst_e s in
  let bound v body =
    let v, s = enter s v body in
    (v, subst_circ s body)
  in
  match c with
  | CSkip -> CSkip
  | CX_ q -> CX_ (e q)
  | CCXg (a, b) -> CCXg (e a, e b)
  | CCCX (a, b, t) -> CCCX (e a, e b, e t)
  | CH q -> CH (e q)
  | CRz (q, k) -> CRz (e q, e k)
  | CCtrl (q, b) -> CCtrl (e q, subst_circ s b)
  | CSeq (a, b) -> CSeq (subst_circ s a, subst_circ s b)
  | CMeasure (q, k) -> CMeasure (e q, e k)
  | CCif (k, b) -> CCif (e k, subst_circ s b)
  | CCifPar (v, n, k, p, b) ->
      (* the slot and the mask are in the scope of the binder too *)
      let scope = CSeq (CIte (p, CX_ k, CSkip), b) in
      let v, inner = enter s v scope in
      CCifPar (v, e n, subst_e inner k, predicate (subst_e inner) p, subst_circ inner b)
  | CEmbed (o, b) -> CEmbed (e o, subst_circ s b)
  | CForRange (v, lo, hi, b) ->
      let v, b = bound v b in
      CForRange (v, e lo, e hi, b)
  | CForRangeH (v, lo, hi, b) ->
      let v, b = bound v b in
      CForRangeH (v, e lo, e hi, b)
  | CForRangeDown (v, hi, b) ->
      let v, b = bound v b in
      CForRangeDown (v, e hi, b)
  | CIte (p, a, b) -> CIte (predicate e p, subst_circ s a, subst_circ s b)
  | CCall (name, args, m) ->
      let within = subst_e (List.filter (fun (v, _) -> v <> idx_var) s) in
      CCall (name, List.map e args, map_through within m)

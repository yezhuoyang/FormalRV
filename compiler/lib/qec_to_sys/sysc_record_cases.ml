(* `record-cases` (System, optional; needs the VM's record case, a draft awaiting the owner's approval): a guard on a
   band followed at once by the negated guard on the same band is one record case, its arms the two guards.

     when b: A ; when ¬b: B      becomes      case record b:  1: when b: A   0: when ¬b: B

   (each guard after the zero-target frame update that reads its band, as the expansion writes it).

   Exactly one of the two runs, so the scheduler lays them as alternatives from one start (`case_at`), the case's
   span the longer arm's, where two guards in a row take the sum.  Each arm keeps its guard, so the band is read,
   decoded and ordered exactly as before; the case only says the arms exclude each other, which the band's two
   parities make so.  The selector is a fresh name `rv_rcase<n>` the scheduler cannot evaluate; the listing prints
   it as `case record <the arms' band>:` (`Sys_ast.record_case`).  `case-rotations`' tree is made of such pairs. *)
open Sysc_ir

let count = ref 0
let prefix = "rv_rcase"

let reset () =
  count := 0

let rec flat = function Seq (a, b) -> flat a @ flat b | Skip -> [] | p -> [ p ]
let rebuild = function [] -> Skip | x :: r -> List.fold_left (fun a b -> Seq (a, b)) x r

let rec apply (p : prog) : prog =
  let fresh () = incr count; Gexpr.Var (prefix ^ string_of_int !count) in
  let rec go = function
    (* as the expansion writes a guard: the classical read of its bands, then the guard *)
    | (Op (Frame (b0, [])) as read) :: Guard (bs, a) :: Op (Frame (b1, [])) :: GuardNot (bs', b) :: rest
      when b0 = bs && b1 = bs && bs' = bs ->
        let sel = fresh () in
        read :: Cases (sel, [ (1, Guard (bs, apply a)); (0, seq read (GuardNot (bs, apply b))) ]) :: go rest
    | Guard (bs, a) :: GuardNot (bs', b) :: rest when bs = bs' ->
        let sel = fresh () in
        Cases (sel, [ (1, Guard (bs, apply a)); (0, GuardNot (bs, apply b)) ]) :: go rest
    | x :: rest -> one x :: go rest
    | [] -> [] in
  match p with
  | Seq _ -> rebuild (go (flat p))
  | _ -> (match go [ p ] with [ x ] -> x | xs -> rebuild xs)
and one = function
  | For (v, lo, hi, b) -> For (v, lo, hi, apply b)
  | Guard (bs, b) -> Guard (bs, apply b)
  | GuardNot (bs, b) -> GuardNot (bs, apply b)
  | Cases (s, arms) -> Cases (s, List.map (fun (j, b) -> (j, apply b)) arms)
  | x -> x

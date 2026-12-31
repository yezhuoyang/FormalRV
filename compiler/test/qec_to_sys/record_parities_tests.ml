(* `Record_parities`: a parity is rewritten to one with the same value for every record, and only where a listing
   could not state it. *)
open Formalrv_expr
open Formalrv_syntax
open Formalrv_qec_to_sys
open Gexpr
open Qec_ast

let record i = SelBits (CRec, { lo = i; hi = fold (Add (i, Lit 1)) }, 1)
let parity n mask i = ParityRec ("v", n, mask, [ record i ], { lo = Lit 9; hi = Lit 10 })

(* the terms that read a record, as the records they read: a parity is their exclusive or *)
let terms env = function
  | ParityRec (v, n, mask, [ SelBits (_, { lo; _ }, _) ], _) ->
      let value = Index_range.value in
      List.concat
        (List.init (value env n) (fun k ->
             let env = (v, k) :: env in
             if value env mask mod 2 = 1 then [ value env lo ] else []))
  | _ -> failwith "one parity"

(* a record that is read twice cancels *)
let odd l = List.filter (fun r -> List.length (List.filter (( = ) r) l) mod 2 = 1) (List.sort_uniq compare l)
let count env = function ParityRec (_, n, _, _, _) -> Index_range.value env n | _ -> 0

let normalized ~trips s =
  let file =
    {
      params = [ "n" ];
      witness = [];
      codes = [];
      merged_decls = [];
      fsurgery = [];
      gadgets = [];
      prog_formals = [];
      prog_q = None;
      prog_c = None;
      prog_anc = None;
      body = ForRange ("i", Lit 0, Lit trips, Stmt s);
      ftotals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit 0 };
    }
  in
  match (Record_parities.normalize ~point:[ ("n", 3) ] file).body with
  | ForRange (_, _, _, Stmt s) -> s
  | _ -> failwith "the loop is kept"

let check name ~trips ~kept s =
  let s' = normalized ~trips s in
  let at n = [ ("i", n); ("n", 3) ] in
  List.iter
    (fun n ->
      if odd (terms (at n) s) <> odd (terms (at n) s') then
        failwith (Printf.sprintf "%s: another parity at trip %d" name n);
      if count (at n) s' < 1 then failwith (name ^ ": a parity of no term is left"))
    (List.init trips Fun.id);
  if s = s' <> kept then failwith (name ^ if kept then ": it was changed" else ": it was not changed")

let one = Lit 1
and v = Var "v"
and i = Var "i"

let () =
  check "no term at the first trip" ~trips:4 ~kept:false (parity i one v);
  check "a mask over a count that can be zero" ~trips:4 ~kept:false
    (parity i (Mod (v, Lit 2)) (Add (v, Lit 2)));
  check "one record many times" ~trips:4 ~kept:false (parity (Lit 3) one i);
  check "one record under a mask" ~trips:4 ~kept:false (parity (Lit 5) (Mod (Add (v, i), Lit 2)) i);
  check "a parameter's count" ~trips:2 ~kept:true (parity (Var "n") one v);
  check "at least one term" ~trips:4 ~kept:true (parity (Add (i, Lit 1)) one v);
  print_endline "record parities keep their value"

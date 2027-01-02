(* The qubits and the record cells that the statements of a merge name, as keys: one qubit or cell has one key,
   however its index is written. *)

open Gexpr
open Sysc_ir
open Fragment_simulation

type substitution = (string * idx) list (* loop variables and formals *)

(* Reads of known tables at known entries are their values. *)
let rec resolve (e : idx) : idx =
  match e with
  | Arr (t, i) -> (
      match (fold (resolve i), Hashtbl.find_opt Sys_ast.listing_tables t) with
      | Lit j, Some a when j >= 0 && j < Array.length a -> Lit a.(j)
      | j, _ -> Arr (t, j))
  | Add (a, b) -> Add (resolve a, resolve b)
  | Sub (a, b) -> Sub (resolve a, resolve b)
  | Mul (a, b) -> Mul (resolve a, resolve b)
  | Div (a, b) -> Div (resolve a, resolve b)
  | Mod (a, b) -> Mod (resolve a, resolve b)
  | e -> e

let close (sub : substitution) e = fold (resolve (fold (subst_idx sub e)))
let index sub e = Polynomial_forms.canon_key (close sub e)

let number ~what sub e =
  match close sub e with Lit j -> j | e -> mismatch "%s: `%s` is not a number" what (pp e)

(* The qubit at [e] of an invented group, by its absolute place among the ancilla. *)
let of_group sub group e = "A:" ^ index sub (Add (Var (Expand_env.base_var group), e))

let qubit sub = function
  | QD e -> "D:" ^ index sub e
  | QG (g, e) -> of_group sub g e
  | QA e | QP e -> "A:" ^ index sub e

(* Cell [i] of a band: an invented group's, or one that a unit names by an absolute index (R); a source cell (S);
   the merge's own outcome band in the unit's `.qec` frame (Q); a syndrome (Y). *)
let cell ?(absolute = false) sub (b : band) (i : int) =
  match b with
  | BI (g, lo, _) -> "R:" ^ index sub (Add (Var (Expand_env.base_var g), Add (lo, Lit i)))
  | BS (_, e) -> "S:" ^ index sub (Add (e, Lit i))
  | BQ (Rec, lo, _) -> (if absolute then "R:" else "Q:") ^ index sub (Add (lo, Lit i))
  | BQ (Syn, lo, _) | BA (_, lo, _) -> "Y:" ^ index sub (Add (lo, Lit i))

(* The first bit of the merge's outcome. *)
let outcome (out : Qec_ast.band) = "Q:" ^ index [] out.lo

let width ~what sub (b : band) =
  match b with BS _ -> 1 | BQ (_, _, w) | BI (_, _, w) | BA (_, _, w) -> number ~what sub w

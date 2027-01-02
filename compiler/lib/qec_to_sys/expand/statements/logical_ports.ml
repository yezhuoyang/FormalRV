(* P2 expand: the blocks of `LogicalAncilla` in scope, each with the qubit group that holds it. *)

open Gexpr
open Sysc_ir
open Expand_env

(** Block [lo + j] of `LogicalAncilla` is block [j], of [n] qubits, of the group [g], for every j < [count].
*)
let hold (e : env) ~(lo : idx) ~(count : int) ~(n : int) (g : string) : unit =
  for j = 0 to count - 1 do
    e.port <- (key "LogicalAncilla" (fold (Add (lo, Lit j))), (g, Lit (j * n))) :: e.port
  done

(* `alloc LogicalAncilla[b)`: a fresh group of blocks of [n] qubits. A band of symbolic width is known by its first
   block. *)
let allocate (e : env) (b : Qec_ast.band) ~(n : int) : string * prog =
  let w = width_of b and g = fresh e "p" in
  let blocks =
    match fold w with
    | Lit k ->
        hold e ~lo:b.Qec_ast.lo ~count:k ~n g;
        k
    | _ ->
        e.port <- (key "LogicalAncilla" b.Qec_ast.lo, (g, Lit 0)) :: e.port;
        -1
  in
  e.port_bands <- (fold b.Qec_ast.lo, blocks, g) :: e.port_bands;
  (g, Def (g, fold (Mul (w, Lit n)), GPhys))

(** Blocks of the file's code, which the machine maintains. *)
let of_file_code (e : env) (b : Qec_ast.band) : prog =
  let g, def = allocate e b ~n:(n_of e) in
  port_groups := (e.unit_name, g) :: !port_groups;
  def

(** Blocks of a declared code, numbered in LogicalAncilla's frame. Their group is not a maintained patch: the
    VM charges patches to the one code of `LogicalAncilla`, so these blocks' rounds are the listing's own
    extractions. *)
let of_declared_code (e : env) (code : string) (b : Qec_ast.band) : prog =
  let n = (code_of_family e (Qec_ast.lanc_of code)).Code.n in
  let g, def = allocate e b ~n in
  Hashtbl.replace port_group_n g n;
  def

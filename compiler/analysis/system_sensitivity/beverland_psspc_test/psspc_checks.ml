(* What the tests of the PSSPC transform share: Pauli factors, quarter rotations and small sources. *)

open Formalrv_compile
open Gexpr
open Qppm_ast

let check label condition = if not condition then failwith label
let factor kind q = { kind; qubit = Lit q; reg = Q; sel = None }

let quarter ?(negative = false) axis =
  let rotation = { rneg = negative; rexp = Lit 2; raxis = axis } in
  Frame_quarters.{ rotation; original = Ppmc.quarter_rot (Lit 0) (Lit 0) rotation; ctx = Plain }

(* the measurements that make a list of rotations *)
let core rotations =
  let p, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) rotations in
  p

(* a Hadamard, and an S or S-dagger, on one wire *)
let hq q = core (Ppmc.h_rots_sym q)

let sq ?(negative = false) q =
  core [ { rneg = negative; rexp = Lit 2; raxis = [ { kind = Z; qubit = q; reg = Q; sel = None } ] } ]

let h = hq (Lit 0)

(* a program without gadgets *)
let source ?(qubits = 1) ?(bits = 0) body =
  { empty_file with prog_qubits = Some (Lit qubits); prog_bits = Some (Lit bits); prog_body = Some body }

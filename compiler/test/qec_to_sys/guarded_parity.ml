(* C2's fragment simulator with classical control (`product-ladders`, S1 phase 2a): a record
   parity of source cells, a guard on that record, and the refusals.  The simulator must run a
   guarded operation exactly when its record is 1, refuse a guard on a measured record (it does
   not branch), and refuse a parity over several bands (a conjunction, not affine). *)
open Formalrv_compile
open Sysc_ir

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let raises f =
  try
    ignore (f ());
    false
  with Fragment_simulation.Mismatch _ -> true

let key _ (q : qubit) =
  match q with
  | QD e -> "d:" ^ Gexpr.pp e
  | QG (g, e) -> g ^ ":" ^ Gexpr.pp e
  | QA e -> "a:" ^ Gexpr.pp e
  | QP e -> "p:" ^ Gexpr.pp e

let is_data k = String.length k > 2 && String.sub k 0 2 = "d:"
let q = QG ("w", Gexpr.Lit 0)
let rec_ i = BI ("r", Gexpr.Lit i, Gexpr.Lit 1)
let src i = BS (Qppm_ast.C, Gexpr.Lit i)

(* p := XOR over v < 2 of (src[v] AND mask); when p: X q; measure Z q -> r1 *)
let fragment ~mask ~(guard_on : band) =
  let guards = Hashtbl.create 2 in
  Hashtbl.replace guards 0 [ guard_on ];
  let ops =
    [
      (Parity ("v", Gexpr.Lit 2, mask, [ BS (Qppm_ast.C, Gexpr.Var "v") ], rec_ 0, Gexpr.Lit 2), []);
      (G1 ("X", q), [ (Fragment_simulation.guard_name, 0) ]);
      (Meas (Sys_ast.BZ, q, rec_ 1), []);
    ]
  in
  (ops, Hashtbl.find guards)

let outcome ~source ~mask =
  let ops, guards = fragment ~mask ~guard_on:(rec_ 0) in
  let sim = Fragment_simulation.simulate ~key ~is_data ~source ~guards ops in
  Hashtbl.find sim.Fragment_simulation.outs (Fragment_simulation.bkey [] (rec_ 1))

let () =
  let src_is l k = List.mem k (List.map (fun i -> Fragment_simulation.bkey [] (src i)) l) in
  (* src = (1, 0), mask 1: p = 1, X runs, outcome 1 *)
  check "guard taken when the parity of the source cells is 1"
    (outcome ~source:(src_is [ 0 ]) ~mask:(Gexpr.Lit 1) = Sysc_stab.aconst true);
  (* src = (1, 1): p = 0, X skipped *)
  check "guard skipped when the parity is 0"
    (outcome ~source:(src_is [ 0; 1 ]) ~mask:(Gexpr.Lit 1) = Sysc_stab.aconst false);
  (* src = (1, 1), mask selects v = 0 only: p = 1 *)
  check "the mask selects the terms"
    (outcome ~source:(src_is [ 0; 1 ]) ~mask:(Gexpr.Sub (Gexpr.Lit 1, Gexpr.Var "v")) = Sysc_stab.aconst true);
  (* a guard on a measured record *)
  check "a guard on a measured record is refused"
    (raises (fun () ->
         let guards = Hashtbl.create 1 in
         Hashtbl.replace guards 0 [ rec_ 5 ];
         Fragment_simulation.simulate ~key ~is_data
           ~source:(fun _ -> true)
           ~guards:(Hashtbl.find guards)
           [
             (G1 ("H", QG ("m", Gexpr.Lit 0)), []);
             (Meas (Sys_ast.BZ, QG ("m", Gexpr.Lit 0), rec_ 5), []);
             (G1 ("X", q), [ (Fragment_simulation.guard_name, 0) ]);
           ]));
  (* a parity over two bands *)
  check "a parity over two bands is refused"
    (raises (fun () ->
         Fragment_simulation.simulate ~key ~is_data
           ~source:(fun _ -> true)
           [ (Parity ("v", Gexpr.Lit 1, Gexpr.Lit 1, [ src 0; src 1 ], rec_ 0, Gexpr.Lit 2), []) ]));
  (* a source cell without a source function, as before *)
  check "a source cell without source values is refused"
    (raises (fun () ->
         Fragment_simulation.simulate ~key ~is_data
           [ (Parity ("v", Gexpr.Lit 1, Gexpr.Lit 1, [ src 0 ], rec_ 0, Gexpr.Lit 1), []) ]));
  if !fails > 0 then exit 1

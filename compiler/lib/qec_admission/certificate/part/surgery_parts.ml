(* The certificate of one part of a surgery, against its code and the code's declared symmetries. *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal

exception Invalid = Surgery_refusal.Invalid

(* A part that passed, as a system reads it. *)
type part_view = {
  rows : Part_rows.t;
  gives : Part_products.given list;
  declared_flips : Bytes.t array; (* of each declared row (X rows, then Z rows): the new checks it flips *)
  frame_flips : Bytes.t list; (* of each `by` operator *)
  kernel : (Bytes.t * Bytes.t) list; (* Part_products.kernel *)
}

(* A-Y1 : a declared symmetry is a code automorphism of the declared form, exactly:
   every check maps to the check of the shifted index and every orbit row to the row of the shifted label, as
   operators (sign included). *)
let check_symmetry (codes : Code.block list) (y : code_symmetry) =
  let code =
    match Part_rows.code_named codes y.ycode with
    | Some c -> c
    | None -> refuse "symmetry `%s` names undeclared code `%s`" y.yname y.ycode
  in
  let refuse fmt = Printf.ksprintf (refuse "symmetry `%s`: %s" y.yname) fmt in
  let n = code.n and m = y.yorder in
  if n mod m <> 0 then refuse "%d qubits are not whole blocks of %d" n m;
  let stabs = Array.of_list code.stabs in
  if Array.length stabs mod m <> 0 then refuse "%d checks are not whole blocks of %d" (Array.length stabs) m;
  let maps (o : Code.oper) o' =
    equal (of_oper n { o with sites = List.map (fun (q, l) -> (sym_cyc m q 1, l)) o.sites }) (of_oper n o')
  in
  Array.iteri
    (fun i o ->
      let i' = sym_cyc m i 1 in
      if not (maps o stabs.(i')) then refuse "check %d is not mapped to check %d" i i')
    stabs;
  let labels = y.ystride * m in
  if labels > code.k then refuse "%d orbit labels exceed k = %d" labels code.k;
  List.iter
    (fun (name, rows) ->
      let rows = Array.of_list rows in
      for i = 0 to labels - 1 do
        let j = sym_label y.ystride m i 1 in
        if not (maps rows.(i) rows.(j)) then refuse "log%s[%d] is not mapped to log%s[%d]" name i name j
      done)
    [ ("X", code.log_x); ("Z", code.log_z) ]

let check_part ?(syms : code_symmetry list = []) (codes : Code.block list) (part : surgery_part) : part_view =
  let rows = Part_rows.read codes part in
  Part_commutation.(check_news rows (representatives syms rows));
  Part_commutation.check_fluxes rows;
  let gives = Part_products.gives rows in
  Part_products.check_sizes rows;
  let frames = Part_frames.frames rows gives in
  let declared_flips = Array.map (Part_rows.flips rows) (Declared_rows.of_code rows.code) in
  let kernel = Part_products.kernel rows declared_flips in
  Part_products.check_exact rows gives kernel;
  Part_frames.check_complete rows gives declared_flips frames;
  {
    rows;
    gives;
    declared_flips;
    frame_flips = List.map (fun (f : Part_frames.frame) -> f.flipped) frames;
    kernel;
  }

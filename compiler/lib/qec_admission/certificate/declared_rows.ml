(* The declared logical rows of a code, as Pauli strings on its data qubits: label j < k is the X row j, label
   k + j the Z row j. *)

open Surgery_algebra
open Surgery_refusal

(* For each declared row, the declared rows it anticommutes with.  A string that is a product of declared rows
   anticommutes with a declared row exactly when an odd number of its factors do, so the class of a `gives` string
   is the XOR of its factors' columns: computed once per code, not once per part and per system (a part of LP24
   compared each of its 1,456 `gives` strings with all 2,960 declared rows, three times over).  Keyed by the code
   value itself. *)
let cache : (string, Code.block * ps array * Bytes.t option array) Hashtbl.t = Hashtbl.create 4
let label k j = if j < k then (Qppm_ast.X, j) else (Qppm_ast.Z, j - k)

let rows_and_columns (code : Code.block) =
  match Hashtbl.find_opt cache code.name with
  | Some (c, rows, columns) when c == code -> (rows, columns)
  | _ ->
      let rows = Array.init (2 * code.k) (fun j -> product_of_rows code.n code [ label code.k j ]) in
      let columns = Array.make (2 * code.k) None in
      Hashtbl.replace cache code.name (code, rows, columns);
      (rows, columns)

let of_code code = fst (rows_and_columns code)

let column code j : Bytes.t =
  let rows, columns = rows_and_columns code in
  match columns.(j) with
  | Some c -> c
  | None ->
      let c = bv (Array.length rows) in
      Array.iteri (fun j' r -> if not (commute r rows.(j)) then flip c j') rows;
      columns.(j) <- Some c;
      c

(* The declared rows that the product of [ops] anticommutes with. *)
let class_of (code : Code.block) (ops : (Qppm_ast.pkind * int) list) : Bytes.t =
  let k = code.k in
  let sum = bv (2 * k) in
  List.iter
    (fun (l, i) ->
      if i < 0 || i >= k then
        refuse "logical row %s[%d] is not declared by code `%s`" (Qppm_ast.pkind_pretty l) i code.name;
      let labels = match l with Qppm_ast.X -> [ i ] | Z -> [ k + i ] | Y -> [ i; k + i ] in
      List.iter (fun j -> xor_into sum (column code j)) labels)
    ops;
  sum

let names ops =
  String.concat "" (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (Qppm_ast.pkind_pretty l) i) ops)

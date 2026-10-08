(* GF(2) bit rows and Pauli strings with a Z4 phase, shared by the high-rate surgery certificate
   (Qec_surgery_certificate) and its generator (Surgery_generator). The generator is not trusted: the
   certificate re-derives everything it checks from the declared code and the printed rows. *)
(* ---- Pauli strings over nq qubits: i^e X^x Z^z ---- *)
type ps = { x : Bytes.t; z : Bytes.t; mutable e : int }
let mk nq = { x = Bytes.make ((nq + 7) / 8) '\000'; z = Bytes.make ((nq + 7) / 8) '\000'; e = 0 }
let get b i = (Char.code (Bytes.get b (i / 8)) lsr (i mod 8)) land 1 = 1
let flip b i = Bytes.set b (i / 8) (Char.chr (Char.code (Bytes.get b (i / 8)) lxor (1 lsl (i mod 8))))
let popcount64 v =
  let v = Int64.sub v (Int64.logand (Int64.shift_right_logical v 1) 0x5555555555555555L) in
  let v = Int64.add (Int64.logand v 0x3333333333333333L) (Int64.logand (Int64.shift_right_logical v 2) 0x3333333333333333L) in
  let v = Int64.logand (Int64.add v (Int64.shift_right_logical v 4)) 0x0F0F0F0F0F0F0F0FL in
  Int64.to_int (Int64.shift_right_logical (Int64.mul v 0x0101010101010101L) 56)
let popcount_and a b =
  let n = Bytes.length a in
  let w = n / 8 and c = ref 0 in
  for i = 0 to w - 1 do
    c := !c + popcount64 (Int64.logand (Bytes.get_int64_le a (8 * i)) (Bytes.get_int64_le b (8 * i)))
  done;
  for i = 8 * w to n - 1 do
    let v = ref (Char.code (Bytes.get a i) land Char.code (Bytes.get b i)) in
    while !v <> 0 do incr c; v := !v land (!v - 1) done
  done; !c
let xor_into a b =
  let n = Bytes.length a in
  let w = n / 8 in
  for i = 0 to w - 1 do
    Bytes.set_int64_le a (8 * i) (Int64.logxor (Bytes.get_int64_le a (8 * i)) (Bytes.get_int64_le b (8 * i)))
  done;
  for i = 8 * w to n - 1 do
    Bytes.set a i (Char.chr (Char.code (Bytes.get a i) lxor Char.code (Bytes.get b i)))
  done
let copy p = { x = Bytes.copy p.x; z = Bytes.copy p.z; e = p.e }
(* p := p * q *)
let mul_into p q =
  p.e <- (p.e + q.e + 2 * popcount_and p.z q.x) land 3;
  xor_into p.x q.x;
  xor_into p.z q.z
let commute p q = (popcount_and p.x q.z + popcount_and p.z q.x) land 1 = 0
let add_letter p q (l : Code.pauli) =
  (* multiply on the right by the single-qubit Pauli l at q: i^e X^x Z^z . X_q picks up (-1)^{z_q} *)
  match l with
  | Code.PX -> if get p.z q then p.e <- (p.e + 2) land 3; flip p.x q
  | Code.PZ -> flip p.z q
  | Code.PY -> p.e <- (p.e + 1 + (if get p.z q then 2 else 0)) land 3; flip p.x q; flip p.z q
let of_oper nq (o : Code.oper) =
  let p = mk nq in
  List.iter (fun (q, l) -> add_letter p q l) o.sites;
  if o.negative then p.e <- (p.e + 2) land 3; p
let code_pauli = function Qppm_ast.X -> Code.PX | Qppm_ast.Y -> Code.PY | Qppm_ast.Z -> Code.PZ
let equal p q = p.e = q.e && Bytes.equal p.x q.x && Bytes.equal p.z q.z
let zero_on p lo hi =
  let ok = ref true in for i = lo to hi - 1 do if get p.x i || get p.z i then ok := false done; !ok

(* ---- GF(2) rank of bit rows (x then z), optionally eliminating chosen columns first ---- *)
let row_bits nq p =
  let b = Bytes.make ((2 * nq + 7) / 8) '\000' in
  for i = 0 to nq - 1 do if get p.x i then flip b i; if get p.z i then flip b (nq + i) done; b
(* rows that remain after eliminating every pivot found in [cols]: the subspace zero on [cols] *)
let eliminate_on (rows : Bytes.t list) (cols : int list) : Bytes.t list =
  let rows = ref (List.map Bytes.copy rows) in
  List.iter (fun c ->
      match List.partition (fun r -> get r c) !rows with
      | [], _ -> ()
      | piv :: others, rest ->
          List.iter (fun r -> xor_into r piv) others;
          rows := others @ rest)
    cols;
  !rows
let rank (rows : Bytes.t list) (ncols : int) : int =
  let rows = ref (List.map Bytes.copy rows) and r = ref 0 in
  for c = 0 to ncols - 1 do
    match List.partition (fun row -> get row c) !rows with
    | [], _ -> ()
    | piv :: others, rest -> List.iter (fun row -> xor_into row piv) others; rows := others @ rest; incr r
  done; !r


(* the product of declared logical rows of a code, as a Pauli string on its n data qubits (+ padding) *)
let logical_row (code : Code.block) (l : Qppm_ast.pkind) (i : int) =
  let rows = match l with Qppm_ast.X -> code.log_x | _ -> code.log_z in
  if i >= List.length rows then failwith (Printf.sprintf "logical row %s[%d] is not declared by code `%s`" (Qppm_ast.pkind_pretty l) i code.name);
  List.nth rows i

let product_of_rows nq code ops =
  let p = mk nq in
  List.iter (fun (l, i) ->
      match l with
      | Qppm_ast.Y ->
          (* Y_i = i X_i Z_i on the logical level *)
          mul_into p (of_oper nq (logical_row code Qppm_ast.X i));
          mul_into p (of_oper nq (logical_row code Qppm_ast.Z i));
          p.e <- (p.e + 1) land 3
      | l -> mul_into p (of_oper nq (logical_row code l i)))
    ops; p


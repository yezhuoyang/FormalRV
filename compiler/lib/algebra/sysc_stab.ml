(* A stabilizer simulator whose signs are affine forms over GF(2) in the
   measurement outcomes (Aaronson-Gottesman tableau with symbolic phases).

   Used by the template checker C2: a template is simulated once, with every
   random measurement outcome a fresh variable and every deterministic outcome
   an affine form in earlier ones, so a single run covers every branch. *)

(* Affine forms: constant bit xor a set of variables *)

type aff = { c : bool; vs : int list } (* vs sorted, distinct *)

let aconst b = { c = b; vs = [] }
let avar v = { c = false; vs = [ v ] }

let rec xor_vs a b =
  match (a, b) with
  | [], x | x, [] -> x
  | x :: xs, y :: ys -> if x = y then xor_vs xs ys else if x < y then x :: xor_vs xs b else y :: xor_vs a ys

let axor a b = { c = a.c <> b.c; vs = xor_vs a.vs b.vs }
let aflip a = { a with c = not a.c }

let aff_pretty a =
  let t = List.map (fun v -> "m" ^ string_of_int v) a.vs in
  match (a.c, t) with
  | false, [] -> "0"
  | true, [] -> "1"
  | false, _ -> String.concat "+" t
  | true, _ -> "1+" ^ String.concat "+" t

(* Bit rows *)

type row = { x : Bytes.t; z : Bytes.t; mutable s : aff }

let words n = (n + 63) / 64
let mk_bits n = Bytes.make (8 * words n) '\000'
let get b i = Char.code (Bytes.get b (i lsr 3)) land (1 lsl (i land 7)) <> 0

let set b i v =
  let k = i lsr 3 and m = 1 lsl (i land 7) in
  let c = Char.code (Bytes.get b k) in
  Bytes.set b k (Char.chr (if v then c lor m else c land lnot m land 255))

let xor_into dst src =
  for w = 0 to (Bytes.length dst / 8) - 1 do
    Bytes.set_int64_le dst (8 * w)
      (Int64.logxor (Bytes.get_int64_le dst (8 * w)) (Bytes.get_int64_le src (8 * w)))
  done

let copy_row r = { x = Bytes.copy r.x; z = Bytes.copy r.z; s = r.s }

(* The phase exponent (mod 4) contributed when multiplying P1 * P2 on one qubit. *)
let g x1 z1 x2 z2 =
  match (x1, z1) with
  | false, false -> 0
  | true, true -> (if z2 then 1 else 0) - if x2 then 1 else 0
  | true, false -> (if z2 then 1 else 0) * if x2 then 1 else -1
  | false, true -> (if x2 then 1 else 0) * if z2 then -1 else 1

(* Set bits of a 64-bit word (SWAR). *)
let popcount64 (x : int64) : int =
  let open Int64 in
  let x = sub x (logand (shift_right_logical x 1) 0x5555555555555555L) in
  let x = add (logand x 0x3333333333333333L) (logand (shift_right_logical x 2) 0x3333333333333333L) in
  let x = logand (add x (shift_right_logical x 4)) 0x0F0F0F0F0F0F0F0FL in
  to_int (shift_right_logical (mul x 0x0101010101010101L) 56)

(* The sum over qubits of `g`, a word at a time.  With (x1, z1) the factor of i and
   (x2, z2) that of h: where i has Y, g = z2 - x2; X, g = z2 (2 x2 - 1); Z, g = x2 (1 - 2 z2).
   So g = +1 exactly on `plus` and -1 exactly on `minus` (disjoint), 0 elsewhere. *)
let phase_sum (i : row) (h : row) : int =
  let open Int64 in
  let e = ref 0 in
  for w = 0 to (Bytes.length i.x / 8) - 1 do
    let x1 = Bytes.get_int64_le i.x (8 * w) and z1 = Bytes.get_int64_le i.z (8 * w) in
    if x1 <> 0L || z1 <> 0L then begin
      let x2 = Bytes.get_int64_le h.x (8 * w) and z2 = Bytes.get_int64_le h.z (8 * w) in
      let y = logand x1 z1 and xo = logand x1 (lognot z1) and zo = logand (lognot x1) z1 in
      let plus =
        logor
          (logand y (logand z2 (lognot x2)))
          (logor (logand xo (logand z2 x2)) (logand zo (logand x2 (lognot z2))))
      in
      let minus =
        logor
          (logand y (logand x2 (lognot z2)))
          (logor (logand xo (logand z2 (lognot x2))) (logand zo (logand x2 z2)))
      in
      e := !e + popcount64 plus - popcount64 minus
    end
  done;
  !e

(* h := i * h  (the Pauli product, sign tracked). *)
let rowmul (_n : int) (h : row) (i : row) =
  let e = phase_sum i h in
  let e = ((e mod 4) + 4) mod 4 in
  if e <> 0 && e <> 2 then invalid_arg "stabilizer rowsum with imaginary phase";
  let s = axor h.s i.s in
  h.s <- (if e = 2 then aflip s else s);
  xor_into h.x i.x;
  xor_into h.z i.z

(* The tableau: rows 0..n-1 destabilizers, n..2n-1 stabilizers *)

type t = { n : int; rows : row array; mutable next_var : int }

let create (n : int) : t =
  (* |0..0>: destabilizer i = X_i, stabilizer i = Z_i. *)
  let rows =
    Array.init (2 * n) (fun r ->
        let row = { x = mk_bits n; z = mk_bits n; s = aconst false } in
        if r < n then set row.x r true else set row.z (r - n) true;
        row)
  in
  { n; rows; next_var = 0 }

let fresh_var t =
  let v = t.next_var in
  t.next_var <- v + 1;
  v

(* A gate acts on every row by itself (conjugation is row-local), so a run of gates is one pass over the rows,
   each row taking every gate of the run in order (the template checker runs tens of thousands of gates on
   tableaux of thousands of rows).  A qubit's byte and mask are computed once per gate. *)
let byte_of b k = Char.code (Bytes.unsafe_get b k)
let toggle b k m = Bytes.unsafe_set b k (Char.unsafe_chr (byte_of b k lxor m))

(* a gate on rows: H, S, X, Z on (byte, mask); CNOT on (control byte, mask, target byte, mask) *)
type rgate =
  | RH of int * int
  | RS of int * int
  | RX of int * int
  | RZ of int * int
  | RCX of int * int * int * int

let at a = (a lsr 3, 1 lsl (a land 7))

let apply_row (g : rgate) (r : row) =
  match g with
  | RH (k, m) ->
      let xa = byte_of r.x k land m <> 0 and za = byte_of r.z k land m <> 0 in
      if xa && za then r.s <- aflip r.s;
      if xa <> za then (
        toggle r.x k m;
        toggle r.z k m)
  | RS (k, m) ->
      if byte_of r.x k land m <> 0 then begin
        if byte_of r.z k land m <> 0 then r.s <- aflip r.s;
        toggle r.z k m
      end
  | RX (k, m) -> if byte_of r.z k land m <> 0 then r.s <- aflip r.s
  | RZ (k, m) -> if byte_of r.x k land m <> 0 then r.s <- aflip r.s
  | RCX (ka, ma, kb, mb) ->
      let xa = byte_of r.x ka land ma <> 0 and zb = byte_of r.z kb land mb <> 0 in
      if xa || zb then begin
        let xb = byte_of r.x kb land mb <> 0 and za = byte_of r.z ka land ma <> 0 in
        if xa && zb && xb = za then r.s <- aflip r.s;
        if xa then toggle r.x kb mb;
        if zb then toggle r.z ka ma
      end

(* a run of gates, in order, in one pass over the rows *)
let apply_gates t (gs : rgate array) =
  match Array.length gs with
  | 0 -> ()
  | 1 ->
      let g = gs.(0) in
      Array.iter (fun r -> apply_row g r) t.rows
  | _ -> Array.iter (fun r -> Array.iter (fun g -> apply_row g r) gs) t.rows

(* the named gates as row gates *)
let rgates1 (name : string) (a : int) : rgate list =
  let k, m = at a in
  match name with
  | "H" -> [ RH (k, m) ]
  | "S" -> [ RS (k, m) ]
  | "Sdg" -> [ RS (k, m); RS (k, m); RS (k, m) ]
  | "X" -> [ RX (k, m) ]
  | "Z" -> [ RZ (k, m) ]
  | "Y" -> [ RX (k, m); RZ (k, m) ]
  | g -> invalid_arg ("stabilizer simulator: unknown gate " ^ g)

let rgates2 (name : string) (a : int) (b : int) : rgate list =
  let ka, ma = at a and kb, mb = at b in
  let cx = RCX (ka, ma, kb, mb) and hb = RH (kb, mb) and sb = RS (kb, mb) in
  match name with
  | "CNOT" -> [ cx ]
  | "CZ" -> [ hb; cx; hb ]
  | "CY" -> [ sb; sb; sb; cx; sb ]
  | g -> invalid_arg ("stabilizer simulator: unknown gate " ^ g)

let h t a = apply_gates t (Array.of_list (rgates1 "H" a))
let s t a = apply_gates t (Array.of_list (rgates1 "S" a))
let cnot t a b = apply_gates t (Array.of_list (rgates2 "CNOT" a b))

let cz t a b =
  h t b;
  cnot t a b;
  h t b

let gate1 t name a = apply_gates t (Array.of_list (rgates1 name a))
let gate2 t name a b = apply_gates t (Array.of_list (rgates2 name a b))

(* A row's sites, the letter of each (Y where both bits are set), in qubit order, a byte at a time: a
   comparison reads every stabilizer of a tableau of thousands of qubits. *)
let row_sites (r : row) (n : int) : (int * Code.pauli) list =
  let acc = ref [] in
  for k = (n - 1) / 8 downto 0 do
    let x = Char.code (Bytes.unsafe_get r.x k) and z = Char.code (Bytes.unsafe_get r.z k) in
    if x lor z <> 0 then
      for b = 7 downto 0 do
        let q = (8 * k) + b in
        if q < n then begin
          let xb = x land (1 lsl b) <> 0 and zb = z land (1 lsl b) <> 0 in
          if xb || zb then acc := (q, if xb && zb then Code.PY else if xb then Code.PX else Code.PZ) :: !acc
        end
      done
  done;
  !acc

(* A Pauli operator as a row (sign +). *)
let pauli_row n (sites : (int * Code.pauli) list) : row =
  let r = { x = mk_bits n; z = mk_bits n; s = aconst false } in
  List.iter
    (fun (q, p) ->
      match p with
      | Code.PX -> set r.x q true
      | Code.PZ -> set r.z q true
      | Code.PY ->
          set r.x q true;
          set r.z q true)
    sites;
  r

let anticommutes _n (a : row) (b : row) =
  (* the symplectic product, a word at a time *)
  let open Int64 in
  let c = ref 0 in
  for w = 0 to (Bytes.length a.x / 8) - 1 do
    let t =
      logxor
        (logand (Bytes.get_int64_le a.x (8 * w)) (Bytes.get_int64_le b.z (8 * w)))
        (logand (Bytes.get_int64_le a.z (8 * w)) (Bytes.get_int64_le b.x (8 * w)))
    in
    c := !c + popcount64 t
  done;
  !c land 1 = 1

(* Anticommutation with a Pauli given by few distinct sites: a bit test per site, not the full-width product
   (the template checker measures one qubit at a time on tableaux of thousands of qubits). *)
let sparse_limit = 64

let anti_sites (r : row) (sites : (int * Code.pauli) list) : bool =
  List.fold_left
    (fun acc (q, p) ->
      let x = get r.x q and z = get r.z q in
      acc <> match p with Code.PX -> z | Code.PZ -> x | Code.PY -> x <> z)
    false sites

let distinct_sites (sites : (int * Code.pauli) list) =
  let qs = List.sort compare (List.map fst sites) in
  let rec ok = function a :: (b :: _ as r) -> a <> b && ok r | _ -> true in
  ok qs

(* the anticommutation test of rows against the Pauli of [sites] (row [p]) *)
let anti_test (n : int) (sites : (int * Code.pauli) list) (p : row) : row -> bool =
  if List.length sites <= sparse_limit && distinct_sites sites then fun r -> anti_sites r sites
  else fun r -> anticommutes n r p

(* Rows use the Aaronson-Gottesman encoding: (x, z) = (1, 1) is the letter Y,
   so a row is a Hermitian Pauli product and its sign is its eigenvalue sign. *)
(* Measure the observable (+1 or -1) * sites; return the outcome as an affine
   form (0 means the +1 eigenvalue of the signed observable). *)
let measure (t : t) ?(negative = false) (sites : (int * Code.pauli) list) : aff =
  let n = t.n in
  let p = pauli_row n sites in
  let anti_p = anti_test n sites p in
  let base_flip = negative in
  let anti = List.filter (fun r -> anti_p t.rows.(r)) (List.init n (fun i -> n + i)) in
  match anti with
  | pr :: _ ->
      (* Random outcome. *)
      (* Row pr - n (pr's own destabilizer) is overwritten below; it anticommutes
         with row pr, so it is not multiplied. *)
      (* No outcome reads a destabilizer's sign (a deterministic outcome is a product of stabilizers, and a
         destabilizer only ever takes a stabilizer's copy), so destabilizers multiply by their bits alone: on a
         code of thousands of qubits the signs are long affine forms and the destabilizers most of the rows. *)
      for r = 0 to (2 * n) - 1 do
        if r <> pr && r <> pr - n && anti_p t.rows.(r) then
          if r < n then (
            xor_into t.rows.(r).x t.rows.(pr).x;
            xor_into t.rows.(r).z t.rows.(pr).z)
          else rowmul n t.rows.(r) t.rows.(pr)
      done;
      t.rows.(pr - n) <- copy_row t.rows.(pr);
      let v = fresh_var t in
      (* The new stabilizer is (-1)^v * signed observable. *)
      let row =
        {
          p with
          s =
            (let a = avar v in
             if base_flip then aflip a else a);
        }
      in
      t.rows.(pr) <- row;
      avar v
  | [] ->
      (* Deterministic: the product of the stabilizers whose destabilizers anticommute. *)
      let scratch = { x = mk_bits n; z = mk_bits n; s = aconst false } in
      for i = 0 to n - 1 do
        if anti_p t.rows.(i) then rowmul n scratch t.rows.(i + n)
      done;
      (* scratch = (-1)^s p, so the signed observable's value is s xor negative. *)
      if base_flip then aflip scratch.s else scratch.s

(* The sign of a Pauli in the stabilizer group, or None if it is not in it. *)
let sign_of (t : t) ?(negative = false) (sites : (int * Code.pauli) list) : aff option =
  let n = t.n in
  let p = pauli_row n sites in
  let anti_p = anti_test n sites p in
  if List.exists (fun r -> anti_p t.rows.(r)) (List.init n (fun i -> n + i)) then None
  else begin
    let scratch = { x = mk_bits n; z = mk_bits n; s = aconst false } in
    for i = 0 to n - 1 do
      if anti_p t.rows.(i) then rowmul n scratch t.rows.(i + n)
    done;
    if Bytes.equal scratch.x p.x && Bytes.equal scratch.z p.z then
      Some (if negative then aflip scratch.s else scratch.s)
    else None
  end

(* A finished tableau read by qubit

   The template checker compares a finished simulation with its specification stabilizer by
   stabilizer (`Fragment_simulation.against`): hundreds of thousands of `sign_of` queries in a CainXu2026
   compile, each testing every one of thousands of rows against a Pauli, a bit at a time per site
   (64% of C2's time).  The rows' bits by qubit answer the same question for every row at once: row
   r anticommutes with p exactly when the XOR over p's qubits q of (x_r[q] and z_p[q]) xor
   (z_r[q] and x_p[q]) is 1, the symplectic product `anticommutes` and `anti_sites` compute. *)

(* [cx.(q)] (resp. [cz.(q)]) has bit r set when row r has an X (resp. Z) bit at qubit q, for the
   qubits below [upto]; read only while the tableau does not change *)
type cols = { upto : int; cx : Bytes.t array; cz : Bytes.t array }

let columns (t : t) ~(upto : int) : cols =
  let upto = max 0 (min upto t.n) in
  let m = 2 * t.n in
  let cx = Array.init upto (fun _ -> mk_bits m) and cz = Array.init upto (fun _ -> mk_bits m) in
  Array.iteri
    (fun r (row : row) ->
      let k = r lsr 3 and bit = 1 lsl (r land 7) in
      for b = 0 to (upto - 1) / 8 do
        let xb = byte_of row.x b and zb = byte_of row.z b in
        if xb lor zb <> 0 then
          for j = 0 to 7 do
            let q = (8 * b) + j in
            if q < upto then begin
              if xb land (1 lsl j) <> 0 then toggle cx.(q) k bit;
              if zb land (1 lsl j) <> 0 then toggle cz.(q) k bit
            end
          done
      done)
    t.rows;
  { upto; cx; cz }

(* [sign_of], read through [columns] taken of this tableau: the same rows multiplied in the same
   order, so the same answer.  A site at or above [upto] falls back to [sign_of]. *)
let sign_of_cols (t : t) (c : cols) ?(negative = false) (sites : (int * Code.pauli) list) : aff option =
  if List.exists (fun (q, _) -> q < 0 || q >= c.upto) sites then sign_of t ~negative sites
  else begin
    let n = t.n in
    let p = pauli_row n sites in
    let mask = mk_bits (2 * n) in
    let fold_in col =
      for w = 0 to (Bytes.length mask / 8) - 1 do
        Bytes.set_int64_le mask (8 * w)
          (Int64.logxor (Bytes.get_int64_le mask (8 * w)) (Bytes.get_int64_le col (8 * w)))
      done
    in
    List.iter
      (fun q ->
        if get p.z q then fold_in c.cx.(q);
        if get p.x q then fold_in c.cz.(q))
      (List.sort_uniq compare (List.map fst sites));
    let anti r = get mask r in
    let stab_anti = ref false in
    for r = n to (2 * n) - 1 do
      if anti r then stab_anti := true
    done;
    if !stab_anti then None
    else begin
      let scratch = { x = mk_bits n; z = mk_bits n; s = aconst false } in
      for i = 0 to n - 1 do
        if anti i then rowmul n scratch t.rows.(i + n)
      done;
      if Bytes.equal scratch.x p.x && Bytes.equal scratch.z p.z then
        Some (if negative then aflip scratch.s else scratch.s)
      else None
    end
  end

(* Conditional Paulis (docs/design/STIM_LER_EXPORT.md, section 6)

   [apply_pauli_if t q letter a] applies the Pauli [letter] on qubit [q] when the affine form [a] is 1:
   every row that anticommutes with it has its sign xored with [a].  A reset is a Z measurement
   followed by [apply_pauli_if t q PX outcome]; a guarded Pauli on a record band is the same rule. *)

let apply_pauli_if (t : t) (q : int) (letter : Code.pauli) (a : aff) : unit =
  if a.c || a.vs <> [] then begin
    let anti (r : row) =
      let x = get r.x q and z = get r.z q in
      match letter with Code.PX -> z | Code.PZ -> x | Code.PY -> x <> z
    in
    (* the stabilizers' signs: no outcome reads a destabilizer's *)
    for i = t.n to (2 * t.n) - 1 do
      let r = t.rows.(i) in
      if anti r then r.s <- axor r.s a
    done
  end

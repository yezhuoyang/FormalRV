(* Conjugation of `.qppm` items by pending CNOTs, shared by the passes that carry a CNOT forward past later
   items instead of running it (`carry-fold`, Carry_fold).

     CX(c -> t); M(P) -> r     equals     M(CX P CX) -> r; CX(c -> t)
     CX(c -> t); frame P       equals     frame CX P CX; CX(c -> t)

   with X_c -> X_c X_t, Z_t -> Z_c Z_t and every other single-qubit Pauli fixed.  Qubits are compared by
   index polynomial: two indices must be equal or differ by a nonzero constant, and anything else refuses
   (`Skip`), since a pass cannot then tell the two wires apart.  A product that would hold X and Z on one
   qubit also refuses, since the sign of the image is then not tracked here.  Test: compiler/test/qppm_to_qec/carry_fold_tests.ml. *)
open Qppm_ast
open Gexpr

exception Skip of string

let skip fmt = Printf.ksprintf (fun s -> raise (Skip s)) fmt

(* `a - b` read exactly: the passes compare indices at a loop index where nothing truncates. *)
let rec exact (e : Gexpr.expr) : Gexpr.expr =
  match e with
  | Gexpr.Add (a, b) -> Gexpr.Add (exact a, exact b)
  | Gexpr.Sub (a, b) -> Gexpr.Add (exact a, Gexpr.Mul (Gexpr.Lit (-1), exact b))
  | Gexpr.Mul (a, b) -> Gexpr.Mul (exact a, exact b)
  | e -> e

(* The constant difference of two indices, when there is one. *)
let diff (a : gexpr) (b : gexpr) : int option = Measurement_lowering.const_diff (exact a) (exact b)
let same a b = diff a b = Some 0

(* Are two indices the same wire?  Refuses when the constant difference is missing, unless [apart] (a pass's
   own proof that two indices name different wires, `carry-ahead`) says they differ. *)
let same_wire ?(apart = fun (_ : gexpr) (_ : gexpr) -> false) a b =
  match diff a b with
  | Some d -> d = 0
  | None when apart a b -> false
  | None ->
      skip "cannot tell q[%s] and q[%s] apart" (Gexpr.pp (Gexpr.of_gexpr a)) (Gexpr.pp (Gexpr.of_gexpr b))

type cnot = { ctrl : gexpr; targ : gexpr }

(* The product's image: its data factors in their order, new qubits after, then its ancilla factors. *)
let factors ?apart (pending : cnot list) (fs : pfactor list) : pfactor list =
  let same_wire = same_wire ?apart in
  let qs, ancs = List.partition (fun f -> f.reg = Q) fs in
  List.iter
    (fun f ->
      if f.sel <> None then skip "a selective factor";
      if f.kind = Y then skip "a Y factor")
    qs;
  let table = ref (List.map (fun f -> (f.qubit, (f.kind = X, f.kind = Z))) qs) in
  let get e =
    match List.find_opt (fun (k, _) -> same_wire k e) !table with Some (_, v) -> v | None -> (false, false)
  in
  let set e v =
    if List.exists (fun (k, _) -> same_wire k e) !table then
      table := List.map (fun (k, o) -> if same_wire k e then (k, v) else (k, o)) !table
    else table := !table @ [ (e, v) ]
  in
  List.iter
    (fun { ctrl; targ } ->
      let xc, zc = get ctrl and xt, zt = get targ in
      set targ (xt <> xc, zt);
      set ctrl (xc, zc <> zt))
    pending;
  let image =
    List.concat_map
      (fun (e, (x, z)) ->
        if x && z then skip "q[%s] would hold X and Z" (Gexpr.pp (Gexpr.of_gexpr e));
        let f kind = { qubit = e; kind; reg = Q; sel = None } in
        (if x then [ f X ] else []) @ if z then [ f Z ] else [])
      !table
  in
  image @ ancs

(* An item after the pending CNOTs, moved before them.  Anything this cannot see through refuses. *)
let rec item ?apart (pending : cnot list) (p : ast) : ast =
  let go = item ?apart pending and factors = factors ?apart in
  match p with
  | Nop | PrepMagic _ | ParityC _ -> p
  | App (a, b) -> App (go a, go b)
  | ForRange (v, a, b, q) -> ForRange (v, a, b, go q)
  | ForRangeH (v, a, b, q) -> ForRangeH (v, a, b, go q)
  | ForRangeDown (v, a, q) -> ForRangeDown (v, a, go q)
  | Ite (g, a, b) -> Ite (g, go a, go b)
  | Cond (s, q) -> Cond (s, go q)
  | CondNot (s, q) -> CondNot (s, go q)
  | MeasP (fs, r) ->
      let image = factors pending fs in
      if image = [] then skip "a readout whose image is the identity";
      MeasP (image, r)
  | Meas (q, dst) -> (
      match factors pending [ { qubit = q; kind = Z; reg = Q; sel = None } ] with
      | [ f ] when f.kind = Z && same f.qubit q -> p
      | image -> MeasP (image, { creg = C; cidx = dst }))
  | FrameP fs -> ( match factors pending fs with [] -> Nop | image -> FrameP image)
  | FrameC fs -> ( match factors pending fs with [] -> Nop | image -> FrameC image)
  | Embed _ | Call _ | PpmRot _ | Gate _ | Rot _ -> skip "an item that cannot be conjugated"

(* C2's fragment simulator recycles a fresh qubit whose last operation measures it (Fragment_simulation.simulate
   ~recycle, used by the merge check): the qubit is reset to |0> and its tableau index serves the next fresh
   qubit.  The state on the data and their references must not change, so every verdict of the merge check
   (`against`, signs of Paulis on data and references) is the same with and without recycling.

   Random fragments: data qubits and fresh ancillas under H, S, CNOT and CZ, ancillas measured in Z or X (each
   ancilla's last use a measurement, or left live), the outcomes recorded.  For every fragment the recorded
   outcomes are equal as affine forms, and so is the sign (or absence) of every one-qubit and two-qubit Pauli
   on the data and references, with recycling and without; the recycled tableau is smaller. *)
open Formalrv_compile
open Sysc_ir

let check label ok =
  if not ok then (
    Printf.printf "FAIL c2 recycle: %s\n" label;
    exit 1)

let key _ (q : qubit) =
  match q with
  | QD e -> "d:" ^ Gexpr.pp e
  | QG (g, e) -> g ^ ":" ^ Gexpr.pp e
  | QA e -> "a:" ^ Gexpr.pp e
  | QP e -> "p:" ^ Gexpr.pp e

let is_data k = String.length k > 2 && String.sub k 0 2 = "d:"

(* a measurement its guard skips measured nothing: that ancilla is not recycled (it stays entangled with the
   data), and the state on the data and references is the plain simulation's *)
let guarded_skip () =
  let d0 = QD (Gexpr.Lit 0) and a = QG ("a", Gexpr.Lit 0) and b = QG ("a", Gexpr.Lit 1) in
  let r i = BI ("r", Gexpr.Lit i, Gexpr.Lit 1) in
  let guards = Hashtbl.create 1 in
  Hashtbl.replace guards 0 [ r 0 ];
  let ops =
    [
      (Parity ("v", Gexpr.Lit 1, Gexpr.Lit 1, [ BS (Qppm_ast.C, Gexpr.Lit 0) ], r 0, Gexpr.Lit 1), []);
      (G2 ("CNOT", d0, a), []);
      (Meas (Sys_ast.BZ, a, r 1), [ (Fragment_simulation.guard_name, 0) ]);
      (G1 ("H", b), []);
      (G2 ("CNOT", b, d0), []);
      (Meas (Sys_ast.BX, b, r 2), []);
    ]
  in
  let sim recycle =
    Fragment_simulation.simulate ~key ~is_data
      ~source:(fun _ -> false)
      ~guards:(Hashtbl.find guards) ~recycle ops
  in
  let plain = sim false and recycled = sim true in
  let paulis = [ Code.PX; Code.PY; Code.PZ ] in
  List.iter
    (fun p ->
      List.iter
        (fun p' ->
          let sites = [ (0, p); (1, p') ] in
          check "a skipped measurement: the data and reference signs"
            (Sysc_stab.sign_of plain.Fragment_simulation.t sites
            = Sysc_stab.sign_of recycled.Fragment_simulation.t sites))
        paulis)
    paulis;
  check "a skipped measurement leaves the ancilla entangled"
    (Sysc_stab.sign_of recycled.Fragment_simulation.t [ (0, Code.PX); (1, Code.PX) ] = None)

let () =
  Random.init 2026;
  let nd = 4 and fragments = 200 and smaller = ref 0 in
  for f = 1 to fragments do
    (* rounds of: fresh ancillas entangled with data by gates, then measured *)
    let ops = ref [] and outs = ref [] and next = ref 0 in
    let add o = ops := (o, []) :: !ops in
    let d i = QD (Gexpr.Lit i) in
    for _ = 1 to 1 + Random.int 4 do
      let k = 1 + Random.int 3 in
      let ancs =
        List.init k (fun _ ->
            let a = QG ("a", Gexpr.Lit !next) in
            incr next;
            a)
      in
      List.iter
        (fun a ->
          if Random.bool () then add (G1 ("H", a));
          for _ = 1 to 1 + Random.int 4 do
            let q = d (Random.int nd) in
            match Random.int 4 with
            | 0 -> add (G2 ("CNOT", q, a))
            | 1 -> add (G2 ("CNOT", a, q))
            | 2 -> add (G2 ("CZ", q, a))
            | _ -> add (G1 ((if Random.bool () then "H" else "S"), q))
          done)
        ancs;
      List.iter
        (fun a ->
          (* most ancillas are measured (their last use); some stay live *)
          if Random.int 5 > 0 then begin
            let r = BI ("r", Gexpr.Lit (List.length !outs), Gexpr.Lit 1) in
            outs := r :: !outs;
            add (Meas ((if Random.bool () then Sys_ast.BZ else Sys_ast.BX), a, r))
          end)
        ancs
    done;
    let ops = List.rev !ops in
    let plain = Fragment_simulation.simulate ~key ~is_data ops in
    let recycled = Fragment_simulation.simulate ~key ~is_data ~recycle:true ops in
    if recycled.Fragment_simulation.t.Sysc_stab.n < plain.Fragment_simulation.t.Sysc_stab.n then incr smaller;
    List.iter
      (fun r ->
        let k = Fragment_simulation.bkey [] r in
        check
          (Printf.sprintf "fragment %d: outcome %s" f k)
          (Hashtbl.find plain.Fragment_simulation.outs k = Hashtbl.find recycled.Fragment_simulation.outs k))
      !outs;
    (* the fragment's data (those it touches, first-use order) are indices [0, m), their references [m, 2m), in
       both tableaux *)
    let m = List.length plain.Fragment_simulation.data in
    check
      (Printf.sprintf "fragment %d: the same data" f)
      (plain.Fragment_simulation.data = recycled.Fragment_simulation.data);
    let paulis = [ Code.PX; Code.PY; Code.PZ ] in
    let wires = List.init (2 * m) Fun.id in
    let singles = List.concat_map (fun i -> List.map (fun p -> [ (i, p) ]) paulis) wires in
    let pairs =
      List.concat_map
        (fun i ->
          List.concat_map
            (fun j ->
              if j <= i then []
              else List.concat_map (fun p -> List.map (fun p' -> [ (i, p); (j, p') ]) paulis) paulis)
            wires)
        wires
    in
    List.iter
      (fun sites ->
        check
          (Printf.sprintf "fragment %d: a Pauli on the data and references" f)
          (Sysc_stab.sign_of plain.Fragment_simulation.t sites
          = Sysc_stab.sign_of recycled.Fragment_simulation.t sites))
      (singles @ pairs);
    (* the sparse anticommutation test (a bit per site) is the full-width symplectic product, on every row *)
    let t = plain.Fragment_simulation.t in
    let n = t.Sysc_stab.n in
    for _ = 1 to 20 do
      let k = 1 + Random.int (min n 6) in
      let qs = List.sort_uniq compare (List.init k (fun _ -> Random.int n)) in
      let sites = List.map (fun q -> (q, List.nth paulis (Random.int 3))) qs in
      let p = Sysc_stab.pauli_row n sites in
      Array.iter
        (fun r ->
          check
            (Printf.sprintf "fragment %d: sparse anticommutation" f)
            (Sysc_stab.anti_sites r sites = Sysc_stab.anticommutes n r p))
        t.Sysc_stab.rows
    done;
    (* the finished tableau read by qubit (`columns`) answers every sign query as `sign_of` does: the
       data and references, random Paulis of any weight with repeated sites, and sites above the
       columns (the fallback) *)
    List.iter
      (fun upto ->
        let c = Sysc_stab.columns t ~upto in
        let random () =
          let k = 1 + Random.int n in
          List.init k (fun _ -> (Random.int n, List.nth paulis (Random.int 3)))
        in
        List.iter
          (fun sites ->
            let negative = Random.bool () in
            check
              (Printf.sprintf "fragment %d: a sign read by qubit (columns below %d)" f upto)
              (Sysc_stab.sign_of t ~negative sites = Sysc_stab.sign_of_cols t c ~negative sites))
          (singles @ pairs @ List.init 40 (fun _ -> random ())))
      [ 2 * m; n ];
    (* a row's sites, read a byte at a time, are its letters read a bit at a time *)
    Array.iter
      (fun r ->
        let naive =
          List.filter_map
            (fun q ->
              match (Sysc_stab.get r.Sysc_stab.x q, Sysc_stab.get r.Sysc_stab.z q) with
              | false, false -> None
              | true, false -> Some (q, Code.PX)
              | false, true -> Some (q, Code.PZ)
              | true, true -> Some (q, Code.PY))
            (List.init n Fun.id)
        in
        check (Printf.sprintf "fragment %d: a row's sites" f) (Sysc_stab.row_sites r n = naive))
      t.Sysc_stab.rows
  done;
  check "recycling shrinks the tableau of some fragments" (!smaller > 0);
  guarded_skip ();
  Printf.printf
    "c2 recycle: %d random fragments, outcomes and data+reference signs equal with and without recycling (%d \
     tableaux smaller); sparse anticommutation equals the symplectic product; signs read by qubit equal \
     sign_of\n"
    fragments !smaller

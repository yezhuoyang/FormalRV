(* C2, the rows of a surgery window, as emitted. *)

open Sysc_ir
open Fragment_simulation

(* A surgery window's rows, as emitted (Expand_windows.extract_window): each row's circuit, simulated
   alone with every qubit but its check qubit carrying data, measures exactly its signed row (the
   data of the bound blocks and the window band; mixed letters take `check_circuit`'s general
   path).  Returns the rows checked.  The rows are prepared in order (their names evaluated), then
   simulated and compared in parallel (Work_pool); the first row that fails, in order, fails the check. *)
(* `layered-windows`: the rows' circuits read from the round unit's body as emitted (its group of
   check qubits, then operations).  Every operation acts on exactly one row's check qubit and is
   returned to that row.  Row r precedes row r' when an operation of r comes before an operation of
   r' of another Pauli on a common qubit (operations of one Pauli on a qubit commute); with no cycle
   the body is the rows' circuits one after another in a topological order, up to commuting
   operations, and each row's circuit is its operations in body order. *)
let window_rows_of_body (c : Expand_windows.window_cert) (body : prog) : prog array =
  let what = Printf.sprintf "%s: window `%s`" c.Expand_windows.wc_unit c.Expand_windows.wc_name in
  let rows = Array.of_list c.Expand_windows.wc_rows in
  let n = Array.length rows in
  let owner = Hashtbl.create ((2 * n) + 1) in
  Array.iteri (fun j (_, anc, _, _) -> Hashtbl.replace owner (raw_key [] anc) j) rows;
  let per = Array.make n [] in
  let seen : (string * char, int list) Hashtbl.t = Hashtbl.create 4096 in
  let before : (int * int, unit) Hashtbl.t = Hashtbl.create 4096 in
  List.iteri
    (fun pos it ->
      match it with
      | Def (_, _, GPhys) when pos = 0 -> ()
      | Op o ->
          let qs =
            match o with
            | G1 (_, x) | Meas (_, x, _) -> [ x ]
            | G2 (_, x, y) -> [ x; y ]
            | _ -> mismatch "%s: operation %d of the round is not a gate or measurement" what pos
          in
          let r =
            match
              List.sort_uniq compare (List.filter_map (fun q -> Hashtbl.find_opt owner (raw_key [] q)) qs)
            with
            | [ r ] -> r
            | _ -> mismatch "%s: operation %d of the round must act on exactly one row's check qubit" what pos
          in
          let cls =
            match o with
            | G2 ("CNOT", _, _) -> [ 'Z'; 'X' ]
            | G2 ("CY", _, _) -> [ 'Z'; 'Y' ]
            | G2 ("CZ", _, _) -> [ 'Z'; 'Z' ]
            | _ -> List.map (fun _ -> 'O') qs
          in
          List.iter2
            (fun q cl ->
              let k = raw_key [] q in
              List.iter
                (fun cl' ->
                  if cl' <> cl || cl = 'O' then
                    List.iter
                      (fun r' -> if r' <> r then Hashtbl.replace before (r', r) ())
                      (Option.value ~default:[] (Hashtbl.find_opt seen (k, cl'))))
                [ 'X'; 'Y'; 'Z'; 'O' ];
              let l = Option.value ~default:[] (Hashtbl.find_opt seen (k, cl)) in
              if not (List.mem r l) then Hashtbl.replace seen (k, cl) (r :: l))
            qs cls;
          per.(r) <- it :: per.(r)
      | _ -> mismatch "%s: item %d of the round is neither its check qubits nor an operation" what pos)
    (Sysc_ir.items body);
  Array.iteri (fun j l -> if l = [] then mismatch "%s: row %d has no operation in the round" what j) per;
  let indeg = Array.make n 0 and succ = Array.make n [] in
  Hashtbl.iter
    (fun (a, b) () ->
      indeg.(b) <- indeg.(b) + 1;
      succ.(a) <- b :: succ.(a))
    before;
  let ready = ref (List.filter (fun i -> indeg.(i) = 0) (List.init n Fun.id)) and done_ = ref 0 in
  while !ready <> [] do
    let i = List.hd !ready in
    ready := List.tl !ready;
    incr done_;
    List.iter
      (fun b ->
        indeg.(b) <- indeg.(b) - 1;
        if indeg.(b) = 0 then ready := b :: !ready)
      succ.(i)
  done;
  if !done_ <> n then
    mismatch "%s: the rows' operations interleave in no order of the rows (non-commuting gates cross)" what;
  Array.map (fun l -> seq_all (List.rev l)) per

let check_window ?(body : prog option) (c : Expand_windows.window_cert) : int =
  let rows =
    match body with
    | None -> c.Expand_windows.wc_rows
    | Some b ->
        let chunks = window_rows_of_body c b in
        List.mapi
          (fun j (_, anc, sites, negative) -> (chunks.(j), anc, sites, negative))
          c.Expand_windows.wc_rows
  in
  let rec prep j = function
    | [] -> []
    | (chunk, anc, sites, negative) :: rest -> (
        let what =
          Printf.sprintf "%s: window `%s` row %d" c.Expand_windows.wc_unit c.Expand_windows.wc_name j
        in
        (* every qubit but the check qubit carries data: a gate on a qubit outside the row shows *)
        match
          let anc = raw_key [] anc in
          prepare ~key:raw_key ~is_data:(fun k -> k <> anc) (unroll [] chunk)
        with
        | plan ->
            let obs = try Ok (List.map (fun (q, p) -> (raw_key [] q, p)) sites) with e -> Error e in
            Ok (what, plan, List.length sites, obs, negative) :: prep (j + 1) rest
        | exception e -> [ Error e ])
  in
  let checked = prep 0 rows in
  List.iter
    (function Ok () -> () | Error e -> raise e)
    (Work_pool.map_results
       (function
         | Error e -> raise e
         | Ok (what, plan, nsites, obs, negative) ->
             let sim = run plan in
             let out =
               match List.of_seq (Hashtbl.to_seq_values sim.outs) with
               | [ o ] -> o
               | _ -> mismatch "%s: the row writes %d outcomes, one expected" what (Hashtbl.length sim.outs)
             in
             if List.length sim.data <> nsites then
               mismatch "%s: the circuit touches %d of the row's %d qubits" what (List.length sim.data) nsites;
             against ~what sim (match obs with Ok o -> o | Error e -> raise e) negative out)
       checked);
  List.length c.Expand_windows.wc_rows

(* A round unit of products under selectors ([guards]: the rows under a record, with the record): its rows with
   every such row measured, with none, and at four draws.  The one operation under a row's record is the H that
   prepares its check qubit.  At a valuation where the record is 0 the H is not run: the row must then be its
   check qubit, fresh in |0>, as the control of every gate of the row (CNOT, CY or CZ from it) with no other
   gate on it before its readout, so that the row acts on nothing; the other rows are checked as a window's
   rows are. *)
let check_masked_window (guards : (int * band) list) (body : prog) (c : Expand_windows.window_cert) : int =
  let rows = Array.of_list guards in
  let ng = Array.length rows in
  let index = Hashtbl.create 64 in
  Array.iteri (fun g (_, cell) -> Hashtbl.replace index cell g) rows;
  let decide (value : bool array) (it : prog) : prog =
    match it with
    | Guard ([ b ], (Op (G1 ("H", _)) as op)) -> (
        match Hashtbl.find_opt index b with
        | Some g -> if value.(g) then op else Skip
        | None ->
            mismatch "%s: a preparation under a record that is no selector of the unit"
              c.Expand_windows.wc_unit)
    | Guard _ | GuardNot _ | Cases _ | Call _ | For _ ->
        mismatch "%s: a guard that is not one H under one record, a loop, a call or a case"
          c.Expand_windows.wc_unit
    | it -> it
  in
  let certs = Array.of_list c.Expand_windows.wc_rows in
  let st = Random.State.make [| 20261114 |] in
  let valuations =
    Array.make ng true :: Array.make ng false
    :: List.init 4 (fun _ -> Array.init ng (fun _ -> Random.State.bool st))
  in
  List.fold_left
    (fun a value ->
      let off =
        List.filter_map (fun g -> if value.(g) then None else Some (fst rows.(g))) (List.init ng Fun.id)
      in
      let chunks = window_rows_of_body c (seq_all (List.map (decide value) (Sysc_ir.items body))) in
      List.iter
        (fun j ->
          let _, anc, _, _ = certs.(j) in
          List.iter
            (function
              | Op (G2 (("CNOT" | "CY" | "CZ"), ctl, _)) when ctl = anc -> ()
              | Op (Meas (_, q, _)) when q = anc -> ()
              | _ ->
                  mismatch
                    "%s: window `%s` row %d, its record 0: an operation that is not a gate controlled by its \
                     check qubit or its readout"
                    c.Expand_windows.wc_unit c.Expand_windows.wc_name j)
            (Sysc_ir.items chunks.(j)))
        off;
      let on =
        List.filteri
          (fun j _ -> not (List.mem j off))
          (List.mapi
             (fun j (_, anc, sites, negative) -> (chunks.(j), anc, sites, negative))
             c.Expand_windows.wc_rows)
      in
      ignore (check_window { c with Expand_windows.wc_rows = on; wc_layered = false });
      a + List.length c.Expand_windows.wc_rows)
    0 valuations

let window_rows = ref 0
let reset () = window_rows := 0

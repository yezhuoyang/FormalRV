(* Optimization `cat-gates` (`Sysc_cat_gates`): a unit rewritten into CNOT gates, X and Z readouts
   and preparations is the same channel as the unit P2 wrote.

   Each case builds a unit in P2's shape, rewrites it, and runs both on a state vector over every
   branch of the readouts: the same records have the same probability and leave the same state on
   the data qubits.  Checked: a merge of a product of Z letters over several rounds (a control per
   check, the merge qubit prepared by a Hadamard and read in Z), with a negative row, on entangled
   inputs; a product of X letters, which the pass leaves; and the refusals of a product with X and
   Z letters on the data, of a CZ outside a window, of a Hadamard on a data qubit, of a control
   used again after its readout and of a merge qubit that no Hadamard prepares, or prepares late.
   After the rewrite the unit holds no Hadamard and no CZ.  The census of a listing's text
   (`Gate_alphabet`) is checked on a small listing.

   `cat-rotations-outside` (`Sysc_cat_gates.left_as_written`), on a block with several logical
   qubits, where a rotation item's factor is a call of its row's ladder: a Y ladder that only
   rotation items call is left as written with them, and goes to the pass, which refuses its CY,
   when another unit calls it; an item that calls a Z ladder is rewritten, and run on a state
   vector with the ladder's alternatives it is the channel the written item is with the written
   ladder, where the written item with the conjugated ladder is another; the census reads a
   ladder's alternatives. *)
open Formalrv_compile
open Sysc_ir

let checked = ref 0

let check name ok =
  if not ok then failwith ("cat gates: " ^ name);
  incr checked

(* ---- a state vector over real amplitudes: H, X, Z, CNOT and CZ are real ---- *)

let apply1 (n : int) (g : string) (q : int) (v : float array) : float array =
  let w = Array.make (1 lsl n) 0. in
  let s = 1. /. sqrt 2. in
  Array.iteri
    (fun i a ->
      let b = (i lsr q) land 1 and j = i lxor (1 lsl q) in
      match g with
      | "H" ->
          w.(i) <- (w.(i) +. if b = 1 then -.s *. a else s *. a);
          w.(j) <- w.(j) +. (s *. a)
      | "X" -> w.(j) <- w.(j) +. a
      | "Z" -> w.(i) <- (w.(i) +. if b = 1 then -.a else a)
      | _ -> failwith ("gate " ^ g))
    v;
  w

let apply2 (n : int) (g : string) (c : int) (t : int) (v : float array) : float array =
  let w = Array.make (1 lsl n) 0. in
  Array.iteri
    (fun i a ->
      let bc = (i lsr c) land 1 and bt = (i lsr t) land 1 in
      match g with
      | "CNOT" ->
          let j = if bc = 1 then i lxor (1 lsl t) else i in
          w.(j) <- w.(j) +. a
      | "CZ" -> w.(i) <- (w.(i) +. if bc = 1 && bt = 1 then -.a else a)
      | _ -> failwith ("gate " ^ g))
    v;
  w

(* the two branches of a Z readout of q: (outcome, probability, normalised state) *)
let read_z (q : int) (v : float array) : (int * float * float array) list =
  List.filter_map
    (fun b ->
      let w = Array.mapi (fun i a -> if (i lsr q) land 1 = b then a else 0.) v in
      let p = Array.fold_left (fun acc a -> acc +. (a *. a)) 0. w in
      if p < 1e-12 then None else Some (b, p, Array.map (fun a -> a /. sqrt p) w))
    [ 0; 1 ]

(* ---- an interpreter of a unit body with literal loops ---- *)

let value env e =
  match Gexpr.fold (Gexpr.subst_env env e) with
  | Gexpr.Lit k -> k
  | _ -> failwith "a loop bound or an index is not closed"

(* Every branch of the readouts: the records in the order written, its probability, the state. *)
let run ?(env = []) ?(units = []) ~(n : int) ~(qubit : (string * Gexpr.idx) list -> qubit -> int)
    (body : prog) (v0 : float array) : (int list * float * float array) list =
  let rec go env p (branches : (int list * float * float array) list) =
    match p with
    | Skip | Def _ | IDef _ -> branches
    (* a helper's alternative, and a call of a helper given as (formals, body) *)
    | Cases (sel, alts) -> go env (List.assoc (value env sel) alts) branches
    | Call (name, args) ->
        let formals, callee = List.assoc name units in
        go (List.map2 (fun f a -> (f, Gexpr.Lit (value env a))) formals args) callee branches
    | Seq _ -> List.fold_left (fun bs s -> go env s bs) branches (items p)
    | For (x, lo, hi, b) ->
        let lo = value env lo and hi = value env hi in
        let rec iter i bs = if i >= hi then bs else iter (i + 1) (go ((x, Gexpr.Lit i) :: env) b bs) in
        iter lo branches
    | Op (G1 (g, q)) -> List.map (fun (r, pr, v) -> (r, pr, apply1 n g (qubit env q) v)) branches
    | Op (G2 (g, a, b)) ->
        List.map (fun (r, pr, v) -> (r, pr, apply2 n g (qubit env a) (qubit env b) v)) branches
    | Op (Meas (basis, q, _)) ->
        let q = qubit env q in
        List.concat_map
          (fun (r, pr, v) ->
            let v = if basis = Sys_ast.BX then apply1 n "H" q v else v in
            List.map
              (fun (b, p, w) -> (r @ [ b ], pr *. p, if basis = Sys_ast.BX then apply1 n "H" q w else w))
              (read_z q v))
          branches
    | _ -> failwith "a statement the interpreter does not run"
  in
  go env body [ ([], 1., v0) ]

(* The state of the data qubits [0, d) of a branch whose other qubits are each in an eigenstate:
   the amplitudes against the heaviest setting of the other qubits, with the sign of its first
   large entry fixed. *)
let data_state ~(d : int) (v : float array) : float array =
  let mask = (1 lsl d) - 1 in
  let weight = Hashtbl.create 16 in
  Array.iteri
    (fun i a ->
      let k = i lsr d in
      Hashtbl.replace weight k ((a *. a) +. Option.value ~default:0. (Hashtbl.find_opt weight k)))
    v;
  let best =
    Hashtbl.fold
      (fun k w (bk, bw) ->
        if w > bw +. 1e-9 || (abs_float (w -. bw) <= 1e-9 && k < bk) then (k, w) else (bk, bw))
      weight (max_int, -1.)
    |> fst
  in
  let u = Array.init (mask + 1) (fun i -> v.((best lsl d) lor i)) in
  let norm = sqrt (Array.fold_left (fun acc a -> acc +. (a *. a)) 0. u) in
  let u = Array.map (fun a -> a /. norm) u in
  let sign =
    match List.find_opt (fun a -> abs_float a > 1e-6) (Array.to_list u) with
    | Some a when a < 0. -> -1.
    | _ -> 1.
  in
  Array.map (fun a -> sign *. a) u

let close a b =
  Array.length a = Array.length b
  &&
  let ok = ref true in
  Array.iteri (fun i x -> if abs_float (x -. b.(i)) > 1e-7 then ok := false) a;
  !ok

(* Two sets of branches describe the same channel on the data qubits: the same records with the
   same probability and the same data state. *)
let same_channel ~(d : int) l r =
  let table bs = List.sort compare (List.map (fun (rec_, p, v) -> (rec_, p, data_state ~d v)) bs) in
  let l = table l and r = table r in
  List.length l = List.length r
  && List.for_all2
       (fun (ra, pa, va) (rb, pb, vb) -> ra = rb && abs_float (pa -. pb) < 1e-9 && close va vb)
       l r

let lit k = Gexpr.Lit k
let var x = Gexpr.Var x
let ( +! ) a b = Gexpr.Add (a, b)
let ( *! ) a b = Gexpr.Mul (a, b)

(* P2's merge of the product of Z letters on [sites] over [rounds] rounds: the merge qubit m[0]
   prepared by a Hadamard; per round a control k[2s] for the product times X on the merge qubit
   and a control k[2s+1] for X on the merge qubit; the merge qubit read in Z.  [negative] puts
   the Z of a negative row on the first control. *)
let merge_unit ?(negative = false) ?(letters = fun _ -> "CZ") ~(rounds : int) (sites : int list) : prog =
  let k e = QG ("k", e) and m = QG ("m", lit 0) in
  let rec_ i = BQ (Rec, i, lit 1) in
  let s = var "s" in
  seq_all
    [
      Def ("m", lit 1, GPhys);
      For ("p", lit 0, lit 1, Op (G1 ("H", QG ("m", var "p"))));
      Def ("k", lit (2 * rounds), GPhys);
      For
        ( "s",
          lit 0,
          lit rounds,
          seq_all
            ([ Op (G1 ("H", k (s *! lit 2))) ]
            @ (if negative then [ Op (G1 ("Z", k (s *! lit 2))) ] else [])
            @ List.map (fun q -> Op (G2 (letters q, k (s *! lit 2), QD (lit q)))) sites
            @ [
                Op (G2 ("CNOT", k (s *! lit 2), m));
                Op (Meas (Sys_ast.BX, k (s *! lit 2), rec_ (s *! lit 2)));
                Op (G1 ("H", k ((s *! lit 2) +! lit 1)));
                Op (G2 ("CNOT", k ((s *! lit 2) +! lit 1), m));
                Op (Meas (Sys_ast.BX, k ((s *! lit 2) +! lit 1), rec_ ((s *! lit 2) +! lit 1)));
              ]) );
      Op (Meas (Sys_ast.BZ, m, rec_ (lit (2 * rounds))));
    ]

let gates p = List.filter_map (function G1 (g, _) | G2 (g, _, _) -> Some g | _ -> None) (ops_of p)

let () =
  (* three data qubits, the merge qubit, and two controls a round *)
  let d = 3 and rounds = 2 in
  let n = d + 1 + (2 * rounds) in
  let qubit env = function
    | QD e -> value env e
    | QG ("m", e) -> d + value env e
    | QG ("k", e) -> d + 1 + value env e
    | QP e -> value env e
    | _ -> failwith "qubit"
  in
  (* an entangled input on the data qubits, the others in |0> *)
  let input seed =
    let st = Random.State.make [| seed |] in
    let v = Array.make (1 lsl n) 0. in
    for i = 0 to (1 lsl d) - 1 do
      v.(i) <- Random.State.float st 2. -. 1.
    done;
    let norm = sqrt (Array.fold_left (fun acc a -> acc +. (a *. a)) 0. v) in
    Array.map (fun a -> a /. norm) v
  in
  let refused name f =
    match f () with (_ : prog) -> check name false | exception Sysc_cat_gates.Not_cat _ -> incr checked
  in
  List.iter
    (fun (label, negative, sites) ->
      let unit_ = merge_unit ~negative ~rounds sites in
      Sysc_cat_gates.reset ();
      let turned = Sysc_cat_gates.apply "merge" unit_ in
      check
        (label ^ ": no Hadamard, no CZ, no Z gate after the rewrite")
        (List.for_all (fun g -> g = "CNOT" || g = "X") (gates turned));
      check
        (label ^ ": every round's two controls are rewritten, the merge group conjugated")
        (!Sysc_cat_gates.windows = 2 && !Sysc_cat_gates.conjugated = 1
        && !Sysc_cat_gates.plus_preparations = 0);
      check
        (label ^ ": the merge qubit is read in X, the controls in Z")
        (List.filter_map (function Meas (b, QG (g, _), _) -> Some (g, b) | _ -> None) (ops_of turned)
        = [ ("k", Sys_ast.BZ); ("k", Sys_ast.BZ); ("m", Sys_ast.BX) ]);
      List.iter
        (fun seed ->
          let v = input seed in
          check
            (Printf.sprintf "%s: the same records, probabilities and data states (input %d)" label seed)
            (same_channel ~d (run ~n ~qubit unit_ v) (run ~n ~qubit turned v)))
        [ 1; 2; 3; 4; 5 ])
    [ ("Z Z", false, [ 0; 1 ]); ("-Z Z", true, [ 0; 1 ]); ("Z Z Z", false, [ 0; 1; 2 ]); ("Z", false, [ 2 ]) ];
  (* the simulator tells two channels apart: a merge of another product is not the same channel *)
  check "the comparison is not vacuous"
    (not
       (same_channel ~d
          (run ~n ~qubit (merge_unit ~rounds [ 0; 1 ]) (input 1))
          (run ~n ~qubit (Sysc_cat_gates.apply "merge" (merge_unit ~rounds [ 0; 2 ])) (input 1))));
  (* a product of X letters is in the operations already: left as P2 wrote it *)
  let xs = merge_unit ~letters:(fun _ -> "CNOT") ~rounds [ 0; 1 ] in
  Sysc_cat_gates.reset ();
  check "a product of X letters is left unchanged" (Sysc_cat_gates.apply "xs" xs = xs);
  check "its Hadamards on fresh qubits count as preparations of |+>"
    (!Sysc_cat_gates.windows = 0 && !Sysc_cat_gates.plus_preparations = 3);
  (* refusals *)
  refused "X and Z letters on the data" (fun () ->
      Sysc_cat_gates.apply "mixed"
        (merge_unit ~letters:(fun q -> if q = 0 then "CZ" else "CNOT") ~rounds [ 0; 1 ]));
  refused "a CZ outside a window" (fun () ->
      Sysc_cat_gates.apply "cz" (Seq (merge_unit ~rounds [ 0; 1 ], Op (G2 ("CZ", QD (lit 0), QD (lit 1))))));
  refused "a Hadamard on a data qubit" (fun () ->
      Sysc_cat_gates.apply "h" (Seq (merge_unit ~rounds [ 0; 1 ], Op (G1 ("H", QD (lit 0))))));
  refused "a merge qubit that no Hadamard prepares" (fun () ->
      Sysc_cat_gates.apply "unprepared"
        (seq_all
           (List.filter
              (function For ("p", _, _, _) -> false | _ -> true)
              (items (merge_unit ~rounds [ 0; 1 ])))));
  refused "a control used again after its readout" (fun () ->
      Sysc_cat_gates.apply "again"
        (seq_all
           [
             Def ("k", lit 1, GPhys);
             Op (G1 ("H", QG ("k", lit 0)));
             Op (G2 ("CZ", QG ("k", lit 0), QD (lit 0)));
             Op (Meas (Sys_ast.BX, QG ("k", lit 0), BQ (Rec, lit 0, lit 1)));
             Op (G2 ("CNOT", QG ("k", lit 0), QD (lit 1)));
           ]));
  refused "a merge qubit prepared after its first use" (fun () ->
      Sysc_cat_gates.apply "late"
        (match items (merge_unit ~rounds [ 0; 1 ]) with
        | dm :: prep :: rest -> seq_all ((dm :: rest) @ [ prep ])
        | _ -> Skip));
  (* ---- `cat-rotations-outside` on a block with several logical qubits ---- *)
  let ladder k = Expand_env.ladder_prefix ^ k ^ "__Toy" in
  let cq = QP (var "cq") and row k = QD (var "dbase" +! lit k) in
  (* two rows: logical Z on one qubit; logical Y a CY on it and a CNOT onto the rest of the X row *)
  let z_ladder = Cases (var "sel", [ (0, Op (G2 ("CZ", cq, row 0))); (1, Op (G2 ("CZ", cq, row 1))) ]) in
  let y_ladder =
    Cases
      ( var "sel",
        [ (0, Seq (Op (G2 ("CY", cq, row 0)), Op (G2 ("CNOT", cq, row 2)))); (1, Op (G2 ("CY", cq, row 1))) ]
      )
  in
  let calling name = Call (name, [ var "w0"; var (Expand_env.base_var "k") +! lit 0; lit 0 ]) in
  let item = Expand_env.has_prefix "synthItem" in
  let units =
    [
      ("synthItemZ21__Data", calling (ladder "Y"));
      ("synthItemZ5__Data", calling (ladder "Z"));
      ("synthItemZ3__Data", Skip);
      (ladder "Y", y_ladder);
      (ladder "Z", z_ladder);
    ]
  in
  check
    "a Y ladder only rotation items call is left as written with them; an item that calls a Z ladder is not"
    (Sysc_cat_gates.left_as_written ~item units
    = ([ "synthItemZ21__Data"; "synthItemZ3__Data" ], [ ladder "Y" ]));
  check "a Y ladder another unit calls is not left as written"
    (snd (Sysc_cat_gates.left_as_written ~item (("gidneyCompare", calling (ladder "Y")) :: units)) = []);
  refused "and the pass refuses its CY, as it does without the option" (fun () ->
      Sysc_cat_gates.apply (ladder "Y") y_ladder);
  check "a Y ladder called from an item that calls a Z ladder too is not left as written"
    (Sysc_cat_gates.left_as_written ~item
       [
         ("synthItemZ9__Data", Seq (calling (ladder "Y"), calling (ladder "Z")));
         (ladder "Y", y_ladder);
         (ladder "Z", z_ladder);
       ]
    = ([], []));
  check "a Y ladder no unit calls is not left as written"
    (Sysc_cat_gates.left_as_written ~item [ ("synthItemZ3__Data", Skip); (ladder "Y", y_ladder) ]
    = ([ "synthItemZ3__Data" ], []));
  (* an item that calls a Z ladder: the merge of Z on the row `sel` names and Z on data qubit 2,
     P2's unit with the row's factor a call of the ladder *)
  let item_unit ~sel =
    let k e = QG ("k", e) and m = QG ("m", lit 0) in
    let rec_ i = BQ (Rec, i, lit 1) in
    let s = var "s" in
    seq_all
      [
        Def ("m", lit 1, GPhys);
        For ("p", lit 0, lit 1, Op (G1 ("H", QG ("m", var "p"))));
        Def ("k", lit (2 * rounds), GPhys);
        For
          ( "s",
            lit 0,
            lit rounds,
            seq_all
              [
                Op (G1 ("H", k (s *! lit 2)));
                Call (ladder "Z", [ lit sel; var (Expand_env.base_var "k") +! (s *! lit 2); lit 0 ]);
                Op (G2 ("CZ", k (s *! lit 2), QD (lit 2)));
                Op (G2 ("CNOT", k (s *! lit 2), m));
                Op (Meas (Sys_ast.BX, k (s *! lit 2), rec_ (s *! lit 2)));
                Op (G1 ("H", k ((s *! lit 2) +! lit 1)));
                Op (G2 ("CNOT", k ((s *! lit 2) +! lit 1), m));
                Op (Meas (Sys_ast.BX, k ((s *! lit 2) +! lit 1), rec_ ((s *! lit 2) +! lit 1)));
              ] );
        Op (Meas (Sys_ast.BZ, m, rec_ (lit (2 * rounds))));
      ]
  in
  let env = [ (Expand_env.base_var "k", lit (d + 1)) ] in
  let formals = [ "sel"; "cq"; "dbase" ] in
  Sysc_cat_gates.reset ();
  let z_turned = Sysc_cat_gates.apply (ladder "Z") z_ladder in
  check "the Z ladder's alternatives are conjugated"
    (gates z_turned = [ "CNOT"; "CNOT" ] && !Sysc_cat_gates.dispatched = 1);
  List.iter
    (fun sel ->
      let written = item_unit ~sel in
      let turned = Sysc_cat_gates.apply "synthItemZ5__Data" written in
      check
        (Printf.sprintf "row %d: the rewritten item holds no Hadamard and no CZ" sel)
        (List.for_all (fun g -> g = "CNOT") (gates turned));
      let as_written = [ (ladder "Z", (formals, z_ladder)) ]
      and conjugated = [ (ladder "Z", (formals, z_turned)) ] in
      List.iter
        (fun seed ->
          let v = input seed in
          check
            (Printf.sprintf
               "row %d: the rewritten item with the conjugated ladder is the written item with the written \
                one (input %d)"
               sel seed)
            (same_channel ~d
               (run ~env ~units:as_written ~n ~qubit written v)
               (run ~env ~units:conjugated ~n ~qubit turned v));
          check
            (Printf.sprintf
               "row %d: the written item with the conjugated ladder is another channel (input %d)" sel seed)
            (not
               (same_channel ~d
                  (run ~env ~units:as_written ~n ~qubit written v)
                  (run ~env ~units:conjugated ~n ~qubit written v))))
        [ 1; 2; 3 ])
    [ 0; 1 ];
  (* the census reads a ladder's alternatives: a Y ladder left as written is outside the operations *)
  let helper =
    Gate_alphabet.census
      (String.concat "\n"
         [
           "gadget logicalLadderY__Toy[data: dbase + 3, ancilla: cq + 1, c: 0, syndrome: 0](sel, cq, dbase) \
            spans 300 ns:";
           "  case sel:";
           "    0:";
           "      @0 ns  route  ancilla[cq], data[dbase], data[dbase + 2]";
           "      @100 ns  CY  ancilla[cq], data[dbase]";
           "      @200 ns  CNOT  ancilla[cq], data[dbase + 2]";
           "    1:";
           "      @0 ns  route  ancilla[cq], data[dbase + 1]";
           "      @100 ns  CY  ancilla[cq], data[dbase + 1]";
         ])
  in
  check "the census counts a ladder's CY lines, one an alternative, and holds them against the alphabet"
    (helper.Gate_alphabet.gates = [ ("CNOT", 1); ("CY", 2) ]
    && Gate_alphabet.outside ~alphabet:Gate_alphabet.cat helper = [ ("CY", 2) ]);
  (* the listing's own census (Gate_alphabet): lines by operation, readouts by basis *)
  let listing =
    String.concat "\n"
      [
        "gadget g[data: 2, ancilla: 3, c: 2, syndrome: 0]() spans 2000 ns:";
        "  @0 ns  request_ancilla  count=2  ancilla[0:1]";
        "  @250 ns  H  ancilla[0]";
        "  for 0 <= r < 3 every 500 ns:";
        "    @300 ns  CZ  ancilla[0], data[r]";
        "    @400 ns  CNOT  data[0], ancilla[1]";
        "  @900 ns  measure  basis=X  ancilla[0]  -> c[0]";
        "  @900 ns  measure  basis=Z  ancilla[1]  -> c[1]";
        "  @1500 ns  H  data[1]";
        "  @1600 ns  c[0:1] -> decode_syndrome  rounds=1";
      ]
  in
  let c = Gate_alphabet.census listing in
  check "the census counts instruction lines by gate"
    (c.Gate_alphabet.gates = [ ("H", 2); ("CNOT", 1); ("CZ", 1) ]);
  check "and readouts by basis" (c.Gate_alphabet.readouts_x = 1 && c.Gate_alphabet.readouts_z = 1);
  check "a Hadamard on a data qubit is counted apart" (c.Gate_alphabet.hadamards_on_data = 1);
  check "outside a cat qubit's operations: the CZ and the Hadamard on data"
    (Gate_alphabet.outside ~alphabet:Gate_alphabet.cat c = [ ("CZ", 1); ("H on data", 1) ]);
  check "a listing of CNOT gates and readouts is inside"
    (Gate_alphabet.outside ~alphabet:Gate_alphabet.cat
       (Gate_alphabet.census
          "  @0 ns  CNOT  data[0], ancilla[1]\n  @5 ns  measure  basis=Z  ancilla[1]  -> c[0]")
    = []);
  (* a start written as an expression with spaces: the operation is still read *)
  let timed =
    Gate_alphabet.census
      (String.concat "\n"
         [
           "    @200*(T[0]%2) + 550 ns  CNOT  ancilla[1], data[1]";
           "    @200*((T[0]/4%2 + T[0]%2)%2) + 600*(T[0]/2%2) + 450 ns  CZ  ancilla[2], data[2]";
           "    @rv_t + 24900 ns  measure  basis=X  ancilla[0]  -> c[6]";
           "    @rv_t + 25000 ns  H  data[3]";
         ])
  in
  check "an instruction whose start is an expression is counted"
    (timed.Gate_alphabet.gates = [ ("H", 1); ("CNOT", 1); ("CZ", 1) ]
    && timed.Gate_alphabet.readouts_x = 1
    && timed.Gate_alphabet.hadamards_on_data = 1);
  check "and held against the alphabet"
    (Gate_alphabet.outside ~alphabet:Gate_alphabet.cat timed = [ ("CZ", 1); ("H on data", 1) ]);
  Printf.printf
    "cat gates: %d checks (merges of Z products on a state vector, X products, refusals, rotation items and \
     their ladders, the listing census)\n"
    !checked
